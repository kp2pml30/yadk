#| doc
Term Stores

A term store holds hash-consed terms, metavariables and definitions, and
unifies terms with definition unfolding. Two stores implement this interface:
`c-store` and the reference of
`(ya store reference)` in plain ya-lisp, slow but needing no C. Code that takes
a store as a parameter runs on either.

A store is a record of procedures, called as `((store-unify s) st a b)`. Each
takes a state `st`; those that may change it or add a term return a new one,
and only the newest may be used: the C store rejects an older one, the
reference cannot tell, and reusing one there may alias terms.

A term is the same value for the same term (`eq?`, an ff key). It is one of

- `app`: a fixnum head, naming a term constant or a definition, and arguments
- `lvar` i: a rigid variable, equal only to itself
- `meta` i: a metavariable, made by `fresh` and bound by `unify`
- `formal` i: parameter i of a template (a definition body, an axiom statement)

```
(new) → st                    the initial state of a fresh store
(app st head terms) → t st
(lvar st i) → t st
(formal st i) → t st
(view st t) → kind x terms    kind app, lvar, meta or formal; x the head or the index
(deref st t) → t              t, or what its metavariable is bound to, repeatedly
(instance st t terms) → t st  formal i replaced by the i-th of terms
(resolve st t) → t st         bound metavariables replaced, recursively
(define st head t) → st       an app of head unfolds to t with its arguments as the formals
(close st head) → st          head has a definition that is not here
(rank st head n) → st         defined head ranks n ≥ 1 in unify; a rollback may undo it
(fresh st) → meta st          at most 2^24 metavariables
(unify st a b) → result st    #true, or (clash x y), (occurs meta t) or (fuel)
(checkpoint st) → mark st
(rollback st mark) → st       what was made since mark is gone, mark and later marks too
(commit st mark) → st         mark and later marks dropped, the changes kept
(set-fuel st n) → st          unify may take n more steps; new sets 2^32
(stats st) → (steps unfolds metas terms)
```

Definitions are acyclic, so unfolding ends: `define` rejects a body that
mentions its own head, and a head that an earlier body mentions. `unify`
rejects arguments with a formal anywhere in them. A formal of a body past the
definition's arguments is a dummy: each unfolding makes a new metavariable for it.

`unify` keeps a stack of pairs, starting with `(a b)`. It takes a step per pair
popped: out of fuel, it fails; it dereferences both sides; equal sides are
done; a metavariable on the left, else on the right, is bound to the other
side unless it occurs there; apps with the same head and arity push their
argument pairs to go left to right; otherwise the side whose head ranks
higher unfolds, or the side that has a definition; otherwise the pair clashes.
Where the side to unfold has a closed head, `unify` spends all its fuel: what follows
fails too, so nothing succeeds that would not with the definition there.
A definition ranks as its number in definition order until `rank` sets it.
On failure the bindings are as before the call; terms made by unfolding stay,
the fuel spent stays spent, and `x`, `y` are the pair that failed. Apps with
the same head never unfold, even when their arguments clash and the head is a
definition, as in mm0-rs; a caller that wants more unfolds itself.
|#

(define-library (ya store)

	(export
		make-store store?
		store-new store-with store-app store-lvar store-formal store-view store-deref store-instance
		store-resolve store-define store-close store-rank store-fresh store-unify store-checkpoint store-rollback
		store-commit store-set-fuel store-stats
		store-free c-store)

	(import
		(owl core)
		(owl list)
		(owl list-extra)
		(rename (owl declared) (declared fn))
		(owl math)
		(only (owl syscall) error call-with-cleanup))

	(begin

		(define-record-type store
			(make-store new with app lvar formal view deref instance resolve def close rank fresh unify
				checkpoint rollback commit set-fuel stats)
			store?
			(new store-new)
			(with store-with)
			(app store-app)
			(lvar store-lvar)
			(formal store-formal)
			(view store-view)
			(deref store-deref)
			(instance store-instance)
			(resolve store-resolve)
			(def store-define)
			(close store-close)
			(rank store-rank)
			(fresh store-fresh)
			(unify store-unify)
			(checkpoint store-checkpoint)
			(rollback store-rollback)
			(commit store-commit)
			(set-fuel store-set-fuel)
			(stats store-stats))

		(define kinds '(app lvar meta formal))
		(define failures '(#false clash occurs fuel))
		(define digit 16777216) # the C store's numbers come as 24-bit halves

		# (hi lo ...) → (number ...)
		(define (join halves)
			(if (null? halves)
				#n
				(cons (+ (* (car halves) digit) (cadr halves)) (join (cddr halves)))))

		(define store-free (fn 'store-free))

		(define c-store
			(lets ((new (fn 'store-new)) (app (fn 'store-app)) (lvar (fn 'store-lvar)) (formal (fn 'store-formal))
						(view (fn 'store-view)) (instance (fn 'store-instance)) (resolve (fn 'store-resolve))
						(fresh (fn 'store-fresh)) (unify (fn 'store-unify)) (checkpoint (fn 'store-checkpoint))
						(set-fuel (fn 'store-set-fuel)) (stats (fn 'store-stats)))
				(define (split r) (values (car r) (cdr r)))
				(make-store
					new
					(λ (f) (let ((st (new)))
						(call-with-cleanup (λ () (f st)) (λ () (ext "store-end-scope" (car st) #f #f)))))
					(λ (st head args) (split (app st head args)))
					(λ (st i) (split (lvar st i)))
					(λ (st i) (split (formal st i)))
					(λ (st t)
						(let ((v (view st t)))
							(values (list-ref kinds (car v)) (cadr v) (cddr v))))
					(fn 'store-deref)
					(λ (st t args) (split (instance st t args)))
					(λ (st t) (split (resolve st t)))
					(fn 'store-define)
					(fn 'store-close)
					(fn 'store-rank)
					(λ (st) (split (fresh st)))
					(λ (st a b)
						(let ((r (unify st a b)))
							(values
								(if (eq? (car r) #true) #true (cons (list-ref failures (caar r)) (cdar r)))
								(cdr r))))
					(λ (st) (split (checkpoint st)))
					(fn 'store-rollback)
					(fn 'store-commit)
					(λ (st n)
						(if (and (integer? n) (<= 0 n) (< n (* digit digit)))
							(set-fuel st (quotient n digit) (remainder n digit))
							(error "store-set-fuel: not a fuel amount:" n)))
					(λ (st) (join (stats st))))))))
