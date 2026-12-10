# MM1 compatibility for transpiled proof files (ELABORATOR.md E12.3, tools/mm1-transpile). MM1's
# builtins the transpiler maps to ya-lisp names need nothing here; this is the rest:
#   (fresh PRE)                    refine PRE, then every metavariable left is a new dummy auxN
#   (exact DUMMIES PROOF)          the proof term mm0-rs found, replay-checked only (E12.8)
#   (frozen-proof DUMMIES PROOF)   its MMU proof as it is, judged by mm0-rs and mm0-c only (E12.6)
#   (mm1-string X)  (mm1-nth N L)  MM1's ->string and nth (#undef past the end)
#   (mm1-atom? X)                  MM1's atom?, true of a dummy! value too
#   (mm1-dummy NAME SORT)          MM1's dummy!: (:dummy NAME SORT), which refine makes the dummy
#                                  NAME of SORT; unlike MM1 it does not shadow a variable NAME
# and, ported by hand, the Lisp of R0.2b's library/logic.mm1, MM1 tactics on hidden state that the
# transpiler maps here instead of translating. MM1 Lisp that reads or changes hidden state runs
# as tactics on the state, with the builtins of --Effects below (ELABORATOR.md E12.4)

(define-library (core mm1)
	(import (owl toplevel) (mm0 env) (core context) (core tactic))
	(export fresh foldl foldl%m refine-extra-args exact frozen-proof mm1-string mm1-nth mm1-atom? mm1-dummy
		mm1-undef mm1-def? mm1-lazy mm1-efn mm1-call mm1-apply mm1-map mm1-error
		mm1-world-empty mm1-enter mm1-leave mm1-world-merge
		mm1-static-ref mm1-static-map mm1-ref? mm1-ref! mm1-get! mm1-set! mm1-atom-map! mm1-lookup mm1-insert!
		mm1-refine mm1-refine-value mm1-proof mm1-focus mm1-get-decl mm1-formula)
	(begin
		(define (fresh pre) (tac-then (refine pre) metas-to-dummies))

		(define (exact dummies proof) (list ':exact dummies proof))

		(define (frozen-proof dummies proof) (list ':frozen dummies proof))

		# MM1's #undef: truthy, equal only to itself
		(define mm1-undef (list 'undef))

		(define (dummy-value? x) (and (pair? x) (eq? (car x) ':dummy)))

		(define (mm1-atom? x) (or (symbol? x) (dummy-value? x)))

		# the strings of a reversed list, joined
		(define (concat rev) (fold (λ (acc s) (string-append s acc)) "" rev))

		# a string as it is, anything else as MM1 prints it, strings inside quoted
		(define (mm1-string x)
			(define (show x top)
				(cond
					((string? x) (if top x (string-append "\"" x "\"")))
					((symbol? x) (symbol->string x))
					((number? x) (number->string x 10))
					((eq? x #t) "#t")
					((eq? x #f) "#f")
					((null? x) "()")
					((eq? x mm1-undef) "#undef")
					((dummy-value? x) (symbol->string (cadr x)))
					((pair? x)
						(let loop ((x (cdr x)) (acc (list (show (car x) #f) "(")))
							(cond
								((null? x) (concat (cons ")" acc)))
								((and (pair? x) (not (dummy-value? x))) (loop (cdr x) (ilist (show (car x) #f) " " acc)))
								(else (concat (ilist ")" (show x #f) " . " acc))))))
					(else (error "->string: a value MM1 prints in a way not mapped:" x))))
			(show x #t))

		# past the end of l is #undef, as in MM1
		(define (mm1-nth n l)
			(cond
				((not (pair? l)) mm1-undef)
				((= n 0) (car l))
				(else (mm1-nth (- n 1) (cdr l)))))

		# refine makes (:dummy NAME SORT) the dummy NAME of SORT at its first use
		(define (mm1-dummy name sort) (list ':dummy name sort))

		# logic.mm1: (def (foldl l z s) (if (null? l) z (foldl (tl l) (s z (hd l)) s)))
		(define (foldl l z s) (if (null? l) z (foldl (cdr l) (s z (car l)) s)))

		# logic.mm1's refine-extra-args, for (set-option F extra-args refine-extra-args): arguments
		# past a theorem's hypotheses are modus ponens steps
		(define (refine-extra-args e ps) (foldl ps e (λ (acc p) (list 'ax_mp p acc))))

		# --Effects. An effectful MM1 function becomes one returning a tactic: what MM1 reads from
		# hidden state it reads from the state, what it changes is threaded in it. A run's Lisp
		# world, an ff of heap (ref id → value) and next (the next fixnum id), follows the units as
		# their environments do (core file); a tactic's state carries it as heap, ref-next, ref-base (the
		# first id made since it entered: ids before it, and symbols, persist) and dirty (a
		# persisting ref was written)

		(define (mm1-def? x) (not (eq? x mm1-undef)))

		# a tactic built only when it runs, so its pure parts evaluate then, in MM1's order
		(define-syntax mm1-lazy
			(syntax-rules ()
				((mm1-lazy m) (λ (s) (m s)))))

		(define (fail-in s message) ((tac-fail message) s))

		(define mm1-world-empty (list->ff (list (cons 'heap empty) (cons 'next 0))))

		(define (mm1-enter s w)
			(pipe s (put 'heap (get w 'heap empty)) (put 'ref-next (get w 'next 0)) (put 'ref-base (get w 'next 0)) (put 'dirty #f)))

		# the world after s, and whether it changed
		(define (mm1-leave s w)
			(if (state-get s 'dirty)
				(values (list->ff (list (cons 'heap (state-get s 'heap)) (cons 'next (state-get s 'ref-next)))) #t)
				(values w #f)))

		# w2's refs over w's: a later import's over an earlier one's, as MM1 merges globals
		(define (mm1-world-merge w w2)
			(list->ff
				(list
					(cons 'heap (ff-fold put (get w 'heap empty) (get w2 'heap empty)))
					(cons 'next (max (get w 'next 0) (get w2 'next 0))))))

		(define-record-type mm1-ref
			(make-mm1-ref id init)
			mm1-ref?
			(id mm1-ref-id)
			(init mm1-ref-init))

		# an atom map: an ff of symbol → value
		(define-record-type mm1-map
			(make-mm1-map ff)
			mm1-map?
			(ff mm1-map-ff))

		# an effectful function as a value: a callee calls it by mm1-call
		(define-record-type mm1-fn
			(mm1-efn proc)
			mm1-efn?
			(proc mm1-efn-proc))

		# --Calls of a function that may be effectful

		(define (mm1-call f . args)
			(if (mm1-efn? f) (apply (mm1-efn-proc f) args) (tac-return (apply f args))))

		(define (mm1-apply f . args)
			(apply mm1-call (cons f (append (take args (- (length args) 1)) (last args '())))))

		(define (mm1-map f . ls)
			(let loop ((ls ls) (out '()))
				(if (all pair? ls)
					(tac-bind (apply mm1-call (cons f (map car ls))) (λ (y) (loop (map cdr ls) (cons y out))))
					(tac-return (reverse out)))))

		(define (foldl%m l z f)
			(if (null? l) (tac-return z) (tac-bind (mm1-call f z (car l)) (λ (z) (foldl%m (cdr l) z f)))))

		(define (mm1-error . parts)
			(tac-fail (fold (λ (acc x) (string-append acc (mm1-string x))) "" parts)))

		(define (key-of k)
			(cond
				((symbol? k) k)
				((string? k) (string->symbol k))
				(else (error "atom map: not an atom:" k))))

		# MM1's atom-map! arguments: (KEY VALUE) puts, (KEY) removes
		(define (map-of pairs)
			(make-mm1-map
				(fold (λ (ff p) (if (pair? (cdr p)) (put ff (key-of (car p)) (cadr p)) (del ff (key-of (car p))))) empty pairs)))

		# a ref a top-level def makes: its id is fixed, its value init until written
		(define (mm1-static-ref id init) (make-mm1-ref id init))
		(define (mm1-static-map id . pairs) (make-mm1-ref id (map-of pairs)))

		(define (heap-get s r) (get (state-get s 'heap) (mm1-ref-id r) (mm1-ref-init r)))

		(define (heap-put s r v)
			(let ((id (mm1-ref-id r)))
				(pipe s
					(put 'heap (put (state-get s 'heap) id v))
					(put 'dirty (or (state-get s 'dirty) (symbol? id) (< id (state-get s 'ref-base)))))))

		(define (mm1-ref! . v)
			(λ (s)
				(let ((r (make-mm1-ref (state-get s 'ref-next) mm1-undef)))
					(ok r (heap-put (put s 'ref-next (+ (state-get s 'ref-next) 1)) r (if (pair? v) (car v) mm1-undef))))))

		(define (mm1-get! r)
			(λ (s) (if (mm1-ref? r) (ok (heap-get s r) s) (fail-in s "get!: not a ref"))))

		(define (mm1-set! r v)
			(λ (s) (if (mm1-ref? r) (ok mm1-undef (heap-put s r v)) (fail-in s "set!: not a ref"))))

		(define (mm1-atom-map! . pairs) (mm1-ref! (map-of pairs)))

		# m, a ref or a map, as a map
		(define (map-value s m)
			(let ((v (if (mm1-ref? m) (heap-get s m) m)))
				(and (mm1-map? v) v)))

		# the value at k, else the default, called if it is a procedure, else #undef
		(define (mm1-lookup m k . default)
			(λ (s)
				(let ((v (map-value s m)))
					(cond
						((not v) (fail-in s "lookup: not an atom map"))
						((not (or (symbol? k) (string? k))) (ok mm1-undef s))
						(else
							(let ((x (get (mm1-map-ff v) (key-of k) mm1-undef)))
								(cond
									((mm1-def? x) (ok x s))
									((null? default) (ok mm1-undef s))
									((or (procedure? (car default)) (mm1-efn? (car default))) ((mm1-call (car default)) s))
									(else (ok (car default) s)))))))))

		(define (mm1-insert! m k . v)
			(λ (s)
				(let ((old (and (mm1-ref? m) (map-value s m))))
					(if (not old)
						(fail-in s "insert!: not a mutable atom map")
						(ok mm1-undef
							(heap-put s m
								(make-mm1-map (if (pair? v) (put (mm1-map-ff old) (key-of k) (car v)) (del (mm1-map-ff old) (key-of k))))))))))

		# --Tactics

		# MM1's (refine e): e against the first goal; #undef
		(define (mm1-refine e) (tac-bind (refine e) (λ (_) (tac-return mm1-undef))))

		# a value MM1 refines when a proof or a focus step gives it: #undef, or no goals, leave
		# the goals as they are
		(define (mm1-refine-value v)
			(λ (s) (if (or (not (mm1-def? v)) (null? (state-get s 'goals))) (ok mm1-undef s) ((mm1-refine v) s))))

		# a theorem's proof that runs Lisp: m, then its value refined
		(define (mm1-proof m) (tac-bind m mm1-refine-value))

		# MM1's (focus e ...): m on the first goal alone, which it must close; the other goals come
		# back after
		(define (mm1-focus m)
			(λ (s)
				(let ((goals (state-get s 'goals)))
					(if (null? goals)
						(fail-in s "focus: no goals")
						(let ((r (m (put s 'goals (list (car goals))))))
							(cond
								((not (result-ok? r)) r)
								((pair? (state-get (result-state r) 'goals))
									(fail-in (result-state r) "focus: the focused goal is not solved"))
								(else (ok mm1-undef (put (result-state r) 'goals (cdr goals))))))))))

		# --The environment

		# a formula evaluated as Lisp: its expression, by the notations in scope; a name no variable
		# or term has stays a name, as in MM1
		(define (mm1-formula text)
			(λ (s)
				(let ((r (parse-formula s text #f)))
					(cond
						((string? r) (fail-in s r))
						((string? (cdr r)) (fail-in s (cdr r)))
						(else (ok (car r) s))))))

		(define (binder-sexp b)
			(if (eq? (binder-kind b) 'bound)
				(list (binder-name b) (binder-sort b))
				(list (binder-name b) (binder-sort b) (binder-deps b))))

		# MM1's (get-decl x) of the environment in scope: (term x BINDERS RET), (def x BINDERS RET
		# [VIS DUMMIES VALUE]), (axiom x BINDERS HYPS CONCL), (theorem x BINDERS HYPS CONCL VIS
		# PROOF), else #undef. VIS is pub, which the environment does not keep; PROOF is #undef
		(define (mm1-get-decl x)
			(λ (s)
				(let* ((env (ctx-get (state-get s 'ctx) 'env)) (t (and (symbol? x) (env-term env x))) (h (and (symbol? x) (env-thm env x))))
					(ok
						(cond
							((and t (eq? (decl-kind t) 'def))
								(append (list 'def x (map binder-sexp (term-args t)) (term-ret t))
									(if (list-ref t 5) (list 'pub (list-ref t 4) (list-ref t 5)) '())))
							(t (list 'term x (map binder-sexp (term-args t)) (term-ret t)))
							((and h (eq? (decl-kind h) 'axiom)) (list 'axiom x (map binder-sexp (caddr h)) (cadddr h) (list-ref h 4)))
							(h (list 'theorem x (map binder-sexp (caddr h)) (cadddr h) (list-ref h 4) 'pub mm1-undef))
							(else mm1-undef))
						s))))))
