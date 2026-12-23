#| doc
Reference Term Store

The interface of `(ya store)` in plain ya-lisp: what the C store does, as the
specification it is tested against and for a bootstrap without C. A state is
a tuple; terms are node numbers, hash-consed through a table of buckets keyed by
a hash of the node; a mark is a number and the state it was taken in. It is
slow, and it cannot see that a state or term is stale: an old state is just an
old value.
|#

(define-library (ya store reference)

	(export
		reference-store)

	(import
		(owl core)
		(owl list)
		(owl list-extra)
		(owl equal)
		(owl ff)
		(owl math)
		(owl string)
		(only (owl syscall) error)
		(ya store))

	(begin

		(define app 0)
		(define lvar 1)
		(define meta 2)
		(define formal 3)
		(define kinds '(app lvar meta formal))
		(define has-meta 1)
		(define has-formal 2)

		# a state is a tuple of these fields
		(define (slot name)
			(case name
				((nodes) 1) ((n) 2) ((table) 3) ((metas) 4) ((binds) 5) ((defs) 6) ((ndefs) 7)
				((marks) 8) ((serial) 9) ((fuel) 10) ((steps) 11) ((unfolds) 12)
				(else (error "store: no field" name))))

		(define (field st name) (ref st (slot name)))
		(define (put-field st name value) (set st (slot name) value))

		# as the C store takes heads and indices
		(define (index? x) (and (fixnum? x) (<= 0 x)))

		(define max-metas 16777216)

		(define (new)
			(tuple empty 0 empty 0 empty empty 0 #n 0 4294967296 0 0))

		# term → #(kind head-or-index args flags)
		(define (node st x)
			(or (get (field st 'nodes) x #false) (error "store: not a term:" x)))

		(define (kind n) (ref n 1))
		(define (head n) (ref n 2))
		(define (args n) (ref n 3))
		(define (has? n flag) (not (eq? 0 (fxand (ref n 4) flag))))

		(define (mix h x)
			(lets ((lo hi (fx* (fxxor h x) 40503)))
				(fxxor lo hi)))

		(define (mknode st k h xs)
			(lets ((hash (fold mix (mix k h) xs))
						(bucket (get (field st 'table) hash #n))
						(same? (λ (x) (let ((n (node st x))) (and (eq? (kind n) k) (eq? (head n) h) (equal? (args n) xs))))))
				(let loop ((b bucket))
					(cond
						((null? b)
							(lets ((x (+ (field st 'n) 1))
										(flags (fold (λ (f a) (fxior f (ref (node st a) 4)))
											(cond ((eq? k meta) has-meta) ((eq? k formal) has-formal) (else 0)) xs)))
								(values x
									(pipe st
										(put-field 'n x)
										(put-field 'nodes (put (field st 'nodes) x (tuple k h xs flags)))
										(put-field 'table (put (field st 'table) hash (cons x bucket)))))))
						((same? (car b)) (values (car b) st))
						(else (loop (cdr b)))))))

		(define (check-terms st xs who)
			(cond
				((not (list? xs)) (error (string-append who ": argument 3 is not a list:") xs))
				((> (length xs) 255) (error (string-append who ": more than 255 arguments:") xs))
				(else (for-each (λ (x) (node st x)) xs))))

		(define (mkapp st h xs)
			(if (index? h)
				(begin (check-terms st xs "store-app") (mknode st app h xs))
				(error "store-app: argument 2 is not a fixnum:" h)))

		(define (mkleaf k who)
			(λ (st i)
				(if (index? i)
					(mknode st k i #n)
					(error (string-append who ": argument 2 is not a fixnum:") i))))

		(define (view st x)
			(let ((n (node st x)))
				(values (list-ref kinds (kind n)) (head n) (args n))))

		(define (deref st x)
			(let ((n (node st x)))
				(if (eq? (kind n) meta)
					(let ((b (get (field st 'binds) (head n) #false)))
						(if b (deref st b) x))
					x)))

		# f: t memo st → t' memo st, over ts left to right
		(define (map-terms f ts memo st)
			(if (null? ts)
				(values #n memo st)
				(lets ((y memo st (f (car ts) memo st))
							(ys memo st (map-terms f (cdr ts) memo st)))
					(values (cons y ys) memo st))))

		# t xs memo st → t' memo st, formal i replaced by the i-th of xs; with dummies, a formal past xs
		# is a dummy of a definition: 1 new metavariable each
		(define (inst t xs dummies memo st)
			(let ((n (node st t)))
				(cond
					((not (has? n has-formal)) (values t memo st))
					((and (eq? (kind n) formal) (< (head n) (length xs))) (values (list-ref xs (head n)) memo st))
					((and (eq? (kind n) formal) (not dummies)) (error "store: a formal without an argument:" t))
					((get memo t #false) => (λ (r) (values r memo st)))
					((eq? (kind n) formal)
						(lets ((i (field st 'metas)))
							(if (= i max-metas) (error "store-unify: more than 16777216 metavariables:" st))
							(lets ((m st (mknode st meta i #n)))
								(values m (put memo t m) (put-field st 'metas (+ i 1))))))
					(else
						(lets ((ys memo st (map-terms (λ (t memo st) (inst t xs dummies memo st)) (args n) memo st))
									(r st (mknode st app (head n) ys)))
							(values r (put memo t r) st))))))

		(define (instance st t xs)
			(node st t)
			(check-terms st xs "store-instance")
			(lets ((r memo st (inst t xs #false empty st)))
				(values r st)))

		(define (res t memo st)
			(lets ((t (deref st t)) (n (node st t)))
				(cond
					((or (not (has? n has-meta)) (eq? (kind n) meta)) (values t memo st))
					((get memo t #false) => (λ (r) (values r memo st)))
					(else
						(lets ((ys memo st (map-terms res (args n) memo st))
									(r st (mknode st (kind n) (head n) ys)))
							(values r (put memo t r) st))))))

		(define (resolve st t)
			(lets ((r memo st (res t empty st)))
				(values r st)))

		# whether head occurs in t
		(define (mentions? st t h)
			(let loop ((todo (list t)) (seen empty))
				(if (null? todo)
					#false
					(lets ((x (car todo)) (n (node st x)))
						(cond
							((or (not (eq? (kind n) app)) (get seen x #false)) (loop (cdr todo) seen))
							((eq? (head n) h) #true)
							(else (loop (append (args n) (cdr todo)) (put seen x #true))))))))

		(define (mentioned? st h)
			(ff-fold (λ (found k d) (or found (and (cdr d) (mentions? st (cdr d) h)))) #false (field st 'defs)))

		# body is #false for a closed head
		(define (define-as st h body)
			(let ((nd (+ (field st 'ndefs) 1)))
				(put-field (put-field st 'ndefs nd) 'defs (put (field st 'defs) h (cons nd body)))))

		(define (define-head st h body)
			(cond
				((not (index? h)) (error "store-define: argument 2 is not a fixnum:" h))
				((get (field st 'defs) h #false) (error "store-define: a head defined already:" h))
				((has? (node st body) has-meta) (error "store-define: a definition with a metavariable:" body))
				((mentions? st body h) (error "store-define: a definition that mentions its head:" h))
				((mentioned? st h) (error "store-define: a head an earlier definition mentions:" h))
				(else (define-as st h body))))

		(define (close-head st h)
			(cond
				((not (index? h)) (error "store-close: argument 2 is not a fixnum:" h))
				((get (field st 'defs) h #false) (error "store-close: a head defined already:" h))
				((mentioned? st h) (error "store-close: a head an earlier definition mentions:" h))
				(else (define-as st h #false))))

		(define (rank-head st h r)
			(let ((d (get (field st 'defs) h #false)))
				(cond
					((not d) (error "store-rank: not a defined head:" h))
					((not (and (fixnum? r) (< 0 r))) (error "store-rank: a rank below 1:" r))
					(else (put-field st 'defs (put (field st 'defs) h (cons r (cdr d))))))))

		(define (fresh st)
			(let ((i (field st 'metas)))
				(if (= i max-metas)
					(error "store-fresh: more than 16777216 metavariables:" st)
					(lets ((x st (mknode st meta i #n)))
						(values x (put-field st 'metas (+ i 1)))))))

		(define (occurs? st v y)
			(let loop ((todo (list y)) (seen empty))
				(if (null? todo)
					#false
					(let ((x (deref st (car todo))))
						(if (eq? x v)
							#true
							(let ((n (node st x)))
								(if (or (not (has? n has-meta)) (get seen x #false))
									(loop (cdr todo) seen)
									(loop (append (args n) (cdr todo)) (put seen x #true)))))))))

		(define (bind st m t)
			(put-field st 'binds (put (field st 'binds) (head (node st m)) t)))

		(define (rank st x)
			(let ((n (node st x)))
				(if (eq? (kind n) app)
					(let ((d (get (field st 'defs) (head n) #false)))
						(if d (car d) 0))
					0)))

		(define (closed? st x)
			(and (> (rank st x) 0) (not (cdr (get (field st 'defs) (head (node st x)) #false)))))

		(define (unfold st x)
			(lets ((n (node st x))
						(st (put-field st 'unfolds (+ (field st 'unfolds) 1)))
						(r memo st (inst (cdr (get (field st 'defs) (head n) #false)) (args n) #true empty st)))
				(values r st)))

		(define (spend st)
			(put-field (put-field st 'fuel (- (field st 'fuel) 1)) 'steps (+ (field st 'steps) 1)))

		(define (unify st0 a b)
			(if (has? (node st0 a) has-formal) (error "store-unify: a formal outside a template:" a))
			(if (has? (node st0 b) has-formal) (error "store-unify: a formal outside a template:" b))
			(let loop ((todo (list (cons a b))) (st st0))
				(define (fail why st) (values why (put-field st 'binds (field st0 'binds))))
				(cond
					((null? todo) (values #true st))
					((eq? (field st 'fuel) 0) (fail '(fuel) st))
					(else
						(lets ((st (spend st))
									(x (deref st (caar todo)))
									(y (deref st (cdar todo)))
									(todo (cdr todo)))
							(if (eq? x y)
								(loop todo st)
								(lets ((p (node st x)) (q (node st y)))
									(cond
										((eq? (kind p) meta)
											(if (occurs? st x y) (fail (list 'occurs x y) st) (loop todo (bind st x y))))
										((eq? (kind q) meta)
											(if (occurs? st y x) (fail (list 'occurs y x) st) (loop todo (bind st y x))))
										((and (eq? (kind p) app) (eq? (kind q) app) (eq? (head p) (head q)))
											(if (= (length (args p)) (length (args q)))
												(loop (append (zip cons (args p) (args q)) todo) st)
												(fail (list 'clash x y) st)))
										(else
											(lets ((rx (rank st x)) (ry (rank st y)))
												(cond
													((closed? st (if (> rx ry) x y))
														(fail '(fuel) (put-field (put-field st 'steps (+ (field st 'steps) (field st 'fuel))) 'fuel 0)))
													((> rx ry) (lets ((u st (unfold st x))) (loop (cons (cons u y) todo) st)))
													((> ry 0) (lets ((u st (unfold st y))) (loop (cons (cons x u) todo) st)))
													(else (fail (list 'clash x y) st)))))))))))))

		(define (checkpoint st)
			(let ((serial (+ (field st 'serial) 1)))
				(values serial
					(put-field (put-field st 'serial serial) 'marks (cons (cons serial st) (field st 'marks))))))

		# the marks from mark on, or #false
		(define (live st mark who)
			(let loop ((ms (field st 'marks)))
				(cond
					((null? ms) (error (string-append who ": not a live checkpoint:") mark))
					((eq? (caar ms) mark) ms)
					(else (loop (cdr ms))))))

		(define (rollback st mark)
			(fold (λ (old name) (put-field old name (field st name)))
				(cdar (live st mark "store-rollback"))
				'(serial fuel steps unfolds)))

		(define (commit st mark)
			(put-field st 'marks (cdr (live st mark "store-commit"))))

		(define (set-fuel st n)
			(if (and (integer? n) (<= 0 n))
				(put-field st 'fuel n)
				(error "store-set-fuel: not a fuel amount:" n)))

		(define (stats st)
			(map (λ (name) (field st name)) '(steps unfolds metas n)))

		(define reference-store
			(make-store
				new (λ (f) (f (new))) mkapp (mkleaf lvar "store-lvar") (mkleaf formal "store-formal") view deref instance
				resolve define-head close-head rank-head fresh unify checkpoint rollback commit set-fuel stats))))
