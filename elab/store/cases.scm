# ya-lisp elab/store/cases.scm CASES SEED
# Randomized small cases run on the C store and the reference in lockstep: a few constants and 2
# definitions, then random steps (fresh, app, instance, unify, resolve, checkpoint, rollback,
# commit, set-fuel). After each step the results and counters of the 2 stores must be equal, terms
# compared as DAGs. Prints what the steps did; exit status 1 on a difference

(import (ya store) (ya store reference) (bench))

(define (say sys . parts)
	(write-stdout sys (foldr (λ (x s) (string-append (str x) s)) "\n" parts)))

(define (next r) (remainder (+ (* r 1103515245) 12345) 2147483648))

# r n → i r', i below n
(define (pick r n)
	(values (remainder (quotient r 65536) n) (next r)))

(define (choose r xs)
	(lets ((i r (pick r (length xs))))
		(values (list-ref xs i) r)))

# head → arity; 5 and 6 are definitions, 7 is closed in some worlds
(define arities '((1 . 0) (2 . 1) (3 . 2) (4 . 2) (5 . 1) (6 . 2) (7 . 0)))

# a world: (S st pool marks) per store; pool: terms, newest first; marks: (mark . pool-size), newest
# first. Both worlds take the same random choices, so their pools match position by position

(define (world S st) (list S st #n #n))
(define (w-store w) (car w))
(define (w-state w) (cadr w))
(define (w-pool w) (caddr w))
(define (w-marks w) (cadddr w))
(define (with-state w st) (list (car w) st (caddr w) (cadddr w)))
(define (add-term w t) (list (car w) (cadr w) (cons t (caddr w)) (cadddr w)))

(define (export w ts)
	(lets ((recs roots size (export-terms (w-store w) (w-state w) ts)))
		(list recs roots)))

(define (outcome w r)
	(if (eq? r #true) r (cons (car r) (export w (cdr r)))))

# a random template over formals 0 .. n-1 and constants, depth d
(define (template S st r n d)
	(lets ((c r (pick r 3)))
		(cond
			((and (eq? c 0) (> n 0))
				(lets ((i r (pick r n)) (t st ((store-formal S) st i))) (values t st r)))
			((or (eq? c 1) (eq? d 0))
				(lets ((t st ((store-app S) st 1 #n))) (values t st r)))
			(else
				(lets ((h r (choose r '(2 3 4)))
							(a st r (template S st r n (- d 1)))
							(b st r (template S st r n (- d 1)))
							(t st ((store-app S) st h (if (eq? h 2) (list a) (list a b)))))
					(values t st r))))))

# 2 definitions and 2 rigid variables; the same r gives the same steps on every store. Each body may
# use 1 formal past the definition's arguments, a dummy: a new metavariable per unfolding. Half the
# worlds rank d5 above d6, so d5 unfolds first. A quarter has a closed head, which takes all the fuel
(define (setup-world S r)
	(lets ((st ((store-new S)))
				(b5 st r (template S st r 2 2))
				(st ((store-define S) st 5 b5))
				(b6 st r (template S st r 3 2))
				(f0 st ((store-formal S) st 0))
				(d5 st ((store-app S) st 5 (list f0)))
				(b6 st ((store-app S) st 3 (list d5 b6)))  # d6 unfolds to an app of d5
				(st ((store-define S) st 6 b6))
				(swap r (choose r '(#f #t)))
				(st (if swap ((store-rank S) ((store-rank S) st 5 7) 6 3) st))
				(shut r (pick r 4))
				(st (if (eq? shut 0) ((store-close S) st 7) st))
				(u st ((store-lvar S) st 0))
				(v st ((store-lvar S) st 1)))
		(values (list S st (list u v) #n) r)))

(define (nth-term w i) (list-ref (w-pool w) i))

# the result of a step that made term t: the term itself as a DAG, so the stores are compared on it
(define (made kind w t)
	(values (cons kind (export w (list t))) (add-term w t)))

# 1 step on a world with the random choices of r; → result world
(define (step w op r)
	(lets ((S (w-store w)) (st (w-state w)) (pool (w-pool w)) (n (length pool)))
		(case op
			((fresh)
				(lets ((m st ((store-fresh S) st)))
					(made 'fresh (with-state w st) m)))
			((app)
				(lets ((h r (choose r (map car arities)))
							(args (let loop ((k (cdr (assq h arities))) (r r) (out #n))
									(if (eq? k 0) out (lets ((i r (pick r n))) (loop (- k 1) r (cons (nth-term w i) out))))))
							(t st ((store-app S) st h args)))
					(made 'app (with-state w st) t)))
			((unify)
				(lets ((i r (pick r n)) (j r (pick r n))
							(res st ((store-unify S) st (nth-term w i) (nth-term w j)))
							(w (with-state w st)))
					(values (outcome w res) w)))
			((cycle) # t against f(t): an occurs check when t is a metavariable
				(lets ((i r (pick r n)) (t (nth-term w i))
							(ft st ((store-app S) st 2 (list t)))
							(res st ((store-unify S) st t ft))
							(w (with-state w st)))
					(values (outcome w res) (add-term w ft))))
			((resolve)
				(lets ((i r (pick r n)) (t st ((store-resolve S) st (nth-term w i))) (w (with-state w st)))
					(values (cons 'resolve (export w (list t))) (add-term w t))))
			((instance)
				(lets ((i r (pick r n)) (j r (pick r n))
							(f st ((store-formal S) st 0))
							(g st ((store-app S) st 3 (list f (nth-term w i))))
							(t st ((store-instance S) st g (list (nth-term w j)))))
					(made 'instance (with-state w st) t)))
			((checkpoint)
				(lets ((k st ((store-checkpoint S) st)))
					(values 'checkpoint (list S st pool (cons (cons k n) (w-marks w))))))
			((rollback commit)
				(if (null? (w-marks w))
					(values 'no-mark w)
					(lets ((i r (pick r (length (w-marks w))))
								(marks (drop (w-marks w) i))
								(k (caar marks)))
						(if (eq? op 'rollback)
							(values 'rollback
								(list S ((store-rollback S) st k) (drop pool (- n (cdar marks))) (cdr marks)))
							(values 'commit (list S ((store-commit S) st k) pool (cdr marks)))))))
			((fuel)
				(lets ((f r (choose r '(0 2 5 100000 100000 100000))))
					(values 'set-fuel (with-state w ((store-set-fuel S) st f)))))
			(else (error "cases: no step" op)))))

(define ops '(fresh fresh app app app unify unify unify unify resolve instance checkpoint checkpoint rollback commit fuel cycle))

(define (bump counts key n) (put counts key (+ n (get counts key 0))))

# → differences and counts: ff kind → number, the kinds of the results, unify steps and unfolds
(define (run-case r steps worlds counts)
	(let loop ((k 0) (r r) (worlds worlds) (bad 0) (counts counts))
		(if (eq? k steps)
			(lets ((w (car worlds)) (s ((store-stats (w-store w)) (w-state w))))
				(store-free (w-state w))
				(values bad (bump (bump counts 'unify-steps (car s)) 'unfolds (cadr s))))
			(lets ((op r (choose r ops))
						(results (map (λ (w) (lets ((res w (step w op r))) (cons res w))) worlds))
						(res (caar results))
						(stats (map (λ (x) ((store-stats (w-store (cdr x))) (w-state (cdr x)))) results))
						(same (and (all (λ (x) (equal? (car x) res)) results)
								(all (λ (s) (equal? s (car stats))) stats)))
						(kind (if (pair? res) (car res) (if (eq? res #true) 'unified res))))
				(loop (+ k 1) (next r) (map cdr results) (if same bad (+ bad 1))
					(bump counts kind 1))))))

(define (main sys)
	(lets ((args (cdr (command-line sys)))
				(n (and (= (length args) 2) (string->number (car args) 10)))
				(seed (and n (string->number (cadr args) 10))))
		(if (not seed)
			(begin (say sys "usage: cases.scm CASES SEED") 2)
			(let loop ((i 0) (r seed) (bad 0) (counts empty))
				(if (< i n)
					(lets ((worlds (map (λ (S) (lets ((w r2 (setup-world S r))) w)) (list c-store reference-store)))
								(b counts (run-case (next r) 60 worlds counts)))
						(if (> b 0) (say sys "case " i " (seed " r "): the stores disagree on " b " steps"))
						(loop (+ i 1) (next (next r)) (+ bad b) counts))
					(begin
						(say sys "cases: " n " cases of 60 steps, "
							(ff-fold (λ (out k v) (string-append out (str k) " " (str v) ", ")) "" counts)
							"the stores disagree on " bad)
						(if (> bad 0) 1 0)))))))
