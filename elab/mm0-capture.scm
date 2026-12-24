# ya-lisp elab/mm0-capture.scm FILE ...
# Unfolding a definition puts its arguments into its value as they are: only its dummies are kept apart from them. So a
# variable given for a bound parameter {x: set} is captured in each argument that the value has below its binder of x, though
# the declared type of the argument has no x. Reports in the statements of each .mm0 FILE, not of its imports, every use of a
# term or definition where the variable given for a bound parameter is free in such an argument, or is given for a 2nd bound
# parameter: `captured` where the value has the argument below the binder, `apart` where it doesn't, `unknown` for one with no
# value. Free variables are those of FV in mm0.md. Exit status 1 for any

(import (mm0 error) (mm0 lex) (mm0 env) (mm0 load))

(define (say sys . parts) (write-stdout sys (string-append (string-concatenate (map show parts)) "\n")))

(define (union xs ys) (fold (λ (out x) (if (memv x out) out (cons x out))) ys xs))
(define (bound? b) (eq? (binder-kind b) 'bound))

# deps: ff of the regular variables with their dependencies; any other variable is free in itself
(define (free-in env deps e)
	(if (pair? e)
		(let* ((d (env-term env (car e))) (bs (term-args d)) (given (zip (λ (b x) (cons (binder-name b) x)) bs (cdr e)))
				(sub (λ (names) (map (λ (n) (cdr (assq n given))) names))))
			(fold
				(λ (out bx)
					(if (bound? (car bx)) out
						(let ((held (sub (binder-deps (car bx))))) (union (remove (λ (v) (memq v held)) (free-in env deps (cdr bx))) out))))
				(sub (cadr (term-ret d))) (zip cons bs (cdr e))))
		(get deps e (list e))))

# (values UNDER MEMO): the pairs (X . Y) of parameters of d such that its value, all unfolded, has Y below a binder of X;
# #false where d has no value. MEMO maps a name to (DECL . UNDER)
(define (under env memo d)
	(let ((old (get memo (decl-name d) #f)))
		(cond
			((and old (eq? (car old) d)) (values (cdr old) memo))
			((or (eq? (decl-kind d) 'term) (not (list-ref d 5))) (values #f memo))
			(else
				(let ((names (map binder-name (term-args d))))
					(let walk ((e (list-ref d 5)) (scope '()) (out '()) (memo memo)
							(done (λ (out memo) (values out (put memo (decl-name d) (cons d out))))))
						(if (pair? e)
							(lets ((t (env-term env (car e))) (bs (term-args t)) (inner memo (under env memo t)))
								(let loop ((cs bs) (xs (cdr e)) (out out) (memo memo))
									(if (null? cs)
										(done out memo)
										(let* ((y (binder-name (car cs)))
												(binds? (λ (x) (if inner (any (λ (p) (and (eq? (car p) x) (eq? (cdr p) y))) inner) (memq x (binder-deps (car cs))))))
												(more (fold (λ (more bx) (if (and (bound? (car bx)) (binds? (binder-name (car bx)))) (cons (cdr bx) more) more)) '() (zip cons bs (cdr e)))))
											(walk (car xs) (union more scope) out memo (λ (out memo) (loop (cdr cs) (cdr xs) out memo)))))))
							(done
								(if (memq e names)
									(fold (λ (out x) (if (or (not (memq x names)) (any (λ (p) (equal? p (cons x e))) out)) out (cons (cons x e) out))) out scope)
									out)
								memo))))))))

# (values HITS MEMO), the hits (USED X VARIABLE Y ARGUMENT KIND) of 1 use
(define (hits-of env memo deps e)
	(lets ((t (env-term env (car e))) (bs (term-args t)))
		(let loop ((cs bs) (xs (cdr e)) (out '()) (memo memo))
			(cond
				((null? cs) (values out memo))
				((not (bound? (car cs))) (loop (cdr cs) (cdr xs) out memo))
				(else
					(let* ((x (binder-name (car cs))) (v (car xs))
							(found
								(filter self
									(zip
										(λ (b a) (and (not (eq? (binder-name b) x)) (not (memq x (binder-deps b))) (memq v (free-in env deps a)) (cons (binder-name b) a)))
										bs (cdr e)))))
						(if (null? found)
							(loop (cdr cs) (cdr xs) out memo)
							(lets ((pairs memo (under env memo t)))
								(loop (cdr cs) (cdr xs)
									(append out
										(map
											(λ (f)
												(list (car e) x v (car f) (cdr f)
													(cond ((not pairs) 'unknown) ((any (λ (p) (equal? p (cons x (car f)))) pairs) 'captured) (else 'apart))))
											found))
									memo)))))))))

(define (hits-in env memo deps e)
	(if (pair? e)
		(lets ((out memo (hits-of env memo deps e)))
			(let loop ((xs (cdr e)) (out out) (memo memo))
				(if (null? xs) (values out memo)
					(lets ((more memo (hits-in env memo deps (car xs)))) (loop (cdr xs) (append out more) memo)))))
		(values '() memo)))

(define (statements d)
	(case (decl-kind d)
		((def) (if (list-ref d 5) (list (list-ref d 5)) '()))
		((axiom theorem) (append (map cadr (list-ref d 3)) (list (list-ref d 4))))
		(else '())))

(define (deps-of d)
	(fold (λ (deps b) (if (bound? b) deps (put deps (binder-name b) (binder-deps b)))) empty (term-args d)))

(define (check sys files)
	(let next ((files files) (cache empty-cache) (atoms empty-atoms) (memo empty) (count 0) (bad 0))
		(if (null? files)
			(begin
				(say sys "mm0-capture: " count " statements; errors " bad)
				(if (= bad 0) 0 1))
			(lets ((path (normalize-path (car files))) (r cache atoms (load-file (sys-fs sys) cache atoms path)))
				(if (or (symbol? r) (mm0-error? r))
					(begin
						(say sys path ": " (if (symbol? r) r (format-error r)))
						(next (cdr files) cache atoms memo count (+ bad 1)))
					(let loop ((todo (concatenate (map (λ (d) (map (λ (e) (cons d e)) (statements d))) (cdr r)))) (memo memo) (count count) (bad bad))
						(if (null? todo)
							(next (cdr files) cache atoms memo count bad)
							(lets ((d (caar todo)) (hits memo (hits-in (car r) memo (deps-of d) (cdar todo))))
								(for-each
									(λ (h)
										(say sys path ": " (decl-name d) ": " (car h) ": " (list-ref h 5) ": " (list-ref h 2) " for {" (list-ref h 1) "} is free in "
											(list-ref h 3) " = " (list-ref h 4)))
									hits)
								(loop (cdr todo) memo (+ count 1) (+ bad (length hits)))))))))))

(define (main sys)
	(let ((files (cdr (command-line sys))))
		(if (null? files)
			(begin (write-stderr sys "usage: mm0-capture.scm FILE ...\n") 2)
			(check sys files))))
