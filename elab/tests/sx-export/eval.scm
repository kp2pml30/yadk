# The pilot's exported defs (bootstrap/sx/pilot/sqrt.mm0) interpreted on literals against A's Lisp run of each
# function, and a def tampered as a control the comparison must catch.
# ya-elab -I work -I . -I elab elab/tests/sx-export/eval.scm prints each mismatch and a summary
# Values are trees of ws_pr over mz and the numerals of symbols; ws_if takes 1 branch, rec_app f_G T is
# f_step f_G T, and sx_isT checks a value against the program's types
(import (owl toplevel) (ya sys) (mm0 env) (mm0 lex) (mm0 load)
	(bootstrap sx lang sx)
	(only (bootstrap sx lang nat) nat-inc nat-dbl nat-add nat-mul nat-cmp nat-le nat-eq)
	(only (bootstrap sx lang sqrt) sx-sqrt isqrt sqrt sqrt-or-zero))

(define (sym . parts) (string->symbol (string-concatenate (map (λ (p) (if (symbol? p) (symbol->string p) p)) parts))))
(define (suffix? s x) (let ((a (string->list s)) (b (string->list x))) (and (<= (length a) (length b)) (equal? a (drop b (- (length b) (length a)))))))

(define (map2 f a b) (if (or (null? a) (null? b)) '() (cons (f (car a) (car b)) (map2 f (cdr a) (cdr b)))))

(define types (apply append (map sx-program-types (append (sx-program-deps sx-sqrt) (list sx-sqrt)))))

# OVERRIDES ((NAME . VALUE) ...) replace defs' values
(define (interpreter env overrides)
	(define (def-of h)
		(let ((d (env-term env h)))
			(and d (eq? (car d) 'def) (list-ref d 5)
				(cons (map binder-name (caddr d)) (let ((o (assq h overrides))) (if o (cdr o) (list-ref d 5)))))))
	(define (subst e m) (cond ((assq e m) => cdr) ((pair? e) (cons (car e) (map (λ (a) (subst a m)) (cdr e)))) (else e)))
	(define (bad . parts) (error "sx-export eval:" parts))
	(define (graph? e) (and (pair? e) (null? (cdr e)) (suffix? "__rc_G" (symbol->string (car e)))))
	(define (pr? v) (and (pair? v) (eq? (car v) 'pr)))
	(define (sym-of s) (ev (list (sym "sym_" (sx-mangle s)))))
	# a value of type TY, PARAMS ((NAME . TYPE) ...)
	(define (of-type? v ty params)
		(cond
			((and (symbol? ty) (assq ty params)) => (λ (p) (of-type? v (cdr p) params)))
			(else
				(let* ((name (if (pair? ty) (car ty) ty)) (t (find (λ (t) (eq? (sx-type-name t) name)) types)))
					(if (not t) (bad "no type" ty))
					(let ((ps (map2 cons (sx-type-params t) (if (pair? ty) (cdr ty) '()))))
						(and (pr? v)
							(any (λ (shape)
									(and (equal? (cadr v) (sym-of (car shape)))
										(let loop ((as (caddr v)) (ts (cdr shape)))
											(if (null? ts)
												(eq? as 'mz)
												(and (pr? as) (of-type? (cadr as) (subst (car ts) ps) params) (loop (caddr as) (cdr ts)))))))
								(sx-type-shapes t))))))))
	# the type a class argument sxt_T (U ..) of a predicate stands for
	(define (class-type c)
		(let ((n (symbol->string (car c))))
			(if (not (equal? (take (string->list n) 4) (string->list "sxt_"))) (bad "no type class" c))
			(let ((t (find (λ (t) (eq? (sx-mangle (sx-type-name t)) (string->symbol (list->string (drop (string->list n) 4))))) types)))
				(if (null? (cdr c)) (sx-type-name t) (cons (sx-type-name t) (map class-type (cdr c)))))))
	(define (wff e)
		(case (car e)
			((wtru) #t)
			((wceq) (equal? (ev (cadr e)) (ev (caddr e))))
			((wn) (not (wff (cadr e))))
			((wa) (and (wff (cadr e)) (wff (caddr e))))
			((or) (or (wff (cadr e)) (wff (caddr e))))
			((wi) (or (not (wff (cadr e))) (wff (caddr e))))
			(else
				(let* ((n (symbol->string (car e)))
						(t (find (λ (t) (eq? (sym "sx_is" (sx-mangle (sx-type-name t))) (car e))) types)))
					(if (not t) (bad "no wff" e))
					(of-type? (ev (last e #f)) (if (null? (sx-type-params t)) (sx-type-name t) (cons (sx-type-name t) (map class-type (cdr (reverse (cdr (reverse e))))))) '())))))
	(define (ev e)
		(cond
			((not (pair? e)) (bad "a variable" e))
			((eq? (car e) 'mz) 'mz)
			((memq (car e) '(Tb0 Tb1)) (list (car e) (ev (cadr e))))
			((eq? (car e) 'ws_pr) (list 'pr (ev (cadr e)) (ev (caddr e))))
			((memq (car e) '(ws_fst ws_snd))
				(let ((v (ev (cadr e)))) (if (pr? v) (if (eq? (car e) 'ws_fst) (cadr v) (caddr v)) (bad "a projection of" v))))
			((eq? (car e) 'ws_if) (ev (if (wff (cadr e)) (caddr e) (cadddr e))))
			((and (eq? (car e) 'rec_app) (graph? (cadr e)))
				(let ((n (symbol->string (car (cadr e)))))
					(ev (list (sym (list->string (take (string->list n) (- (string-length n) 2))) "_step") (cadr e) (list 'quote (ev (caddr e)))))))
			((eq? (car e) 'quote) (cadr e))
			((graph? e) e)
			((def-of (car e))
				=> (λ (d) (ev (subst (cdr d) (map2 (λ (x a) (cons x (if (graph? a) a (list 'quote (ev a))))) (car d) (cdr e))))))
			(else (bad "no def" e))))
	(values ev sym-of))

# an SX value as its tree
(define (encode sym-of v)
	(if (symbol? v)
		(list 'pr (sym-of v) 'mz)
		(list 'pr (sym-of (car v)) (fold (λ (acc a) (list 'pr (encode sym-of a) acc)) 'mz (reverse (cdr v))))))

(define unary
	(list (list 'isqrt isqrt) (list 'sqrt sqrt) (list 'sqrt_or_zero sqrt-or-zero) (list 'nat_inc nat-inc) (list 'nat_dbl nat-dbl)))
(define binary
	(list (list 'nat_add nat-add) (list 'nat_mul nat-mul) (list 'nat_cmp nat-cmp) (list 'nat_le nat-le) (list 'nat_eq nat-eq)))

# (CHECKS . MISMATCHES), each mismatch (CALL MM0 LISP)
(define (compare env overrides)
	(lets ((ev sym-of (interpreter env overrides))
			(lit (λ (n) (list 'quote (encode sym-of (number->nat n)))))
			(calls (append
					(apply append (map (λ (f) (map (λ (n) (list (list (car f) (lit n)) (cadr f) (list n))) (iota 0 1 256))) unary))
					(apply append
						(map (λ (f) (apply append (map (λ (a) (map (λ (b) (list (list (car f) (lit a) (lit b)) (cadr f) (list a b))) (iota 0 1 32))) (iota 0 1 32))))
							binary)))))
		(fold
			(λ (acc c)
				(let ((got (ev (car c))) (want (encode sym-of (apply (cadr c) (map number->nat (caddr c))))))
					(cons (+ (car acc) 1) (if (equal? got want) (cdr acc) (cons (list (car (car c)) (caddr c)) (cdr acc))))))
			(cons 0 '()) calls)))

(define (main sys)
	(lets ((r c a (load-file (sys-fs sys) empty-cache empty-atoms "bootstrap/sx/pilot/sqrt.mm0")) (env (car r))
			(honest (compare env '()))
			# isqrt's last step takes r for s
			(tampered (compare env (list (cons 'isqrt__1 (lets ((v (list-ref (env-term env 'isqrt__1) 5))) (list 'ws_if (cadr v) (cadddr v) (cadddr v))))))))
		(for-each (λ (m) (write-stdout sys (str "MISMATCH " m "\n"))) (reverse (cdr honest)))
		(if (null? (cdr tampered)) (write-stdout sys "FAIL the tampered isqrt__1 computes as A's isqrt\n"))
		(write-stdout sys (str "sx-export eval: " (car honest) " calls as A's Lisp, " (length (cdr honest)) " differ; the tampered isqrt__1 differs on "
			(length (cdr tampered)) "\n"))
		(if (and (null? (cdr honest)) (pair? (cdr tampered))) 0 1)))
