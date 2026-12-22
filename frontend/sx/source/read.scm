# A checked SX program (bootstrap/sx/lang/sx) to the baseline compiler's input (frontend/sx/source/syntax). Untrusted:
#   (sx-source-of P F)  the functions that F reaches, F first, as a `(List SFun)`; F takes 1 value
#   (sx-source-heads)   the constructors with fixed numbers, those of machine.mm0, in their order
# A function is made once per function its parameters stand for; `if` is a match with a last row for all; an `or` pattern
# gives 1 row per alternative, all with 1 body

(define-library (frontend sx source read)
	(import (owl toplevel) (bootstrap sx lang sx))
	(export sx-source-of sx-source-heads)
	(begin
		(define (append-map f l) (foldr (λ (x acc) (append (f x) acc)) '() l))
		(define (to-list l) (foldr (λ (x r) (list 'Cons x r)) 'Nil l))
		(define (spine l) (foldr (λ (x r) (list 'eArg x r)) 'eNil l))
		(define (fields l) (foldr (λ (x r) (list 'pArg x r)) 'pNil l))
		(define num number->nat)
		(define (position x l) (let loop ((l l) (i 0)) (cond ((null? l) #false) ((equal? (car l) x) i) (else (loop (cdr l) (+ i 1))))))
		(define (function-type? t) (and (pair? t) (eq? (car t) '->)))

		(define sx-source-heads '(Z B0 B1 Nil Cons ok))

		# --State: the constructors seen and the functions reached, by number, and the next variable

		(define (index-of l x) (let ((i (position x l))) (if i (values i l) (values (length l) (append l (list x))))))
		(define (tag s head) (lets ((i heads (index-of (car s) head))) (values (num i) (cons heads (cdr s)))))
		(define (function s key)
			(lets ((i keys (index-of (cadr s) key))) (values (num i) (list (car s) keys (caddr s)))))
		(define (fresh s) (values (caddr s) (list (car s) (cadr s) (+ 1 (caddr s)))))
		# F on each of L with the state
		(define (each f l s)
			(if (null? l) (values '() s)
				(lets ((x s (f (car l) s)) (r s (each f (cdr l) s))) (values (cons x r) s))))

		# --Patterns

		(define (pat-vars p)
			(case (car p)
				((pvar) (cdr p))
				((pcon) (append-map pat-vars (cddr p)))
				((por) (pat-vars (cadr p)))
				(else '())))
		# the patterns without `or` that P stands for, in the order they are tried
		(define (alternatives p)
			(case (car p)
				((por) (append-map alternatives (cdr p)))
				((pcon)
					(map (λ (qs) (cons 'pcon (cons (cadr p) qs)))
						(foldr (λ (q r) (append-map (λ (a) (map (λ (l) (cons a l)) r)) (alternatives q))) '(()) (cddr p))))
				(else (list p))))
		(define (pattern env)
			(define (walk p s)
				(case (car p)
					((pany) (values 'pAny s))
					((pvar) (values (list 'pVar (num (cdr (assq (cadr p) env)))) s))
					((pcon) (lets ((t s (tag s (cadr p))) (qs s (each walk (cddr p) s))) (values (list 'pCon t (fields qs)) s)))
					(else (error "sx-source-of: not a pattern" p))))
			walk)

		# --Expressions. ENV is ((X . NUMBER) ...) and FS ((FUNCTION-PARAMETER . KEY) ...), KEY being (FUNCTION . FS)

		(define (key-of f args params fs)
			(cons f (filter pair? (zip (λ (p a) (and (function-type? (cadr p))
					(cons (car p) (if (eq? (car a) 'fn) (list (cadr a)) (cdr (assq (cadr a) fs)))))) params args))))
		(define (bind xs env s)
			(lets ((new s (each (λ (x s) (lets ((n s (fresh s))) (values (cons x n) s))) xs s))) (values (append new env) s)))

		(define (expression fn-of)
			(define (all cs env fs s) (lets ((es s (each (λ (c s) (walk c env fs s)) cs s))) (values (spine es) s)))
			(define (call key args env fs s)
				(lets ((f s (function s key)) (es s (all args env fs s))) (values (list 'eCall f es) s)))
			# the rows and the bodies of the arms AS, the first with body J
			(define (arms as j env fs s)
				(if (null? as) (values '() '() s)
					(lets ((p (caar as)) (env2 s (bind (pat-vars p) env s)) (qs s (each (pattern env2) (alternatives p) s))
							(b s (walk (cadar as) env2 fs s)) (rows bs s (arms (cdr as) (+ j 1) env fs s)))
						(values (append (map (λ (q) (list 'row q (num j))) qs) rows) (cons b bs) s))))
			(define (match-of c as env fs s)
				(lets ((e s (walk c env fs s)) (rows bs s (arms as 0 env fs s)))
					(values (list 'eMatch e (to-list rows) (spine bs)) s)))
			(define (walk c env fs s)
				(case (car c)
					((var) (values (list 'eVar (num (cdr (assq (cadr c) env)))) s))
					((con) (lets ((t s (tag s (cadr c))) (es s (all (cddr c) env fs s))) (values (list 'eCon t es) s)))
					((call)
						(lets ((params (sx-fn-params (fn-of (cadr c)))) (args (cddr c)))
							(call (key-of (cadr c) args params fs)
								(filter self (zip (λ (p a) (and (not (function-type? (cadr p))) a)) params args)) env fs s)))
					((pcall) (call (cdr (assq (cadr c) fs)) (cddr c) env fs s))
					((let)
						(lets ((a s (walk (list-ref c 3) env fs s)) (env2 s (bind (list (cadr c)) env s)) (b s (walk (list-ref c 4) env2 fs s)))
							(values (list 'eLet (num (cdar env2)) a b) s)))
					((if) (match-of (cadr c) (list (list '(pcon True) (caddr c)) (list '(pany) (cadddr c))) env fs s))
					((match) (match-of (cadr c) (cdddr c) env fs s))
					(else (error "sx-source-of: not supported" c))))
			walk)

		(define (sx-source-of p f)
			(lets ((fns (append (append-map sx-program-fns (sx-program-deps p)) (sx-program-fns p)))
					(fn-of (λ (g) (or (find (λ (h) (eq? (sx-fn-name h) g)) fns) (error "sx-source-of: no function" g))))
					(walk (expression fn-of)))
				(if (not (= 1 (length (sx-fn-params (fn-of f))))) (error "sx-source-of: not a function of 1 value:" f))
				(let loop ((i 0) (s (list sx-source-heads (list (list f)) 0)) (out '()))
					(if (= i (length (cadr s)))
						(to-list (reverse out))
						(lets ((key (list-ref (cadr s) i)) (h (fn-of (car key)))
								(xs (map car (filter (λ (q) (not (assq (car q) (cdr key)))) (sx-fn-params h))))
								(env s (bind xs '() (list (car s) (cadr s) 0)))
								(e s (walk (sx-fn-body h) env (cdr key) s)))
							(loop (+ i 1) s (cons (list 'fun (fields (map (λ (x) (list 'pVar (num (cdr x)))) env)) e) out)))))))))
