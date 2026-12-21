# Symbolic goals by the SX evaluator: (abs-sym ENV PREFIX OPTIONS GOALS), a goal (NAME (VAR ..) ((H CALL VALUE) ..) EXPR),
# gives pub NAME: H: CALL = VALUE .. -> EXPR = W, W what the evaluator makes of EXPR with the variables VAR standing for
# values, as in the case lemmas it makes itself: a call it cannot open is a variable Zi more, with zi: CALL = Zi, and a
# fact on the variables a hypothesis ai. The hypotheses H decide the calls the code tests, as `nat_lt X 32 = sx_True`
(define-library (backend amd64-bootstrap proof sx sym)
	(import (owl toplevel) (mm0 env) (only (bootstrap sx eval eval) sx-eval-start sx-eval sx-eval-decls))
	(export abs-sym abs-unfolds abs-unfold-name abs-mm0)
	(begin
		# the .mm0 text of the public theorems of DECLS
		(define (math e)
			(cond
				((symbol? e) (symbol->string e))
				((eq? (car e) 'wceq) (string-append (math (cadr e)) " = " (math (caddr e))))
				((null? (cdr e)) (symbol->string (car e)))
				(else (fold (λ (s x) (string-append s " " (if (or (symbol? x) (null? (cdr x))) (math x) (string-append "(" (math x) ")"))))
					(symbol->string (car e)) (cdr e)))))
		(define (abs-mm0 decls)
			(fold
				(λ (s d)
					(let ((t (cadr d)))
						(if (not (eq? (car d) 'pub)) s
							(string-append s "theorem " (symbol->string (cadr t))
								(if (null? (caddr t)) "" (string-append " (" (fold (λ (s b) (string-append s " " (symbol->string (cadr b)))) "" (caddr t)) ": class)"))
								(fold (λ (s h) (string-append s " (" (symbol->string (car h)) ": $ " (math (cadr h)) " $)")) "" (cadddr t))
								": $ " (math (list-ref t 4)) " $;\n"))))
				"" decls))
		# a definition without dummies the evaluator opens only at constructors, as the rule abs_u_D: D X1 .. = its value
		(define (abs-unfold-name h) (string->symbol (string-append "abs_u_" (symbol->string h))))
		(define (abs-unfolds env heads)
			(map
				(λ (h)
					(let* ((d (env-term env h)) (xs (map binder-name (term-args d))))
						(list 'local (list 'theorem (abs-unfold-name h) (map (λ (x) (list 'reg x 'class '())) xs) '()
							(list 'wceq (cons h xs) (list-ref d 5)))
							'mEqId)))
				heads))
		(define (abs-sym env prefix options goals)
			(let loop ((gs goals) (st (sx-eval-start env prefix options)) (out '()))
				(if (null? gs)
					(append (sx-eval-decls st) (reverse out))
					(lets ((g (car gs)) (name (car g)) (vars (cadr g)) (seeds (caddr g)) (e (cadddr g))
							(st (put (put (put st 'svars vars) 'zcalls '()) 'zfacts '()))
							# a seed under the key the evaluator looks its calls up by: the call on values
							(zs st
								(let seed ((ss seeds) (st st) (zs '()))
									(if (null? ss) (values (reverse zs) st)
										(lets ((h (car ss)) (call (cadr h))
												(vs st (let args ((as (cdr call)) (st st) (vs '()))
													(if (null? as) (values (reverse vs) st)
														(lets ((v p st (sx-eval st (car as)))) (args (cdr as) st (cons v vs))))))
												(w p st (sx-eval st (caddr h))))
											(seed (cdr ss) st (cons (list (cons (car call) vs) w (car h)) zs))))))
							(st (put st 'zcalls zs))
							(w p st (sx-eval st e))
							(svars (get st 'svars '())) (more (drop (get st 'zcalls '()) (length seeds))) (facts (get st 'zfacts '()))
							(hyps
								(append (map (λ (h) (list (car h) (list 'wceq (cadr h) (caddr h)))) seeds)
									(map (λ (z) (list (caddr z) (list 'wceq (car z) (cadr z)))) more)
									(map (λ (f) (list (cadr f) (car f))) facts)))
							(decl (list 'pub (list 'theorem name (map (λ (y) (list 'reg y 'class '())) svars) hyps (list 'wceq e w)) (or p 'mEqId)))
							(st (put (put (put st 'svars '()) 'zcalls '()) 'zfacts '())))
						(loop (cdr gs) st (cons decl out))))))))
