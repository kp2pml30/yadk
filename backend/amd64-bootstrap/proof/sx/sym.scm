# Symbolic goals by the SX evaluator: (abs-sym ENV PREFIX OPTIONS GOALS), a goal (NAME (VAR ..) ((H CALL VALUE) ..) EXPR),
# gives pub NAME: H: CALL = VALUE .. -> EXPR = W, W what the evaluator makes of EXPR with the variables VAR standing for
# values, as in the case lemmas it makes itself: a call it cannot open is a variable Zi more, with zi: CALL = Zi, and a
# fact on the variables a hypothesis ai. The hypotheses H decide the calls the code tests, as `nat_lt X 32 = sx_True`
(define-library (backend amd64-bootstrap proof sx sym)
	(import (owl toplevel) (mm0 env) (only (bootstrap sx eval eval) sx-eval-start sx-eval sx-eval-decls))
	(export abs-sym abs-unfolds abs-unfold-name abs-mm0 abs-lifts abs-lift-name)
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
		# per (F K): the rule abs_l_F_K, F at a ws_if in argument K (from 1) is the ws_if of F at its branches
		(define (abs-lift-name f k) (string->symbol (string-append "abs_l_" (symbol->string f) "_" (number->string k))))
		(define (abs-lifts env specs)
			(map
				(λ (s)
					(lets ((f (car s)) (k (cadr s)) (is (iota 1 1 (+ 1 (length (term-args (env-term env f))))))
							(xs (map (λ (i) (string->symbol (string-append "X" (number->string i)))) is))
							(at (λ (v) (cons f (zip (λ (x i) (if (= i k) v x)) xs is))))
							(cong (λ (q) (fold (λ (acc i) (list 'Lmpd (if (= i k) q '(La1i mEqId)) acc)) (list 'La1i (string->symbol (string-append (symbol->string f) "Eq"))) is)))
							(side (λ (q) (list 'mEqTrd (cong q) (list 'Lsyl 'Teqcom q)))))
						(list 'local
							(list 'theorem (abs-lift-name f k)
								(append (map (λ (x) (list 'reg x 'class '())) (filter (λ (x) (not (eq? x (list-ref xs (- k 1))))) xs))
									'((reg A class ()) (reg B class ()) (reg p wff ())))
								'()
								(list 'wceq (at '(ws_if p A B)) (list 'ws_if 'p (at 'A) (at 'B))))
							(list 'cases (side 'ws_ifT) (side 'ws_ifF)))))
				specs))
		# the arguments of a constructor, else #false
		(define (ctor-arity env h)
			(let ((d (and (symbol? h) (env-term env h))))
				(and d (pair? (list-ref d 5)) (eq? (car (list-ref d 5)) 'sx_node) (length (term-args d)))))
		(define (has-if? e) (and (pair? e) (or (eq? (car e) 'ws_if) (any has-if? (cdr e)))))
		(define (tr p q) (cond ((not p) q) ((not q) p) (else (list 'mEqTr p q))))
		# as sx-eval, then also both branches of an undecided ws_if, and the arguments of a constructor around one
		(define (deep env st e)
			(lets ((w p st (sx-eval st e)))
				(cond
					((not (has-if? w)) (values w p st))
					((eq? (car w) 'ws_if)
						(lets ((a pa st (deep env st (caddr w))) (b pb st (deep env st (cadddr w))))
							(values (list 'ws_if (cadr w) a b) (tr p (and (or pa pb) (list 'ws_ifEq 'Lbiid (or pa 'mEqId) (or pb 'mEqId)))) st)))
					((ctor-arity env (car w))
						(lets ((vps st (let loop ((as (cdr w)) (st st) (acc '()))
									(if (null? as) (values (reverse acc) st)
										(lets ((v q st (deep env st (car as)))) (loop (cdr as) st (cons (cons v q) acc)))))))
							(values (cons (car w) (map car vps))
								(tr p (and (any cdr vps)
									(list 'sx_nodeEq 'mEqId (fold (λ (r vp) (list 'ws_prEq (or (cdr vp) 'mEqId) r)) 'mEqId (reverse vps)))))
								st)))
					(else (values w p st)))))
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
							(w p st (deep env st e))
							(svars (get st 'svars '())) (more (drop (get st 'zcalls '()) (length seeds))) (facts (get st 'zfacts '()))
							(hyps
								(append (map (λ (h) (list (car h) (list 'wceq (cadr h) (caddr h)))) seeds)
									(map (λ (z) (list (caddr z) (list 'wceq (car z) (cadr z)))) more)
									(map (λ (f) (list (cadr f) (car f))) facts)))
							(decl (list 'pub (list 'theorem name (map (λ (y) (list 'reg y 'class '())) svars) hyps (list 'wceq e w)) (or p 'mEqId)))
							(st (put (put (put st 'svars '()) 'zcalls '()) 'zfacts '())))
						(loop (cdr gs) st (cons decl out))))))))
