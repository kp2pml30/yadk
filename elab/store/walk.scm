# The proof-generating walk of owl/prototype/walk.scm (OF4.1): proofs of e = v for an arithmetic
# expression e over binary numerals, as proof terms (axiom subproof ...). Statements compile
# variables to -1, -2, ...

(define-library (walk)

	(export
		compile-term      # term ((symbol . -i) ...) → term
		var-alist         # (symbol ...) i → ((symbol . -1-i) ...)
		def-table         # definitions → ff name → (index body)
		ev                # e tab defs → v proof tab
		sz)               # proof → its nodes

	(import (owl toplevel))

	(begin

		(define (compile-term t vars)
			(cond
				((symbol? t) (let ((v (assq t vars))) (if v (cdr v) t)))
				(else (map (λ (x) (compile-term x vars)) t))))

		(define (var-alist vs i)
			(if (null? vs) '() (cons (cons (car vs) (- -1 i)) (var-alist (cdr vs) (+ i 1)))))

		(define (def-table dfs)
			(let loop ((dfs dfs) (i 0) (ff empty))
				(if (null? dfs)
					ff
					(let ((d (car dfs)))
						(loop (cdr dfs) (+ i 1) (put ff (car d) (list i (compile-term (caddr d) (var-alist (cadr d) 0)))))))))

		(define (subst-args t args)
			(cond
				((symbol? t) t)
				((number? t) (list-ref args (- -1 t)))
				(else (cons (car t) (map (λ (x) (subst-args x args)) (cdr t))))))

		(define (unfold d t) (subst-args (cadr d) (if (pair? t) (cdr t) '())))

		(define (nat n)
			(if (eq? n 0)
				'pZeroNat
				(list 'ax_mp (nat (quotient n 2)) (if (eq? (remainder n 2) 0) 'gd0 'gd1))))

		(define (suc n)
			(cond
				((eq? n 0) '(Teqcom Tb10))
				((eq? (remainder n 2) 0) (list 'Tsucb0 (nat (quotient n 2))))
				(else (list 'Teqtr (list 'Tsucb1 (nat (quotient n 2))) (list 'Tb0eq (suc (quotient n 2)))))))

		(define (add a b)
			(cond
				((eq? a 0) (list 'Tadd01 (nat b)))
				((eq? b 0) (list 'Tadd0 (nat a)))
				(else
					(lets ((x (quotient a 2)) (y (quotient b 2)) (i (remainder a 2)) (j (remainder b 2))
								(nx (nat x)) (ny (nat y)))
						(if (eq? i 0)
							(if (eq? j 0)
								(list 'Teqtr (list 'Taddb00 nx ny) (list 'Tb0eq (add x y)))
								(list 'Teqtr (list 'Taddb01 nx ny) (list 'Tb1eq (add x y))))
							(if (eq? j 0)
								(list 'Teqtr (list 'Taddb10 nx ny) (list 'Tb1eq (add x y)))
								(list 'Teqtr (list 'Taddb11 nx ny)
									(list 'Tb0eq (list 'Teqtr (list 'Tsuceq (add x y)) (suc (+ x y)))))))))))

		(define (mul m n)
			(cond
				((eq? n 0) (list 'Tmul0 (nat m)))
				((eq? m 0) (list 'Tmul01 (nat n)))
				((eq? n 1) (list 'Tmul1 (nat m)))
				(else
					(let ((b (quotient n 2)))
						(if (eq? (remainder n 2) 0)
							(list 'Teqtr (list 'TmulB0 (nat m) (nat b)) (list 'Tb0eq (mul m b)))
							(list 'Teqtr (list 'TmulB1 (nat m) (nat b))
								(list 'Teqtr (list 'Taddeq1 (list 'Tb0eq (mul m b))) (add (* 2 (* m b)) m))))))))

		# tab memoizes the constants evaluated so far
		(define (ev e tab defs)
			(let ((f (if (pair? e) (car e) e)))
				(case f
					((mz) (values 0 'Teqid tab))
					((Tb0) (lets ((v p t (ev (cadr e) tab defs))) (values (* 2 v) (list 'Tb0eq p) t)))
					((Tb1) (lets ((v p t (ev (cadr e) tab defs))) (values (+ (* 2 v) 1) (list 'Tb1eq p) t)))
					((ms) (lets ((v p t (ev (cadr e) tab defs))) (values (+ v 1) (list 'Teqtr (list 'Tsuceq p) (suc v)) t)))
					((pAdd)
						(lets ((a pa t (ev (cadr e) tab defs)) (b pb t (ev (caddr e) t defs)))
							(values (+ a b) (list 'Teqtr (list 'pAddEq pa pb) (add a b)) t)))
					((pMul)
						(lets ((a pa t (ev (cadr e) tab defs)) (b pb t (ev (caddr e) t defs)))
							(values (* a b) (list 'Teqtr (list 'pMulEq pa pb) (mul a b)) t)))
					(else
						(if (or (symbol? e) (null? (cdr e)))
							(let ((m (assq f tab)))
								(if m
									(values (cadr m) (caddr m) tab)
									(lets ((v p t (ev (unfold (get defs f #f) e) tab defs)))
										(values v p (cons (list f v p) t)))))
							(ev (unfold (get defs f #f) e) tab defs))))))

		(define (sz p) (if (pair? p) (fold (λ (acc x) (+ acc (sz x))) 1 (cdr p)) 1))))
