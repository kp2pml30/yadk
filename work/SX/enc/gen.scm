# In-elaborator generators of the SX encoding (SX-pilot.md "Encoding in MM0"): declarations as values
# for (generate F ...), and refine terms the exporter and the evaluator build proofs from
#   (sx-mangle 'nat-add)              nat_add, or #false for a name with other characters
#   (sx-num n)                        the numeral of n: (mz), (Tb0 ..), (Tb1 ..), no leading Tb0
#   (sx-sym-num 'Some)                the numeral of the name's UTF-8 octets, base 256, first octet lowest
#   (sx-num-nat e)                    a term proving pNat e for a numeral e
#   (sx-num-ne a b)                   a term proving ~ a = b for distinct numerals a, b
#   (sx-sym-ne 'Some 'None)           a term proving ~ sym_Some = sym_None
#   (sx-arg-decls k)                  sx_arg1 .. sx_argk and their lemmas sx_argINode
#   (sx-symbol-decls '((Some 1) ..))  per symbol sym_S, sx_S, sym_S_nat, sx_S_set, sx_S_eq (arity > 0)
#   (sx-sym-ne-decls '((Some None) ..)) per pair sym_S_ne_T
(define-library (SX enc gen)
	(import (owl toplevel))
	(export sx-mangle sx-num sx-sym-num sx-num-nat sx-num-ne sx-sym-ne sx-arg-decls sx-symbol-decls sx-sym-ne-decls)
	(begin
		(define (sym . parts)
			(string->symbol
				(string-concatenate
					(map (λ (p) (cond ((string? p) p) ((symbol? p) (symbol->string p)) (else (number->string p 10)))) parts))))

		(define (alnum? c)
			(or (and (>= c 48) (<= c 57)) (and (>= c 65) (<= c 90)) (and (>= c 97) (<= c 122))))

		(define (sx-mangle name)
			(let loop ((cs (string->list (symbol->string name))) (out '()))
				(cond
					((null? cs) (and (pair? out) (list->string (reverse out))))
					((and (eqv? (car cs) 45) (pair? (cdr cs)) (eqv? (cadr cs) 62)) (loop (cddr cs) (append (reverse (string->list "_to_")) out)))
					((eqv? (car cs) 45) (loop (cdr cs) (cons 95 out)))
					((eqv? (car cs) 63) (loop (cdr cs) (append (reverse (string->list "_p")) out)))
					((alnum? (car cs)) (loop (cdr cs) (cons (car cs) out)))
					(else #f))))

		(define (sx-num n) (if (= n 0) '(mz) (list (if (even? n) 'Tb0 'Tb1) (sx-num (quotient n 2)))))

		(define (sx-sym-num name)
			(sx-num (fold (λ (v b) (+ b (* 256 v))) 0 (reverse (string->bytes (symbol->string name))))))

		(define (sx-num-nat e)
			(case (car e)
				((mz) 'pZeroNat)
				((Tb0) (list 'sxn_nat_b0 (sx-num-nat (cadr e))))
				(else (list 'sxn_nat_b1 (sx-num-nat (cadr e))))))

		(define (sx-num-ne a b)
			(let ((x (and (pair? (cdr a)) (cadr a))) (y (and (pair? (cdr b)) (cadr b))))
				(case (car a)
					((mz)
						(if (eq? (car b) 'mz) (error "sx-num-ne: equal numerals" a) (list 'sxn_necom (sx-num-ne b a))))
					((Tb0)
						(case (car b)
							((mz) (list 'sxn_ne_b0z (sx-num-nat x) (sx-num-ne x '(mz))))
							((Tb0) (list 'sxn_ne_00 (sx-num-nat x) (sx-num-nat y) (sx-num-ne x y)))
							(else (list 'sxn_ne_01 (sx-num-nat x) (sx-num-nat y)))))
					(else
						(case (car b)
							((mz) (list 'sxn_ne_b1z (sx-num-nat x)))
							((Tb0) (list 'sxn_ne_10 (sx-num-nat x) (sx-num-nat y)))
							(else (list 'sxn_ne_11 (sx-num-nat x) (sx-num-nat y) (sx-num-ne x y))))))))

		(define (sx-sym-ne a b) (sx-num-ne (sx-sym-num a) (sx-sym-num b)))

		(define (append-map f l) (fold (λ (acc x) (append acc (f x))) '() l))
		(define (classes names) (map (λ (x) (list 'reg x 'class '())) names))
		(define (xs k) (map (λ (i) (sym "X" i)) (iota 1 1 (+ k 1))))
		(define (cons-list xs tail) (fold (λ (l x) (list 'ws_pr x l)) tail (reverse xs)))

		(define (sx-arg-decls kmax)
			(append-map
				(λ (k)
					(lets ((vs (xs k)) (proj (fold (λ (t _) (list 'ws_snd t)) '(sx_args X) (iota 1 1 k)))
							(chain (fold (λ (p _) (list 'mEqTr (list 'ax_mp p 'ws_sndEq) 'ws_sndPr)) 'sx_argsNode (iota 1 1 k))))
						(list
							(list 'pub (list 'def (sym "sx_arg" k) (classes '(X)) '(class ()) '() (list 'ws_fst proj)) #f)
							(list 'pub
								(list 'theorem (sym "sx_arg" k "Node") (classes (append '(S) vs '(L))) '()
									(list 'wceq (list (sym "sx_arg" k) (list 'sx_node 'S (cons-list vs 'L))) (list-ref vs (- k 1))))
								(list 'mEqTr (list 'ax_mp chain 'ws_fstEq) 'ws_fstPr)))))
				(iota 1 1 (+ kmax 1))))

		# hypothesis i of a left-nested conjunction of n, and the n - 1 currying steps around a proof from it
		(define (acc n i) (if (= n 1) 'Lid (if (= i n) 'anr (list 'anwl (acc (- n 1) i)))))
		(define (curry n pf) (if (<= n 1) pf (list 'exp (curry (- n 1) pf))))
		(define (implies hyps concl) (fold (λ (c h) (list 'wi h c)) concl (reverse hyps)))

		(define (sx-symbol-decls symbols)
			(let ((bad (filter (λ (s) (not (sx-mangle (car s)))) symbols)))
				(if (pair? bad)
					(string-append "sx-symbol-decls: no MM0 name for " (symbol->string (caar bad)))
					(append-map
						(λ (s)
							(lets ((m (sx-mangle (car s))) (k (cadr s)) (vs (xs k)) (ws (map (λ (i) (sym "Y" i)) (iota 1 1 (+ k 1))))
									(sy (sym "sym_" m)) (cn (sym "sx_" m)) (nat (sym "sym_" m "_nat"))
									(head-set (list 'ax_mp nat 'ws_natSet))
									(list-set (fold (λ (p i) (list 'sylc 'ws_prSet (acc k i) p)) '(La1i sx_nilSet) (reverse (iota 1 1 (+ k 1)))))
									(list-eq (fold (λ (p i) (list 'sylc 'ws_prEq (acc k i) p)) '(La1i mEqId) (reverse (iota 1 1 (+ k 1))))))
								(append
									(list
										(list 'pub (list 'def sy '() '(class ()) '() (sx-sym-num (car s))) #f)
										(list 'pub (list 'def cn (classes vs) '(class ()) '() (list 'sx_node (list sy) (cons-list vs '(mz)))) #f)
										(list 'pub (list 'theorem nat '() '() (list 'pNat (list sy))) (sx-num-nat (sx-sym-num (car s))))
										(list 'pub
											(list 'theorem (sym "sx_" m "_set") (classes vs) '()
												(implies (map (λ (x) (list 'ws_isSet x)) vs) (list 'ws_isSet (cons cn vs))))
											(if (= k 0)
												(list 'ax_mp 'sx_nilSet (list 'ax_mp head-set 'ws_prSet))
												(curry k (list 'sylc 'ws_prSet (list 'La1i head-set) list-set)))))
									(if (= k 0)
										'()
										(list
											(list 'pub
												(list 'theorem (sym "sx_" m "_eq") (classes (append vs ws)) '()
													(implies (map (λ (i) (list 'wceq (sym "X" i) (sym "Y" i))) (iota 1 1 (+ k 1))) (list 'wceq (cons cn vs) (cons cn ws))))
												(curry k (list 'Lsyl '(ax_mp mEqId sx_nodeEq) list-eq))))))))
						symbols))))

		(define (sx-sym-ne-decls pairs)
			(map
				(λ (p)
					(lets ((a (sx-mangle (car p))) (b (sx-mangle (cadr p))))
						(list 'pub
							(list 'theorem (sym "sym_" a "_ne_" b) '() '() (list 'wn (list 'wceq (list (sym "sym_" a)) (list (sym "sym_" b)))))
							(sx-sym-ne (car p) (cadr p)))))
				pairs))))
