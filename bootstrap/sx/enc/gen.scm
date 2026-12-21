# In-elaborator generators of the SX encoding (SX-pilot.md "Encoding in MM0"): declarations as values
# for (generate F ...), and refine terms the exporter and the evaluator build proofs from
#   (sx-mangle 'nat-add?)             "nat_add__p" (`-` `_`, `?` `__p`, `->` `__t`), #false for a name not
#                                     a letter then letters, digits, `-`, `?`, `->`, or with `--`; injective
#   (sx-symbol-error 'S)              #false, or why S is no name of a symbol (also reserved: sx_S, sym_S clash)
#   (sx-num n)                        the numeral of n: (mz), (Tb0 ..), (Tb1 ..), no leading Tb0
#   (sx-sym-num 'Some)                the numeral of the name's UTF-8 octets, base 256, first octet lowest
#   (sx-num-nat e)                    a term proving pNat e for a numeral e
#   (sx-num-ne a b)                   a term proving ~ a = b for distinct numerals a, b
#   (sx-sym-ne 'Some 'None)           a term proving ~ sym_Some = sym_None
#   (sx-arg-decls k)                  sx_arg1 .. sx_argk and their lemmas sx_argINode
#   (sx-symbol-decls '((Some 1) ..))  per symbol sym_S, sx_S, sym_S_nat, sx_S_set, and for arity > 0 sx_S_eq,
#                                     sx_S_injI (I = 1 .. arity); arity at most 8; a message on a bad list
#   (sx-sym-ne-decls '((Some None) ..)) per pair sym_S_ne_T, or a message
(define-library (bootstrap sx enc gen)
	(import (owl toplevel))
	(export sx-mangle sx-symbol-error sx-num sx-sym-num sx-num-nat sx-num-ne sx-sym-ne sx-arg-decls sx-symbol-decls sx-sym-ne-decls)
	(begin
		(define (sym . parts)
			(string->symbol
				(string-concatenate
					(map (λ (p) (cond ((string? p) p) ((symbol? p) (symbol->string p)) (else (number->string p 10)))) parts))))

		(define (alnum? c)
			(or (and (>= c 48) (<= c 57)) (and (>= c 65) (<= c 90)) (and (>= c 97) (<= c 122))))
		(define (letter? c) (or (and (>= c 65) (<= c 90)) (and (>= c 97) (<= c 122))))
		(define (upper? c) (and (>= c 65) (<= c 90)))
		(define (digits? cs) (and (pair? cs) (all (λ (c) (and (>= c 48) (<= c 57))) cs)))

		# `-` is `_`, `?` is `__p`, `->` is `__t`, and `--` is refused, so a run of 2 or 3 `_` is always an escape
		(define (sx-mangle name)
			(let ((cs (string->list (symbol->string name))))
				(and (pair? cs) (letter? (car cs))
					(let loop ((cs cs) (out '()))
						(cond
							((null? cs) (list->string (reverse out)))
							((alnum? (car cs)) (loop (cdr cs) (cons (car cs) out)))
							((eqv? (car cs) 63) (loop (cdr cs) (append '(112 95 95) out)))
							((and (eqv? (car cs) 45) (pair? (cdr cs)) (eqv? (cadr cs) 62)) (loop (cddr cs) (append '(116 95 95) out)))
							((and (eqv? (car cs) 45) (pair? (cdr cs)) (eqv? (cadr cs) 45)) #f)
							((eqv? (car cs) 45) (loop (cdr cs) (cons 95 out)))
							(else #f))))))

		(define (prefix? p cs) (or (null? p) (and (pair? cs) (eqv? (car p) (car cs)) (prefix? (cdr p) (cdr cs)))))
		(define (suffix? p cs) (prefix? (reverse p) (reverse cs)))
		(define (infix? p cs) (and (pair? cs) (or (prefix? p cs) (infix? p (cdr cs)))))
		# names of the encoding's own lemmas: sx_ then 1 of the first, or 1 of the stems before an upper-case letter or a digit
		(define reserved-names '("node" "head" "args" "lc" "in" "ind"))
		(define reserved-stems '("node" "head" "args" "arg" "lc" "in" "ind" "step" "hyp" "el" "ab" "nil" "cons" "mono" "is"))
		(define (reserved? m)
			(let ((cs (string->list m)))
				(or (member m reserved-names) (suffix? (string->list "_set") cs) (suffix? (string->list "_eq") cs) (suffix? (string->list "_nat") cs)
					(infix? (string->list "_ne_") cs)
					(let ((inj (let loop ((r (reverse cs)) (ds '())) (if (and (pair? r) (>= (car r) 48) (<= (car r) 57)) (loop (cdr r) (cons (car r) ds)) (cons r ds)))))
						(and (pair? (cdr inj)) (prefix? (reverse (string->list "_inj")) (car inj))))
					(any (λ (stem)
							(let ((st (string->list stem)))
								(and (prefix? st cs) (let ((rest (list-tail cs (length st)))) (and (pair? rest) (or (upper? (car rest)) (digits? (list (car rest)))))))))
						reserved-stems))))

		# #false for a name the generators take, else why not
		(define (sx-symbol-error name)
			(let ((m (and (symbol? name) (sx-mangle name))))
				(cond
					((not m) (string-append "no MM0 name for " (if (symbol? name) (symbol->string name) "a non-symbol")
						": a letter, then letters, digits, -, ?, ->, no --"))
					((reserved? m) (string-append (symbol->string name) " gives " m ", a name the encoding reserves"))
					(else #f))))

		(define (sx-num n) (if (= n 0) '(mz) (list (if (even? n) 'Tb0 'Tb1) (sx-num (quotient n 2)))))

		(define (sx-sym-num name)
			(sx-num (fold (λ (v b) (+ b (* 256 v))) 0 (reverse (string->bytes (symbol->string name))))))

		(define (sx-num-nat e)
			(case (car e)
				((mz) 'pZeroNat)
				((Tb0) (list 'sxn_nat_b0 (sx-num-nat (cadr e))))
				(else (list 'sxn_nat_b1 (sx-num-nat (cadr e))))))

		# a proof of pNat a /\ (pNat b /\ ~ a = b), 1 lemma per bit, pNat proofs only below the first differing bit
		(define (num-tri a b)
			(let ((x (and (pair? (cdr a)) (cadr a))) (y (and (pair? (cdr b)) (cadr b))))
				(case (car a)
					((mz) (if (eq? (car b) 'mz) (error "sx-num-ne: equal numerals" a) (list 'ax_mp (num-tri b a) 'sxn_tcom)))
					((Tb0)
						(case (car b)
							((mz) (list 'ax_mp (num-tri x '(mz)) 'sxn_t0z))
							((Tb0) (list 'ax_mp (num-tri x y) 'sxn_t00))
							(else (list 'ax_mp (sx-num-nat y) (list 'ax_mp (sx-num-nat x) 'sxn_t01)))))
					(else
						(case (car b)
							((mz) (list 'ax_mp (sx-num-nat x) 'sxn_t1z))
							((Tb0) (list 'ax_mp (sx-num-nat y) (list 'ax_mp (sx-num-nat x) 'sxn_t10)))
							(else (list 'ax_mp (num-tri x y) 'sxn_t11)))))))

		(define (sx-num-ne a b) (list 'ax_mp (num-tri a b) 'anrr))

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

		(define (symbols-error symbols)
			(let loop ((ss symbols) (seen '()))
				(cond
					((null? ss) #f)
					((not (and (list? (car ss)) (= (length (car ss)) 2) (integer? (cadr (car ss))) (<= 0 (cadr (car ss)) 8)))
						"sx-symbol-decls: a symbol is (NAME ARITY), ARITY 0 to 8")
					((sx-symbol-error (caar ss)) => (λ (e) (string-append "sx-symbol-decls: " e)))
					((memq (caar ss) seen) (string-append "sx-symbol-decls: " (symbol->string (caar ss)) " twice"))
					(else (loop (cdr ss) (cons (caar ss) seen))))))

		(define (sx-symbol-decls symbols)
			(or (symbols-error symbols)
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
										(cons
											(list 'pub
												(list 'theorem (sym "sx_" m "_eq") (classes (append vs ws)) '()
													(implies (map (λ (i) (list 'wceq (sym "X" i) (sym "Y" i))) (iota 1 1 (+ k 1))) (list 'wceq (cons cn vs) (cons cn ws))))
												(curry k (list 'Lsyl '(ax_mp mEqId sx_nodeEq) list-eq)))
											(map
												(λ (i)
													(list 'pub
														(list 'theorem (sym "sx_" m "_inj" i) (classes (append vs ws)) '()
															(list 'wi (list 'wceq (cons cn vs) (cons cn ws)) (list 'wceq (sym "X" i) (sym "Y" i))))
														(list 'Lsyl 'anl (list 'Lsyl 'ws_prInj
															(fold (λ (p _) (list 'Lsyl 'anr (list 'Lsyl 'ws_prInj p))) '(Lsyl anr (bi1i sx_nodeInj)) (iota 1 1 i))))))
												(iota 1 1 (+ k 1))))))))
						symbols)))

		(define (sx-sym-ne-decls pairs)
			(or
				(any (λ (p)
						(cond
							((not (and (list? p) (= (length p) 2))) "sx-sym-ne-decls: a pair is (NAME NAME)")
							((or (sx-symbol-error (car p)) (sx-symbol-error (cadr p))) => (λ (e) (string-append "sx-sym-ne-decls: " e)))
							((eq? (car p) (cadr p)) (string-append "sx-sym-ne-decls: " (symbol->string (car p)) " with itself"))
							(else #f)))
					pairs)
				(map
					(λ (p)
						(lets ((a (sx-mangle (car p))) (b (sx-mangle (cadr p))))
							(list 'pub
								(list 'theorem (sym "sym_" a "_ne_" b) '() '() (list 'wn (list 'wceq (list (sym "sym_" a)) (list (sym "sym_" b)))))
								(sx-sym-ne (car p) (cadr p)))))
					pairs)))))
