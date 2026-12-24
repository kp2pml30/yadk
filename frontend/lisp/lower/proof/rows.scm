# The rows of the primitives of 1 argument, by the number of the primitive
(define-library (frontend lisp lower proof rows)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(only (frontend lisp source fine) add-theorem)
		(prefix (only (frontend lisp lower proof numbers) F) frontend/lisp/lower/proof/numbers:)
		(prefix (only (frontend lisp lower proof ready) F) frontend/lisp/lower/proof/ready:))
	(export F lit)
	(begin
		(define F (unit "frontend/lisp/lower/proof/rows"))
		(import-unit F frontend/lisp/lower/proof/numbers:F)
		(import-unit F frontend/lisp/lower/proof/ready:F)
		(define (lit n)
			(case n
				((0) "mz") ((1) "u1") ((2) "u2") ((4) "u4") ((8) "u8") ((16) "u10")
				(else (str "(Tb" (remainder n 2) " " (lit (quotient n 2)) ")"))))

		(def F lz_unaryOf ((N X class) (dummy y set)) class #"{y | lp_unary N X y}")
		(theorem F lzUnaryC ((N X V U class)) #"V = U -> (lp_unary N X V <-> lp_unary N X U)" (proof (by congr)))
		(theorem F lzUnaryAt ((N X class) (y set) (bound z set)) #"y ec. lz_unaryOf N X <-> lp_unary N X y" '(!! mBeta z (Lsyl lzUnaryC (bi2i mSetEq))))
		(theorem F lzUnaryIn ((N X V class) (bound y z set) (hV #"xSet V")) #"lp_unary N X V -> V e. lz_unaryOf N X"
			'(!! opsUse y (La1i hV) (Lsyl (bi2i (!! df_clel y)) (Lsyl (!! iex y) (iand anr (Lsyl (bi2i (!! lzUnaryAt z)) (mpbird (Lsyl lzUnaryC anr) anl)))))))
		(theorem F pub lz_unaryIn ((N X V class) (hV #"xSet V")) #"lp_unary N X V -> V e. lz_unaryOf N X" (named '(lzUnaryIn hV)))
		(theorem F lzUnaryHas ((N X V class) (bound y z set)) #"V e. lz_unaryOf N X -> lp_unary N X V"
			(uses '(y) '(bi1i (!! df_clel y)) `(mpbid (Lsyl lzUnaryC ,(fst 'anr)) (Lsyl (bi1i (!! lzUnaryAt z)) ,(snd 'anr)))))
		(theorem F lzUnaryNone ((G wff) (N X class) (bound y w z set) (h #"G /\ lp_unary N X y -> mz = u1")) #"G -> ~ E. y y e. lz_unaryOf N X"
			`(mtd (La1i ,(ne 0 1)) (com12 (!! eex y (com12 (exp (Lsyl h (iand anl (Lsyl (!! lzUnaryHas w z) anr)))))))))
		(theorem F pub lz_unaryNone ((G wff) (N X class) (bound y set) (h #"G /\ lp_unary N X y -> mz = u1")) #"G -> ~ E. y y e. lz_unaryOf N X"
			(named '(!! lzUnaryNone y q1 q2 h)))

		# (NAME ROW NUMBER P): the tests
		(define F
			(fold
				(λ (u row)
					(lets ((name (list-ref row 0)) (at (list-ref row 1)) (is (str "i = " (lit (list-ref row 2)))) (p (list-ref row 3))
							(says (λ (u part v said)
								(add-theorem u (string->symbol (str "lzRow" name part)) '((i v set)) (str is " /\\ " (if (string=? part "Yes") p (str "~ " p)) " -> lp_unary i v " v)
									(with-dummies (d1 d2) (dis at 14 `(iand anl ,said))))))
							(u (says u "Yes" "lp_true" `(orld (iand ,refl anr)))))
						(says u "No" "lm_false" `(orrd (iand ,refl anr)))))
				F
				'(("Nil" 2 3 "v = lm_nil") ("Pair" 3 4 "lz_aPair v") ("Int" 4 13 "lp_isInt v") ("Symbol" 5 14 "lzASym v") ("Bool" 6 15 "(v = lp_true \\/ v = lm_false)")
					("Proc" 7 16 "lp_isProc v") ("Bytes" 8 17 "lzABytes v") ("Typed" 11 21 "lz_aTyped v"))))
		# the parts of a pair or a typed value
		(define F
			(fold
				(λ (u row)
					(add-theorem u (string->symbol (str "lzRow" (car row))) '((i v a b set)) (str "i = " (lit (cadr row)) " /\\ v = " (caddr row) " -> lp_unary i v " (cadddr row))
						'(:steps (by decide))))
				F
				'(("Car" 1 "lm_pair a b" "a") ("Cdr" 2 "lm_pair a b" "b") ("Name" 23 "lp_typed a b" "a") ("Inner" 24 "lp_typed a b" "b"))))

		# -- No row

		(define F
			(fold
				(λ (u row) (add-theorem u (string->symbol (str "lzOnly" (car row))) '((i v y set)) (str "i = " (lit (cadr row)) " /\\ lp_unary i v y -> " (caddr row)) '(:steps (by decide))))
				F
				'(("Car" 1 "lz_aPair v") ("Cdr" 2 "lz_aPair v") ("Length" 19 "lzABytes v") ("Name" 23 "lz_aTyped v") ("Inner" 24 "lz_aTyped v"))))
))
