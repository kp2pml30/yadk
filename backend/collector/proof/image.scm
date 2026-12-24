# What a map gives to the members of a set is a set
(define-library (backend collector proof image)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(backend object proof tac)
		(only (backend object proof simtac) V mps elim)
		(only (backend collector proof kept) all inst sym meet)
		(prefix (only (backend collector proof kept) F) backend/collector/proof/kept:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/image"))
		(import-unit F backend/collector/proof/kept:F)
		(def F cgc_one ((R class) (dummy w d e set)) wff #"A. w A. d A. e (pr w d e. R -> pr w e e. R -> d = e)")
		(def F cgc_image ((M R class) (dummy w e v set)) class #"relationClass w e (E. v (pr v w e. M /\ pr w e e. R))")
		(theorem F cgc_imageC ((M R class) (a b w e set) (bound v set))
			#"a = w /\ b = e -> (E. v (pr v a e. M /\ pr a b e. R) <-> E. v (pr v w e. M /\ pr w e e. R))" (proof (by congr)))
		(theorem F pub cgc_imageAt ((M R class) (w e set) (bound v set)) #"pr w e e. cgc_image M R <-> E. v (pr v w e. M /\ pr w e e. R)"
			`(ibii (Lsyl (!! eex a (!! eex b (mpbid (Lsyl cgc_imageC anl) anr))) (!! xRelE a b ,V ,V))
				(Lsyl (!! xRelI a b ,V ,V) (!! xPut a ,V (!! xPut b ,V (iand (iand anlr anr) (mpbird (Lsyl cgc_imageC (iand anlr anr)) anll)))))))
		(theorem F cgc_oneAt ((R class) (bound w d e set)) #"cgc_one R -> pr w d e. R -> pr w e e. R -> d = e" (named (inst '(w d e))))
		(theorem F cgc_memIs ((A C class) (a set)) #"a = A -> (A e. C <-> a ec. C)"
			'(ibid (exp (Lmpd (Lsyl (bi1i (!! df_clel x)) anr) (!! opsElim x (exp (mpbird (Lsyl xClel (Lsyl (bi1i mSetEq) (mEqTrd (Lsyl anl anl) (opsSym (Lsyl anl anr))))) (Lsyl anr anr))))))
				(exp (Lsyl (bi2i (!! df_clel x)) (!! xPut x xSetS (iand (mEqTrd anr (Lsyl anl anl)) (mpbird (Lsyl xClel (Lsyl (bi1i mSetEq) anr)) (Lsyl anr anl))))))))

		# --The rows, for the axiom of replacement
		(define (row y z v w e) (string-append "((" y " = pr " v " " w " /\\ " z " = pr " w " " e ") /\\ pr " w " " e " e. R)"))
		(define (rows y z v w e) (string-append "E. " v " E. " w " E. " e " " (row y z v w e)))
		(theorem F cgc_rowOne ((R class) (y z t v a set) (bound w e b c set)) (string-append "cgc_one R -> " (row "y" "z" "v" "w" "e") " -> " (row "y" "t" "a" "b" "c") " -> z =s t")
			(let* ((w-is (snd `(xInjD ,V ,V ,V ,V ,(meet (pth 'anlr 'anl 'anl) (pth 'anr 'anl 'anl)))))
					(e-is (mps '(!! cgc_oneAt b e c) 'anll `(sylc xElL (Lsyl xEq1 ,w-is) (Lsyl anr anlr)) '(Lsyl anr anr))))
				`(exp (exp (Lsyl (bi1i mSetEq) (mEqTrd ,(pth 'anlr 'anl 'anr) (mEqTrd (sylc xPairEq ,w-is ,e-is) ,(sym (pth 'anr 'anl 'anr)))))))))
		(define some-row (string-append "E. g " (rows "y" "g" "a" "b" "c")))
		(theorem F cgc_rowSome ((R class) (y z set) (bound v w e g a b c set)) (string-append (rows "y" "z" "v" "w" "e") " -> " some-row)
			`(!! eex v (!! eex w (!! eex e ,(put-names '() `((g ,V) (a ,V) (b ,V) (c ,V))
				(λ (lf eq) (lf '(and (and (= y (pr a b)) (= g (pr b c))) (wcel (pr b c) R)) 'Lid)))))))
		(define all-one (string-append "E. t A. z (" (rows "y" "z" "v" "w" "e") " -> z =s t)"))
		(theorem F cgc_rowTo ((R class) (y set) (bound t z v w e g a b c set)) (string-append "cgc_one R -> " some-row " -> " all-one)
			`(Lcom12 (!! eex g (!! eex a (!! eex b (!! eex c (Lcom12 (exp (!! xPut t ,V (!! iald z (Lcom12 (!! eex v (!! eex w (!! eex e (Lcom12 (exp
				(Lsyl (bi1i mSetEq) (mEqTrd (Lsyl (bi2i mSetEq) ,(mps '(!! cgc_rowOne w e b c) (up 3) 'anr (at 3 1))) ,(sym (at 3 2))))))))))))))))))))
		(theorem F cgc_rowNot ((R class) (y set) (bound t z v w e g a b c set)) (string-append "~ " some-row " -> " all-one)
			'(Lsyl (!! iex t) (!! iald z (exp (sylc absurd anl (Lsyl (!! cgc_rowSome v w e g a b c) anr))))))
		(theorem F cgc_rowFun ((R class) (bound y t z v w e g a b c set)) (string-append "cgc_one R -> A. y E. t A. z (" (rows "y" "z" "v" "w" "e") " -> z =s t)")
			'(!! iald y (casesd (!! cgc_rowTo t z v w e g a b c) (La1i (!! cgc_rowNot t z v w e g a b c)))))
		(theorem F cgc_rowIn ((R class) (m z set) (bound y v w e set))
			(string-append "E. y (y es. m /\\ " (rows "y" "z" "v" "w" "e") ") <-> z ec. cgc_image m R")
			`(ibii
				(!! eex y (imp (Lcom12 (!! eex v (!! eex w (!! eex e (Lcom12 (exp (mpbid (Lsyl cgc_memIs ,(pth 'anr 'anl 'anr)) (Lsyl (bi2i (!! cgc_imageAt v)) (Lsyl (!! iex v) (iand
					(mpbird (Lsyl cgc_memIs ,(pth 'anr 'anl 'anl)) (Lsyl (bi2i mMember) anl)) (Lsyl anr anr)))))))))))))
				(Lsyl (!! eex b (!! eex c (imp (Lcom12 (!! eex a (Lcom12 (exp (!! xPut y ,(pS V V) (iand
					(Lsyl (bi1i mMember) (mpbid (Lsyl cgc_memIs anr) ,(fst (at 2 1))))
					,(put-names '() `((v ,V) (w ,V) (e ,V)) (λ (lf eq) (lf '(and (and (= y (pr v w)) (= z (pr w e))) (wcel (pr w e) R))
						`(iand (iand anr (Lsyl (bi1i xOp) ,(up 2))) ,(snd (at 2 1))))))))))))))) (bi1i relationBit))))
		(theorem F pub cgc_imageSet ((R class) (m set) (bound s set)) #"cgc_one R -> E. s s = cgc_image m R"
			'(sylc (!! seq_repClose s z) (La1i (!! ax_gen z (!! cgc_rowIn y v w e))) (Lsyl (! ax_rep s y z m _) (!! cgc_rowFun y s z v w e g a b c))))
	))
