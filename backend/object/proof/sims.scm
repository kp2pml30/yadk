# A body whose steps the output meets from every related pair of states
(define-library (backend object proof sims)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(prefix (only (backend object proof meets) F) backend/object/proof/meets:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/sims"))
		(import-unit F backend/object/proof/meets:F)
		(define V 'xSetS)
		(define names '(a b e m t h n g v p q r))
		(def F obl_sims ((P D Q L S class) (dummy a b e m t h n g v p q r set)) wff
			#"A. a A. b A. e A. m A. t A. h A. n A. g A. v A. p A. q A. r ((obl_inBody S e g /\ (obl_store m n h L v p q /\ obl_env L v g t p q)) /\ (a = yb_state m t (sxd_term (ol_term S e)) /\ b = yo_state h n g (yod_term S)) -> pr b r e. yo_step Q -> obl_meets P D Q L a b)")
		(define F (congr-lemmas F '((obl_sims 5 #t))))
		(theorem F pub obl_simsC ((P D Q L S S2 class)) #"S = S2 -> (obl_sims P D Q L S <-> obl_sims P D Q L S2)"
			`(Lsyl congr_obl_sims (iand ,same (iand ,same (iand ,same (iand ,same Lid))))))
		(theorem F pub obl_simsE ((P D Q L S class) (bound a b e m t h n g v p q r set))
			#"obl_sims P D Q L S -> (obl_inBody S e g /\ (obl_store m n h L v p q /\ obl_env L v g t p q)) /\ (a = yb_state m t (sxd_term (ol_term S e)) /\ b = yo_state h n g (yod_term S)) -> pr b r e. yo_step Q -> obl_meets P D Q L a b"
			(foldr (λ (x p) `(Lsyl (!! eal ,x) ,p)) 'Lid (reverse names)))
		(theorem F obl_simsI ((G wff) (P D Q L S class) (bound a b e m t h n g v p q r set)
				(k #"(G /\ ((obl_inBody S e g /\ (obl_store m n h L v p q /\ obl_env L v g t p q)) /\ (a = yb_state m t (sxd_term (ol_term S e)) /\ b = yo_state h n g (yod_term S)))) /\ pr b r e. yo_step Q -> obl_meets P D Q L a b"))
			#"G -> obl_sims P D Q L S"
			(foldr (λ (x p) `(!! iald ,x ,p)) '(exp (exp k)) names))

		(define (head-of eq) `(mEqTrd (Lsyl sx_headEq ,eq) (La1i sx_headNode)))
		(theorem F pub obl_knownOther ((K T W class)) #"K = sx_kOther -> ~ T = yo_any -> obl_knownAt K T W"
			(let ((other `(opsSym ,(head-of 'anll))))
				`(exp (iand (ibid (exp (sylc absurd (La1i ,(sx-sym-ne 'kOther 'kAny)) (mEqTrd ,other anr))) (exp (sylc absurd anlr anr)))
					(!! iald c1 (exp (sylc absurd (La1i ,(sx-sym-ne 'kOther 'kNum)) (mEqTrd ,other ,(head-of 'anr)))))))))
		(theorem F pub obl_knownConst ((K T C class)) #"sx_isNat C /\ K = sx_kNum C -> ~ T = yo_any -> obl_knownAt K T (natv C)"
			`(exp (iand (ibid (exp (sylc absurd (La1i ,(sx-sym-ne 'kNum 'kAny)) (mEqTrd (opsSym ,(head-of '(Lsyl anr anll))) anr))) (exp (sylc absurd anlr anr)))
				(!! iald c1 (exp (Lsyl natvEq (mEqTrd (La1i (ax_mp sx_arg1Node Teqcom))
					(mEqTrd (Lsyl sxx_arg1Eq (mEqTrd (opsSym (Lsyl anr anll)) anr)) (La1i sx_arg1Node)))))))))

		(define (tag-ne a b x) `(obl_tagNe ,(num a) ,x ,(num b) ,(num 0) ,(ne a b)))
		(theorem F pub obl_bvNotAny ((N class) (hN #"xSet N")) #"~ yb_bv N = yo_any" (tag-ne 0 2 'hN))
		(theorem F pub obl_codeNotAny ((S class) (hS #"xSet S")) #"~ yb_code S = yo_any" (tag-ne 1 2 'hS))
		(theorem F pub obl_fitsBits ((N X class) (hN #"xSet N") (hX #"xSet X")) #"yb_bits N X -> obl_fitsVal (pr (yb_bv N) X)"
			(let* ((eqs `(xInjD ,(pS (num 0) 'hN) hX ,(pS (num 0) V) ,V anr)) (n-eq (snd `(xInjD ,(num 0) hN ,(num 0) ,V ,(fst eqs)))))
				`(!! iald n1 (!! iald x1 (exp (mpbid (Lsyl congr_yb_bits (iand ,n-eq ,(snd eqs))) anl))))))
		(theorem F obl_codeNotWord ((S N class) (hS #"xSet S") (hN #"xSet N")) #"~ yb_code S = yb_bv N" `(obl_tagNe ,(num 1) hS ,(num 0) hN ,(ne 1 0)))
		(theorem F obl_fitsCode1 ((S X class) (hS #"xSet S") (hX #"xSet X")) #"T. -> obl_fitsVal (pr (yb_code S) X)"
			`(!! iald n1 (!! iald x1 (exp (sylc absurd (La1i (obl_codeNotWord hS ,V)) ,(fst `(xInjD ,(pS (num 1) 'hS) hX ,(pS (num 0) V) ,V anr)))))))
		(theorem F pub obl_fitsCode ((S X class) (hS #"xSet S") (hX #"xSet X")) #"obl_fitsVal (pr (yb_code S) X)" '(ax_mp tru (obl_fitsCode1 hS hX)))))
