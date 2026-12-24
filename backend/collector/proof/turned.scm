# The slots of an object as they lie, the last one first
(define-library (backend collector proof turned)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) all inst)
		(prefix (only (backend collector proof send) F) backend/collector/proof/send:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/turned"))
		(import-unit F backend/collector/proof/send:F)
		(define slot #"(pAdd (ms j) i = R /\ pr i x e. S)")

		(theorem F cgv_turnedE ((R S class) (j x set) (bound a b i set)) (string-append "pr j x e. cgc_turned R S -> E. i " slot)
			`(Lsyl (!! eex a (!! eex b (imp (!! eximd i (exp (iand
				(mEqTrd (opsSym (Lsyl Taddeq1 (Lsyl Tsuceq anll))) anrl)
				(sylc xElL (Lsyl xEq2 anlr) anrr)))))))
				(!! xRelE a b ,V ,V)))
		(theorem F cgv_turnedI1 ((R S class) (j x i set) (bound a b k set)) (string-append slot " -> pr j x e. cgc_turned R S")
			`(Lsyl (!! xRelI a b ,V ,V) (!! xPut a ,V (!! xPut b ,V (iand (iand anlr anr) (!! xPut k ,V (iand
				(mEqTrd ,(congr 'congr_pAdd `(Lsyl Tsuceq ,(at 3 1)) 'anr) ,(fst (up 3)))
				(sylc xElL (opsSym (Lsyl congr_pr (iand anr ,(at 3 2)))) ,(snd (up 3))))))))))
		(theorem F pub cgv_turnedI ((R S class) (j x i set)) (string-append slot " -> pr j x e. cgc_turned R S") (named 'cgv_turnedI1))

		(theorem F cgv_msNat ((bound x n i set)) #"pNat (ms x) -> pNat x"
			(let ((is-succ `(!! iald i @ bitrd (La1i (bicom mMember)) @ bitrd (Lsyl (!! eal i) ,(snd 'anr)) (La1i mSuccBit))))
				`(!! opsUseNat n Lid @ Lsyl indNatCv (sylc finitePred ,is-succ ,(fst 'anr)))))
		(theorem F cgv_turnedPos ((R I class)) #"pNat R /\ (pNat I /\ paLT I R) -> ~ R = mz" (proof (by lia :cert (gt ((0 1))))))
		(theorem F cgv_turnedLt ((R J I class)) #"(pNat J /\ pNat I) /\ pAdd (ms J) I = R -> paLT J R" (proof (by lia :cert ((0 1)))))
		(theorem F cgv_turnedLt2 ((R J I class)) #"(pNat J /\ pNat I) /\ pAdd (ms J) I = R -> paLT I R" (proof (by lia :cert ((0 1)))))
		(theorem F cgv_turnedLe ((R J class)) #"(pNat J /\ pNat R) /\ paLT J R -> ~ paLT R (ms J)" (proof (by lia :cert ((0 1)))))
		(theorem F cgv_turnedOne ((R J I K class)) #"(pNat J /\ (pNat I /\ pNat K)) /\ (pAdd (ms J) I = R /\ pAdd (ms J) K = R) -> K = I" (proof (by lia :cert ((0 -1) (1 1)))))
		(theorem F cgv_turnedLow ((R S class) (bound j i x n y set)) (string-append #"cgc_fills S R /\ pNat R -> " slot #" -> word_below R j /\ word_below R i")
			(let* ((low (mps '(!! cgs_fillsBelow i x) 'anll 'anrr)) (nat-i `(word_belowNat ,low))
					(nat-j `(Lsyl (!! cgv_msNat j n y) ,(mps 'pAddNatL `(mpbird (noteqd (Lsyl Teqeq1 anrl)) (Lsyl cgv_turnedPos (iand anlr (iand ,nat-i ,(snd low))))) nat-i '(mpbird (Lsyl bNatCong anrl) anlr)))))
				`(exp (iand (iand (Lsyl powFin ,nat-j) (Lsyl cgv_turnedLt (iand (iand ,nat-j ,nat-i) anrl))) ,low))))
		(theorem F cgv_fillsAt ((R S class) (bound i x y set)) #"cgc_fills S R -> word_below R i -> E. x pr i x e. S" (named `(bi2d (Lsyl ,(inst '(i)) anr))))
		(theorem F cgv_turnedAt ((R S class) (bound j i x y k set)) #"cgc_fills S R /\ pNat R -> word_below R j -> E. i (pAdd (ms j) i = R /\ E. x pr i x e. S)"
			`(exp (Lmpd (Lsyl (!! cgw_diff i k) (iand (iand (Lsyl pSuccNat (word_belowNat anr)) anlr) (Lsyl cgv_turnedLe (iand (iand (word_belowNat anr) anlr) (Lsyl anr anr)))))
				(!! eximd i (exp (iand anrr ,(mps '(!! cgv_fillsAt i x y) (pth (up 2) 'anl)
					`(iand (Lsyl powFin anrl) (Lsyl cgv_turnedLt2 (iand (iand (word_belowNat ,(at 2 1)) anrl) anrr))))))))))
		(theorem F cgv_turnedSome ((R S class) (j i set) (bound x a b k set)) #"pAdd (ms j) i = R /\ E. x pr i x e. S -> E. x pr j x e. cgc_turned R S"
			'(imp (!! eximd x (exp (!! cgv_turnedI1 a b k)))))
		(theorem F cgv_turnedFills1 ((R S class) (bound j x y i k a b n set)) #"cgc_fills S R /\ pNat R -> cgc_fills (cgc_turned R S) R"
			(let* ((slots (λ (d) `(Lsyl (!! cgv_turnedE a b i) ,(at d 1)))) (slots2 (λ (d) `(Lsyl (!! cgv_turnedE a b k) ,(at d 2))))
					(low (λ (i x k) (mps `(!! cgv_turnedLow j ,i ,x n b) (up 4) (at 4 k)))))
				(named `(iand
					,(all '(j x y) `(exp (exp (Lmpd ,(slots 2) ,(elim '(i) `(Lmpd ,(slots2 3) ,(elim '(k)
						(mps '(!! cgs_fillsFun i x y) (pth (up 4) 'anl) (snd (at 4 3)) `(sylc xElL (Lsyl xEq1 (Lsyl cgv_turnedOne (iand
							(iand (word_belowNat ,(fst (low 'i 'x 3))) (iand (word_belowNat ,(snd (low 'i 'x 3))) (word_belowNat ,(snd (low 'k 'y 4)))))
							(iand ,(fst (at 4 3)) ,(fst (at 4 4)))))) ,(snd (at 4 4)))))))))))
					,(all '(j) `(ibid
						,(elim '(x) `(Lmpd ,(slots 1) ,(elim '(i) (fst (mps '(!! cgv_turnedLow j i x n y) (up 2) 'anr)))))
						(exp (Lmpd (imp (!! cgv_turnedAt j i x y k)) ,(elim '(i) '(Lsyl (!! cgv_turnedSome x a b k) anr))))))))))
		(theorem F pub cgv_turnedFills ((R S class)) #"cgc_fills S R /\ pNat R -> cgc_fills (cgc_turned R S) R" (named 'cgv_turnedFills1))
))
