(define-library (R3.1.3 top count)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 top size) F) R3.1.3/top/size:))
	(export F)
	(begin
		(define F (unit "R3.1.3/top/count"))
		(import-unit F R3.1.3/top/size:F)
		# 1 if a block before `N` has code `X`
		(def F local tw_seen ((L N X class) (dummy i set)) wff #"E. i (word_below N i /\ bk_bv L i = X)")
		(def F local tw_one ((L N X class)) class #"wr_ite (tw_seen L N X) u1 mz")
		(def F local tw_inj ((L class) (dummy i j set)) wff
			#"A. i A. j (word_below (bk_nb L) i -> word_below (bk_nb L) j -> bk_bv L i = bk_bv L j -> i = j)")
		# `A` grows to `B`, by at least 1 if `P`
		(def F local tw_grow ((P wff) (A B class)) wff #"(pNat A /\ pNat B) /\ (ws_le A B /\ (P -> ws_le (ms A) B))")
		(theorem F tw_growAdd ((G P Q wff) (A B C E class) (h1 #"G -> tw_grow P A B") (h2 #"G -> tw_grow Q C E")) #"G -> tw_grow (P \/ Q) (pAdd A C) (pAdd B E)"
			(let*
				((nA '(Lsyl anll h1)) (nB '(Lsyl anlr h1)) (nC '(Lsyl anll h2)) (nE '(Lsyl anlr h2)) (l1 '(Lsyl anl (Lsyl anr h1))) (l2 '(Lsyl anl (Lsyl anr h2)))
					(up (λ (p) `(Lsyl ,p anl))))
				`(iand (iand (sylc pAddNat ,nA ,nC) (sylc pAddNat ,nB ,nE)) (iand (tm_addLe ,nA ,nC ,nB ,nE ,l1 ,l2) (eord
					(exp (mpbid (Lsyl word_ltCongL (DaddS1 ,(up nA) ,(up nC)))
						(tm_addLe (Lsyl pSuccNat ,(up nA)) ,(up nC) ,(up nB) ,(up nE) (Lmpd anr (Lsyl (Lsyl anr (Lsyl anr h1)) anl)) ,(up l2))))
					(exp (mpbid (Lsyl word_ltCongL (DaddS2 ,(up nA) ,(up nC)))
						(tm_addLe ,(up nA) (Lsyl pSuccNat ,(up nC)) ,(up nB) ,(up nE) ,(up l1) (Lmpd anr (Lsyl (Lsyl anr (Lsyl anr h2)) anl))))))))))
		(theorem F tw_oneNat ((L N X class)) #"pNat (tw_one L N X)"
			'(cases (mpbird (Lsyl bNatCong wr_iteT) (La1i tu1)) (mpbird (Lsyl bNatCong wr_iteF) (La1i pZeroNat))))
		(theorem F tw_oneLe ((L N X class)) #"ws_le (tw_one L N X) u1"
			'(cases (mpbird (Lsyl word_ltCongL wr_iteT) (La1i (ordLtSuccSelf tu1))) (mpbird (Lsyl word_ltCongL wr_iteF) (La1i (ordNonzero (pSuccNat tu1) (pPeano1 tu1))))))
		(theorem F tw_injAt ((L class) (bound a b set)) #"tw_inj L -> word_below (bk_nb L) a -> word_below (bk_nb L) b -> bk_bv L a = bk_bv L b -> a = b"
			'(Lsyl (!! eal b) (!! eal a)))
		(theorem F tw_seenS ((L X class) (bound n set)) #"pNat n -> tw_seen L n X -> tw_seen L (ms n) X"
			(with-dummies () '(!! sem_eexd i @ exp @ Lsyl (!! iex i) @ iand
				(iand (Lsyl anl (Lsyl anl anr)) (bkS_Tsyl3 ordTrans (word_belowNat (Lsyl anl anr)) (Lsyl anr (Lsyl anl anr)) (Lsyl ordLtSuccSelf anl)))
				(Lsyl anr anr))))
		(theorem F tw_seenN ((L X class) (bound n set)) #"word_below (bk_nb L) n /\ bk_bv L n = X -> tw_seen L (ms n) X"
			(with-dummies () '(!! tm_exI i (La1i ir_setIsSet) @ iand
				(tm_belowI anr (word_belowNat (Lsyl anl anl)) (Lsyl ordLtSuccSelf (word_belowNat (Lsyl anl anl)))) (mEqTrd (Lsyl bkLc_k_bk_bv_1 anr) (Lsyl anr anl)))))
		# No block before `n` has the code of `n`
		(theorem F tw_unseen ((L X class) (bound n set)) #"(tw_inj L /\ word_below (bk_nb L) n) /\ bk_bv L n = X -> ~ tw_seen L n X"
			(let ((lt '(Lsyl anr (Lsyl anl anr))) (below '(Lsyl anr (Lsyl anl anl))))
				(with-dummies () `(!! nexd i @ mtd (Lsyl ordIrrefl (word_belowNat (Lsyl anr anl))) @ exp @ mpbid (Lsyl word_ltCongL
					(Lmpd (mEqTrd (Lsyl anr anr) (Lsyl Teqcom (Lsyl anr anl))) @ Lmpd ,below @
						Lmpd (iand (Lsyl anl (Lsyl anl anr)) (bkS_Tsyl3 ordTrans (word_belowNat (Lsyl anl anr)) ,lt (Lsyl anr ,below))) @
						Lsyl (!! tw_injAt i n) (Lsyl anl (Lsyl anl anl)))) ,lt))))
		(theorem F tw_oneGrow ((L X class) (bound n set)) #"tw_inj L /\ word_below (bk_nb L) n -> tw_grow (bk_bv L n = X) (tw_one L n X) (tw_one L (ms n) X)"
			'(iand (La1i (iani tw_oneNat tw_oneNat)) (iand
				(casesd
					(exp (mpbird (sylc ws_leCong (Lsyl wr_iteT anr) (Lsyl wr_iteT (sylc tw_seenS (word_belowNat (Lsyl anr anl)) anr))) (La1i (ordLtSuccSelf tu1))))
					(exp (mpbird (Lsyl word_ltCongL (Lsyl wr_iteF anr)) (fgc_le0 (La1i tw_oneNat)))))
				(exp (mpbird (sylc ws_leCong (Lsyl Tsuceq (Lsyl wr_iteF tw_unseen)) (Lsyl wr_iteT (Lsyl tw_seenN (iand (Lsyl anr anl) anr))))
					(La1i (mpbir (word_ltCongL tm_one) (ordLtSuccSelf tu1))))))))))
