# Transpiled once from R3.4a/coverS.mm1 at d09142bf0df9; this is the source
(define-library (R3.4a coverS)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.4a coverD) F) R3.4a/coverD:)
		(only (R0.2b library logic) foldl)
		(only (R3.1.1 stage R2.2-zf.1b core cong) ws-cc)
		(only (R3.2.3 bk sNode) bkA bkE))
	(export F r34c-e1 r34c-e2 r34c-ltrw r34c-ex r34c-app r34c-l0 r34c-succ r34c-wby r34c-ltrwS r34c-at r34c-ixn r34c-sn r34c-c2n r34c-c3n r34c-s2n r34c-ile r34c-kle r34c-fle r34c-cst r34c-cstLe r34c-sums r34c-tot r34c-up r34c-g r34c-ilt r34c-rw r34c-cTot r34c-ileg r34c-C1 r34c-C2 r34c-C3 r34c-CK r34c-CIR)
	(begin
		(define F (unit "R3.4a/coverS"))
		(import-unit F R3.4a/coverD:F)
		# Order of naturals: `le` is `paLT A B \/ A = B`
		(theorem F r34c_sLeLt ((A B C class)) #"pNat A -> paLT A B \/ A = B -> paLT B C -> paLT A C"
			'(exp @ exp @ Lmpd (Lsyl anr anl) @ eord
				(exp @ bkS_Tsyl3 ordTrans (Lsyl anll anl) anr (Lsyl anr anl))
				(exp @ mpbird (Lsyl word_ltCongL anr) (Lsyl anr anl))))
		(theorem F r34c_sLtLe ((A B C class)) #"pNat A -> paLT A B -> paLT B C \/ B = C -> paLT A C"
			'(exp @ exp @ Lmpd anr @ eord (exp @ bkS_Tsyl3 ordTrans (Lsyl anll anl) (Lsyl anlr anl) anr)
				(exp @ mpbid (Lsyl ordLtCongR anr) (Lsyl anlr anl))))
		(theorem F r34c_sLeTr ((A B C class))
			#"pNat A -> (paLT A B \/ A = B) -> (paLT B C \/ B = C) -> (paLT A C \/ A = C)"
			'(exp @ eord (exp @ orld @ bkS_Tsyl3 r34c_sLeLt anll anlr anr)
				(exp @ mpbid (oreqd (Lsyl ordLtCongR anr) (Lsyl Teqeq2 anr)) anlr)))
		(theorem F r34c_sLeL ((A B C class))
			#"pNat A -> pNat C -> paLT A B \/ A = B -> paLT (pAdd C A) (pAdd C B) \/ pAdd C A = pAdd C B"
			'(exp @ eord (exp @ orld @ bkS_Tsyl3 wrW_ltAddL (Lsyl anl anl) (Lsyl anr anl) anr)
				(exp @ orrd @ Lsyl Taddeq2 anr)))
		(define r34c-e1 (list 'Daddcom (bkA 4 1) (bkA 4 3)))
		(define r34c-e2 (list 'Daddcom (bkA 4 2) (bkA 4 3)))
		(define r34c-ltrw (list 'bitrd (list 'Lsyl 'word_ltCongL r34c-e1) (list 'Lsyl 'ordLtCongR r34c-e2)))
		(theorem F r34c_sLeR ((A B C class))
			#"pNat A -> pNat B -> pNat C -> paLT A B \/ A = B -> paLT (pAdd A C) (pAdd B C) \/ pAdd A C = pAdd B C"
			(bkE 4
				(list 'mpbird (list 'oreqd r34c-ltrw (list 'Teqeqd r34c-e1 r34c-e2))
					(list 'bkS_Tsyl3 'r34c_sLeL (bkA 4 1) (bkA 4 3) (bkA 4 4)))))
		(theorem F r34c_sLtR ((A B C class))
			#"pNat A -> pNat B -> pNat C -> paLT A B -> paLT (pAdd A C) (pAdd B C)"
			(bkE 4 (list 'mpbird r34c-ltrw (list 'bkS_Tsyl3 'wrW_ltAddL (bkA 4 1) (bkA 4 3) (bkA 4 4)))))
		(theorem F r34c_sA2L ((A B C D class))
			#"pNat A -> pNat B -> pNat C -> pNat D -> (paLT A C \/ A = C) -> (paLT B D \/ B = D) -> (paLT (pAdd A B) (pAdd C D) \/ pAdd A B = pAdd C D)"
			(bkE 6
				(list 'bkS_Tsyl3 'r34c_sLeTr (list 'sylc 'pAddNat (bkA 6 1) (bkA 6 2))
					(list 'Lmpd (bkA 6 5) (list 'bkS_Tsyl3 'r34c_sLeR (bkA 6 1) (bkA 6 3) (bkA 6 2)))
					(list 'bkS_Tsyl3 'r34c_sLeL (bkA 6 2) (bkA 6 3) (bkA 6 6)))))
		(theorem F r34c_sA2A ((A B C D class))
			#"pNat A -> pNat B -> pNat C -> pNat D -> paLT A C -> (paLT B D \/ B = D) -> paLT (pAdd A B) (pAdd C D)"
			(bkE 6
				(list 'bkS_Tsyl3 'r34c_sLtLe (list 'sylc 'pAddNat (bkA 6 1) (bkA 6 2))
					(list 'Lmpd (bkA 6 5) (list 'bkS_Tsyl3 'r34c_sLtR (bkA 6 1) (bkA 6 3) (bkA 6 2)))
					(list 'bkS_Tsyl3 'r34c_sLeL (bkA 6 2) (bkA 6 3) (bkA 6 6)))))
		(theorem F r34c_sA2B ((A B C D class))
			#"pNat A -> pNat B -> pNat C -> pNat D -> (paLT A C \/ A = C) -> paLT B D -> paLT (pAdd A B) (pAdd C D)"
			(bkE 6
				(list 'bkS_Tsyl3 'r34c_sLeLt (list 'sylc 'pAddNat (bkA 6 1) (bkA 6 2))
					(list 'Lmpd (bkA 6 5) (list 'bkS_Tsyl3 'r34c_sLeR (bkA 6 1) (bkA 6 3) (bkA 6 2)))
					(list 'bkS_Tsyl3 'wrW_ltAddL (bkA 6 2) (bkA 6 3) (bkA 6 6)))))
		(theorem F r34c_sZeroLe ((B class)) #"pNat B -> paLT mz B \/ mz = B"
			'(Lsyl (eori orr orl) bkS_TzeroLe))
		# Sums over graphs `F`, `K` with natural terms, termwise `le` below `X`
		(def F local r34c_sH ((F K X class) (dummy i set)) wff
			#"A. i (word_below X i -> (pNat (x_at F i) /\ pNat (x_at K i)) /\ (paLT (x_at F i) (x_at K i) \/ x_at F i = x_at K i))")
		(define r34c-ex '(Lsyl x_atCong (bi2i mSetEq)))
		(define r34c-app
			(mm1-fix-variadic
				(lambda (r34c-app %args)
					(let* ((f (list-ref %args 0)) (h (list-ref %args 1)) (hs (list-tail %args 2)))
						(foldl hs (list 'Lsyl f h) (lambda (acc x) (list 'Lmpd x acc)))))))
		(theorem F r34c_sHAt ((F K N class) (y set))
			#"r34c_sH F K N -> word_below N y -> (pNat (x_at F y) /\ pNat (x_at K y)) /\ (paLT (x_at F y) (x_at K y) \/ x_at F y = x_at K y)"
			(fresh
				(list '!! 'get 'i
					(list 'bi1d
						(list 'imeqd 'xBelowIdx
							(list 'aneqd
								(list 'aneqd (list 'Lsyl 'bNatCong r34c-ex) (list 'Lsyl 'bNatCong r34c-ex))
								(list 'oreqd (list 'bitrd (list 'Lsyl 'word_ltCongL r34c-ex) (list 'Lsyl 'ordLtCongR r34c-ex)) (list 'Teqeqd r34c-ex r34c-ex))))))))
		(theorem F r34c_sHDown ((F K N class)) #"pNat N -> r34c_sH F K (ms N) -> r34c_sH F K N"
			(fresh
				'(exp @ !! iald i @ exp @ Lmpd (Lmpd anr (bkS_nwbS (Lsyl anl anl))) (Lsyl eal (Lsyl anr anl)))))
		(def F local r34c_sLeP ((F K X class)) wff
			#"r34c_sH F K X -> (paLT (bk_sum F X) (bk_sum K X) \/ bk_sum F X = bk_sum K X)")
		(theorem F r34c_sLePCong ((F K X Y class)) #"X = Y -> (r34c_sLeP F K X <-> r34c_sLeP F K Y)"
			(fresh
				'(imeqd (!! aleqd i @ imeq1d xBelowBound) @ oreqd
					(bitrd (Lsyl word_ltCongL bkS_ucong) (Lsyl ordLtCongR bkS_ucong))
					(Teqeqd bkS_ucong bkS_ucong))))
		(define r34c-l0 '(La1i (La1i (ax_mp (mEqTr bkS_sumZero (ax_mp bkS_sumZero Teqcom)) orr))))
		(define (r34c-succ ny) (list 'Lsyl 'bkS_sumSucc ny))
		(define (r34c-wby ny) (list 'iand (list 'Lsyl 'bkS_Tfin ny) (list 'Lsyl 'ordLtSuccSelf ny)))
		(define (r34c-ltrwS ny)
			(list 'bitrd (list 'Lsyl 'word_ltCongL (r34c-succ ny)) (list 'Lsyl 'ordLtCongR (r34c-succ ny))))
		(theorem F r34c_sLePS ((F K N class) (y set))
			#"pNat N /\ pNat y -> r34c_sLeP F K y -> r34c_sLeP F K (ms y)"
			(let* ((ny '(Lsyl anr anll)) (Py 'anlr) (Hs 'anr))
				(let* ((Hy (list 'sylc 'r34c_sHDown ny Hs)) (AT (list 'sylc 'r34c_sHAt Hs (r34c-wby ny))))
					(list 'exp
						(list 'exp
							(list 'mpbird
								(list 'oreqd (r34c-ltrwS ny) (list 'Teqeqd (r34c-succ ny) (r34c-succ ny)))
								(r34c-app 'r34c_sA2L '(La1i bkS_sumNat) (list 'Lsyl 'anl (list 'Lsyl 'anl AT)) '(La1i bkS_sumNat) (list 'Lsyl 'anr (list 'Lsyl 'anl AT)) (list 'Lmpd Hy Py) (list 'Lsyl 'anr AT))))))))
		(theorem F r34c_sSumLe ((F K N class))
			#"pNat N -> r34c_sH F K N -> (paLT (bk_sum F N) (bk_sum K N) \/ bk_sum F N = bk_sum K N)"
			(list 'sylc
				(list '!! 'interpIndD 'x 'y 'r34c_sLePCong 'r34c_sLePCong 'r34c_sLePCong 'r34c_sLePCong
					r34c-l0 'r34c_sLePS) 'Lid 'Lid))
		(theorem F r34c_sSumLe2 ((F K N class))
			#"r34c_sH F K N -> (paLT (bk_sum F N) (bk_sum K N) \/ bk_sum F N = bk_sum K N)"
			'(casesd (exp @ sylc r34c_sSumLe anr anl)
				(exp @ orrd @ mEqTrd (Lsyl bkS_unone anr) (opsSym (Lsyl bkS_unone anr)))))
		(def F local r34c_sLtP ((F K X class) (j set)) wff
			#"r34c_sH F K X -> word_below X j -> paLT (x_at F j) (x_at K j) -> paLT (bk_sum F X) (bk_sum K X)")
		(theorem F r34c_sLtPCong ((F K X Y class) (j set))
			#"X = Y -> (r34c_sLtP F K X j <-> r34c_sLtP F K Y j)"
			(fresh
				'(imeqd (!! aleqd i @ imeq1d xBelowBound) @ imeqd xBelowBound @ imeqd biidd @ bitrd
					(Lsyl word_ltCongL bkS_ucong) (Lsyl ordLtCongR bkS_ucong))))
		(theorem F r34c_sLtP0 ((G wff) (F K class) (j set)) #"G -> r34c_sLtP F K mz j"
			'(La1i @ La1i @ exp @ sylc absurd (Lsyl ordZeroLeast (word_belowNat anl)) (Lsyl anr anl)))
		(theorem F r34c_sLtPS ((F K N class) (j y set))
			#"pNat N /\ pNat y -> r34c_sLtP F K y j -> r34c_sLtP F K (ms y) j"
			(let*
				((ny (list 'Lsyl 'anr (bkA 5 1))) (Py (bkA 5 2)) (Hs (bkA 5 3)) (WBj (bkA 5 4))
					(LTj (bkA 5 5)))
				(let*
					((Hy (list 'sylc 'r34c_sHDown ny Hs)) (AT (list 'sylc 'r34c_sHAt Hs (r34c-wby ny)))
						(up (lambda (p) (list 'Lsyl p 'anl))))
					(let* ((EJ '(Lsyl x_atCong anr)))
						(let*
							((C1 (r34c-app 'r34c_sA2B '(La1i bkS_sumNat) (list 'Lsyl 'anl (list 'Lsyl 'anl (up AT))) '(La1i bkS_sumNat) (list 'Lsyl 'anr (list 'Lsyl 'anl (up AT))) (list 'sylc 'r34c_sSumLe (up ny) (up Hy)) (list 'mpbid (list 'bitrd (list 'Lsyl 'word_ltCongL EJ) (list 'Lsyl 'ordLtCongR EJ)) (up LTj))))
								(C2 (r34c-app 'r34c_sA2A '(La1i bkS_sumNat) (list 'Lsyl 'anl (list 'Lsyl 'anl (up AT))) '(La1i bkS_sumNat) (list 'Lsyl 'anr (list 'Lsyl 'anl (up AT))) (list 'Lmpd (up LTj) (list 'Lmpd 'anr (list 'Lmpd (up Hy) (up Py)))) (list 'Lsyl 'anr (up AT)))))
							(bkE 5
								(list 'mpbird (r34c-ltrwS ny) (list 'Lmpd (list 'sylc 'ws_belowSucc ny WBj) (list 'eord (list 'exp C1) (list 'exp C2))))))))))
		(theorem F r34c_sSumLt ((F K N class) (j set))
			#"pNat N -> r34c_sH F K N -> word_below N j -> paLT (x_at F j) (x_at K j) -> paLT (bk_sum F N) (bk_sum K N)"
			'(sylc
				(!! interpIndD x y r34c_sLtPCong r34c_sLtPCong r34c_sLtPCong r34c_sLtPCong r34c_sLtP0
					r34c_sLtPS) Lid Lid))
		# Indicators
		(theorem F r34c_sIxNat ((Q X class)) #"pNat (r34c_ix Q X)"
			'(cases (mpbird (Lsyl bNatCong ws_ifT) (La1i bkS_su1Nat))
				(mpbird (Lsyl bNatCong ws_ifF) (La1i pZeroNat))))
		(theorem F r34c_sElMono ((Q Q2 X class) (bound x set))
			#"A. x (x ec. Q -> x ec. Q2) -> X e. Q -> X e. Q2"
			(fresh
				'(!! eximd y @ exp @ iand anrl
					(Lmpd anrr (Lsyl (!! get x (bi1d (imeqd seq_elCong seq_elCong))) anl)))))
		(theorem F r34c_sIxLe ((Q Q2 X class) (bound x set))
			#"A. x (x ec. Q -> x ec. Q2) -> paLT (r34c_ix Q X) (r34c_ix Q2 X) \/ r34c_ix Q X = r34c_ix Q2 X"
			'(casesd
				(exp @ orrd @ mEqTrd (Lsyl ws_ifT anr) (opsSym (Lsyl ws_ifT (sylc r34c_sElMono anl anr))))
				(exp @ mpbird (oreqd (Lsyl word_ltCongL (Lsyl ws_ifF anr)) (Lsyl Teqeq1 (Lsyl ws_ifF anr)))
					(La1i (ax_mp r34c_sIxNat r34c_sZeroLe)))))
		(theorem F r34c_sIxLt ((Q Q2 X Y class))
			#"X e. Q2 -> ~ X e. Q -> X = Y -> paLT (r34c_ix Q Y) (r34c_ix Q2 Y)"
			'(exp @ exp @ mpbird
				(bitrd
					(Lsyl word_ltCongL (Lsyl ws_ifF (mtd (Lsyl anr anl) (Lsyl fgt_elEq (Lsyl Teqcom anr)))))
					(Lsyl ordLtCongR (Lsyl ws_ifT (sylc fgt_elEq anr (Lsyl anl anl))))) (La1i bkS_nzLt1)))
		(theorem F r34c_sRvNat ((Q Y class)) #"pNat (r34c_rv Q Y)"
			'(pAddNat r34c_sIxNat r34c_sIxNat))
		(theorem F r34c_sRvLe ((Q Q2 Y class) (bound x set))
			#"A. x (x ec. Q -> x ec. Q2) -> paLT (r34c_rv Q Y) (r34c_rv Q2 Y) \/ r34c_rv Q Y = r34c_rv Q2 Y"
			(r34c-app 'r34c_sA2L '(La1i r34c_sIxNat) '(La1i r34c_sIxNat) '(La1i r34c_sIxNat)
				'(La1i r34c_sIxNat) 'r34c_sIxLe 'r34c_sIxLe))
		# Terms of the graphs
		(theorem F r34c_sKvCong ((Q K L class))
			#"K = L -> r34c_ix Q (fe_brCode K mz) = r34c_ix Q (fe_brCode L mz)"
			(mm1-proof (tac-bind (ws-cc '(r34c_ix Q (fe_brCode K mz)) 'K) (lambda (%v1) (fresh %v1)))))
		(theorem F r34c_sRvCong ((Q T R S class)) #"R = S -> r34c_rv Q (ws_at T R) = r34c_rv Q (ws_at T S)"
			(mm1-proof (tac-bind (ws-cc '(r34c_rv Q (ws_at T R)) 'R) (lambda (%v2) (fresh %v2)))))
		(theorem F r34c_sFvCong ((Q T I J class))
			#"I = J -> bk_sum (r34c_rG Q (ws_at T I)) (ws_len (ws_at T I)) = bk_sum (r34c_rG Q (ws_at T J)) (ws_len (ws_at T J))"
			(mm1-proof
				(tac-bind
					(tac-bind
						(tac-bind (ws-cc '(r34c_rG Q (ws_at T I)) 'I)
							(lambda (%v3) (tac-return (list 'bkS_ncongF %v3))))
						(lambda (%v5)
							(tac-bind
								(tac-bind (ws-cc '(ws_len (ws_at T I)) 'I) (lambda (%v4) (tac-return (list 'Lsyl 'bkS_ucong %v4))))
								(lambda (%v6) (tac-return (list 'mEqTrd %v5 %v6))))))
					(lambda (%v7) (fresh %v7)))))
		(define (r34c-at nat cong)
			`(bkS_nxatSet (!! eximi e anr ,nat)
				(!! ax_gen c
					(!! relationAt k2 v2
						(exp (Teqeqd (Lsyl (bi2i mSetEq) anr) (Lsyl ,cong (Lsyl (bi2i mSetEq) anl))))))))
		(theorem F r34c_sKGAt ((Q class) (k set)) #"x_at (r34c_kG Q) k = r34c_ix Q (fe_brCode k mz)"
			(fresh (r34c-at 'r34c_sIxNat 'r34c_sKvCong)))
		(theorem F r34c_sRGAt ((Q T class) (r set)) #"x_at (r34c_rG Q T) r = r34c_rv Q (ws_at T r)"
			(fresh (r34c-at 'r34c_sRvNat 'r34c_sRvCong)))
		(theorem F r34c_sFGAt ((Q T class) (i set))
			#"x_at (r34c_fG Q T) i = bk_sum (r34c_rG Q (ws_at T i)) (ws_len (ws_at T i))"
			(fresh (r34c-at 'bkS_sumNat 'r34c_sFvCong)))
		(theorem F r34c_sPt ((A B C D class))
			#"A = C -> B = D -> (pNat C /\ pNat D) /\ (paLT C D \/ C = D) -> (pNat A /\ pNat B) /\ (paLT A B \/ A = B)"
			'(exp @ bi2d @ aneqd (aneqd (Lsyl bNatCong anl) (Lsyl bNatCong anr))
				(oreqd (bitrd (Lsyl word_ltCongL anl) (Lsyl ordLtCongR anr)) (Teqeqd anl anr))))
		(theorem F r34c_sKH ((Q Q2 N class) (bound x set))
			#"A. x (x ec. Q -> x ec. Q2) -> r34c_sH (r34c_kG Q) (r34c_kG Q2) N"
			(fresh
				'(!! iald i @ a1d @ Lmpd (iand (iand (La1i r34c_sIxNat) (La1i r34c_sIxNat)) r34c_sIxLe)
					(sylc r34c_sPt (La1i r34c_sKGAt) (La1i r34c_sKGAt)))))
		(theorem F r34c_sRH ((Q Q2 T N class) (bound x set))
			#"A. x (x ec. Q -> x ec. Q2) -> r34c_sH (r34c_rG Q T) (r34c_rG Q2 T) N"
			(fresh
				'(!! iald i @ a1d @ Lmpd (iand (iand (La1i r34c_sRvNat) (La1i r34c_sRvNat)) r34c_sRvLe)
					(sylc r34c_sPt (La1i r34c_sRGAt) (La1i r34c_sRGAt)))))
		(theorem F r34c_sFH ((Q Q2 T N class) (bound x set))
			#"A. x (x ec. Q -> x ec. Q2) -> r34c_sH (r34c_fG Q T) (r34c_fG Q2 T) N"
			(fresh
				'(!! iald i @ a1d @ Lmpd
					(iand (iand (La1i bkS_sumNat) (La1i bkS_sumNat)) (Lsyl r34c_sSumLe2 r34c_sRH))
					(sylc r34c_sPt (La1i r34c_sFGAt) (La1i r34c_sFGAt)))))
		# The count is natural, monotone in `Q`, strictly so when a counted code joins `Q`
		(theorem F r34c_cqNat ((M D T Q class)) #"pNat (r34c_cq M D T Q)"
			'(pAddNat (pAddNat (pAddNat r34c_sIxNat r34c_sIxNat) r34c_sIxNat) (pAddNat bkS_sumNat bkS_sumNat)))
		(define r34c-ixn '(La1i r34c_sIxNat))
		(define r34c-sn '(La1i bkS_sumNat))
		(define r34c-c2n (list 'sylc 'pAddNat r34c-ixn r34c-ixn))
		(define r34c-c3n (list 'sylc 'pAddNat r34c-c2n r34c-ixn))
		(define r34c-s2n (list 'sylc 'pAddNat r34c-sn r34c-sn))
		(define (r34c-ile sub) (list 'Lsyl 'r34c_sIxLe sub))
		(define (r34c-kle sub) (list 'Lsyl 'r34c_sSumLe2 (list 'Lsyl 'r34c_sKH sub)))
		(define (r34c-fle sub) (list 'Lsyl 'r34c_sSumLe2 (list 'Lsyl 'r34c_sFH sub)))
		(define (r34c-cst l1 l2 o1 o2 o3)
			(r34c-app l2 r34c-c2n r34c-ixn r34c-c2n r34c-ixn
				(r34c-app l1 r34c-ixn r34c-ixn r34c-ixn r34c-ixn o1 o2) o3))
		(define (r34c-cstLe sub) (r34c-cst 'r34c_sA2L 'r34c_sA2L (r34c-ile sub) (r34c-ile sub) (r34c-ile sub)))
		(define (r34c-sums l a b) (r34c-app l r34c-sn r34c-sn r34c-sn r34c-sn a b))
		(define (r34c-tot l a b) (r34c-app l r34c-c3n r34c-s2n r34c-c3n r34c-s2n a b))
		(define (r34c-up d p) (if (= d 0) p (list 'Lsyl (r34c-up (- d 1) p) 'anl)))
		(define (r34c-g d k) (r34c-up d (bkA 4 k)))
		(define (r34c-ilt d eq) (r34c-app 'r34c_sIxLt (r34c-g d 3) (r34c-g d 4) eq))
		(define (r34c-rw at)
			(list 'bitrd (list 'Lsyl 'word_ltCongL (list 'La1i at)) (list 'Lsyl 'ordLtCongR (list 'La1i at))))
		(theorem F r34c_cqLe ((M D T Q Q2 class) (bound x set))
			#"A. x (x ec. Q -> x ec. Q2) -> paLT (r34c_cq M D T Q) (r34c_cq M D T Q2) \/ r34c_cq M D T Q = r34c_cq M D T Q2"
			(r34c-tot 'r34c_sA2L (r34c-cstLe 'Lid) (r34c-sums 'r34c_sA2L (r34c-kle 'Lid) (r34c-fle 'Lid))))
		(define (r34c-cTot cst)
			(list 'exp
				(r34c-tot 'r34c_sA2A cst
					(r34c-sums 'r34c_sA2L (r34c-kle (r34c-g 1 1)) (r34c-fle (r34c-g 1 1))))))
		(define r34c-ileg (r34c-ile (r34c-g 1 1)))
		(define r34c-C1 (r34c-cTot (r34c-cst 'r34c_sA2A 'r34c_sA2A (r34c-ilt 1 'anr) r34c-ileg r34c-ileg)))
		(define r34c-C2 (r34c-cTot (r34c-cst 'r34c_sA2B 'r34c_sA2A r34c-ileg (r34c-ilt 1 'anr) r34c-ileg)))
		(define r34c-C3 (r34c-cTot (r34c-cst 'r34c_sA2L 'r34c_sA2B r34c-ileg r34c-ileg (r34c-ilt 1 'anr))))
		(define r34c-CK
			(let* ((wb '(Lsyl anl anr)) (sub (r34c-g 1 1)))
				(list '!! 'opsElim 'k
					(list 'exp
						(r34c-tot 'r34c_sA2B (r34c-cstLe sub)
							(r34c-sums 'r34c_sA2A
								(r34c-app 'r34c_sSumLt (list 'Lsyl 'bkS_nwbNat wb) (list 'Lsyl 'r34c_sKH sub) wb (list 'mpbird (r34c-rw 'r34c_sKGAt) (r34c-ilt 1 '(Lsyl anr anr))))
								(r34c-fle sub)))))))
		(define r34c-CIR
			(let* ((sub (r34c-g 1 1)) (ile2 (r34c-ile (r34c-g 2 1))))
				(let*
					((RV
							(list 'Lmpd '(Lsyl anr anr)
								(list 'eord (list 'exp (r34c-app 'r34c_sA2A r34c-ixn r34c-ixn r34c-ixn r34c-ixn (r34c-ilt 2 'anr) ile2)) (list 'exp (r34c-app 'r34c_sA2B r34c-ixn r34c-ixn r34c-ixn r34c-ixn ile2 (r34c-ilt 2 'anr)))))))
					(let*
						((ILT
								(r34c-app 'r34c_sSumLt '(La1i fgt_lenNat) (list 'Lsyl 'r34c_sRH sub) '(Lsyl anlr anr) (list 'mpbird (r34c-rw 'r34c_sRGAt) RV))))
						(let*
							((OLT (r34c-app 'r34c_sSumLt '(La1i fgt_lenNat) (list 'Lsyl 'r34c_sFH sub) '(Lsyl anll anr) (list 'mpbird (r34c-rw 'r34c_sFGAt) ILT))))
							(list '!! 'opsElim 'i
								(list '!! 'opsElim 'r (list 'exp (r34c-tot 'r34c_sA2B (r34c-cstLe sub) (r34c-sums 'r34c_sA2B (r34c-kle sub) OLT))))))))))
		(theorem F r34c_cqLt ((M D T Q Q2 X class) (bound x set))
			#"A. x (x ec. Q -> x ec. Q2) -> r34c_pos M D T X -> X e. Q2 -> ~ X e. Q -> paLT (r34c_cq M D T Q) (r34c_cq M D T Q2)"
			(fresh
				(bkE 4
					(list 'Lmpd (bkA 4 2)
						(list 'eord (list 'eord (list 'eord (list 'eord r34c-C1 r34c-C2) r34c-C3) r34c-CK)
							r34c-CIR)))))))
