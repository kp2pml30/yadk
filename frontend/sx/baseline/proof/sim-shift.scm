# A value more on the stack: the fields left to match and the frame below are the same
(define-library (frontend sx baseline proof sim-shift)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend sx source match) ind-by hyp-in)
		(only (frontend sx text terms) open sym)
		(only (frontend sx baseline proof queue-run) exists)
		(frontend sx baseline proof tac)
		(prefix (only (frontend sx baseline proof sim-match) F) frontend/sx/baseline/proof/sim-match:))
	(export F)
	(begin
		(define F (unit "frontend/sx/baseline/proof/sim-shift"))
		(import-unit F frontend/sx/baseline/proof/sim-match:F)
		(define V 'xSetS)

		# -- Only as many slots as a number can be dropped

		(def F local sksNumbered ((Y class) (dummy n p set)) wff #"E. n E. p (Y = pr n p /\ pNat n)")
		(theorem F sksNumberedC ((X Y class)) #"X = Y -> (sksNumbered X <-> sksNumbered Y)" (proof (by congr)))
		(theorem F sksNumberedI ((N P Y class) (bound n p set) (hn #"xSet N") (hp #"xSet P")) #"Y = pr N P /\ pNat N -> sksNumbered Y"
			`(!! xPut n hn (!! xPut p hp (iand (mEqTrd ,(fst (up 2)) (sylc xPairEq (opsSym ,(at 2 1)) (opsSym ,(at 2 2)))) (mpbird (Lsyl bNatCong ,(at 2 1)) ,(snd (up 2)))))))
		(theorem F sksNumberedE ((N P class) (bound n p set) (hn #"xSet N") (hp #"xSet P")) #"sksNumbered (pr N P) -> pNat N"
			`(!! eex n (!! eex p (mpbird (Lsyl bNatCong ,(fst `(xInjD hn hp ,V ,V anl))) anr))))
		(define numbered '(!! sksNumberedI n3 p3))
		(define number-of '(!! sksNumberedE n3 p3))
		(theorem F sksDropStep ((bound x z n1 e1 z1 r1 set) (i y set)) #"A. z (z es. i -> z ec. {x | sksNumbered x}) /\ iterEdge i y skd_dropRule -> sksNumbered y"
			(open `(Lsyl (bi1i (!! sksDropAt n1 e1 z1 r1)) anr)
				(list '(z1) `(Lsyl (,@numbered ,(num 0) (xSetP ,V ,V)) (iand anr (La1i pZeroNat))))
				(list '(n1 e1 z1 r1) `(Lsyl (,@numbered smMsSet (xSetP (xSetP ,V ,V) ,V)) (iand ,(snd 'anr)
					(Lsyl pSuccNat (Lsyl (,@number-of ,V (xSetP ,V ,V)) (Lsyl ,(hyp-in 'sksNumberedC) (iand (Lsyl anl anl) ,(fst 'anr))))))))))
		(theorem F sksDropNat ((K S R class) (hk #"xSet K") (hs #"xSet S") (hr #"xSet R")) #"skd_drop K S R -> pNat K"
			`(Lsyl (,@number-of hk (xSetP hs hr)) ,(ind-by 'sksNumberedC '(!! sksDropStep x z n1 e1 z1 r1))))

		# -- 1 slot more

		(theorem F sksAddS ((A B class) (ha #"xSet A")) #"pNat B -> pAdd A (ms B) = ms (pAdd A B)"
			'(!! opsUse x (La1i ha) @ !! opsUseNat y anl @ !! opsUseSucc d @ !! opsUsePlus y u (anwl anrl) @ !! opsUseSucc v @
				!! opsAddStep x y d u v (anw4l anr) (anw3l anrr) (anw3l anrl) anllr anlr anr))
		# S + 1 slots with D + 1 of them below A
		(theorem F sksMore ((S T A D class) (ha #"xSet A")) #"(T = ms S /\ S = pAdd A D) /\ pNat D -> T = pAdd A (ms D)"
			`(mEqTrd (Lsyl anl anl) (mEqTrd (Lsyl Tsuceq (Lsyl anr anl)) (opsSym (Lsyl (sksAddS ha) anr)))))
		(theorem F sksKontPush ((Q A E class) (n v s c set) (bound d u w x2 k2 l2 d1 u1 w1 set) (he #"xSet E"))
			#"sx_isSEnv v /\ sks_kont Q A (sx_kRet n) v s c -> sks_kont Q A (sx_kRet n) (sx_vAnon v) (pr E s) c"
			(uses '(d1 u1 w1) `(Lsyl (!! sksRet d1 u1 w1 x2 k2 l2) anr)
				`(Lsyl (!! sksRetI d u w x2 k2 l2 ,V (ax_mp ,V sx_vAnon_set) (xSetP he ,V) ,V)
					,(exists '(d u w) '(!! sksFrameWC x2 k2 l2) `((La1i smMsSet) (La1i ,V) (La1i ,V))
						(let ((drop (pth 'anr 'anl 'anr)) (ret `(xSetP (xSetP ,(num 0) ,V) ,V)))
							`(iand (iand (Lsyl (sksMore sxd_natvSet) (iand (iand (Lsyl sksSizeA (Lsyl anl anl)) ,(pth 'anr 'anl 'anl)) (Lsyl (sksDropNat ,V ,V ,ret) ,drop)))
									(Lsyl (sksDropSI ,V he ,V ,ret) ,drop))
								,(snd 'anr)))))))
		(def F local sksShifted ((V W Z E Y class)) wff #"natv (sk_size W) = ms (natv (sk_size V)) -> sx_ind (sks_fieldsRule W (pr E Z)) Y")
		(theorem F sksShiftedC ((V W Z E X Y class)) #"X = Y -> (sksShifted V W Z E X <-> sksShifted V W Z E Y)" '(imeq2d sx_indCong))
		(theorem F sksShiftStep ((V W E class) (z0 i y set) (bound x z q1 m1 f1 l1 s1 w1 d1 t1 a1 b1 x1 set) (he #"xSet E"))
			#"A. z (z es. i -> z ec. {x | sksShifted V W z0 E x}) /\ iterEdge i y (sks_fieldsRule V z0) -> sksShifted V W z0 E y"
			`(exp ,(open `(Lsyl (bi1i (!! sksFieldsAt q1 m1 f1 l1 s1 w1 d1 t1 a1 b1 x1)) (Lsyl anr anl))
				(list '() `(mpbird (Lsyl sx_indCong anr) (La1i sksFields0I)))
				(list '(q1 m1 f1 l1 s1 w1 d1 t1 a1 b1 x1)
					(let* ((size '(Lsyl anr anl)) (one (fst 'anr)) (drop (pth one 'anl 'anr 'anr)) (kept `(xSetP (xSetP ,(num 1) (xSetP ,V ,V)) ,V)))
						`(mpbird (Lsyl sx_indCong ,(snd 'anr)) (Lsyl (sksFieldsI ,V ,V ,V smMsSet ,V)
							(iand (iand (Lmpd ,size (Lsyl ,(hyp-in 'sksShiftedC) (iand (Lsyl anl (Lsyl anl anl)) ,(pth one 'anl 'anl))))
									(iand (Lsyl (sksMore (ax_mp sxd_natvSet sksMsSet)) (iand (iand ,size ,(pth one 'anl 'anr 'anl)) (Lsyl (sksDropNat ,V ,V ,kept) ,drop)))
										(Lsyl (sksDropSI ,V he ,V ,kept) ,drop)))
								,(snd one)))))))))
		(theorem F sksFieldsShift ((V W L S X E class) (z0 set) (bound i y z q1 m1 f1 l1 s1 w1 d1 t1 a1 b1 x1 set) (he #"xSet E"))
			#"natv (sk_size W) = ms (natv (sk_size V)) /\ sks_fields V z0 L S X -> sks_fields W (pr E z0) L S X"
			`(Lmpd anl (Lsyl ,(ind-by 'sksShiftedC '(!! sksShiftStep x z q1 m1 f1 l1 s1 w1 d1 t1 a1 b1 x1 he)) anr)))

		# -- With a value on top the stack has more than the frame

		(theorem F sksNoneMore ((N D class)) #"(pNat N /\ pNat D) /\ mz = pAdd N D -> ~ paLT mz D" (proof (by lia :cert ((0 -1)))))
		(theorem F sksFilled ((Q A class) (n v u x s c set))
			#"((sx_isNat n /\ sx_isSEnv v) /\ s = pr (skd_val u) x) /\ sks_kont Q A (sx_kRet n) v s c -> ~ sk_size v = sx_Z"
			`(mtand (La1i ,(ne 1 0)) ,(uses '(d3 u3 w3) `(Lsyl (!! sksRet d3 u3 w3 x2 k2 l2) (Lsyl anr anl))
				(let* ((val `(xSetP ,(num 1) ,V)) (ret `(xSetP ,(num 0) ,V)) (drop (pth 'anr 'anl 'anr)) (nat `(Lsyl (sksDropNat ,V ,V (xSetP ,ret ,V)) ,drop)))
					(note `(Lmpd (Lsyl sksNoneMore (iand (iand (Lsyl natvNat (Lsyl anl ,(pth 'anl 'anl 'anl 'anl))) ,nat)
								(mEqTrd (opsSym (mEqTrd (Lsyl natvEq (Lsyl anr anl)) (La1i natv_Z))) ,(pth 'anr 'anl 'anl))))
							(Lsyl Lcon1 (Lsyl ordNonzero ,nat)))
						(fst `(xInjD ,(num 1) ,V ,(num 0) ,V
							,(fst `(xInjD ,val ,V ,ret ,V (Lsyl (sksDrop0 (xSetP ,val ,V) (xSetP ,ret ,V)) (mpbid (Lsyl congr_skd_drop (iand anr (iand ,(pth (up 3) 'anl 'anr) ,refl))) (Lsyl ,drop anl))))))))))))))
