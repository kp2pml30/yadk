# Transpiled once from R3.1.3/stagebe/R3.2.3/bk/sNode.mm1 at 53d8059; this is the source
(define-library (R3.1.3 stagebe R3.2.3 bk sNode)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 stagebe R3.2.3 bk sSrc) F) R3.1.3/stagebe/R3.2.3/bk/sSrc:)
		(only (R3.2.2 stage R2.3.2b yair irData) ir_numNe ir_numSet))
	(export F bkA bkE bkS_nX bkS_nE3 bkS_nE2 bkS_nP2 bkS_nP1 bkS_nOE bkS_nCore bkS_nOEv bkS_nNEoe bkS_nTree bkS_nD1 bkS_nD1%m bkS_nD2 bkS_nD2%m bkS_nClash bkS_nFF bkS_nPay bkS_nAcc1 bkS_nAcc2 bkS_nCn bkS_nLeaf bkS_nRow bkS_nAppR bkS_nApp bkS_nZZ bkS_nW1 bkS_nO1 bkS_nQ1 bkS_nR1 bkS_nW2 bkS_nO2 bkS_nQ2 bkS_nR2 bkS_nEE bkS_nS0 bkS_nRPl bkS_nTLeaf bkS_nTv bkS_nTRow bkS_nTCol bkS_nHeS bkS_nHpS bkS_nHeK bkS_nHpK)
	(begin
		(define F (unit "R3.1.3/stagebe/R3.2.3/bk/sNode"))
		(import-unit F R3.1.3/stagebe/R3.2.3/bk/sSrc:F)
		# Folds run over naturals; `pAdd` with a non-natural right side is empty
		(def F local bkS_TfinC ((dummy a b set)) class #"relationClass a b (finiteNat a)")
		(theorem F bkS_TfinAt ((n v set)) #"iterEdge n v bkS_TfinC <-> finiteNat n"
			(fresh '(!! relationAt a b @ exp @ Lsyl bFin anl)))
		(theorem F bkS_TfinStable ((z set) (R class)) #"foldStable z R bkS_TfinC"
			(fresh
				'(iani (!! ax_gen e (Lsyl (bi2i bkS_TfinAt) finiteZero))
					(!! ax_gen n @ !! ax_gen m @ !! ax_gen v @ !! ax_gen w @ exp @ a1d @ Lsyl
						(bi2i bkS_TfinAt) @ sylc finiteStep (Lsyl (bi1i bkS_TfinAt) anl) anr))))
		(theorem F bkS_TfoldFin ((z set) (R class) (n v set)) #"foldVal z R n v -> finiteNat n"
			'(Lsyl (bi1i bkS_TfinAt) (foldInduction bkS_TfinStable)))
		(theorem F bkS_TaddZ ((A B class)) #"~ pNat B -> pAdd A B = mz"
			(fresh
				'(!! iald i @ binthd
					(ax_mp
						(Lsyl
							(!! eex a @ !! eex b @ !! eex c @ mpbid (Lsyl bNatCong (Lsyl anr anll))
								(Lsyl bNatCv (Lsyl bkS_TfoldFin anlr))) (bi1i (!! opsBit a b c))) con3)
					(La1i (mtbir mEmptyBit (notnot1 tru))))))
		(theorem F bkS_TaddNat ((A B class)) #"pNat A -> pNat (pAdd A B)"
			'(casesd pAddNat (La1i (mpbird (Lsyl bNatCong bkS_TaddZ) (La1i bNatZero)))))
		# Prefix sums: the fold state `<j, o>` steps to `<j + 1, o + F j>`
		(def F local bkS_ulink ((F class) (u w set) (dummy j m o p set)) wff
			#"E. j E. o E. m E. p ((zOp j o u /\ zOp m p w) /\ (zSucc j m /\ p = pAdd o (x_at F j)))")
		(theorem F bkS_uedge ((F class) (u w set)) #"iterEdge u w (bk_sumStep F) <-> bkS_ulink F u w"
			(fresh
				'(!! relationAt s t @ exp @ !! exeqd j @ !! exeqd o @ !! exeqd m @ !! exeqd p @ aneq1d @ aneqd
					(Lsyl opOut anl) (Lsyl opOut anr))))
		(theorem F bkS_uedgeIn ((F class) (v w set) (bound a o b p set))
			#"((zOp a o v /\ zOp b p w) /\ (zSucc a b /\ p = pAdd o (x_at F a))) -> iterEdge v w (bk_sumStep F)"
			'(sylibr bkS_uedge @ Lsyl (!! iex a) @ Lsyl (!! iex o) @ Lsyl (!! iex b) (!! iex p)))
		(theorem F bkS_ufunCore ((F class) (x u v j o m p j2 o2 m2 p2 set))
			#"((zOp j o x /\ zOp m p u) /\ (zSucc j m /\ p = pAdd o (x_at F j))) -> ((zOp j2 o2 x /\ zOp m2 p2 v) /\ (zSucc j2 m2 /\ p2 = pAdd o2 (x_at F j2))) -> u =s v"
			(let* ((ji '(sylc opInject (anwl anll) (anwr anll))))
				`(exp
					(sylc opUnique (anwl anlr)
						(mpbird
							(bitrd
								(Lsyl fOpL (sylc zSuccUnique (anwl anrl) (mpbird (Lsyl suL (anld ,ji)) (anwr anrl))))
								(Lsyl fOpR (opsSame (anwl anrr) (anwr anrr) (sylc pAddEq (Lsyl (bi2i mSetEq) (anrd ,ji)) (Lsyl x_atCong (Lsyl (bi2i mSetEq) (anld ,ji)))))))
							(anwr anlr))))))
		(theorem F bkS_ufun ((F class)) #"rightUnique (bk_sumStep F)"
			(fresh
				'(!! ax_gen x @ !! ax_gen u @ !! ax_gen v @ syl5 (bi1i bkS_uedge) @ Lsyl
					(!! eex j @ !! eex o @ !! eex m @ !! eex p @ Lcom12 @ !! eex j2 @ !! eex o2 @ !! eex m2 @
						!! eex p2 @ Lcom12 bkS_ufunCore) (bi1i bkS_uedge))))
		(theorem F bkS_ufoldZ ((a b set) (R class) (n v set))
			#"a =s b -> (foldVal a R n v <-> foldVal b R n v)"
			(fresh
				'(!! exeqd C @ aneq2d @ !! aleqd I @ imeq1d @ aneq1d @ !! aleqd e @ imeq2d @ imeqd cellR cellR)))
		(theorem F bkS_uval ((F K class) (bound z e n v o set))
			#"((zEmpty e /\ zOp e e z) /\ (finiteNat n /\ n = K)) /\ ((finiteNat o /\ foldVal z (bk_sumStep F) n v) /\ zOp n o v) -> bk_sum F K = o"
			(mm1-proof
				(let*
					((ee '(sylc zEmptyUnique (anwr (Lsyl anl anll)) (anwl (Lsyl anl anll))))
						(zz
							`(sylc opUnique
								(mpbid (bitrd (Lsyl fOpL ,ee) (Lsyl fOpR ,ee)) (anwr (Lsyl anr anll)))
								(anwl (Lsyl anr anll))))
						(nn '(opsSame (anwr (Lsyl anl anlr)) (anwl (Lsyl anr anlr)) (La1i mEqId)))
						(fv `(mpbid (bitrd (Lsyl bkS_ufoldZ ,zz) (Lsyl foldL ,nn)) (anwr (Lsyl anr anlr))))
						(vv
							`(Lmpd (anwl (Lsyl anlr anr))
								(Lmpd ,fv (Lsyl (foldFunction bkS_ufun) (anwl (Lsyl anl anlr))))))
						(on `(mpbid (bitrd (Lsyl fOpL ,nn) (Lsyl opOut ,vv)) (anwr (Lsyl anl anr))))
						(oo `(anrd (sylc opInject ,on (anwl (Lsyl anr anr))))))
					(fresh
						`(!! iald i
							(syl6bbr mMember
								(ibid (syl5 (bi1i (!! mBeta x (!! exeqd z2 (!! exeqd e2 (!! exeqd n2 (!! exeqd v2 (!! exeqd o2 (aneq2d (aneq2d elemEq))))))))) (Lcom12 (!! eex z2 (!! eex e2 (!! eex n2 (!! eex v2 (!! eex o2 (Lcom12 (exp (mpbid (Lsyl memREq ,oo) (anwr (Lsyl anr anr)))))))))))) (syl6 (bi2i (!! mBeta x (!! exeqd z (!! exeqd e (!! exeqd n (!! exeqd v (!! exeqd o (aneq2d (aneq2d elemEq))))))))) (exp (Lsyl (!! iex z) (Lsyl (!! iex e) (Lsyl (!! iex n) (Lsyl (!! iex v) (Lsyl (!! iex o) (iand (iand (anwl anll) (iand (anwl (Lsyl anr anlr)) (anwl (Lsyl anlr anr)))) (iand (anwl (Lsyl anr anr)) anr))))))))))))))))
		(def F local bkS_ureach ((z set) (F class) (n set) (dummy o v set)) wff
			#"E. v E. o ((finiteNat o /\ foldVal z (bk_sumStep F) n v) /\ zOp n o v)")
		(def F local bkS_ureachC ((z set) (F class) (dummy n set)) class #"{n | bkS_ureach z F n}")
		(theorem F bkS_ureachAt ((z set) (F class) (n set)) #"n ec. bkS_ureachC z F <-> bkS_ureach z F n"
			(fresh '(!! mBeta x @ !! exeqd v @ !! exeqd o @ aneqd (aneq2d foldL) fOpL)))
		(theorem F bkS_ureachBase ((F class) (z e set) (bound a set))
			#"(zOp e e z /\ zEmpty e) /\ zEmpty a -> bkS_ureach z F a"
			(mm1-proof
				(let* ((ze '(anwr (anwr anlr))) (za '(anwr (anwr anr))))
					(fresh
						`(!! put v
							(exp
								(!! put o (exp (iand (iand (Lsyl finiteZero (mpbird (Lsyl emptyEq anl) ,ze)) (mpbird (Lsyl foldR anrl) (Lsyl foldZero ,za))) (mpbird (bitrd (Lsyl fOpL (sylc zEmptyUnique ,za ,ze)) (bitrd (Lsyl fOpR anl) (Lsyl opOut anrl))) (anwr (anwr anll))))))))))))
		(def F local bkS_uafter ((z set) (F class) (m o n set) (dummy p w set)) wff
			#"E. w E. p (((finiteNat p /\ foldVal z (bk_sumStep F) m w) /\ zOp m p w) /\ p = pAdd o (x_at F n))")
		(theorem F bkS_unext ((F class) (z set) (bound n m v o set))
			#"zSucc n m -> ((finiteNat o /\ foldVal z (bk_sumStep F) n v) /\ zOp n o v) -> bkS_uafter z F m o n"
			(fresh
				'(exp @ !! opsUseNat p (Lsyl bkS_TaddNat (Lsyl bNatCv @ anwr anll)) @ !! opsUse w
					(La1i (! orderedPairExists m p w)) @ Lsyl (!! iex w) @ Lsyl (!! iex p) @ iand
					(iand
						(iand (anwl anrl)
							(Lmpd
								(Lsyl bkS_uedgeIn @ iand (iand (anwll @ anwr anr) anr) (iand (anwll anl) (anwl anrr)))
								@ Lmpd (anwll anl) (Lsyl foldSucc @ anwll @ anwr anlr))) anr) (anwl anrr))))
		(theorem F bkS_ureachStep ((F class) (z set) (bound a b set))
			#"zSucc a b -> bkS_ureach z F a -> bkS_ureach z F b"
			(fresh '(Lcom12 @ !! eex v @ !! eex o @ Lcom12 @ syl6 (!! eximi w @ !! eximi p anl) bkS_unext)))
		(theorem F bkS_uind ((F class) (z e set)) #"(zOp e e z /\ zEmpty e) -> zIndC (bkS_ureachC z F)"
			(fresh
				'(iand (!! iald c @ exp @ Lsyl (bi2i bkS_ureachAt) bkS_ureachBase)
					(La1i @ !! ax_gen a @ !! ax_gen b @ Lcom12 @ syl6 (bi2i bkS_ureachAt) @ syl5
						(bi1i bkS_ureachAt) bkS_ureachStep))))
		(theorem F bkS_uexist ((F class) (z e set) (bound n set))
			#"(zOp e e z /\ zEmpty e) -> finiteNat n -> bkS_ureach z F n"
			'(syl6 (bi1i bkS_ureachAt) @ Lsyl finiteInduction bkS_uind))
		(theorem F bkS_ucong ((F K L class)) #"K = L -> bk_sum F K = bk_sum F L"
			(fresh
				'(!! mAbsCond x @ !! exeqd z @ !! exeqd e @ !! exeqd n @ !! exeqd v @ !! exeqd o @ aneq1d @
					aneq2d @ aneq1d @ Teqeqd (La1i mEqId) Lid)))
		(theorem F bkS_useTwo
			((bound x y set) (G Q wff) (P (wff x y)) (n #"G -> E. x E. y P") (h #"G /\ P -> Q"))
			#"G -> Q"
			'(Lmpd n @ !! opsElim x @ !! opsElim y @ exp h))
		(theorem F bkS_usuccCore ((F K class) (bound z e n m v o w p set))
			#"(((zEmpty e /\ zOp e e z) /\ (finiteNat n /\ n = K)) /\ ((finiteNat o /\ foldVal z (bk_sumStep F) n v) /\ zOp n o v)) /\ (zSucc n m /\ (((finiteNat p /\ foldVal z (bk_sumStep F) m w) /\ zOp m p w) /\ p = pAdd o (x_at F n))) -> bk_sum F (ms K) = pAdd (bk_sum F K) (x_at F K)"
			'(mEqTrd
				(Lsyl bkS_uval @ iand
					(iand (Lsyl anll anl)
						(iand (sylc finiteStep (Lsyl anl @ Lsyl anlr anl) (anwr anl))
							(opsSucTag (anwr anl) (Lsyl anr @ Lsyl anlr anl)))) (anwr @ Lsyl anl anr)) @
				mEqTrd (anwr anrr) @ sylc pAddEq (opsSym @ Lsyl bkS_uval anl)
				(Lsyl x_atCong @ Lsyl anr @ Lsyl anlr anl)))
		(theorem F bkS_sumZero ((F class)) #"bk_sum F mz = mz"
			(mm1-proof
				(let*
					((vz '(mpbid (Lsyl foldZeroEq anlr) (Lsyl anlr anr)))
						(oe `(anrd (sylc opInject (mpbid (Lsyl opOut ,vz) (Lsyl anr anr)) anllr))))
					(fresh
						`(!! eex e
							(!! opsUse z (La1i (! orderedPairExists e e z))
								(!! opsUseZero n (!! bkS_useTwo v o (sylc bkS_uexist (iand anlr anll) (Lsyl finiteZero anr)) (mEqTrd (Lsyl bkS_uval (iand (iand (iand an3l anllr) (iand (Lsyl finiteZero anlr) (Lsyl mZeroBridge anlr))) anr)) (Lsyl mZeroBridge (mpbird (Lsyl emptyEq ,oe) an3l))))))
							emptySet)))))
		(theorem F bkS_sumSucc ((F N class)) #"pNat N -> bk_sum F (ms N) = pAdd (bk_sum F N) (x_at F N)"
			(fresh
				'(!! opsUseNat n Lid @ !! opsUseZero e @ !! opsUse z (La1i (! orderedPairExists e e z)) @ !!
					bkS_useTwo v o (sylc bkS_uexist (iand anr anlr) (anwll anrl)) @ ! opsUseSucc n m _ _ @ !!
					bkS_useTwo w p (sylc bkS_unext anr anlr) @ Lsyl bkS_usuccCore @ iand
					(iand (iand (iand an4lr an3lr) an5lr) anllr) (iand anlr anr))))
		(theorem F bkS_unat ((F K class)) #"pNat K -> pNat (bk_sum F K)"
			(fresh
				'(!! opsUseNat n Lid @ !! opsUseZero e @ !! opsUse z (La1i (! orderedPairExists e e z)) @ !!
					bkS_useTwo v o (sylc bkS_uexist (iand anr anlr) (anwll anrl)) @ !! opsNatI o
					(Lsyl anll anr) (opsSym @ Lsyl bkS_uval @ iand (iand (iand anllr anlr) an3lr) anr))))
		# Order helpers
		# Accessor of hypothesis `i` of a left-nested conjunction of `n` hypotheses, and `n - 1` currying steps
		(define (bkA n i) (if (= n 1) 'Lid (if (= i n) 'anr (list 'anwl (bkA (- n 1) i)))))
		(define (bkE n pf) (if (<= n 1) pf (list 'exp (bkE (- n 1) pf))))
		(theorem F bkS_Tsyl3
			((a b c d e wff) (h #"b -> c -> d -> e") (h1 #"a -> b") (h2 #"a -> c") (h3 #"a -> d"))
			#"a -> e"
			'(Lmpd h3 (sylc h h1 h2)))
		(theorem F bkS_Tfin ((y set)) #"pNat y -> finiteNat y"
			(fresh '(!! eex n @ mpbid (Lsyl bFin (Lsyl (bi1i mSetEq) anr)) anl)))
		(theorem F bkS_TltSucc ((A Q class)) #"pNat A -> pNat Q -> (paLT A (ms Q) <-> paLT A Q \/ A = Q)"
			'(exp @ ibid
				(exp @ Lmpd (sylc ordSuccBound anll anr) @ eord
					(exp @ orrd @ mpbid (sylc pPeano2 an3l anllr) anr)
					(exp @ orld @ ordSuccDown an3l anllr anr))
				(eord (exp @ word_cmpLtStep anll anr)
					(exp @ mpbird (Lsyl word_ltCongL anr) (Lsyl ordLtSuccSelf anlr)))))
		(theorem F bkS_TzeroLe ((B class)) #"pNat B -> mz = B \/ paLT mz B"
			'(casesd (exp @ orld @ Lsyl Teqcom anr) (exp @ orrd @ sylc ordNonzero anl anr)))
		(def F local bkS_Ttr ((A B class)) wff #"(A = B \/ paLT A B) \/ paLT B A")
		(theorem F bkS_TtrCong ((A C B class)) #"A = C -> (bkS_Ttr A B <-> bkS_Ttr C B)"
			'(oreqd (oreqd Teqeq1 word_ltCongL) ordLtCongR))
		(theorem F bkS_Ttri ((A B class)) #"pNat B -> pNat A -> (A = B \/ paLT A B) \/ paLT B A"
			(fresh
				'(!! interpIndD x y bkS_TtrCong bkS_TtrCong bkS_TtrCong bkS_TtrCong (Lsyl orl bkS_TzeroLe)
					(eord
						(eord (exp @ orrd @ mpbid (Lsyl word_ltCongL anr) (Lsyl ordLtSuccSelf anlr))
							(exp @ Lsyl orl @ sylc ordSuccBound anlr anr))
						(exp @ orrd @ Lmpd (Lsyl ordLtSuccSelf anlr) @ Lmpd anr @ Lsyl ordTrans anll)))))
		(theorem F bkS_uhypAt ((F N class) (y set) (bound i set))
			#"A. i (word_below N i -> pNat (x_at F i)) -> word_below N y -> pNat (x_at F y)"
			'(!! get i @ bi1d @ imeqd xBelowIdx (Lsyl bNatCong (Lsyl x_atCong (bi2i mSetEq)))))
		(theorem F bkS_uhypLt ((F N J class) (bound i set))
			#"A. i (word_below N i -> pNat (x_at F i)) -> paLT J N -> A. i (word_below J i -> pNat (x_at F i))"
			'(exp @ sylc
				(al2imi @ exp @ exp @ Lmpd
					(iand (Lsyl anl anr) (bkS_Tsyl3 ordTrans (Lsyl bNatCv (Lsyl anl anr)) (Lsyl anr anr) anlr))
					anll) anl (Lsyl ial anr)))
		(def F local bkS_ultP ((F I A X class) (dummy i set)) wff
			#"A. i (word_below X i -> pNat (x_at F i)) -> paLT I X -> paLT (pAdd (bk_sum F I) A) (bk_sum F X)")
		(theorem F bkS_ultCong ((F I A X Y class)) #"X = Y -> (bkS_ultP F I A X <-> bkS_ultP F I A Y)"
			(fresh '(imeqd (!! aleqd i @ imeq1d xBelowBound) @ imeqd ordLtCongR @ Lsyl ordLtCongR bkS_ucong)))
		(theorem F bkS_ultBase ((F I A class)) #"(pNat I /\ pNat A) /\ paLT A (x_at F I) -> bkS_ultP F I A mz"
			(fresh '(a1d @ exp @ sylc absurd (Lsyl ordZeroLeast (anwl anll)) anr)))
		(theorem F bkS_ultStep ((F I A class) (y set))
			#"((pNat I /\ pNat A) /\ paLT A (x_at F I)) /\ pNat y -> bkS_ultP F I A y -> bkS_ultP F I A (ms y)"
			(mm1-proof
				(let*
					((nI '(Lsyl anll an4l)) (nA '(Lsyl anlr an4l)) (lA '(Lsyl anr an4l)) (ny 'an3lr)
						(nX '(sylc pAddNat (Lsyl bkS_unat (Lsyl anll an4l)) (Lsyl anlr an4l))))
					(fresh
						`(exp
							(exp
								(exp (Lmpd (mpbid (sylc bkS_TltSucc ,nI ,ny) anr) (eord (exp (mpbird (Lsyl ordLtCongR (Lsyl bkS_sumSucc (anwl ,ny))) (bkS_Tsyl3 wrW_ltAddR (anwl ,nX) (anwl (sylc bkS_uhypAt anlr (iand (Lsyl bkS_Tfin ,ny) (Lsyl ordLtSuccSelf ,ny)))) (Lmpd anr (Lmpd (anwl (sylc bkS_uhypLt anlr (Lsyl ordLtSuccSelf ,ny))) (anwl anllr)))))) (exp (mpbird (Lsyl ordLtCongR (mEqTrd (Lsyl bkS_sumSucc (anwl ,ny)) (sylc pAddEq (Lsyl bkS_ucong (Lsyl Teqcom anr)) (Lsyl x_atCong (Lsyl Teqcom anr))))) (bkS_Tsyl3 wrW_ltAddL (anwl ,nA) (Lsyl bkS_unat (anwl ,nI)) (anwl ,lA)))))))))))))
		(theorem F bkS_sumLt ((F N I A class) (bound i set))
			#"pNat N -> A. i (word_below N i -> pNat (x_at F i)) -> pNat I -> paLT I N -> pNat A -> paLT A (x_at F I) -> paLT (pAdd (bk_sum F I) A) (bk_sum F N)"
			(fresh
				'(exp @ exp @ exp @ exp @ exp @ Lmpd anllr @ Lmpd an4lr @ sylc
					(!! interpIndD x y bkS_ultCong bkS_ultCong bkS_ultCong bkS_ultCong bkS_ultBase bkS_ultStep)
					(iand (iand an3lr anlr) anr) an5l)))
		(theorem F bkS_uuniqLtD
			((bound i set) (G (wff i)) (F N I J A B class)
				(h #"G -> A. i (word_below N i -> pNat (x_at F i))") (nI #"G -> pNat I")
				(lij #"G -> paLT I J") (nJ #"G -> pNat J") (ljn #"G -> paLT J N") (nA #"G -> pNat A")
				(la #"G -> paLT A (x_at F I)") (nB #"G -> pNat B"))
			#"G -> ~ pAdd (bk_sum F I) A = pAdd (bk_sum F J) B"
			'(mtand (Lsyl ordIrrefl (sylc pAddNat (Lsyl bkS_unat nI) nA)) @ mpbird (Lsyl ordLtCongR anr) @
				anwl @ bkS_Tsyl3 wrW_ltAddR (sylc pAddNat (Lsyl bkS_unat nI) nA) nB @ Lmpd la @ Lmpd nA @ Lmpd
				lij @ Lmpd nI @ Lmpd (sylc bkS_uhypLt h ljn) @ Lsyl bkS_sumLt nJ))
		(theorem F bkS_sumUniq ((F N I J A B class) (bound i set))
			#"pNat N -> A. i (word_below N i -> pNat (x_at F i)) -> pNat I -> paLT I N -> pNat J -> paLT J N -> pNat A -> paLT A (x_at F I) -> pNat B -> paLT B (x_at F J) -> pAdd (bk_sum F I) A = pAdd (bk_sum F J) B -> I = J /\ A = B"
			(let*
				((nN (bkA 11 1)) (h (bkA 11 2)) (nI (bkA 11 3)) (lI (bkA 11 4)) (nJ (bkA 11 5))
					(lJ (bkA 11 6)) (nA (bkA 11 7)) (la (bkA 11 8)) (nB (bkA 11 9)) (lb (bkA 11 10))
					(e (bkA 11 11)))
				(bkE 11
					`(Lmpd (sylc bkS_Ttri ,nJ ,nI)
						(eord
							(eord
								(exp (iand anr (wrLe_cancelD (anwl ,nA) (anwl ,nB) (Lsyl bkS_unat (anwl ,nI)) (mEqTrd (anwl ,e) (Lsyl Taddeq1 (Lsyl bkS_ucong (Lsyl Teqcom anr)))))))
								(exp (sylc absurd (bkS_uuniqLtD (anwl ,h) (anwl ,nI) anr (anwl ,nJ) (anwl ,lJ) (anwl ,nA) (anwl ,la) (anwl ,nB)) (anwl ,e))))
							(exp
								(sylc absurd (bkS_uuniqLtD (anwl ,h) (anwl ,nJ) anr (anwl ,nI) (anwl ,lI) (anwl ,nB) (anwl ,lb) (anwl ,nA)) (opsSym (anwl ,e)))))))))
		(theorem F bkS_unone ((F K class)) #"~ pNat K -> bk_sum F K = mz"
			(fresh
				'(!! iald i @ binthd
					(ax_mp
						(Lsyl
							(!! eex z @ !! eex e @ !! eex n @ !! eex v @ !! eex o @ mpbid
								(Lsyl bNatCong (Lsyl anrl anl))
								(Lsyl bNatCv (Lsyl bkS_TfoldFin (Lsyl anrr anl))))
							(bi1i @ !! mBeta x @ !! exeqd z @ !! exeqd e @ !! exeqd n @ !! exeqd v @ !! exeqd
								o @ aneq2d @ aneq2d elemEq)) con3) (La1i mNoBits))))
		(theorem F bkS_sumNat ((F K class)) #"pNat (bk_sum F K)"
			'(cases bkS_unat (mpbird (Lsyl bNatCong bkS_unone) (La1i bNatZero))))
		# `pThe` of a class with exactly one natural element, given its renaming `hs`
		(theorem F bkS_Tthe ((bound n y set) (P (wff n)) (Q (wff y)) (A class) (hs #"n =s y -> (P <-> Q)"))
			#"pNat A -> A. y (finiteNat y -> (Q <-> y = A)) -> pThe (pAb n P) = A"
			(fresh
				'(exp @ sylc pTheid anl @ Lsyl
					(alimi @ exp @ bitrd (Lsyl (syl5bb (bitr bElCv (!! mBeta n @ aneqd bFin hs)) bian1) anr) @
						bitrd (Lmpd anr anl) (bicomd (Lsyl bSingleAt anr))) anr)))
		(theorem F bkS_TmzCz () #"mz = cz"
			(fresh 'mEqId))
		(theorem F bkS_Tcp ((t set) (bound x set)) #"E. x x =s t"
			'(!! put1 x Lid))
		(theorem F bkS_TnoMz ((i set)) #"~ i ec. mz"
			'mNoBits)
		# `bk_snd` of anything is a set: the second component of a pair, else empty
		(theorem F bkS_TsndIs ((X class) (bound x a b set)) #"x = X /\ zOp a b x -> bk_snd X = b"
			(fresh
				'(!! iald z @ syl6bbr mMember @ ibid
					(syl5 (bi1i @ !! mBeta w @ !! exeqd x2 @ !! exeqd a2 @ !! exeqd b2 @ aneq2d elemEq) @
						Lcom12 @ !! eex x2 @ !! eex a2 @ !! eex b2 @ Lcom12 @ exp @ mpbid
						(Lsyl memREq @ anrd @ sylc opInject
							(mpbid
								(Lsyl opOut @ Lsyl (bi1i mSetEq) @ mEqTrd (Lsyl anll anr) (opsSym @ Lsyl anl anl))
								(Lsyl anlr anr)) (Lsyl anr anl)) (Lsyl anr anr))
					(syl6 (bi2i @ !! mBeta w @ !! exeqd x @ !! exeqd a @ !! exeqd b @ aneq2d elemEq) @ exp @
						Lsyl (!! iex x) @ Lsyl (!! iex a) @ Lsyl (!! iex b) @ iand anl anr))))
		(theorem F bkS_TsndNone ((X class) (bound x a b set))
			#"~ E. x E. a E. b (x = X /\ zOp a b x) -> bk_snd X = mz"
			(fresh
				'(!! iald z @ binthd
					(ax_mp
						(Lsyl (!! eximi x @ !! eximi a @ !! eximi b anl)
							(bi1i @ !! mBeta w @ !! exeqd x @ !! exeqd a @ !! exeqd b @ aneq2d elemEq)) con3)
					(La1i bkS_TnoMz))))
		(theorem F bkS_TsndSet ((X class) (bound y set)) #"E. y y = bk_snd X"
			(fresh
				'(cases
					(!! eex x @ !! eex a @ !! eex b @ !! put y @ exp @ mEqTrd (Lsyl (bi2i mSetEq) anl)
						(opsSym @ Lsyl bkS_TsndIs anr))
					(!! opsUseZero e @ !! put y @ exp @ mEqTrd (Lsyl (bi2i mSetEq) anl) @ mEqTrd
						(Lsyl mZeroBridge anrr) (opsSym @ Lsyl bkS_TsndNone anrl)))))
		# Node kinds
		(theorem F bkS_n3Eq
			((G wff) (X F A K F2 A2 K2 class) (h1 #"G -> F = F2") (h2 #"G -> A = A2") (h3 #"G -> K = K2"))
			#"G -> ir_pair X (ir_pair F (ir_pair A K)) = ir_pair X (ir_pair F2 (ir_pair A2 K2))"
			'(sylc ir_pairEq (La1i mEqId) @ sylc ir_pairEq h1 (sylc ir_pairEq h2 h3)))
		(theorem F bkS_nSame ((X A B class) (Q wff) (h #"A = B -> Q")) #"X = A -> X = B -> Q"
			'(exp @ Lsyl h (sylc ir_eqtr3 anl anr)))
		(theorem F bkS_nClash ((X A B class) (P wff) (ne #"~ A = B")) #"X = A -> X = B -> P"
			'(exp @ Lsyl (absurd ne) (sylc ir_eqtr3 anl anr)))
		(theorem F bkS_nNe ((X A B class) (ne #"~ A = B")) #"X = A -> ~ X = B"
			'(mtd (La1i ne) (exp @ sylc ir_eqtr3 anl anr)))
		(theorem F bkS_isOpI ((T class) (f a k set)) #"T = ir_op f a k -> bk_isOp T"
			(fresh
				'(!! put f2 @ exp @ !! put a2 @ exp @ !! put k2 @ exp @ mEqTrd (Lsyl anr @ Lsyl anr anr) @
					bkS_n3Eq (Lsyl (bi2i mSetEq) @ Lsyl eqcom @ Lsyl anl @ Lsyl anr anr)
					(Lsyl (bi2i mSetEq) @ Lsyl eqcom @ Lsyl anl anr) (Lsyl (bi2i mSetEq) @ Lsyl eqcom anl))))
		(theorem F bkS_notOpEff ((T class) (f a k set)) #"T = ir_eff f a k -> ~ bk_isOp T"
			(fresh '(ax_mp (!! eex x @ !! eex y @ !! eex z @ bkS_nNe sem_neOE) Lcon2)))
		(theorem F bkS_notOpBr ((T class) (x b c set)) #"T = ir_br x b c -> ~ bk_isOp T"
			(fresh '(ax_mp (!! eex f @ !! eex a @ !! eex k @ bkS_nNe sem_neOB) Lcon2)))
		# Body edges: spine steps through the else-arm of a branch, group steps through the then-arm
		(define bkS_nX '(Lsyl (bi2i mSetEq) anl))
		(define bkS_nE3 '(bkS_n3Eq (La1i mEqId) (La1i mEqId) (Lsyl (bi2i mSetEq) anr)))
		(define bkS_nE2 '(bkS_n3Eq (La1i mEqId) (Lsyl (bi2i mSetEq) anr) (La1i mEqId)))
		(theorem F bkS_nsxAt ((u v set) (bound f a i b set))
			#"iterEdge u v bk_sx <-> (E. f E. a (u = ir_op f a v \/ u = ir_eff f a v) \/ E. i E. b u = ir_br i b v)"
			(fresh
				`(!! relationAt x y @ exp @ oreqd
					(!! exeqd f @ !! exeqd a @ oreqd (Teqeqd ,bkS_nX ,bkS_nE3) (Teqeqd ,bkS_nX ,bkS_nE3))
					(!! exeqd i @ !! exeqd b @ Teqeqd ,bkS_nX ,bkS_nE3))))
		(theorem F bkS_ntxAt ((u v set) (bound f a i c set))
			#"iterEdge u v bk_tx <-> (E. f E. a (u = ir_op f a v \/ u = ir_eff f a v) \/ E. i E. c u = ir_br i v c)"
			(fresh
				`(!! relationAt x y @ exp @ oreqd
					(!! exeqd f @ !! exeqd a @ oreqd (Teqeqd ,bkS_nX ,bkS_nE3) (Teqeqd ,bkS_nX ,bkS_nE3))
					(!! exeqd i @ !! exeqd c @ Teqeqd ,bkS_nX ,bkS_nE2))))
		(define bkS_nP2 '(Lsyl (bi2i mSetEq) (Lsyl eqcom (Lsyl anl anr))))
		(define bkS_nP1 '(Lsyl (bi2i mSetEq) (Lsyl eqcom anl)))
		(define bkS_nOE
			`(mpbid
				(oreqd (Lsyl Teqeq2 (bkS_n3Eq ,bkS_nP2 ,bkS_nP1 (La1i mEqId)))
					(Lsyl Teqeq2 (bkS_n3Eq ,bkS_nP2 ,bkS_nP1 (La1i mEqId)))) (Lsyl anr anr)))
		(theorem F bkS_nsxI ((u v f a set)) #"u = ir_op f a v \/ u = ir_eff f a v -> iterEdge u v bk_sx"
			(fresh `(sylibr bkS_nsxAt @ orld @ !! put f2 @ exp @ !! put a2 @ exp ,bkS_nOE)))
		(theorem F bkS_ntxI ((u v f a set)) #"u = ir_op f a v \/ u = ir_eff f a v -> iterEdge u v bk_tx"
			(fresh `(sylibr bkS_ntxAt @ orld @ !! put f2 @ exp @ !! put a2 @ exp ,bkS_nOE)))
		(theorem F bkS_nsxBr ((u i b v set)) #"u = ir_br i b v -> iterEdge u v bk_sx"
			(fresh
				`(sylibr bkS_nsxAt @ orrd @ !! put i2 @ exp @ !! put b2 @ exp @ mEqTrd (Lsyl anr anr)
					(bkS_n3Eq ,bkS_nP2 ,bkS_nP1 (La1i mEqId)))))
		(theorem F bkS_ntxBr ((u i v c set)) #"u = ir_br i v c -> iterEdge u v bk_tx"
			(fresh
				`(sylibr bkS_ntxAt @ orrd @ !! put i2 @ exp @ !! put c2 @ exp @ mEqTrd (Lsyl anr anr)
					(bkS_n3Eq ,bkS_nP2 (La1i mEqId) ,bkS_nP1))))
		(define (bkS_nCore injB)
			(begin
				(define LO
					'(Lcom12
						(eori
							(!! eex f2
								(!! eex a2 (eori (bkS_nSame (Lsyl anr sem_injO)) (bkS_nClash (mt ir_eqcom sem_neOE)))))
							(!! eex i2 (!! eex b2 (bkS_nClash (mt ir_eqcom sem_neOB)))))))
				(define LE
					'(Lcom12
						(eori
							(!! eex f2
								(!! eex a2 (eori (bkS_nClash sem_neOE) (bkS_nSame (Lsyl anr sem_injE)))))
							(!! eex i2 (!! eex b2 (bkS_nClash (mt ir_eqcom sem_neEB)))))))
				(define LB
					`(Lcom12
						(eori (!! eex f2 (!! eex a2 (eori (bkS_nClash sem_neOB) (bkS_nClash sem_neEB))))
							(!! eex i2 (!! eex b2 (bkS_nSame ,injB))))))
				`(eori (!! eex f (!! eex a (eori ,LO ,LE))) (!! eex i (!! eex b ,LB)))))
		(theorem F bkS_nsxFun () #"rightUnique bk_sx"
			(fresh
				`(!! ax_gen x @ !! ax_gen u @ !! ax_gen v @ syl5 (bi1i bkS_nsxAt) @ Lsyl
					,(bkS_nCore '(Lsyl anr sem_injB)) (bi1i bkS_nsxAt))))
		(theorem F bkS_ntxFun () #"rightUnique bk_tx"
			(fresh
				`(!! ax_gen x @ !! ax_gen u @ !! ax_gen v @ syl5 (bi1i bkS_ntxAt) @ Lsyl
					,(bkS_nCore '(Lsyl anr (Lsyl anl sem_injB))) (bi1i bkS_ntxAt))))
		# Nodes: the value of the two folds, nothing when they do not reach
		(theorem F bkS_nfun2 ((R class) (z z2 n n2 u v set))
			#"rightUnique R -> z =s z2 -> n =s n2 -> foldVal z R n u -> foldVal z2 R n2 v -> u =s v"
			(bkE 5
				`(bkS_Tsyl3 bkS_LfunR ,(bkA 5 1) ,(bkA 5 4)
					(mpbid
						(bitrd (Lsyl bkS_LfoldBase (Lsyl eqcom ,(bkA 5 2)))
							(Lsyl foldL (Lsyl eqcom ,(bkA 5 3)))) ,(bkA 5 5)))))
		(theorem F bkS_nval ((L J M T class) (bound b m s t u set))
			#"((b = bk_body L J /\ m = M) /\ ((foldVal b bk_sx m s /\ t = T) /\ foldVal s bk_tx t u)) -> bk_node L J M T = u"
			(mm1-proof
				(let*
					((bb '(Lsyl (bi1i mSetEq) (mEqTrd (Lsyl anll anr) (opsSym (Lsyl anll anl)))))
						(mm '(Lsyl (bi1i mSetEq) (mEqTrd (Lsyl anlr anr) (opsSym (Lsyl anlr anl)))))
						(fs2 '(Lsyl anl (Lsyl anl (Lsyl anr anr)))) (fs '(Lsyl anl (Lsyl anl (Lsyl anr anl))))
						(tt
							'(Lsyl (bi1i mSetEq)
								(mEqTrd (Lsyl anr (Lsyl anl (Lsyl anr anr))) (opsSym (Lsyl anr (Lsyl anl (Lsyl anr anl)))))))
						(fu2 '(Lsyl anl (Lsyl anr (Lsyl anr anr)))) (fu '(Lsyl anr (Lsyl anr anl))))
					(let*
						((ss `(Lmpd ,fs (Lmpd ,fs2 (Lmpd ,mm (Lmpd ,bb (La1i (ax_mp bkS_nsxFun bkS_nfun2))))))))
						(let*
							((uu `(Lmpd ,fu (Lmpd ,fu2 (Lmpd ,tt (Lmpd ,ss (La1i (ax_mp bkS_ntxFun bkS_nfun2))))))))
							(fresh
								`(!! iald z (syl6bbr mMember (ibid (syl5 (bi1i (!! mBeta w (!! exeqd b2 (!! exeqd m2 (!! exeqd s2 (!! exeqd t2 (!! exeqd u2 (aneq2d (aneq2d (aneq2d elemEq)))))))))) (Lcom12 (!! eex b2 (!! eex m2 (!! eex s2 (!! eex t2 (!! eex u2 (Lcom12 (exp (mpbid (Lsyl memREq ,uu) (Lsyl anr (Lsyl anr (Lsyl anr anr))))))))))))) (syl6 (bi2i (!! mBeta w (!! exeqd b (!! exeqd m (!! exeqd s (!! exeqd t (!! exeqd u (aneq2d (aneq2d (aneq2d elemEq)))))))))) (exp (Lsyl (!! iex b) (Lsyl (!! iex m) (Lsyl (!! iex s) (Lsyl (!! iex t) (Lsyl (!! iex u) (iand (Lsyl anl anl) (iand (Lsyl anl (Lsyl anr anl)) (iand (Lsyl anr (Lsyl anr anl)) anr)))))))))))))))))))
		(theorem F bkS_nnone ((L J M T class) (bound b m s t u set))
			#"~ E. b E. m E. s E. t E. u ((b = bk_body L J /\ m = M) /\ ((foldVal b bk_sx m s /\ t = T) /\ foldVal s bk_tx t u)) -> bk_node L J M T = mz"
			(fresh
				'(!! iald z @ binthd
					(ax_mp
						(Lsyl
							(!! eximi b @ !! eximi m @ !! eximi s @ !! eximi t @ !! eximi u @ iand anl
								(iand (Lsyl anl anr) (Lsyl anl @ Lsyl anr anr)))
							(bi1i @ !! mBeta w @ !! exeqd b @ !! exeqd m @ !! exeqd s @ !! exeqd t @ !! exeqd
								u @ aneq2d @ aneq2d @ aneq2d elemEq)) con3) (La1i bkS_TnoMz))))
		(theorem F bkS_nE ((L J M T class) (bound b m s t u set))
			#"~ bk_node L J M T = mz -> E. b E. m E. s E. t E. u ((b = bk_body L J /\ m = M) /\ ((foldVal b bk_sx m s /\ t = T) /\ foldVal s bk_tx t u))"
			'(ax_mp bkS_nnone Lcon1))
		(theorem F bkS_nCongM ((L J M M2 T class)) #"M = M2 -> bk_node L J M T = bk_node L J M2 T"
			(fresh
				'(!! mAbsCond z @ !! exeqd b @ !! exeqd m @ !! exeqd s @ !! exeqd t @ !! exeqd u @ aneq1d @
					aneq2d Teqeq2)))
		(theorem F bkS_nCongT ((L J M T T2 class)) #"T = T2 -> bk_node L J M T = bk_node L J M T2"
			(fresh
				'(!! mAbsCond z @ !! exeqd b @ !! exeqd m @ !! exeqd s @ !! exeqd t @ !! exeqd u @ aneq2d @
					aneq1d @ aneq2d Teqeq2)))
		(theorem F bkS_nspine ((L J M class) (bound b m s set))
			#"((b = bk_body L J /\ m = M) /\ foldVal b bk_sx m s) -> bk_node L J M mz = s"
			(fresh
				'(!! opsUseZero e @ !! opsUse u (La1i (! bkS_Tcp s u)) @ mEqTrd
					(Lsyl bkS_nval @ iand (Lsyl anl anll)
						(iand (iand (Lsyl anr anll) (Lsyl mZeroBridge anlr))
							(mpbird (Lsyl foldR anr) (Lsyl foldZero anlr)))) (Lsyl (bi2i mSetEq) anr))))
		(theorem F bkS_nspE ((L J M class) (bound b m s set))
			#"~ bk_node L J M mz = mz -> E. b E. m E. s ((b = bk_body L J /\ m = M) /\ foldVal b bk_sx m s)"
			(fresh
				'(Lsyl
					(!! eximi b @ !! eximi m @ !! eximi s @ !! eex t @ !! eex u @ iand anl
						(Lsyl anl @ Lsyl anl anr)) bkS_nE)))
		(theorem F bkS_nset ((L J M T class) (bound v set))
			#"~ bk_node L J M T = mz -> E. v v = bk_node L J M T"
			(fresh
				'(Lsyl
					(!! eex b @ !! eex m @ !! eex s @ !! eex t @ !! eex u @ !! put v @ exp @ mEqTrd
						(Lsyl (bi2i mSetEq) anl) (opsSym @ Lsyl bkS_nval anr)) bkS_nE)))
		(theorem F bkS_nsuccT ((L J M T class) (k set) (bound b m s t u set))
			#"((b = bk_body L J /\ m = M) /\ ((foldVal b bk_sx m s /\ t = T) /\ foldVal s bk_tx t u)) -> iterEdge u k bk_tx -> bk_node L J M (ms T) = k"
			(mm1-proof
				(let* ((H (bkA 4 1)) (Ed (bkA 4 2)) (Sc (bkA 4 3)) (Cp (bkA 4 4)))
					(fresh
						`(exp
							(! opsUseSucc t t2 _ _
								(!! opsUse k2 (La1i (! bkS_Tcp k k2)) (mEqTrd (Lsyl bkS_nval (iand (Lsyl anl ,H) (iand (iand (Lsyl anl (Lsyl anl (Lsyl anr ,H))) (opsSucTag ,Sc (Lsyl anr (Lsyl anl (Lsyl anr ,H))))) (bkS_Tsyl3 bkS_LfoldSuccR (Lsyl anr (Lsyl anr ,H)) ,Sc (mpbird (Lsyl edgeR ,Cp) ,Ed))))) (Lsyl (bi2i mSetEq) ,Cp)))))))))
		(theorem F bkS_nsuccS ((L J M class) (k set) (bound b m s set))
			#"((b = bk_body L J /\ m = M) /\ foldVal b bk_sx m s) -> iterEdge s k bk_sx -> bk_node L J (ms M) mz = k"
			(mm1-proof
				(let* ((H (bkA 4 1)) (Ed (bkA 4 2)) (Sc (bkA 4 3)) (Cp (bkA 4 4)))
					(fresh
						`(exp
							(! opsUseSucc m m2 _ _
								(!! opsUse k2 (La1i (! bkS_Tcp k k2)) (mEqTrd (Lsyl bkS_nspine (iand (iand (Lsyl anll ,H) (opsSucTag ,Sc (Lsyl anlr ,H))) (bkS_Tsyl3 bkS_LfoldSuccR (Lsyl anr ,H) ,Sc (mpbird (Lsyl edgeR ,Cp) ,Ed)))) (Lsyl (bi2i mSetEq) ,Cp)))))))))
		(theorem F bkS_nnextT ((L J M T class) (v k set))
			#"~ bk_node L J M T = mz -> bk_node L J M T = v -> iterEdge v k bk_tx -> bk_node L J M (ms T) = k"
			(fresh
				'(exp @ exp @ Lmpd (Lsyl bkS_nE anll) @ Lcom12 @ !! eex b @ !! eex m @ !! eex s @ !! eex t @
					!! eex u @ Lcom12 @ exp @ sylc bkS_nsuccT anr @ mpbird
					(Lsyl edgeL @ Lsyl (bi1i mSetEq) @ mEqTrd (opsSym @ Lsyl bkS_nval anr) (Lsyl anlr anl))
					(Lsyl anr anl))))
		(theorem F bkS_nnextS ((L J M class) (v k set))
			#"~ bk_node L J M mz = mz -> bk_node L J M mz = v -> iterEdge v k bk_sx -> bk_node L J (ms M) mz = k"
			(fresh
				'(exp @ exp @ Lmpd (Lsyl bkS_nspE anll) @ Lcom12 @ !! eex b @ !! eex m @ !! eex s @ Lcom12 @
					exp @ sylc bkS_nsuccS anr @ mpbird
					(Lsyl edgeL @ Lsyl (bi1i mSetEq) @ mEqTrd (opsSym @ Lsyl bkS_nspine anr) (Lsyl anlr anl))
					(Lsyl anr anl))))
		(theorem F bkS_nneP ((X A B class) (h #"ir_isSet A")) #"X = ir_pair A B -> ~ X = mz"
			'(mtd (La1i (ir_pairNeCz h)) (exp @ mEqTrd (opsSym anl) (mEqTrd anr (La1i bkS_TmzCz)))))
		(define bkS_nOEv '(mpbid (oreqd (Lsyl Teqeq1 (opsSym anr)) (Lsyl Teqeq1 (opsSym anr))) (Lsyl anr anl)))
		(define bkS_nNEoe '(Lsyl (eori (bkS_nneP ir_czIsSet) (bkS_nneP ir_n1IsSet)) anr))
		(theorem F bkS_nodeStart ((L J class)) #"bk_node L J mz mz = bk_body L J"
			(fresh
				'(ax_mp tru @ !! opsUse b (La1i bkS_TsndSet) @ !! opsUseZero e @ !! opsUse s
					(La1i (! bkS_Tcp b s)) @ mEqTrd
					(Lsyl bkS_nspine @ iand (iand (Lsyl anr anll) (Lsyl mZeroBridge anlr))
						(mpbird (Lsyl foldR anr) (Lsyl foldZero anlr)))
					(mEqTrd (Lsyl (bi2i mSetEq) anr) (Lsyl anr anll)))))
		(theorem F bkS_nodeNextS ((L J M class) (f a k set))
			#"pNat M -> (bk_node L J M mz = ir_op f a k \/ bk_node L J M mz = ir_eff f a k) -> bk_node L J (ms M) mz = k"
			(fresh
				`(exp @ !! opsUse v (Lsyl bkS_nset ,bkS_nNEoe) @ bkS_Tsyl3 bkS_nnextS (Lsyl ,bkS_nNEoe anl)
					(opsSym anr) (Lsyl bkS_nsxI ,bkS_nOEv))))
		(theorem F bkS_nodeNextT ((L J M T class) (f a k set))
			#"pNat M -> pNat T -> (bk_node L J M T = ir_op f a k \/ bk_node L J M T = ir_eff f a k) -> bk_node L J M (ms T) = k"
			(fresh
				`(exp @ exp @ !! opsUse v (Lsyl bkS_nset ,bkS_nNEoe) @ bkS_Tsyl3 bkS_nnextT
					(Lsyl ,bkS_nNEoe anl) (opsSym anr) (Lsyl bkS_ntxI ,bkS_nOEv))))
		(theorem F bkS_nodeThen ((L J M class) (x b c set))
			#"pNat M -> bk_node L J M mz = ir_br x b c -> bk_node L J M u1 = b"
			(fresh
				'(exp @ !! opsUse v (Lsyl bkS_nset @ Lsyl (bkS_nneP ir_n2IsSet) anr) @ mEqTrd
					(La1i (bkS_nCongT (Teqcom wrW_s0))) @ bkS_Tsyl3 bkS_nnextT
					(Lsyl (bkS_nneP ir_n2IsSet) @ Lsyl anr anl) (opsSym anr)
					(Lsyl bkS_ntxBr @ mEqTrd anr (Lsyl anr anl)))))
		(theorem F bkS_nodeElse ((L J M class) (x b c set))
			#"pNat M -> bk_node L J M mz = ir_br x b c -> bk_node L J (ms M) mz = c"
			(fresh
				'(exp @ !! opsUse v (Lsyl bkS_nset @ Lsyl (bkS_nneP ir_n2IsSet) anr) @ bkS_Tsyl3 bkS_nnextS
					(Lsyl (bkS_nneP ir_n2IsSet) @ Lsyl anr anl) (opsSym anr)
					(Lsyl bkS_nsxBr @ mEqTrd anr (Lsyl anr anl)))))
		# Environment sizes: each operation node adds one
		(theorem F bkS_nxatSet ((R V class) (i set) (bound c e set))
			#"E. e e = V -> A. c (bytes_at R i c <-> c = V) -> x_at R i = V"
			(mm1-proof
				(let*
					((gc '(!! get c (bi1d (bieqd edgeR (Lsyl Teqeq1 (bi2i mSetEq))))))
						(dv '(mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl anl (Lsyl anl anr)))))
					(fresh
						`(!! eex e
							(exp
								(!! iald k (bitrd (La1i x_atEdge) (ibid (Lcom12 (!! eex d (Lcom12 (exp (mpbid (Lsyl (!! eal k) (mpbid (Lsyl ,gc (Lsyl anr anl)) (Lsyl anl anr))) (mpbird (La1i mMember) (Lsyl anr anr))))))) (exp (!! put d (exp (iand (mpbird (Lsyl ,gc (Lsyl anr (Lsyl anl anr))) ,dv) (mpbid (La1i mMember) (mpbird (Lsyl (!! eal k) ,dv) (Lsyl anr anr))))))))))))))))
		(theorem F bkS_nisOpCong ((X Y class)) #"X = Y -> (bk_isOp X <-> bk_isOp Y)"
			(fresh '(!! exeqd f @ !! exeqd a @ !! exeqd k Teqeq1)))
		(theorem F bkS_nop1Cong ((X Y class)) #"X = Y -> bk_op1 X = bk_op1 Y"
			(fresh '(!! mAbsCond x @ oreqd (aneq1d bkS_nisOpCong) (aneq1d @ noteqd bkS_nisOpCong))))
		(theorem F bkS_nop1Nat ((X class)) #"pNat (bk_op1 X)"
			'(cases (mpbird (Lsyl bNatCong wr_iteT) (La1i bkS_su1Nat))
				(mpbird (Lsyl bNatCong wr_iteF) (La1i pZeroNat))))
		(theorem F bkS_nsopAt ((L J M class)) #"pNat M -> x_at (bk_sopG L J) M = bk_op1 (bk_node L J M mz)"
			(fresh
				'(!! opsUseNat m Lid @ mEqTrd (Lsyl x_atCong (opsSym anrr)) @ mEqTrd
					(La1i @ bkS_nxatSet (!! eximi e anr bkS_nop1Nat) @ !! ax_gen c @ !! relationAt m2 s @ exp
						@ Teqeqd (Lsyl (bi2i mSetEq) anr)
						(Lsyl bkS_nop1Cong @ Lsyl bkS_nCongM @ Lsyl (bi2i mSetEq) anl))
					(Lsyl bkS_nop1Cong @ Lsyl bkS_nCongM anrr))))
		(theorem F bkS_ntopAt ((L J M T class)) #"pNat T -> x_at (bk_topG L J M) T = bk_op1 (bk_node L J M T)"
			(fresh
				'(!! opsUseNat t Lid @ mEqTrd (Lsyl x_atCong (opsSym anrr)) @ mEqTrd
					(La1i @ bkS_nxatSet (!! eximi e anr bkS_nop1Nat) @ !! ax_gen c @ !! relationAt t2 s @ exp
						@ Teqeqd (Lsyl (bi2i mSetEq) anr)
						(Lsyl bkS_nop1Cong @ Lsyl bkS_nCongT @ Lsyl (bi2i mSetEq) anl))
					(Lsyl bkS_nop1Cong @ Lsyl bkS_nCongT anrr))))
		(theorem F bkS_nkNat ((L J class)) #"pNat (bk_k L J)"
			(fresh 'pTheNat))
		(theorem F bkS_nk2Nat ((L J M class)) #"pNat (pAdd (bk_k L J) (bk_sum (bk_sopG L J) M))"
			'(bkS_TaddNat bkS_nkNat))
		(theorem F bkS_enNat ((L J M T class)) #"pNat (bk_en L J M T)"
			'(bkS_TaddNat bkS_nk2Nat))
		(theorem F bkS_enStart ((L J class)) #"bk_en L J mz mz = bk_k L J"
			'(ax_mp tru @ mEqTrd (Taddeq2d (La1i bkS_sumZero)) @ mEqTrd (Dadd02 (La1i bkS_nk2Nat)) @ mEqTrd
				(Taddeq2d (La1i bkS_sumZero)) (Dadd02 (La1i bkS_nkNat))))
		(theorem F bkS_nenS ((L J M class))
			#"pNat M -> bk_en L J (ms M) mz = pAdd (bk_en L J M mz) (bk_op1 (bk_node L J M mz))"
			'(mEqTrd (mEqTrd (Taddeq2d (La1i bkS_sumZero)) (Dadd02 (La1i bkS_nk2Nat))) @ mEqTrd
				(Taddeq2d (Lsyl bkS_sumSucc Lid)) @ mEqTrd (Taddeq2d (Taddeq2d (Lsyl bkS_nsopAt Lid))) @
				mEqTrd (opsSym (Daddass (La1i bkS_nkNat) (La1i bkS_sumNat) (La1i bkS_nop1Nat))) @ opsSym
				(Lsyl Taddeq1 (mEqTrd (Taddeq2d (La1i bkS_sumZero)) (Dadd02 (La1i bkS_nk2Nat))))))
		(theorem F bkS_nenT ((L J M T class))
			#"pNat T -> bk_en L J M (ms T) = pAdd (bk_en L J M T) (bk_op1 (bk_node L J M T))"
			'(mEqTrd (Taddeq2d (Lsyl bkS_sumSucc Lid)) @ mEqTrd (Taddeq2d (Taddeq2d (Lsyl bkS_ntopAt Lid)))
				(opsSym (Daddass (La1i bkS_nk2Nat) (La1i bkS_sumNat) (La1i bkS_nop1Nat)))))
		(theorem F bkS_nadd1 ((G wff) (X class) (h #"G -> pNat X")) #"G -> pAdd X u1 = ms X"
			'(mEqTrd (Taddeq2d (La1i (Teqcom wrW_s0))) (Dadd12 h)))
		(theorem F bkS_enOpS ((L J M class))
			#"pNat M -> bk_isOp (bk_node L J M mz) -> bk_en L J (ms M) mz = ms (bk_en L J M mz)"
			'(exp @ mEqTrd (Lsyl bkS_nenS anl) @ mEqTrd (Taddeq2d (Lsyl wr_iteT anr))
				(bkS_nadd1 (La1i bkS_enNat))))
		(theorem F bkS_enOpT ((L J M T class))
			#"pNat M -> pNat T -> bk_isOp (bk_node L J M T) -> bk_en L J M (ms T) = ms (bk_en L J M T)"
			'(exp @ exp @ mEqTrd (Lsyl bkS_nenT anlr) @ mEqTrd (Taddeq2d (Lsyl wr_iteT anr))
				(bkS_nadd1 (La1i bkS_enNat))))
		(theorem F bkS_enKeepS ((L J M class))
			#"pNat M -> ~ bk_isOp (bk_node L J M mz) -> bk_en L J (ms M) mz = bk_en L J M mz"
			'(exp @ mEqTrd (Lsyl bkS_nenS anl) @ mEqTrd (Taddeq2d (Lsyl wr_iteF anr))
				(Dadd02 (La1i bkS_enNat))))
		(theorem F bkS_enKeepT ((L J M T class))
			#"pNat M -> pNat T -> ~ bk_isOp (bk_node L J M T) -> bk_en L J M (ms T) = bk_en L J M T"
			'(exp @ exp @ mEqTrd (Lsyl bkS_nenT anlr) @ mEqTrd (Taddeq2d (Lsyl wr_iteF anr))
				(Dadd02 (La1i bkS_enNat))))
		# Congruences of the environment size
		(theorem F bkS_nfoldR ((G wff) (z set) (R R2 class) (n v set) (h #"G -> R = R2"))
			#"G -> (foldVal z R n v <-> foldVal z R2 n v)"
			(fresh
				'(!! exeqd C @ aneq2d @ !! aleqd I @ imeq1d @ aneq2d @ !! aleqd n2 @ !! aleqd m2 @ !! aleqd v2
					@ !! aleqd w2 @ imeq2d @ imeq2d @ imeq1d @ !! exeqd p @ aneq2d @ Lsyl (!! eal p) h)))
		(theorem F bkS_ncongF ((G wff) (F F2 K class) (h #"G -> F = F2")) #"G -> bk_sum F K = bk_sum F2 K"
			(fresh
				'(!! mAbsCond i @ !! exeqd z @ !! exeqd e @ !! exeqd n @ !! exeqd v @ !! exeqd o @ aneq1d @
					aneq2d @ aneq2d @ bkS_nfoldR @ !! mAbsCond q @ !! exeqd s @ !! exeqd t @ aneq2d @ !! exeqd
					j @ !! exeqd o2 @ !! exeqd m @ !! exeqd p @ aneq2d @ aneq2d @ Lsyl Teqeq2 @ Taddeq2d @ !!
					mAbsCond k @ !! exeqd j2 @ !! exeqd b @ aneq1d @ aneq2d @ Lsyl wrW_atCongM h)))
		(theorem F bkS_ntopCong ((G wff) (L J M M2 class) (h #"G -> M = M2"))
			#"G -> bk_topG L J M = bk_topG L J M2"
			(fresh
				'(!! mAbsCond p @ !! exeqd a @ !! exeqd b @ aneq2d @ Lsyl Teqeq2 @ Lsyl bkS_nop1Cong @ Lsyl
					bkS_nCongM h)))
		(theorem F bkS_nenCongM ((G wff) (L J M M2 T class) (h #"G -> M = M2"))
			#"G -> bk_en L J M T = bk_en L J M2 T"
			'(Taddeqd (Taddeq2d (Lsyl bkS_ucong h)) (bkS_ncongF (bkS_ntopCong h))))
		(theorem F bkS_nenCongT ((G wff) (L J M T T2 class) (h #"G -> T = T2"))
			#"G -> bk_en L J M T = bk_en L J M T2"
			'(Taddeq2d (Lsyl bkS_ucong h)))
		(theorem F bkS_nresCong ((X X2 Y class)) #"X = X2 -> (bk_resTy X Y <-> bk_resTy X2 Y)"
			(fresh '(!! exeqd f @ !! exeqd a @ !! exeqd k @ aneq1d Teqeq1)))
		(theorem F bkS_nresOp ((X Y class)) #"bk_resTy X Y -> bk_isOp X"
			(fresh '(!! eex f @ !! eex a @ !! eex k @ Lsyl bkS_isOpI anl)))
		# Result types are functional: operation kinds by head tag
		(def F local bkS_nK1 ((F class) (dummy l set)) wff
			#"E. l F = ir_fConst1 l \/ (F = ir_fEq64 \/ F = ir_fLtU64)")
		(def F local bkS_nK2 ((F class) (dummy l set)) wff
			#"E. l F = ir_fConst64 l \/ (F = ir_fAdd64 \/ F = ir_fSub64)")
		(def F local bkS_nK3 ((F T class) (dummy s v set)) wff
			#"E. v E. s (F = ir_fAddr v s /\ T = ir_tCode s)")
		(def F local bkS_nK4 ((F T class) (dummy e h set)) wff
			#"E. h E. e (F = ir_fTable h e /\ T = ir_tTable ir_w64 e)")
		(def F local bkS_nK5 ((F T class) (dummy e set)) wff #"E. e (F = ir_fGet e /\ T = e)")
		(theorem F bkS_nCl ((F1 X F2 Y class) (P wff) (ne #"~ X = Y")) #"F1 = X -> F2 = Y -> F1 = F2 -> P"
			'(exp @ exp @ Lsyl (absurd ne) (sylc ir_eqtr (Lsyl ir_eqcom anll) (sylc ir_eqtr anr anlr))))
		# Kind `p` as a tree of existentials, conjunctions and head atoms `(atom tag payloadIsSet)`; `s` suffixes the variables
		(define (bkS_nTree p s)
			(begin (define (v x) (string->symbol (string-append x s)))
				(define PS '(ir_pairIsSet ir_setIsSet ir_setIsSet))
				(if (= p 1)
					(list 'or (list 'ex (v "l") '(atom 0 ir_setIsSet))
						'(or (atom 2 ir_czIsSet) (atom 11 ir_czIsSet)))
					(if (= p 2)
						(list 'or (list 'ex (v "l") '(atom 1 ir_setIsSet))
							'(or (atom 3 ir_czIsSet) (atom 4 ir_czIsSet)))
						(if (= p 3) (list 'ex (v "v") (list 'ex (v "s") (list 'and (list 'atom 8 PS))))
							(if (= p 4) (list 'ex (v "h") (list 'ex (v "e") (list 'and (list 'atom 10 PS))))
								(list 'ex (v "e") '(and (atom 7 ir_setIsSet)))))))))
		(define (bkS_nD1 t k)
			(let ((%m0 t))
				(cond
					((and (mm1-pair? %m0) (mm1-equal? (car %m0) 'or) (mm1-pair? (cdr %m0))
							(mm1-pair? (cdr (cdr %m0))) (mm1-null? (cdr (cdr (cdr %m0)))))
						(let* ((a (car (cdr %m0))) (b (car (cdr (cdr %m0)))))
							(list 'eori (bkS_nD1 a k) (bkS_nD1 b k))))
					((and (mm1-pair? %m0) (mm1-equal? (car %m0) 'ex) (mm1-pair? (cdr %m0))
							(mm1-pair? (cdr (cdr %m0))) (mm1-null? (cdr (cdr (cdr %m0)))))
						(let* ((x (car (cdr %m0))) (a (car (cdr (cdr %m0))))) (list '!! 'eex x (bkS_nD1 a k))))
					((and (mm1-pair? %m0) (mm1-equal? (car %m0) 'and) (mm1-pair? (cdr %m0))
							(mm1-null? (cdr (cdr %m0))))
						(let* ((a (car (cdr %m0)))) (list 'Lsyl (bkS_nD1 a k) 'anl)))
					((and (mm1-pair? %m0) (mm1-equal? (car %m0) 'atom) (mm1-pair? (cdr %m0))
							(mm1-pair? (cdr (cdr %m0))) (mm1-null? (cdr (cdr (cdr %m0)))))
						(let* ((n (car (cdr %m0))) (s (car (cdr (cdr %m0))))) (k n s)))
					(else (error "match: no arm matches" %m0)))))
		(define (bkS_nD1%m t k)
			(mm1-lazy
				(let ((%m1 t))
					(cond
						((and (mm1-pair? %m1) (mm1-equal? (car %m1) 'or) (mm1-pair? (cdr %m1))
								(mm1-pair? (cdr (cdr %m1))) (mm1-null? (cdr (cdr (cdr %m1)))))
							(let* ((a (car (cdr %m1))) (b (car (cdr (cdr %m1)))))
								(tac-bind (bkS_nD1%m a k) (lambda (%v3) (tac-bind (bkS_nD1%m b k) (lambda (%v4) (tac-return (list 'eori %v3 %v4))))))))
						((and (mm1-pair? %m1) (mm1-equal? (car %m1) 'ex) (mm1-pair? (cdr %m1))
								(mm1-pair? (cdr (cdr %m1))) (mm1-null? (cdr (cdr (cdr %m1)))))
							(let* ((x (car (cdr %m1))) (a (car (cdr (cdr %m1)))))
								(tac-bind (bkS_nD1%m a k) (lambda (%v5) (tac-return (list '!! 'eex x %v5))))))
						((and (mm1-pair? %m1) (mm1-equal? (car %m1) 'and) (mm1-pair? (cdr %m1))
								(mm1-null? (cdr (cdr %m1))))
							(let* ((a (car (cdr %m1))))
								(tac-bind (bkS_nD1%m a k) (lambda (%v6) (tac-return (list 'Lsyl %v6 'anl))))))
						((and (mm1-pair? %m1) (mm1-equal? (car %m1) 'atom) (mm1-pair? (cdr %m1))
								(mm1-pair? (cdr (cdr %m1))) (mm1-null? (cdr (cdr (cdr %m1)))))
							(let* ((n (car (cdr %m1))) (s (car (cdr (cdr %m1))))) (mm1-call k n s)))
						(else (mm1-error "match: no arm matches" %m1))))))
		(define (bkS_nD2 t k)
			(let ((%m6 t))
				(cond
					((and (mm1-pair? %m6) (mm1-equal? (car %m6) 'or) (mm1-pair? (cdr %m6))
							(mm1-pair? (cdr (cdr %m6))) (mm1-null? (cdr (cdr (cdr %m6)))))
						(let* ((a (car (cdr %m6))) (b (car (cdr (cdr %m6)))))
							(list 'eord (bkS_nD2 a k) (bkS_nD2 b k))))
					((and (mm1-pair? %m6) (mm1-equal? (car %m6) 'ex) (mm1-pair? (cdr %m6))
							(mm1-pair? (cdr (cdr %m6))) (mm1-null? (cdr (cdr (cdr %m6)))))
						(let* ((x (car (cdr %m6))) (a (car (cdr (cdr %m6)))))
							(list 'Lcom12 (list '!! 'eex x (list 'Lcom12 (bkS_nD2 a k))))))
					((and (mm1-pair? %m6) (mm1-equal? (car %m6) 'and) (mm1-pair? (cdr %m6))
							(mm1-null? (cdr (cdr %m6))))
						(let* ((a (car (cdr %m6)))) (list 'syl5 'anl (bkS_nD2 a k))))
					((and (mm1-pair? %m6) (mm1-equal? (car %m6) 'atom) (mm1-pair? (cdr %m6))
							(mm1-pair? (cdr (cdr %m6))) (mm1-null? (cdr (cdr (cdr %m6)))))
						(let* ((n (car (cdr %m6))) (s (car (cdr (cdr %m6))))) (k n s)))
					(else (error "match: no arm matches" %m6)))))
		(define (bkS_nD2%m t k)
			(mm1-lazy
				(let ((%m7 t))
					(cond
						((and (mm1-pair? %m7) (mm1-equal? (car %m7) 'or) (mm1-pair? (cdr %m7))
								(mm1-pair? (cdr (cdr %m7))) (mm1-null? (cdr (cdr (cdr %m7)))))
							(let* ((a (car (cdr %m7))) (b (car (cdr (cdr %m7)))))
								(tac-bind (bkS_nD2%m a k) (lambda (%v9) (tac-bind (bkS_nD2%m b k) (lambda (%v10) (tac-return (list 'eord %v9 %v10))))))))
						((and (mm1-pair? %m7) (mm1-equal? (car %m7) 'ex) (mm1-pair? (cdr %m7))
								(mm1-pair? (cdr (cdr %m7))) (mm1-null? (cdr (cdr (cdr %m7)))))
							(let* ((x (car (cdr %m7))) (a (car (cdr (cdr %m7)))))
								(tac-bind (tac-bind (tac-bind (bkS_nD2%m a k) (lambda (%v11) (tac-return (list 'Lcom12 %v11)))) (lambda (%v12) (tac-return (list '!! 'eex x %v12)))) (lambda (%v13) (tac-return (list 'Lcom12 %v13))))))
						((and (mm1-pair? %m7) (mm1-equal? (car %m7) 'and) (mm1-pair? (cdr %m7))
								(mm1-null? (cdr (cdr %m7))))
							(let* ((a (car (cdr %m7))))
								(tac-bind (bkS_nD2%m a k) (lambda (%v14) (tac-return (list 'syl5 'anl %v14))))))
						((and (mm1-pair? %m7) (mm1-equal? (car %m7) 'atom) (mm1-pair? (cdr %m7))
								(mm1-pair? (cdr (cdr %m7))) (mm1-null? (cdr (cdr (cdr %m7)))))
							(let* ((n (car (cdr %m7))) (s (car (cdr (cdr %m7))))) (mm1-call k n s)))
						(else (mm1-error "match: no arm matches" %m7))))))
		(define (bkS_nClash p q)
			(bkS_nD1 (bkS_nTree p "")
				(lambda (n1 s1)
					(bkS_nD2 (bkS_nTree q "2")
						(lambda (n2 s2)
							(list 'bkS_nCl
								(list 'ir_pairNe1 (ir_numSet n1) s1 (ir_numSet n2) s2 (ir_numNe n1 n2))))))))
		(theorem F bkS_nC12 ((F1 F2 class) (P wff)) #"bkS_nK1 F1 -> bkS_nK2 F2 -> F1 = F2 -> P"
			(fresh (bkS_nClash 1 2)))
		(theorem F bkS_nC13 ((F1 F2 U class) (P wff)) #"bkS_nK1 F1 -> bkS_nK3 F2 U -> F1 = F2 -> P"
			(fresh (bkS_nClash 1 3)))
		(theorem F bkS_nC14 ((F1 F2 U class) (P wff)) #"bkS_nK1 F1 -> bkS_nK4 F2 U -> F1 = F2 -> P"
			(fresh (bkS_nClash 1 4)))
		(theorem F bkS_nC15 ((F1 F2 U class) (P wff)) #"bkS_nK1 F1 -> bkS_nK5 F2 U -> F1 = F2 -> P"
			(fresh (bkS_nClash 1 5)))
		(theorem F bkS_nC23 ((F1 F2 U class) (P wff)) #"bkS_nK2 F1 -> bkS_nK3 F2 U -> F1 = F2 -> P"
			(fresh (bkS_nClash 2 3)))
		(theorem F bkS_nC24 ((F1 F2 U class) (P wff)) #"bkS_nK2 F1 -> bkS_nK4 F2 U -> F1 = F2 -> P"
			(fresh (bkS_nClash 2 4)))
		(theorem F bkS_nC25 ((F1 F2 U class) (P wff)) #"bkS_nK2 F1 -> bkS_nK5 F2 U -> F1 = F2 -> P"
			(fresh (bkS_nClash 2 5)))
		(theorem F bkS_nC34 ((F1 F2 T U class) (P wff)) #"bkS_nK3 F1 T -> bkS_nK4 F2 U -> F1 = F2 -> P"
			(fresh (bkS_nClash 3 4)))
		(theorem F bkS_nC35 ((F1 F2 T U class) (P wff)) #"bkS_nK3 F1 T -> bkS_nK5 F2 U -> F1 = F2 -> P"
			(fresh (bkS_nClash 3 5)))
		(theorem F bkS_nC45 ((F1 F2 T U class) (P wff)) #"bkS_nK4 F1 T -> bkS_nK5 F2 U -> F1 = F2 -> P"
			(fresh (bkS_nClash 4 5)))
		# Same-kind payloads: `F1 = F2` with heads `pair tag X` gives the payloads equal
		(define bkS_nFF '(sylc ir_eqtr (Lsyl ir_eqcom (Lsyl anl anll)) (sylc ir_eqtr anr (Lsyl anl anlr))))
		(define (bkS_nPay tS pS) (list 'Lsyl 'anr (list 'Lsyl (list 'ir_pairInjC tS pS tS pS) bkS_nFF)))
		(theorem F bkS_nI3 ((F1 F2 T U class)) #"bkS_nK3 F1 T -> bkS_nK3 F2 U -> F1 = F2 -> T = U"
			(fresh
				`(!! eex v @ !! eex s @ Lcom12 @ !! eex v2 @ !! eex s2 @ Lcom12 @ exp @ exp @ mEqTrd
					(Lsyl anr anll) @ mEqTrd
					(sylc ir_pairEq (La1i mEqId) @ Lsyl (bi2i mSetEq) @ Lsyl anr @ Lsyl ir_pairInj
						,(bkS_nPay 'ir_n8IsSet '(ir_pairIsSet ir_setIsSet ir_setIsSet)))
					(opsSym @ Lsyl anr anlr))))
		(theorem F bkS_nI4 ((F1 F2 T U class)) #"bkS_nK4 F1 T -> bkS_nK4 F2 U -> F1 = F2 -> T = U"
			(fresh
				`(!! eex h @ !! eex e @ Lcom12 @ !! eex h2 @ !! eex e2 @ Lcom12 @ exp @ exp @ mEqTrd
					(Lsyl anr anll) @ mEqTrd
					(sylc ir_pairEq (La1i mEqId) @ sylc ir_pairEq (La1i mEqId) @ Lsyl (bi2i mSetEq) @ Lsyl anr
						@ Lsyl ir_pairInj ,(bkS_nPay 'ir_n10IsSet '(ir_pairIsSet ir_setIsSet ir_setIsSet)))
					(opsSym @ Lsyl anr anlr))))
		(theorem F bkS_nI5 ((F1 F2 T U class)) #"bkS_nK5 F1 T -> bkS_nK5 F2 U -> F1 = F2 -> T = U"
			(fresh
				`(!! eex e @ Lcom12 @ !! eex e2 @ Lcom12 @ exp @ exp @ mEqTrd (Lsyl anr anll) @ mEqTrd
					,(bkS_nPay 'ir_n7IsSet 'ir_setIsSet) (opsSym @ Lsyl anr anlr))))
		(theorem F bkS_nKind ((F T class) (bound l v s h e set))
			#"(E. l F = ir_fConst1 l /\ T = ir_tWord ir_w1) \/ (E. l F = ir_fConst64 l /\ T = ir_tWord ir_w64) \/ ((F = ir_fEq64 \/ F = ir_fLtU64) /\ T = ir_tWord ir_w1) \/ ((F = ir_fAdd64 \/ F = ir_fSub64) /\ T = ir_tWord ir_w64) \/ E. v E. s (F = ir_fAddr v s /\ T = ir_tCode s) \/ E. h E. e (F = ir_fTable h e /\ T = ir_tTable ir_w64 e) \/ E. e (F = ir_fGet e /\ T = e) -> ((((bkS_nK1 F /\ T = ir_tWord ir_w1) \/ (bkS_nK2 F /\ T = ir_tWord ir_w64)) \/ bkS_nK3 F T) \/ bkS_nK4 F T) \/ bkS_nK5 F T"
			(mm1-proof
				(let*
					((P1 '(Lsyl orl (Lsyl orl (Lsyl orl orl)))) (P2 '(Lsyl orl (Lsyl orl (Lsyl orl orr))))
						(P3 '(Lsyl orl (Lsyl orl orr))) (P4 '(Lsyl orl orr)))
					(fresh
						`(eori
							(eori
								(eori (eori (eori (eori (Lsyl ,P1 (iand (Lsyl orl anl) anr)) (Lsyl ,P2 (iand (Lsyl orl anl) anr))) (Lsyl ,P1 (iand (Lsyl orr anl) anr))) (Lsyl ,P2 (iand (Lsyl orr anl) anr))) ,P3)
								,P4) orr)))))
		(define (bkS_nAcc1 i) (if (<= i 2) '(Lsyl anl anll) 'anll))
		(define (bkS_nAcc2 j) (if (<= j 2) '(Lsyl anl anlr) 'anlr))
		(define (bkS_nCn i j) (string->symbol (string-append "bkS_nC" (mm1-string i) (mm1-string j))))
		(define (bkS_nLeaf i j)
			(if (= i j)
				(if (<= i 2) '(exp (exp (mEqTrd (Lsyl anr anll) (opsSym (Lsyl anr anlr)))))
					(list 'exp
						(list 'exp
							(list 'Lmpd 'anr
								(list 'Lmpd 'anlr (list 'Lsyl (string->symbol (string-append "bkS_nI" (mm1-string i))) 'anll))))))
				(if (< i j)
					(list 'exp
						(list 'exp
							(list 'Lmpd 'anr
								(list 'Lmpd (bkS_nAcc2 j) (list 'Lsyl (bkS_nCn i j) (bkS_nAcc1 i))))))
					(list 'exp
						(list 'exp
							(list 'Lmpd '(Lsyl ir_eqcom anr)
								(list 'Lmpd (bkS_nAcc1 i) (list 'Lsyl (bkS_nCn j i) (bkS_nAcc2 j)))))))))
		(define (bkS_nRow i)
			(list 'eord
				(list 'eord (list 'eord (list 'eord (bkS_nLeaf i 1) (bkS_nLeaf i 2)) (bkS_nLeaf i 3))
					(bkS_nLeaf i 4)) (bkS_nLeaf i 5)))
		(theorem F bkS_nBody ((F1 F2 T U class))
			#"((((bkS_nK1 F1 /\ T = ir_tWord ir_w1) \/ (bkS_nK2 F1 /\ T = ir_tWord ir_w64)) \/ bkS_nK3 F1 T) \/ bkS_nK4 F1 T) \/ bkS_nK5 F1 T -> ((((bkS_nK1 F2 /\ U = ir_tWord ir_w1) \/ (bkS_nK2 F2 /\ U = ir_tWord ir_w64)) \/ bkS_nK3 F2 U) \/ bkS_nK4 F2 U) \/ bkS_nK5 F2 U -> F1 = F2 -> T = U"
			(list 'eori
				(list 'eori (list 'eori (list 'eori (bkS_nRow 1) (bkS_nRow 2)) (bkS_nRow 3)) (bkS_nRow 4))
				(bkS_nRow 5)))
		(theorem F bkS_resTyFun ((X Y Y2 class)) #"bk_resTy X Y -> bk_resTy X Y2 -> Y = Y2"
			(fresh
				'(!! eex f @ !! eex a @ !! eex k @ Lcom12 @ !! eex f2 @ !! eex a2 @ !! eex k2 @ Lcom12 @ exp @
					bkS_Tsyl3 bkS_nBody (Lsyl bkS_nKind @ Lsyl anr anl) (Lsyl bkS_nKind @ Lsyl anr anr)
					(Lsyl (bi2i mSetEq) @ Lsyl eqcom @ Lsyl anl @ Lsyl anl @ Lsyl sem_injO @ sylc ir_eqtr3
						(Lsyl anl anl) (Lsyl anl anr)))))
		# Arithmetic for distinct type derivations
		# `(bkS_nApp th args)` discharges the curried antecedents of `th` by the deductions `args`, in order
		(define (bkS_nAppR acc args)
			(let ((%m14 args))
				(cond ((mm1-null? %m14) acc)
					((mm1-pair? %m14) (let* ((a (car %m14)) (r (cdr %m14))) (bkS_nAppR (list 'Lmpd a acc) r)))
					(else (error "match: no arm matches" %m14)))))
		(define (bkS_nApp th args) (bkS_nAppR (list 'La1i th) args))
		(theorem F bkS_nltNat ((A B class)) #"pNat A -> paLT A B -> pNat B"
			(fresh
				'(Lcom12 @ !! eex d @ Lcom12 @ exp @ mpbid (Lsyl bNatCong (Lsyl anr anr))
					(Lsyl bkS_TaddNat (Lsyl pSuccNat anl)))))
		(theorem F bkS_nwbNat ((M class) (m set)) #"word_below M m -> pNat M"
			'(sylc bkS_nltNat (word_belowNat Lid) anr))
		(theorem F bkS_nsopH ((L J M class) (bound i set))
			#"A. i (word_below M i -> pNat (x_at (bk_sopG L J) i))"
			'(!! ax_gen i @ mpbird (Lsyl bNatCong (Lsyl bkS_nsopAt (word_belowNat Lid))) (La1i bkS_nop1Nat)))
		(theorem F bkS_ntopH ((L J M T class) (bound i set))
			#"A. i (word_below T i -> pNat (x_at (bk_topG L J M) i))"
			'(!! ax_gen i @ mpbird (Lsyl bNatCong (Lsyl bkS_ntopAt (word_belowNat Lid))) (La1i bkS_nop1Nat)))
		(theorem F bkS_nzLt1 () #"paLT mz u1"
			'(mpbi (ordLtCongR wrW_s0) (bkS_NzLtS pZeroNat)))
		(theorem F bkS_nop1Pos ((X class)) #"bk_isOp X -> paLT mz (bk_op1 X)"
			'(mpbird (Lsyl ordLtCongR wr_iteT) (La1i bkS_nzLt1)))
		(theorem F bkS_ncan ((A B N class))
			#"pNat A -> pNat B -> pNat N -> pAdd (pAdd A N) u1 = pAdd (pAdd B N) u1 -> A = B"
			(let* ((nA (bkA 4 1)) (nB (bkA 4 2)) (nN (bkA 4 3)))
				(let* ((nAN (list 'sylc 'pAddNat nA nN)) (nBN (list 'sylc 'pAddNat nB nN)))
					(bkE 4
						`(wrLe_cancelD ,nA ,nB ,nN
							(mEqTrd (Daddcom ,nN ,nA)
								(mEqTrd (mpbid (sylc pPeano2 ,nAN ,nBN) (mEqTrd (opsSym (bkS_nadd1 ,nAN)) (mEqTrd ,(bkA 4 4) (bkS_nadd1 ,nBN)))) (Daddcom ,nB ,nN))))))))
		(theorem F bkS_nRP ((K S Z N E I class) (P wff))
			#"pNat K -> pNat S -> pNat Z -> pNat N -> pNat I -> pAdd (pAdd (pAdd (pAdd K S) Z) N) u1 = E -> pAdd E I = pAdd N K -> P"
			(let*
				((nK (bkA 7 1)) (nS (bkA 7 2)) (nZ (bkA 7 3)) (nN (bkA 7 4)) (nI (bkA 7 5)) (h6 (bkA 7 6))
					(h7 (bkA 7 7)))
				(let*
					((nW (list 'sylc 'pAddNat nS nZ)) (nNK (list 'sylc 'pAddNat nN nK))
						(nX (list 'sylc 'pAddNat (list 'sylc 'pAddNat nK nS) nZ)))
					(let* ((nW1 (list 'sylc 'pAddNat nW '(La1i bkS_su1Nat))))
						(let* ((nV (list 'sylc 'pAddNat nW1 nI)))
							(let*
								((eqE `(mEqTrd (Lsyl Taddeq1 (opsSym ,h6)) (mEqTrd (Lsyl Taddeq1 (mEqTrd (Lsyl Taddeq1 (mEqTrd (Daddcom ,nX ,nN) (mEqTrd (Taddeq2d (Daddass ,nK ,nS ,nZ)) (opsSym (Daddass ,nN ,nK ,nW))))) (Daddass ,nNK ,nW (La1i bkS_su1Nat)))) (Daddass ,nNK ,nW1 ,nI)))) (lt0 `(bkS_Tsyl3 wrW_ltAddR (La1i pZeroNat) ,nI (mpbird (Lsyl ordLtCongR (bkS_nadd1 ,nW)) (Lsyl bkS_NzLtS ,nW)))))
								(let* ((lt `(mpbid (Lsyl word_ltCongL (Dadd02 ,nNK)) (bkS_Tsyl3 wrW_ltAddL (La1i pZeroNat) ,nNK ,lt0)))) (bkE 7 `(sylc absurd (Lsyl ordIrrefl ,nNK) (mpbid (Lsyl ordLtCongR (mEqTrd (opsSym ,eqE) ,h7)) ,lt))))))))))
		(define bkS_nZZ '(mEqTrd (Taddeq2d (La1i bkS_sumZero)) (Dadd02 (La1i bkS_nk2Nat))))
		(define bkS_nW1 '(Lsyl anll anlr))
		(define bkS_nO1 '(Lsyl anlr anlr))
		(define bkS_nQ1 '(Lsyl anrl anlr))
		(define bkS_nR1 '(Lsyl anrr anlr))
		(define bkS_nW2 '(Lsyl anll anr))
		(define bkS_nO2 '(Lsyl anlr anr))
		(define bkS_nQ2 '(Lsyl anrl anr))
		(define bkS_nR2 '(Lsyl anrr anr))
		(define bkS_nEE
			(bkS_nApp 'bkS_ncan
				(list '(La1i bkS_enNat) '(La1i bkS_enNat) 'anll (list 'mEqTrd bkS_nQ1 (list 'opsSym bkS_nQ2)))))
		(define bkS_nS0 '(Dadd02 (La1i bkS_sumNat)))
		(theorem F bkS_nFSS ((L J M T N Y Y2 class) (m m2 set))
			#"pNat N -> ((word_below M m /\ bk_isOp (bk_node L J m mz)) /\ (pAdd (pAdd (bk_en L J m mz) N) u1 = bk_en L J M T /\ bk_resTy (bk_node L J m mz) Y)) -> ((word_below M m2 /\ bk_isOp (bk_node L J m2 mz)) /\ (pAdd (pAdd (bk_en L J m2 mz) N) u1 = bk_en L J M T /\ bk_resTy (bk_node L J m2 mz) Y2)) -> Y = Y2"
			(mm1-proof
				(let*
					((kk (list 'mEqTrd (list 'opsSym bkS_nZZ) (list 'mEqTrd bkS_nEE bkS_nZZ)))
						(nm1 (list 'word_belowNat bkS_nW1)) (nm2 (list 'word_belowNat bkS_nW2)))
					(let*
						((ss
								(bkS_nApp 'word_cancel (list '(La1i bkS_sumNat) '(La1i bkS_sumNat) '(La1i bkS_nkNat) kk)))
							(pos1
								(list 'mpbird (list 'Lsyl 'ordLtCongR (list 'Lsyl 'bkS_nsopAt nm1)) (list 'Lsyl 'bkS_nop1Pos bkS_nO1)))
							(pos2
								(list 'mpbird (list 'Lsyl 'ordLtCongR (list 'Lsyl 'bkS_nsopAt nm2)) (list 'Lsyl 'bkS_nop1Pos bkS_nO2))))
						(let*
							((mm (list 'Lsyl 'anl (bkS_nApp 'bkS_sumUniq (list (list 'Lsyl 'bkS_nwbNat bkS_nW1) '(La1i bkS_nsopH) nm1 (list 'Lsyl 'anr bkS_nW1) nm2 (list 'Lsyl 'anr bkS_nW2) '(La1i pZeroNat) pos1 '(La1i pZeroNat) pos2 (list 'mEqTrd bkS_nS0 (list 'mEqTrd ss (list 'opsSym bkS_nS0))))))))
							(fresh
								(bkE 3 `(sylc bkS_resTyFun ,bkS_nR1 (mpbird (Lsyl bkS_nresCong (Lsyl bkS_nCongM ,mm)) ,bkS_nR2)))))))))
		(theorem F bkS_nFGG ((L J M T N Y Y2 class) (t t2 set))
			#"pNat N -> ((word_below T t /\ bk_isOp (bk_node L J M t)) /\ (pAdd (pAdd (bk_en L J M t) N) u1 = bk_en L J M T /\ bk_resTy (bk_node L J M t) Y)) -> ((word_below T t2 /\ bk_isOp (bk_node L J M t2)) /\ (pAdd (pAdd (bk_en L J M t2) N) u1 = bk_en L J M T /\ bk_resTy (bk_node L J M t2) Y2)) -> Y = Y2"
			(mm1-proof
				(let* ((nm1 (list 'word_belowNat bkS_nW1)) (nm2 (list 'word_belowNat bkS_nW2)))
					(let*
						((ss
								(bkS_nApp 'word_cancel (list '(La1i bkS_sumNat) '(La1i bkS_sumNat) '(La1i bkS_nk2Nat) bkS_nEE)))
							(pos1
								(list 'mpbird (list 'Lsyl 'ordLtCongR (list 'Lsyl 'bkS_ntopAt nm1)) (list 'Lsyl 'bkS_nop1Pos bkS_nO1)))
							(pos2
								(list 'mpbird (list 'Lsyl 'ordLtCongR (list 'Lsyl 'bkS_ntopAt nm2)) (list 'Lsyl 'bkS_nop1Pos bkS_nO2))))
						(let*
							((mm (list 'Lsyl 'anl (bkS_nApp 'bkS_sumUniq (list (list 'Lsyl 'bkS_nwbNat bkS_nW1) '(La1i bkS_ntopH) nm1 (list 'Lsyl 'anr bkS_nW1) nm2 (list 'Lsyl 'anr bkS_nW2) '(La1i pZeroNat) pos1 '(La1i pZeroNat) pos2 (list 'mEqTrd bkS_nS0 (list 'mEqTrd ss (list 'opsSym bkS_nS0))))))))
							(fresh
								(bkE 3 `(sylc bkS_resTyFun ,bkS_nR1 (mpbird (Lsyl bkS_nresCong (Lsyl bkS_nCongT ,mm)) ,bkS_nR2)))))))))
		(theorem F bkS_nFSG ((L J M T N Y Y2 class) (m t set) (P wff))
			#"pNat N -> ((word_below M m /\ bk_isOp (bk_node L J m mz)) /\ (pAdd (pAdd (bk_en L J m mz) N) u1 = bk_en L J M T /\ bk_resTy (bk_node L J m mz) Y)) -> ((word_below T t /\ bk_isOp (bk_node L J M t)) /\ (pAdd (pAdd (bk_en L J M t) N) u1 = bk_en L J M T /\ bk_resTy (bk_node L J M t) Y2)) -> P"
			(mm1-proof
				(let* ((nm1 (list 'word_belowNat bkS_nW1)))
					(let*
						((sLt
								(list 'mpbid '(Lsyl word_ltCongL (Dadd02 (La1i bkS_sumNat))) (bkS_nApp 'bkS_sumLt (list (list 'Lsyl 'bkS_nwbNat bkS_nW1) '(La1i bkS_nsopH) nm1 (list 'Lsyl 'anr bkS_nW1) '(La1i pZeroNat) (list 'mpbird (list 'Lsyl 'ordLtCongR (list 'Lsyl 'bkS_nsopAt nm1)) (list 'Lsyl 'bkS_nop1Pos bkS_nO1)))))))
						(let*
							((lt2 `(bkS_Tsyl3 wrW_ltAddR (La1i bkS_nk2Nat) (La1i bkS_sumNat) (bkS_Tsyl3 wrW_ltAddL (La1i bkS_sumNat) (La1i bkS_nkNat) ,sLt))))
							(fresh
								(bkE 3 `(sylc absurd (Lsyl ordIrrefl (La1i bkS_enNat)) (mpbid (Lsyl word_ltCongL (mEqTrd (opsSym ,bkS_nZZ) ,bkS_nEE)) ,lt2)))))))))
		(define (bkS_nRPl ni eqA eqP)
			(bkS_nApp 'bkS_nRP (list '(La1i bkS_nkNat) '(La1i bkS_sumNat) '(La1i bkS_sumNat) 'anll ni eqA eqP)))
		(define (bkS_nTLeaf a b)
			(let ((%m15 (list a b)))
				(cond
					((and (mm1-pair? %m15) (mm1-equal? (car %m15) 'S) (mm1-pair? (cdr %m15))
							(mm1-equal? (car (cdr %m15)) 'S) (mm1-null? (cdr (cdr %m15))))
						'(bkS_Tsyl3 bkS_nFSS anll anlr anr))
					((and (mm1-pair? %m15) (mm1-equal? (car %m15) 'S) (mm1-pair? (cdr %m15))
							(mm1-equal? (car (cdr %m15)) 'G) (mm1-null? (cdr (cdr %m15))))
						'(bkS_Tsyl3 bkS_nFSG anll anlr anr))
					((and (mm1-pair? %m15) (mm1-equal? (car %m15) 'G) (mm1-pair? (cdr %m15))
							(mm1-equal? (car (cdr %m15)) 'S) (mm1-null? (cdr (cdr %m15))))
						'(bkS_Tsyl3 bkS_nFSG anll anr anlr))
					((and (mm1-pair? %m15) (mm1-equal? (car %m15) 'G) (mm1-pair? (cdr %m15))
							(mm1-equal? (car (cdr %m15)) 'G) (mm1-null? (cdr (cdr %m15))))
						'(bkS_Tsyl3 bkS_nFGG anll anlr anr))
					((and (mm1-pair? %m15) (mm1-equal? (car %m15) 'P) (mm1-pair? (cdr %m15))
							(mm1-equal? (car (cdr %m15)) 'P) (mm1-null? (cdr (cdr %m15))))
						(list 'sylc 'bkS_nthFun '(Lsyl anr anlr)
							(list 'mpbird
								(list 'Lsyl 'bkS_LnthCongJ (bkS_nApp 'word_cancel (list '(word_belowNat (Lsyl anll anlr)) '(word_belowNat (Lsyl anll anr)) '(La1i bkS_enNat) '(mEqTrd (Lsyl anlr anlr) (opsSym (Lsyl anlr anr))))))
								'(Lsyl anr anr))))
					((and (mm1-pair? %m15) (mm1-equal? (car %m15) 'P) (mm1-pair? (cdr %m15))
							(mm1-null? (cdr (cdr %m15))))
						(bkS_nRPl '(word_belowNat (Lsyl anll anlr)) '(Lsyl anrl anr) '(Lsyl anlr anlr)))
					((and (mm1-pair? %m15) (mm1-pair? (cdr %m15)) (mm1-equal? (car (cdr %m15)) 'P)
							(mm1-null? (cdr (cdr %m15))))
						(bkS_nRPl '(word_belowNat (Lsyl anll anr)) '(Lsyl anrl anlr) '(Lsyl anlr anr)))
					(else (error "match: no arm matches" %m15)))))
		(define (bkS_nTv a s)
			(string->symbol
				(string-append
					(let ((%m16 a))
						(cond ((mm1-equal? %m16 'S) "m") ((mm1-equal? %m16 'G) "t") ((mm1-equal? %m16 'P) "i")
							(else (error "match: no arm matches" %m16)))) s)))
		(define-values (bkS_nTRow bkS_nTCol)
			(letrec
				((bkS_nTRow
						(lambda (a)
							(list 'Lcom12
								(list '!! 'eex (bkS_nTv a "") (list 'Lcom12 (list 'exp (list 'eord (list 'eord (bkS_nTCol a 'S) (bkS_nTCol a 'G)) (bkS_nTCol a 'P))))))))
					(bkS_nTCol
						(lambda (a b)
							(list 'Lcom12
								(list '!! 'eex (bkS_nTv b "2") (list 'Lcom12 (list 'exp (bkS_nTLeaf a b))))))))
				(values bkS_nTRow bkS_nTCol)))
		(theorem F bkS_tyFun ((L J M T N Y Y2 class))
			#"pNat N -> bk_ty L J M T N Y -> bk_ty L J M T N Y2 -> Y = Y2"
			(fresh (list 'eord (list 'eord (bkS_nTRow 'S) (bkS_nTRow 'G)) (bkS_nTRow 'P))))
		(theorem F bkS_nSpW
			((G wff) (L J M M2 T T2 N N2 Y class) (bound m set) (hb #"G -> word_below M m -> word_below M2 m")
				(he
					#"G -> pAdd (pAdd (bk_en L J m mz) N) u1 = bk_en L J M T -> pAdd (pAdd (bk_en L J m mz) N2) u1 = bk_en L J M2 T2"))
			#"G -> E. m ((word_below M m /\ bk_isOp (bk_node L J m mz)) /\ (pAdd (pAdd (bk_en L J m mz) N) u1 = bk_en L J M T /\ bk_resTy (bk_node L J m mz) Y)) -> E. m ((word_below M2 m /\ bk_isOp (bk_node L J m mz)) /\ (pAdd (pAdd (bk_en L J m mz) N2) u1 = bk_en L J M2 T2 /\ bk_resTy (bk_node L J m mz) Y))"
			'(!! eximd m @ exp @ iand (iand (sylc hb anl (Lsyl anll anr)) (Lsyl anlr anr))
				(iand (sylc he anl (Lsyl anrl anr)) (Lsyl anrr anr))))
		(theorem F bkS_nGrW
			((G wff) (L J M T T2 N N2 Y class) (bound t set) (hb #"G -> word_below T t -> word_below T2 t")
				(he
					#"G -> pAdd (pAdd (bk_en L J M t) N) u1 = bk_en L J M T -> pAdd (pAdd (bk_en L J M t) N2) u1 = bk_en L J M T2"))
			#"G -> E. t ((word_below T t /\ bk_isOp (bk_node L J M t)) /\ (pAdd (pAdd (bk_en L J M t) N) u1 = bk_en L J M T /\ bk_resTy (bk_node L J M t) Y)) -> E. t ((word_below T2 t /\ bk_isOp (bk_node L J M t)) /\ (pAdd (pAdd (bk_en L J M t) N2) u1 = bk_en L J M T2 /\ bk_resTy (bk_node L J M t) Y))"
			'(!! eximd t @ exp @ iand (iand (sylc hb anl (Lsyl anll anr)) (Lsyl anlr anr))
				(iand (sylc he anl (Lsyl anrl anr)) (Lsyl anrr anr))))
		(theorem F bkS_nPaW
			((G wff) (L J E E2 N N2 Y class) (bound i set)
				(he
					#"G -> word_below (bk_k L J) i -> pAdd E i = pAdd N (bk_k L J) -> pAdd E2 i = pAdd N2 (bk_k L J)"))
			#"G -> E. i ((word_below (bk_k L J) i /\ pAdd E i = pAdd N (bk_k L J)) /\ bk_nth (bk_sig L J) i Y) -> E. i ((word_below (bk_k L J) i /\ pAdd E2 i = pAdd N2 (bk_k L J)) /\ bk_nth (bk_sig L J) i Y)"
			'(!! eximd i @ exp @ iand
				(iand (Lsyl anll anr) (Lmpd (Lsyl anlr anr) @ sylc he anl (Lsyl anll anr))) (Lsyl anr anr)))
		(theorem F bkS_nGr0 ((bound t set) (A B (wff t)) (P wff)) #"E. t ((word_below mz t /\ A) /\ B) -> P"
			'(!! eex t @ sylc absurd (Lsyl ordZeroLeast (word_belowNat anll)) (Lsyl anr anll)))
		(theorem F bkS_nOr3
			((G A B C A2 B2 C2 wff) (h1 #"G -> A -> A2") (h2 #"G -> B -> B2") (h3 #"G -> C -> C2"))
			#"G -> (A \/ B) \/ C -> (A2 \/ B2) \/ C2"
			'(eord (eord (syl6 (Lsyl orl orl) h1) (syl6 (Lsyl orl orr) h2)) (syl6 orr h3)))
		(theorem F bkS_nwbS ((G wff) (M class) (m set) (h #"G -> pNat M"))
			#"G -> word_below M m -> word_below (ms M) m"
			'(exp @ iand (Lsyl anl anr)
				(bkS_Tsyl3 ordTrans (word_belowNat anr) (Lsyl anr anr) (Lsyl ordLtSuccSelf (anwl h)))))
		# `N + 1` against an environment one larger (`ee`: new size = old size + 1), and an unchanged size
		(define (bkS_nHeS nN ee)
			`(exp (mEqTrd (bkS_Tsyl3 bkS_sarS (La1i bkS_enNat) (anwl ,nN) anr) (opsSym (anwl ,ee)))))
		(define (bkS_nHpS nN ee)
			`(exp
				(exp
					(mEqTrd (Lsyl Taddeq1 (anwll ,ee))
						(mEqTrd (DaddS1 (La1i bkS_enNat) (word_belowNat anlr))
							(mEqTrd (Tsuceqd anr) (opsSym (DaddS1 (anwll ,nN) (La1i bkS_nkNat)))))))))
		(define (bkS_nHeK ee) `(exp (mEqTrd anr (opsSym (anwl ,ee)))))
		(define (bkS_nHpK ee) `(exp (exp (mEqTrd (Lsyl Taddeq1 (anwll ,ee)) anr))))
		(theorem F bkS_tyOpS ((L J M N Y class))
			#"pNat M -> bk_isOp (bk_node L J M mz) -> pNat N -> bk_ty L J M mz N Y -> bk_ty L J (ms M) mz (ms N) Y"
			(mm1-proof
				(let* ((ee (list 'sylc 'bkS_enOpS (bkA 4 1) (bkA 4 2))) (nN (bkA 4 3)))
					(fresh
						(bkE 4
							`(Lmpd ,(bkA 4 4)
								(bkS_nOr3 (bkS_nSpW (bkS_nwbS ,(bkA 4 1)) ,(bkS_nHeS nN ee)) (La1i bkS_nGr0) (bkS_nPaW ,(bkS_nHpS nN ee)))))))))
		(theorem F bkS_tyOpT ((L J M T N Y class))
			#"pNat M -> pNat T -> bk_isOp (bk_node L J M T) -> pNat N -> bk_ty L J M T N Y -> bk_ty L J M (ms T) (ms N) Y"
			(mm1-proof
				(let* ((ee (list 'bkS_Tsyl3 'bkS_enOpT (bkA 5 1) (bkA 5 2) (bkA 5 3))) (nN (bkA 5 4)))
					(fresh
						(bkE 5
							`(Lmpd ,(bkA 5 5)
								(bkS_nOr3 (bkS_nSpW (La1i Lid) ,(bkS_nHeS nN ee)) (bkS_nGrW (bkS_nwbS ,(bkA 5 2)) ,(bkS_nHeS nN ee)) (bkS_nPaW ,(bkS_nHpS nN ee)))))))))
		(theorem F bkS_tyKeepS ((L J M N Y class))
			#"pNat M -> ~ bk_isOp (bk_node L J M mz) -> pNat N -> bk_ty L J M mz N Y -> bk_ty L J (ms M) mz N Y"
			(mm1-proof
				(let* ((ee (list 'sylc 'bkS_enKeepS (bkA 4 1) (bkA 4 2))))
					(fresh
						(bkE 4
							`(Lmpd ,(bkA 4 4)
								(bkS_nOr3 (bkS_nSpW (bkS_nwbS ,(bkA 4 1)) ,(bkS_nHeK ee)) (La1i bkS_nGr0) (bkS_nPaW ,(bkS_nHpK ee)))))))))
		(theorem F bkS_tyKeepT ((L J M T N Y class))
			#"pNat M -> pNat T -> ~ bk_isOp (bk_node L J M T) -> pNat N -> bk_ty L J M T N Y -> bk_ty L J M (ms T) N Y"
			(mm1-proof
				(let* ((ee (list 'bkS_Tsyl3 'bkS_enKeepT (bkA 5 1) (bkA 5 2) (bkA 5 3))))
					(fresh
						(bkE 5
							`(Lmpd ,(bkA 5 5)
								(bkS_nOr3 (bkS_nSpW (La1i Lid) ,(bkS_nHeK ee)) (bkS_nGrW (bkS_nwbS ,(bkA 5 2)) ,(bkS_nHeK ee)) (bkS_nPaW ,(bkS_nHpK ee)))))))))
		(theorem F bkS_tyResS ((L J M Y class))
			#"pNat M -> bk_resTy (bk_node L J M mz) Y -> bk_ty L J (ms M) mz mz Y"
			(mm1-proof
				(let* ((ne '(Lsyl bkS_nCongM anrr)))
					(fresh
						`(exp
							(!! opsUseNat m anl
								(Lsyl (Lsyl orl orl) (Lsyl (!! iex m) (iand (iand (iand anrl (mpbird (Lsyl word_ltCongL anrr) (Lsyl ordLtSuccSelf anll))) (mpbird (Lsyl bkS_nisOpCong ,ne) (Lsyl bkS_nresOp anlr))) (iand (mEqTrd (Lsyl Taddeq1 (mEqTrd (Dadd02 (La1i bkS_enNat)) (bkS_nenCongM anrr))) (mEqTrd (bkS_nadd1 (La1i bkS_enNat)) (opsSym (sylc bkS_enOpS anll (Lsyl bkS_nresOp anlr))))) (mpbird (Lsyl bkS_nresCong ,ne) anlr)))))))))))
		(theorem F bkS_tyResT ((L J M T Y class))
			#"pNat M -> pNat T -> bk_resTy (bk_node L J M T) Y -> bk_ty L J M (ms T) mz Y"
			(mm1-proof
				(let* ((ne '(Lsyl bkS_nCongT anrr)) (pM '(Lsyl anl anll)) (pT '(Lsyl anr anll)))
					(fresh
						`(exp
							(exp
								(!! opsUseNat t (Lsyl anr anl) (Lsyl (Lsyl orl orr) (Lsyl (!! iex t) (iand (iand (iand anrl (mpbird (Lsyl word_ltCongL anrr) (Lsyl ordLtSuccSelf ,pT))) (mpbird (Lsyl bkS_nisOpCong ,ne) (Lsyl bkS_nresOp anlr))) (iand (mEqTrd (Lsyl Taddeq1 (mEqTrd (Dadd02 (La1i bkS_enNat)) (bkS_nenCongT anrr))) (mEqTrd (bkS_nadd1 (La1i bkS_enNat)) (opsSym (bkS_Tsyl3 bkS_enOpT ,pM ,pT (Lsyl bkS_nresOp anlr))))) (mpbird (Lsyl bkS_nresCong ,ne) anlr))))))))))))
		(theorem F bkS_tyParam ((L J I Y class))
			#"pNat I -> paLT I (bk_k L J) -> bk_nth (bk_sig L J) I Y -> bk_ty L J mz mz I Y"
			(mm1-proof
				(let*
					((g1 (list 'Lsyl (bkA 3 1) 'anl)) (g2 (list 'Lsyl (bkA 3 2) 'anl))
						(g3 (list 'Lsyl (bkA 3 3) 'anl)))
					(fresh
						(bkE 3
							`(!! opsUseNat i ,(bkA 3 1)
								(Lsyl orr (Lsyl (!! iex i) (iand (iand (iand anrl (mpbird (Lsyl word_ltCongL anrr) ,g2)) (mEqTrd (La1i (Taddeq1 bkS_enStart)) (mEqTrd (Daddcom (La1i bkS_nkNat) (mpbird (Lsyl bNatCong anrr) ,g1)) (Lsyl Taddeq1 anrr)))) (mpbird (Lsyl bkS_LnthCongJ anrr) ,g3))))))))))))
