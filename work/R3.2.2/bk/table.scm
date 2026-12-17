# Transpiled once from R3.2.2/bk/table.mm1 at eb542aff0297; this is the source
(define-library (R3.2.2 bk table)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.2 bk src) F) R3.2.2/bk/src:)
		(only (R0.2b library logic) foldl)
		(only (R3.2.2 stage R2.3.2b yair irSem) sem-S2 sem-S3 sem-nS sem-numne))
	(export F bkA bkE bkZ-JS bkZ-BS bkZ-nn bkZ-tne bkZ-c bkC-H bkC-O bkC-cat bkI-nat bkI-s bkI-lt bkI-ne bkI-qne bkOr bkOri bkL bkI-not2 bkI-not3 bkI-opT bkI-opT%m bkI-opQ bkI-opTag bkI-opPair bkJ-T bkJ-T%m bkJ-nt bkJ-nr bkJ-lt bkJ-con bkI-bO bkI-bLt bkI-bQJ bkI-bPair bkI-ex bkI-vE bkI-vF bkI-EQ bkI-c bkI-same bkV-rex bkV-modrm bkV-one bkV-two bkV-four)
	(begin
		(define F (unit "R3.2.2/bk/table"))
		(import-unit F R3.2.2/bk/src:F)
		# Folds run over naturals; `pAdd` with a non-natural right side is empty
		(def F local bkT_finC ((dummy a b set)) class #"relationClass a b (finiteNat a)")
		(theorem F bkT_finAt ((n v set)) #"iterEdge n v bkT_finC <-> finiteNat n"
			'(!! relationAt a b @ exp @ Lsyl bFin anl))
		(theorem F bkT_finStable ((z set) (R class)) #"foldStable z R bkT_finC"
			'(iani (!! ax_gen e (Lsyl (bi2i bkT_finAt) finiteZero))
				(!! ax_gen n @ !! ax_gen m @ !! ax_gen v @ !! ax_gen w @ exp @ a1d @ Lsyl (bi2i bkT_finAt)
					@ sylc finiteStep (Lsyl (bi1i bkT_finAt) anl) anr)))
		(theorem F bkT_foldFin ((z set) (R class) (n v set)) #"foldVal z R n v -> finiteNat n"
			'(Lsyl (bi1i bkT_finAt) (foldInduction bkT_finStable)))
		(theorem F bkT_addZ ((A B class)) #"~ pNat B -> pAdd A B = mz"
			'(!! iald i @ binthd
				(ax_mp
					(Lsyl
						(!! eex a @ !! eex b @ !! eex c @ mpbid (Lsyl bNatCong (Lsyl anr anll))
							(Lsyl bNatCv (Lsyl bkT_foldFin anlr))) (bi1i (!! opsBit a b c))) con3)
				(La1i (mtbir mEmptyBit (notnot1 tru)))))
		(theorem F bkT_addNat ((A B class)) #"pNat A -> pNat (pAdd A B)"
			'(casesd pAddNat (La1i (mpbird (Lsyl bNatCong bkT_addZ) (La1i bNatZero)))))
		# Prefix sums: the fold state `<j, o>` steps to `<j + 1, o + F j>`
		(def F local bkS_link ((F class) (u w set) (dummy j m o p set)) wff
			#"E. j E. o E. m E. p ((zOp j o u /\ zOp m p w) /\ (zSucc j m /\ p = pAdd o (x_at F j)))")
		(theorem F bkS_edge ((F class) (u w set)) #"iterEdge u w (bk_sumStep F) <-> bkS_link F u w"
			'(!! relationAt s t @ exp @ !! exeqd j @ !! exeqd o @ !! exeqd m @ !! exeqd p @ aneq1d @ aneqd
				(Lsyl opOut anl) (Lsyl opOut anr)))
		(theorem F bkS_edgeIn ((F class) (v w set) (bound a o b p set))
			#"((zOp a o v /\ zOp b p w) /\ (zSucc a b /\ p = pAdd o (x_at F a))) -> iterEdge v w (bk_sumStep F)"
			'(sylibr bkS_edge @ Lsyl (!! iex a) @ Lsyl (!! iex o) @ Lsyl (!! iex b) (!! iex p)))
		(theorem F bkS_funCore ((F class) (x u v j o m p j2 o2 m2 p2 set))
			#"((zOp j o x /\ zOp m p u) /\ (zSucc j m /\ p = pAdd o (x_at F j))) -> ((zOp j2 o2 x /\ zOp m2 p2 v) /\ (zSucc j2 m2 /\ p2 = pAdd o2 (x_at F j2))) -> u =s v"
			(let* ((ji '(sylc opInject (anwl anll) (anwr anll))))
				`(exp
					(sylc opUnique (anwl anlr)
						(mpbird
							(bitrd
								(Lsyl fOpL (sylc zSuccUnique (anwl anrl) (mpbird (Lsyl suL (anld ,ji)) (anwr anrl))))
								(Lsyl fOpR (opsSame (anwl anrr) (anwr anrr) (sylc pAddEq (Lsyl (bi2i mSetEq) (anrd ,ji)) (Lsyl x_atCong (Lsyl (bi2i mSetEq) (anld ,ji)))))))
							(anwr anlr))))))
		(theorem F bkS_fun ((F class)) #"rightUnique (bk_sumStep F)"
			'(!! ax_gen x @ !! ax_gen u @ !! ax_gen v @ syl5 (bi1i bkS_edge) @ Lsyl
				(!! eex j @ !! eex o @ !! eex m @ !! eex p @ Lcom12 @ !! eex j2 @ !! eex o2 @ !! eex m2 @
					!! eex p2 @ Lcom12 bkS_funCore) (bi1i bkS_edge)))
		(theorem F bkS_foldZ ((a b set) (R class) (n v set))
			#"a =s b -> (foldVal a R n v <-> foldVal b R n v)"
			(with-dummies (aux1 aux2 aux3 aux4)
				'(!! exeqd C @ aneq2d @ !! aleqd I @ imeq1d @ aneq1d @ !! aleqd e @ imeq2d @ imeqd cellR cellR)))
		(theorem F bkS_val ((F K class) (bound z e n v o set))
			#"((zEmpty e /\ zOp e e z) /\ (finiteNat n /\ n = K)) /\ ((finiteNat o /\ foldVal z (bk_sumStep F) n v) /\ zOp n o v) -> bk_sum F K = o"
			(mm1-proof
				(let*
					((ee '(sylc zEmptyUnique (anwr (Lsyl anl anll)) (anwl (Lsyl anl anll))))
						(zz
							`(sylc opUnique
								(mpbid (bitrd (Lsyl fOpL ,ee) (Lsyl fOpR ,ee)) (anwr (Lsyl anr anll)))
								(anwl (Lsyl anr anll))))
						(nn '(opsSame (anwr (Lsyl anl anlr)) (anwl (Lsyl anr anlr)) (La1i mEqId)))
						(fv `(mpbid (bitrd (Lsyl bkS_foldZ ,zz) (Lsyl foldL ,nn)) (anwr (Lsyl anr anlr))))
						(vv
							`(Lmpd (anwl (Lsyl anlr anr))
								(Lmpd ,fv (Lsyl (foldFunction bkS_fun) (anwl (Lsyl anl anlr))))))
						(on `(mpbid (bitrd (Lsyl fOpL ,nn) (Lsyl opOut ,vv)) (anwr (Lsyl anl anr))))
						(oo `(anrd (sylc opInject ,on (anwl (Lsyl anr anr))))))
					(refine
						`(!! iald i
							(syl6bbr mMember
								(ibid (syl5 (bi1i (!! mBeta x (!! exeqd z2 (!! exeqd e2 (!! exeqd n2 (!! exeqd v2 (!! exeqd o2 (aneq2d (aneq2d elemEq))))))))) (Lcom12 (!! eex z2 (!! eex e2 (!! eex n2 (!! eex v2 (!! eex o2 (Lcom12 (exp (mpbid (Lsyl memREq ,oo) (anwr (Lsyl anr anr)))))))))))) (syl6 (bi2i (!! mBeta x (!! exeqd z (!! exeqd e (!! exeqd n (!! exeqd v (!! exeqd o (aneq2d (aneq2d elemEq))))))))) (exp (Lsyl (!! iex z) (Lsyl (!! iex e) (Lsyl (!! iex n) (Lsyl (!! iex v) (Lsyl (!! iex o) (iand (iand (anwl anll) (iand (anwl (Lsyl anr anlr)) (anwl (Lsyl anlr anr)))) (iand (anwl (Lsyl anr anr)) anr))))))))))))))))
		(def F local bkS_reach ((z set) (F class) (n set) (dummy o v set)) wff
			#"E. v E. o ((finiteNat o /\ foldVal z (bk_sumStep F) n v) /\ zOp n o v)")
		(def F local bkS_reachC ((z set) (F class) (dummy n set)) class #"{n | bkS_reach z F n}")
		(theorem F bkS_reachAt ((z set) (F class) (n set)) #"n ec. bkS_reachC z F <-> bkS_reach z F n"
			'(!! mBeta x @ !! exeqd v @ !! exeqd o @ aneqd (aneq2d foldL) fOpL))
		(theorem F bkS_reachBase ((F class) (z e set) (bound a set))
			#"(zOp e e z /\ zEmpty e) /\ zEmpty a -> bkS_reach z F a"
			(mm1-proof
				(let* ((ze '(anwr (anwr anlr))) (za '(anwr (anwr anr))))
					(refine
						`(!! put v
							(exp
								(!! put o (exp (iand (iand (Lsyl finiteZero (mpbird (Lsyl emptyEq anl) ,ze)) (mpbird (Lsyl foldR anrl) (Lsyl foldZero ,za))) (mpbird (bitrd (Lsyl fOpL (sylc zEmptyUnique ,za ,ze)) (bitrd (Lsyl fOpR anl) (Lsyl opOut anrl))) (anwr (anwr anll))))))))))))
		(def F local bkS_after ((z set) (F class) (m o n set) (dummy p w set)) wff
			#"E. w E. p (((finiteNat p /\ foldVal z (bk_sumStep F) m w) /\ zOp m p w) /\ p = pAdd o (x_at F n))")
		(theorem F bkS_next ((F class) (z set) (bound n m v o set))
			#"zSucc n m -> ((finiteNat o /\ foldVal z (bk_sumStep F) n v) /\ zOp n o v) -> bkS_after z F m o n"
			'(exp @ !! opsUseNat p (Lsyl bkT_addNat (Lsyl bNatCv @ anwr anll)) @ !! opsUse w
				(La1i (! orderedPairExists m p w)) @ Lsyl (!! iex w) @ Lsyl (!! iex p) @ iand
				(iand
					(iand (anwl anrl)
						(Lmpd
							(Lsyl bkS_edgeIn @ iand (iand (anwll @ anwr anr) anr) (iand (anwll anl) (anwl anrr)))
							@ Lmpd (anwll anl) (Lsyl foldSucc @ anwll @ anwr anlr))) anr) (anwl anrr)))
		(theorem F bkS_reachStep ((F class) (z set) (bound a b set))
			#"zSucc a b -> bkS_reach z F a -> bkS_reach z F b"
			'(Lcom12 @ !! eex v @ !! eex o @ Lcom12 @ syl6 (!! eximi w @ !! eximi p anl) bkS_next))
		(theorem F bkS_ind ((F class) (z e set)) #"(zOp e e z /\ zEmpty e) -> zIndC (bkS_reachC z F)"
			'(iand (!! iald c @ exp @ Lsyl (bi2i bkS_reachAt) bkS_reachBase)
				(La1i @ !! ax_gen a @ !! ax_gen b @ Lcom12 @ syl6 (bi2i bkS_reachAt) @ syl5
					(bi1i bkS_reachAt) bkS_reachStep)))
		(theorem F bkS_exist ((F class) (z e set) (bound n set))
			#"(zOp e e z /\ zEmpty e) -> finiteNat n -> bkS_reach z F n"
			'(syl6 (bi1i bkS_reachAt) @ Lsyl finiteInduction bkS_ind))
		(theorem F bkS_cong ((F K L class)) #"K = L -> bk_sum F K = bk_sum F L"
			'(!! mAbsCond x @ !! exeqd z @ !! exeqd e @ !! exeqd n @ !! exeqd v @ !! exeqd o @ aneq1d @
				aneq2d @ aneq1d @ Teqeqd (La1i mEqId) Lid))
		(theorem F bkS_useTwo
			((bound x y set) (G Q wff) (P (wff x y)) (n #"G -> E. x E. y P") (h #"G /\ P -> Q"))
			#"G -> Q"
			'(Lmpd n @ !! opsElim x @ !! opsElim y @ exp h))
		(theorem F bkS_succCore ((F K class) (bound z e n m v o w p set))
			#"(((zEmpty e /\ zOp e e z) /\ (finiteNat n /\ n = K)) /\ ((finiteNat o /\ foldVal z (bk_sumStep F) n v) /\ zOp n o v)) /\ (zSucc n m /\ (((finiteNat p /\ foldVal z (bk_sumStep F) m w) /\ zOp m p w) /\ p = pAdd o (x_at F n))) -> bk_sum F (ms K) = pAdd (bk_sum F K) (x_at F K)"
			'(mEqTrd
				(Lsyl bkS_val @ iand
					(iand (Lsyl anll anl)
						(iand (sylc finiteStep (Lsyl anl @ Lsyl anlr anl) (anwr anl))
							(opsSucTag (anwr anl) (Lsyl anr @ Lsyl anlr anl)))) (anwr @ Lsyl anl anr)) @
				mEqTrd (anwr anrr) @ sylc pAddEq (opsSym @ Lsyl bkS_val anl)
				(Lsyl x_atCong @ Lsyl anr @ Lsyl anlr anl)))
		(theorem F pub bk_sumZero ((F class)) #"bk_sum F mz = mz"
			(mm1-proof
				(let*
					((vz '(mpbid (Lsyl foldZeroEq anlr) (Lsyl anlr anr)))
						(oe `(anrd (sylc opInject (mpbid (Lsyl opOut ,vz) (Lsyl anr anr)) anllr))))
					(refine
						`(!! eex e
							(!! opsUse z (La1i (! orderedPairExists e e z))
								(!! opsUseZero n (!! bkS_useTwo v o (sylc bkS_exist (iand anlr anll) (Lsyl finiteZero anr)) (mEqTrd (Lsyl bkS_val (iand (iand (iand an3l anllr) (iand (Lsyl finiteZero anlr) (Lsyl mZeroBridge anlr))) anr)) (Lsyl mZeroBridge (mpbird (Lsyl emptyEq ,oe) an3l))))))
							emptySet)))))
		(theorem F pub bk_sumSucc ((F N class)) #"pNat N -> bk_sum F (ms N) = pAdd (bk_sum F N) (x_at F N)"
			'(!! opsUseNat n Lid @ !! opsUseZero e @ !! opsUse z (La1i (! orderedPairExists e e z)) @ !!
				bkS_useTwo v o (sylc bkS_exist (iand anr anlr) (anwll anrl)) @ ! opsUseSucc n m _ _ @ !!
				bkS_useTwo w p (sylc bkS_next anr anlr) @ Lsyl bkS_succCore @ iand
				(iand (iand (iand an4lr an3lr) an5lr) anllr) (iand anlr anr)))
		(theorem F bkS_nat ((F K class)) #"pNat K -> pNat (bk_sum F K)"
			'(!! opsUseNat n Lid @ !! opsUseZero e @ !! opsUse z (La1i (! orderedPairExists e e z)) @ !!
				bkS_useTwo v o (sylc bkS_exist (iand anr anlr) (anwll anrl)) @ !! opsNatI o
				(Lsyl anll anr) (opsSym @ Lsyl bkS_val @ iand (iand (iand anllr anlr) an3lr) anr)))
		(theorem F pub bk_sumNat ((F N class) (bound i set))
			#"pNat N -> A. i (word_below N i -> pNat (x_at F i)) -> pNat (bk_sum F N)"
			'(a1d bkS_nat))
		# Order helpers
		# Accessor of hypothesis `i` of a left-nested conjunction of `n` hypotheses, and `n - 1` currying steps
		(define (bkA n i) (if (= n 1) 'Lid (if (= i n) 'anr (list 'anwl (bkA (- n 1) i)))))
		(define (bkE n pf) (if (<= n 1) pf (list 'exp (bkE (- n 1) pf))))
		(theorem F bkT_syl3
			((a b c d e wff) (h #"b -> c -> d -> e") (h1 #"a -> b") (h2 #"a -> c") (h3 #"a -> d"))
			#"a -> e"
			'(Lmpd h3 (sylc h h1 h2)))
		(theorem F bkT_fin ((y set)) #"pNat y -> finiteNat y"
			'(!! eex n @ mpbid (Lsyl bFin (Lsyl (bi1i mSetEq) anr)) anl))
		(theorem F bkT_ltSucc ((A Q class)) #"pNat A -> pNat Q -> (paLT A (ms Q) <-> paLT A Q \/ A = Q)"
			'(exp @ ibid
				(exp @ Lmpd (sylc ordSuccBound anll anr) @ eord
					(exp @ orrd @ mpbid (sylc pPeano2 an3l anllr) anr)
					(exp @ orld @ ordSuccDown an3l anllr anr))
				(eord (exp @ word_cmpLtStep anll anr)
					(exp @ mpbird (Lsyl word_ltCongL anr) (Lsyl ordLtSuccSelf anlr)))))
		(theorem F bkT_zeroLe ((B class)) #"pNat B -> mz = B \/ paLT mz B"
			'(casesd (exp @ orld @ Lsyl Teqcom anr) (exp @ orrd @ sylc ordNonzero anl anr)))
		(def F local bkT_tr ((A B class)) wff #"(A = B \/ paLT A B) \/ paLT B A")
		(theorem F bkT_trCong ((A C B class)) #"A = C -> (bkT_tr A B <-> bkT_tr C B)"
			'(oreqd (oreqd Teqeq1 word_ltCongL) ordLtCongR))
		(theorem F bkT_tri ((A B class)) #"pNat B -> pNat A -> (A = B \/ paLT A B) \/ paLT B A"
			'(!! interpIndD x y bkT_trCong bkT_trCong bkT_trCong bkT_trCong (Lsyl orl bkT_zeroLe)
				(eord
					(eord (exp @ orrd @ mpbid (Lsyl word_ltCongL anr) (Lsyl ordLtSuccSelf anlr))
						(exp @ Lsyl orl @ sylc ordSuccBound anlr anr))
					(exp @ orrd @ Lmpd (Lsyl ordLtSuccSelf anlr) @ Lmpd anr @ Lsyl ordTrans anll))))
		(theorem F bkS_hypAt ((F N class) (y set) (bound i set))
			#"A. i (word_below N i -> pNat (x_at F i)) -> word_below N y -> pNat (x_at F y)"
			'(!! get i @ bi1d @ imeqd xBelowIdx (Lsyl bNatCong (Lsyl x_atCong (bi2i mSetEq)))))
		(theorem F bkS_hypLt ((F N J class) (bound i set))
			#"A. i (word_below N i -> pNat (x_at F i)) -> paLT J N -> A. i (word_below J i -> pNat (x_at F i))"
			'(exp @ sylc
				(al2imi @ exp @ exp @ Lmpd
					(iand (Lsyl anl anr) (bkT_syl3 ordTrans (Lsyl bNatCv (Lsyl anl anr)) (Lsyl anr anr) anlr))
					anll) anl (Lsyl ial anr)))
		(def F local bkS_ltP ((F I A X class) (dummy i set)) wff
			#"A. i (word_below X i -> pNat (x_at F i)) -> paLT I X -> paLT (pAdd (bk_sum F I) A) (bk_sum F X)")
		(theorem F bkS_ltCong ((F I A X Y class)) #"X = Y -> (bkS_ltP F I A X <-> bkS_ltP F I A Y)"
			'(imeqd (!! aleqd i @ imeq1d xBelowBound) @ imeqd ordLtCongR @ Lsyl ordLtCongR bkS_cong))
		(theorem F bkS_ltBase ((F I A class)) #"(pNat I /\ pNat A) /\ paLT A (x_at F I) -> bkS_ltP F I A mz"
			(with-dummies (aux1) '(a1d @ exp @ sylc absurd (Lsyl ordZeroLeast (anwl anll)) anr)))
		(theorem F bkS_ltStep ((F I A class) (y set))
			#"((pNat I /\ pNat A) /\ paLT A (x_at F I)) /\ pNat y -> bkS_ltP F I A y -> bkS_ltP F I A (ms y)"
			(mm1-proof
				(let*
					((nI '(Lsyl anll an4l)) (nA '(Lsyl anlr an4l)) (lA '(Lsyl anr an4l)) (ny 'an3lr)
						(nX '(sylc pAddNat (Lsyl bkS_nat (Lsyl anll an4l)) (Lsyl anlr an4l))))
					(refine
						`(exp
							(exp
								(exp (Lmpd (mpbid (sylc bkT_ltSucc ,nI ,ny) anr) (eord (exp (mpbird (Lsyl ordLtCongR (Lsyl bk_sumSucc (anwl ,ny))) (bkT_syl3 wrW_ltAddR (anwl ,nX) (anwl (sylc (!! bkS_hypAt aux1) anlr (iand (Lsyl bkT_fin ,ny) (Lsyl ordLtSuccSelf ,ny)))) (Lmpd anr (Lmpd (anwl (sylc bkS_hypLt anlr (Lsyl ordLtSuccSelf ,ny))) (anwl anllr)))))) (exp (mpbird (Lsyl ordLtCongR (mEqTrd (Lsyl bk_sumSucc (anwl ,ny)) (sylc pAddEq (Lsyl bkS_cong (Lsyl Teqcom anr)) (Lsyl x_atCong (Lsyl Teqcom anr))))) (bkT_syl3 wrW_ltAddL (anwl ,nA) (Lsyl bkS_nat (anwl ,nI)) (anwl ,lA)))))))))))))
		(theorem F pub bk_sumLt ((F N I A class) (bound i set))
			#"pNat N -> A. i (word_below N i -> pNat (x_at F i)) -> pNat I -> paLT I N -> pNat A -> paLT A (x_at F I) -> paLT (pAdd (bk_sum F I) A) (bk_sum F N)"
			'(exp @ exp @ exp @ exp @ exp @ Lmpd anllr @ Lmpd an4lr @ sylc
				(!! interpIndD x y bkS_ltCong bkS_ltCong bkS_ltCong bkS_ltCong bkS_ltBase bkS_ltStep)
				(iand (iand an3lr anlr) anr) an5l))
		(theorem F bkS_uniqLtD
			((bound i set) (G (wff i)) (F N I J A B class)
				(h #"G -> A. i (word_below N i -> pNat (x_at F i))") (nI #"G -> pNat I")
				(lij #"G -> paLT I J") (nJ #"G -> pNat J") (ljn #"G -> paLT J N") (nA #"G -> pNat A")
				(la #"G -> paLT A (x_at F I)") (nB #"G -> pNat B"))
			#"G -> ~ pAdd (bk_sum F I) A = pAdd (bk_sum F J) B"
			'(mtand (Lsyl ordIrrefl (sylc pAddNat (Lsyl bkS_nat nI) nA)) @ mpbird (Lsyl ordLtCongR anr) @ anwl
				@ bkT_syl3 wrW_ltAddR (sylc pAddNat (Lsyl bkS_nat nI) nA) nB @ Lmpd la @ Lmpd nA @ Lmpd lij @
				Lmpd nI @ Lmpd (sylc bkS_hypLt h ljn) @ Lsyl bk_sumLt nJ))
		(theorem F pub bk_sumUniq ((F N I J A B class) (bound i set))
			#"pNat N -> A. i (word_below N i -> pNat (x_at F i)) -> pNat I -> paLT I N -> pNat J -> paLT J N -> pNat A -> paLT A (x_at F I) -> pNat B -> paLT B (x_at F J) -> pAdd (bk_sum F I) A = pAdd (bk_sum F J) B -> I = J /\ A = B"
			(let*
				((nN (bkA 11 1)) (h (bkA 11 2)) (nI (bkA 11 3)) (lI (bkA 11 4)) (nJ (bkA 11 5))
					(lJ (bkA 11 6)) (nA (bkA 11 7)) (la (bkA 11 8)) (nB (bkA 11 9)) (lb (bkA 11 10))
					(e (bkA 11 11)))
				(bkE 11
					`(Lmpd (sylc bkT_tri ,nJ ,nI)
						(eord
							(eord
								(exp (iand anr (wrLe_cancelD (anwl ,nA) (anwl ,nB) (Lsyl bkS_nat (anwl ,nI)) (mEqTrd (anwl ,e) (Lsyl Taddeq1 (Lsyl bkS_cong (Lsyl Teqcom anr)))))))
								(exp (sylc absurd (bkS_uniqLtD (anwl ,h) (anwl ,nI) anr (anwl ,nJ) (anwl ,lJ) (anwl ,nA) (anwl ,la) (anwl ,nB)) (anwl ,e))))
							(exp
								(sylc absurd (bkS_uniqLtD (anwl ,h) (anwl ,nJ) anr (anwl ,nI) (anwl ,lI) (anwl ,nB) (anwl ,lb) (anwl ,nA)) (opsSym (anwl ,e)))))))))
		(theorem F bkS_none ((F K class)) #"~ pNat K -> bk_sum F K = mz"
			'(!! iald i @ binthd
				(ax_mp
					(Lsyl
						(!! eex z @ !! eex e @ !! eex n @ !! eex v @ !! eex o @ mpbid
							(Lsyl bNatCong (Lsyl anrl anl))
							(Lsyl bNatCv (Lsyl bkT_foldFin (Lsyl anrr anl))))
						(bi1i @ !! mBeta x @ !! exeqd z @ !! exeqd e @ !! exeqd n @ !! exeqd v @ !! exeqd
							o @ aneq2d @ aneq2d elemEq)) con3) (La1i mNoBits)))
		(theorem F bkS_natAll ((F K class)) #"pNat (bk_sum F K)"
			'(cases bkS_nat (mpbird (Lsyl bNatCong bkS_none) (La1i bNatZero))))
		# `pThe` of a class with exactly one natural element, given its renaming `hs`
		(theorem F bkT_the ((bound n y set) (P (wff n)) (Q (wff y)) (A class) (hs #"n =s y -> (P <-> Q)"))
			#"pNat A -> A. y (finiteNat y -> (Q <-> y = A)) -> pThe (pAb n P) = A"
			'(exp @ sylc (!! pTheid aux1) anl @ Lsyl
				(alimi @ exp @ bitrd (Lsyl (syl5bb (bitr bElCv (!! mBeta n @ aneqd bFin hs)) bian1) anr) @
					bitrd (Lmpd anr anl) (bicomd (Lsyl bSingleAt anr))) anr))
		(theorem F bkT_mzCz () #"mz = cz"
			'mEqId)
		(theorem F bkT_cp ((t set) (bound x set)) #"E. x x =s t"
			'(!! put1 x Lid))
		(theorem F bkT_noMz ((i set)) #"~ i ec. mz"
			'mNoBits)
		# `bk_snd` of anything is a set: the second component of a pair, else empty
		(theorem F bkT_sndIs ((X class) (bound x a b set)) #"x = X /\ zOp a b x -> bk_snd X = b"
			'(!! iald z @ syl6bbr mMember @ ibid
				(syl5 (bi1i @ !! mBeta w @ !! exeqd x2 @ !! exeqd a2 @ !! exeqd b2 @ aneq2d elemEq) @
					Lcom12 @ !! eex x2 @ !! eex a2 @ !! eex b2 @ Lcom12 @ exp @ mpbid
					(Lsyl memREq @ anrd @ sylc opInject
						(mpbid
							(Lsyl opOut @ Lsyl (bi1i mSetEq) @ mEqTrd (Lsyl anll anr) (opsSym @ Lsyl anl anl))
							(Lsyl anlr anr)) (Lsyl anr anl)) (Lsyl anr anr))
				(syl6 (bi2i @ !! mBeta w @ !! exeqd x @ !! exeqd a @ !! exeqd b @ aneq2d elemEq) @ exp @
					Lsyl (!! iex x) @ Lsyl (!! iex a) @ Lsyl (!! iex b) @ iand anl anr)))
		(theorem F bkT_sndNone ((X class) (bound x a b set))
			#"~ E. x E. a E. b (x = X /\ zOp a b x) -> bk_snd X = mz"
			'(!! iald z @ binthd
				(ax_mp
					(Lsyl (!! eximi x @ !! eximi a @ !! eximi b anl)
						(bi1i @ !! mBeta w @ !! exeqd x @ !! exeqd a @ !! exeqd b @ aneq2d elemEq)) con3)
				(La1i bkT_noMz)))
		(theorem F bkT_sndSet ((X class) (bound y set)) #"E. y y = bk_snd X"
			'(cases
				(!! eex x @ !! eex a @ !! eex b @ !! put y @ exp @ mEqTrd (Lsyl (bi2i mSetEq) anl)
					(opsSym @ Lsyl bkT_sndIs anr))
				(!! opsUseZero e @ !! put y @ exp @ mEqTrd (Lsyl (bi2i mSetEq) anl) @ mEqTrd
					(Lsyl mZeroBridge anrr) (opsSym @ Lsyl bkT_sndNone anrl))))
		# Chains and nodes: `bk_nx` steps from `ir_op f a v` to `v`
		(theorem F bkN_opEq
			((G wff) (F A K F2 A2 K2 class) (h1 #"G -> F = F2") (h2 #"G -> A = A2") (h3 #"G -> K = K2"))
			#"G -> ir_op F A K = ir_op F2 A2 K2"
			'(sylc ir_pairEq (La1i mEqId) @ sylc ir_pairEq h1 (sylc ir_pairEq h2 h3)))
		(theorem F bkN_edge ((u v set) (bound f a set)) #"iterEdge u v bk_nx <-> E. f E. a u = ir_op f a v"
			'(!! relationAt x y @ exp @ !! exeqd f @ !! exeqd a @ Teqeqd (Lsyl (bi2i mSetEq) anl)
				(bkN_opEq (La1i mEqId) (La1i mEqId) (Lsyl (bi2i mSetEq) anr))))
		(theorem F bkN_edgeI ((u v f a set)) #"u = ir_op f a v -> iterEdge u v bk_nx"
			'(Lsyl (bi2i bkN_edge) @ !! put f2 @ exp @ !! put a2 @ exp @ mEqTrd (Lsyl anr anr) @ bkN_opEq
				(Lsyl (bi2i mSetEq) (Lsyl eqcom anrl)) (Lsyl (bi2i mSetEq) (Lsyl eqcom anl)) (La1i mEqId)))
		(theorem F bkN_fun () #"rightUnique bk_nx"
			'(!! ax_gen x @ !! ax_gen u @ !! ax_gen v @ syl5 (bi1i bkN_edge) @ Lsyl
				(!! eex f @ !! eex a @ Lcom12 @ !! eex f2 @ !! eex a2 @ Lcom12 @ syl6
					(Lsyl eqcom (Lsyl anr sem_injO)) ir_eqtr3) (bi1i bkN_edge)))
		(theorem F bkN_val ((L J M class) (bound b m t set))
			#"(b = bk_body L J /\ m = M) /\ foldVal b bk_nx m t -> bk_node L J M = t"
			(mm1-proof
				(let*
					((bb '(Lsyl (bi1i mSetEq) (mEqTrd (Lsyl anll anr) (opsSym (Lsyl anll anl)))))
						(mm '(Lsyl (bi1i mSetEq) (mEqTrd (Lsyl anlr anr) (opsSym (Lsyl anlr anl)))))
						(f2 `(mpbid (bitrd (Lsyl bkS_foldZ ,bb) (Lsyl foldL ,mm)) (Lsyl anrl anr))))
					(refine
						`(!! iald z
							(syl6bbr mMember
								(ibid (syl5 (bi1i (!! mBeta w (!! exeqd b2 (!! exeqd m2 (!! exeqd t2 (aneq2d (aneq2d elemEq))))))) (Lcom12 (!! eex b2 (!! eex m2 (!! eex t2 (Lcom12 (exp (mpbid (Lsyl memREq (Lmpd (Lsyl anr anl) (Lmpd ,f2 (Lsyl (foldFunction bkN_fun) (Lsyl bkT_foldFin (Lsyl anr anl)))))) (Lsyl anrr anr))))))))) (syl6 (bi2i (!! mBeta w (!! exeqd b (!! exeqd m (!! exeqd t (aneq2d (aneq2d elemEq))))))) (exp (Lsyl (!! iex b) (Lsyl (!! iex m) (Lsyl (!! iex t) (iand (Lsyl anl anl) (iand (Lsyl anr anl) anr))))))))))))))
		(theorem F bkN_none ((L J M class) (bound b m t set))
			#"~ E. b E. m E. t ((b = bk_body L J /\ m = M) /\ foldVal b bk_nx m t) -> bk_node L J M = mz"
			'(!! iald z @ binthd
				(ax_mp
					(Lsyl (!! eximi b @ !! eximi m @ !! eximi t @ iand anl (Lsyl anl anr))
						(bi1i @ !! mBeta w @ !! exeqd b @ !! exeqd m @ !! exeqd t @ aneq2d @ aneq2d elemEq))
					con3) (La1i bkT_noMz)))
		(theorem F bkN_cong ((L J M M2 class)) #"M = M2 -> bk_node L J M = bk_node L J M2"
			'(!! mAbsCond z @ !! exeqd b @ !! exeqd m @ !! exeqd t @ aneq1d @ aneq2d Teqeq2))
		(theorem F bkN_isOpCong ((T T2 class)) #"T = T2 -> (bk_isOp T <-> bk_isOp T2)"
			'(!! exeqd f @ !! exeqd a @ !! exeqd k @ Teqeq1d Lid))
		(theorem F bkN_chainCong ((L J N N2 class)) #"N = N2 -> (bk_chain L J N <-> bk_chain L J N2)"
			'(aneqd bNatCong @ aneqd (noteqd @ Lsyl bkN_isOpCong bkN_cong)
				(!! aleqd i @ imeq1d xBelowBound)))
		(theorem F bkN_allAt ((L J B class) (y set) (bound i set))
			#"A. i (word_below B i -> bk_isOp (bk_node L J i)) -> word_below B y -> bk_isOp (bk_node L J y)"
			'(!! get i @ bi1d @ imeqd xBelowIdx (Lsyl bkN_isOpCong (Lsyl bkN_cong (bi2i mSetEq)))))
		(theorem F bkN_lt1 ((L J B class) (y set)) #"bk_chain L J y -> bk_chain L J B -> ~ paLT y B"
			(with-dummies (aux1 aux2 aux3)
				'(exp @ mtand (Lsyl anrl anl) @ Lmpd (iand (Lsyl bkT_fin (Lsyl anl anll)) anr)
					(Lsyl bkN_allAt (Lsyl anrr (Lsyl anr anl))))))
		(theorem F bkN_lt2 ((L J B class) (y set)) #"bk_chain L J B -> bk_chain L J y -> ~ paLT B y"
			(with-dummies (aux1)
				'(exp @ !! opsUseNat n (Lsyl anl anl) @ mtbird (Lsyl word_ltCongL (opsSym (Lsyl anr anr))) @
					sylc bkN_lt1 (mpbird (Lsyl bkN_chainCong (Lsyl anr anr)) anll) anlr)))
		(theorem F pub bk_nUniq ((L J N class)) #"bk_chain L J N -> bk_n L J = N"
			(with-dummies (aux1 aux2 aux3)
				'(sylc (bkT_the (Lsyl bkN_chainCong (bi2i mSetEq))) anl @ !! iald y @ exp @ ibid
					(exp @ Lmpd (sylc bkT_tri (Lsyl anl anll) (Lsyl bNatCv anlr)) @ eord
						(eord (exp @ anr) (exp @ sylc absurd (sylc bkN_lt1 anlr (Lsyl anl anll)) anr))
						(exp @ sylc absurd (sylc bkN_lt2 (Lsyl anl anll) anlr) anr))
					(exp @ mpbird (Lsyl bkN_chainCong anr) anll))))
		(theorem F pub bk_nodeZero ((L J class)) #"bk_node L J mz = bk_body L J"
			'(ax_mp tru @ !! opsUse b (La1i bkT_sndSet) @ !! opsUseZero e @ !! opsUse t
				(La1i (! bkT_cp b t)) @ mEqTrd
				(Lsyl bkN_val @ iand (iand anllr (Lsyl mZeroBridge anlr))
					(mpbird (Lsyl foldR anr) (Lsyl foldZero anlr))) @ mEqTrd (Lsyl (bi2i mSetEq) anr)
				anllr))
		(theorem F bkN_succCore ((L J M class) (f a k set) (bound b m t set))
			#"(pNat M /\ bk_node L J M = ir_op f a k) /\ ((b = bk_body L J /\ m = M) /\ foldVal b bk_nx m t) -> bk_node L J (ms M) = k"
			'(! opsUseSucc m y _ _ @ !! opsUse k2 (La1i (! bkT_cp k k2)) @ mEqTrd
				(Lsyl bkN_val @ iand (iand (Lsyl anll anllr) (opsSucTag anlr (Lsyl anlr anllr))) @ Lmpd
					(Lsyl bkN_edgeI @ mEqTrd (sylc ir_eqtr3 (Lsyl bkN_val anllr) an3lr) @ bkN_opEq
						(La1i mEqId) (La1i mEqId) (Lsyl (bi2i mSetEq) (Lsyl eqcom anr)))
					(sylc foldSucc (Lsyl anr anllr) anlr)) (Lsyl (bi2i mSetEq) anr)))
		(theorem F pub bk_nodeSucc ((L J M class) (f a k set))
			#"pNat M -> bk_node L J M = ir_op f a k -> bk_node L J (ms M) = k"
			'(exp @ casesd (Lcom12 @ !! eex b @ !! eex m @ !! eex t @ Lcom12 @ exp bkN_succCore)
				(exp @ sylc absurd (La1i (ir_pairNeCz ir_czIsSet))
					(mEqTrd (mEqTrd (opsSym (anwl anr)) (Lsyl bkN_none anr)) (La1i bkT_mzCz)))))
		# Slot counts: the body of `bk_size`
		(def F local bkZ_k1 ((f set) (dummy l s v set)) wff
			#"(E. l f = ir_fConst1 l \/ E. l f = ir_fConst64 l) \/ E. v E. s f = ir_fAddr v s")
		(def F local bkZ_D ((f n set)) wff
			#"(bkZ_k1 f /\ n = u1 \/ (f = ir_fAdd64 \/ f = ir_fSub64) /\ n = Tb1 u1) \/ f = ir_fEq64 /\ n = Tb1 u2")
		(def F local bkZ_P ((L J M class) (n set) (dummy a a1 a2 f k x x1 x2 set)) wff
			#"((E. f E. a E. k (bk_node L J M = ir_op f a k /\ bkZ_D f n) \/ E. x (bk_node L J M = ir_exit x /\ n = Tb1 u1)) \/ E. x E. a (bk_node L J M = ir_jmp x a /\ n = bk_jsz a)) \/ E. x E. x1 E. a1 E. x2 E. a2 (bk_node L J M = ir_br x (ir_jmp x1 a1) (ir_jmp x2 a2) /\ n = pAdd u2 (pAdd (bk_jsz a1) (bk_jsz a2)))")
		(theorem F bkZ_hs ((L J M class) (n y set)) #"n =s y -> (bkZ_P L J M n <-> bkZ_P L J M y)"
			(mm1-proof
				(let* ((T '(Lsyl Teqeq1 (bi2i mSetEq))))
					(refine
						`(oreqd
							(oreqd
								(oreqd (!! exeqd f (!! exeqd a (!! exeqd k (aneq2d (oreqd (oreqd (aneq2d ,T) (aneq2d ,T)) (aneq2d ,T)))))) (!! exeqd x (aneq2d ,T)))
								(!! exeqd x (!! exeqd a (aneq2d ,T))))
							(!! exeqd x (!! exeqd x1 (!! exeqd a1 (!! exeqd x2 (!! exeqd a2 (aneq2d ,T)))))))))))
		(theorem F bkZ_Dcong ((f g n set)) #"f =s g -> (bkZ_D f n <-> bkZ_D g n)"
			(mm1-proof
				(let* ((T '(Lsyl Teqeq1 (bi2i mSetEq))))
					(refine
						`(oreqd
							(oreqd
								(aneq1d (oreqd (oreqd (!! exeqd l ,T) (!! exeqd l ,T)) (!! exeqd v (!! exeqd s ,T))))
								(aneq1d (oreqd ,T ,T))) (aneq1d ,T))))))
		(theorem F bkZ_eq ((L J M V class) (bound y set))
			#"pNat V -> A. y (finiteNat y -> (bkZ_P L J M y <-> y = V)) -> bk_size L J M = V"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12) '(bkT_the bkZ_hs)))
		(theorem F bkZ_lenCong ((A B class)) #"A = B -> bk_len A = bk_len B"
			'(Lsyl wrCode_theCong @ !! mAbsCond n @ aneq2d @ !! exeqd l @ aneq1d @ !! exeqd z @ !! exeqd j
				@ aneq1d @ aneq1d Teqeq2))
		(theorem F bkZ_jszCong ((A B class)) #"A = B -> bk_jsz A = bk_jsz B"
			'(Lsyl Taddeq1 @ Lsyl (sylc pAddEq Lid Lid) bkZ_lenCong))
		(theorem F bkZ_jszNat ((A class)) #"pNat (bk_jsz A)"
			(with-dummies (aux1 aux2) '(pAddNat (Tb0Nat pTheNat) tu2)))
		# Distinct node kinds and operation tags
		(define bkZ-JS (list 'ir_pairIsSet (sem-nS 3) sem-S2))
		(define bkZ-BS (list 'ir_pairIsSet 'ir_setIsSet (list 'ir_pairIsSet bkZ-JS bkZ-JS)))
		(define (bkZ-nn i j) (if (< i j) (sem-numne i j) (list 'mt 'ir_eqcom (sem-numne j i))))
		# `f = T1 -> ~ f = T2` for tags `ir_pair n_i S1`, `ir_pair n_j S2`
		(define (bkZ-tne i si j sj)
			(list 'Lmpd (list 'La1i (list 'sem_hdNe (sem-nS i) si (sem-nS j) sj (bkZ-nn i j)))
				'(con3d ir_eqtr3)))
		# `v2 =s v` to `v = v2`
		(define (bkZ-c h) (list 'Lsyl '(bi2i mSetEq) (list 'Lsyl 'eqcom h)))
		(theorem F bkZ_neOB ((f a k x x1 a1 x2 a2 set))
			#"~ ir_op f a k = ir_br x (ir_jmp x1 a1) (ir_jmp x2 a2)"
			(list 'sem_hdNe (sem-nS 0) sem-S3 (sem-nS 2) bkZ-BS 'sem_n02))
		(theorem F bkZ_neXB ((y x x1 a1 x2 a2 set)) #"~ ir_exit y = ir_br x (ir_jmp x1 a1) (ir_jmp x2 a2)"
			(list 'sem_hdNe (sem-nS 4) 'ir_setIsSet (sem-nS 2) bkZ-BS '(mt ir_eqcom sem_n24)))
		(theorem F bkZ_neJB ((y b x x1 a1 x2 a2 set)) #"~ ir_jmp y b = ir_br x (ir_jmp x1 a1) (ir_jmp x2 a2)"
			(list 'sem_hdNe (sem-nS 3) sem-S2 (sem-nS 2) bkZ-BS '(mt ir_eqcom sem_n23)))
		(theorem F bkZ_brInj ((x x1 a1 x2 a2 y y1 b1 y2 b2 set))
			#"ir_br x (ir_jmp x1 a1) (ir_jmp x2 a2) = ir_br y (ir_jmp y1 b1) (ir_jmp y2 b2) -> b1 =s a1 /\ b2 =s a2"
			(let*
				((s3
						(list 'Lsyl (list 'ir_pairInjC bkZ-JS bkZ-JS bkZ-JS bkZ-JS)
							(list 'Lsyl 'anr
								(list 'Lsyl (list 'ir_pairInjC 'ir_setIsSet (list 'ir_pairIsSet bkZ-JS bkZ-JS) 'ir_setIsSet (list 'ir_pairIsSet bkZ-JS bkZ-JS)) (list 'Lsyl 'anr (list 'ir_pairInjC (sem-nS 2) bkZ-BS (sem-nS 2) bkZ-BS)))))))
				(list 'iand (list 'Lsyl 'anr (list 'Lsyl 'sem_injJ (list 'Lsyl 'anl s3)))
					(list 'Lsyl 'anr (list 'Lsyl 'sem_injJ (list 'Lsyl 'anr s3))))))
		(theorem F bkZ_k1NotEq ((f set)) #"bkZ_k1 f -> ~ f = ir_fEq64"
			(list 'eori
				(list 'eori (list '!! 'eex 'l (bkZ-tne 0 'ir_setIsSet 2 'ir_czIsSet))
					(list '!! 'eex 'l (bkZ-tne 1 'ir_setIsSet 2 'ir_czIsSet)))
				(list '!! 'eex 'v (list '!! 'eex 's (bkZ-tne 8 sem-S2 2 'ir_czIsSet)))))
		(theorem F bkZ_k1NotAS ((f set)) #"bkZ_k1 f -> ~ (f = ir_fAdd64 \/ f = ir_fSub64)"
			(mm1-proof
				(let*
					((two
							(lambda (i si)
								(list 'Lsyl '(bi2i notor) (list 'iand (bkZ-tne i si 3 'ir_czIsSet) (bkZ-tne i si 4 'ir_czIsSet))))))
					(refine
						(list 'eori
							(list 'eori (list '!! 'eex 'l (two 0 'ir_setIsSet))
								(list '!! 'eex 'l (two 1 'ir_setIsSet)))
							(list '!! 'eex 'v (list '!! 'eex 's (two 8 sem-S2))))))))
		(theorem F bkZ_asNotEq ((f set)) #"(f = ir_fAdd64 \/ f = ir_fSub64) -> ~ f = ir_fEq64"
			(list 'eori (bkZ-tne 3 'ir_czIsSet 2 'ir_czIsSet) (bkZ-tne 4 'ir_czIsSet 2 'ir_czIsSet)))
		(theorem F bkZ_dK1 ((G wff) (f y set) (h #"G -> bkZ_k1 f")) #"G -> (bkZ_D f y <-> y = u1)"
			'(ibid
				(eord (eord (exp anrr) (exp @ sylc absurd (Lsyl bkZ_k1NotAS (anwl h)) anrl))
					(exp @ sylc absurd (Lsyl bkZ_k1NotEq (anwl h)) anrl))
				(exp @ orld @ orld @ iand (anwl h) anr)))
		(theorem F bkZ_dK3 ((G wff) (f y set) (h #"G -> (f = ir_fAdd64 \/ f = ir_fSub64)"))
			#"G -> (bkZ_D f y <-> y = Tb1 u1)"
			'(ibid
				(eord (eord (exp @ sylc absurd (Lsyl bkZ_k1NotAS anrl) (anwl h)) (exp anrr))
					(exp @ sylc absurd (Lsyl bkZ_asNotEq (anwl h)) anrl))
				(exp @ orld @ orrd @ iand (anwl h) anr)))
		(theorem F bkZ_dK5 ((G wff) (f y set) (h #"G -> f = ir_fEq64")) #"G -> (bkZ_D f y <-> y = Tb1 u2)"
			'(ibid
				(eord
					(eord (exp @ sylc absurd (Lsyl bkZ_k1NotEq anrl) (anwl h))
						(exp @ sylc absurd (Lsyl bkZ_asNotEq anrl) (anwl h))) (exp anrr))
				(exp @ orrd @ iand (anwl h) anr)))
		# The slot count of each node kind, as the unique solution of the `bk_size` body
		(theorem F bkZ_opIff
			((G wff) (L J M V class) (f a k y set) (hn #"G -> bk_node L J M = ir_op f a k")
				(hd #"G -> (bkZ_D f y <-> y = V)"))
			#"G -> (bkZ_P L J M y <-> y = V)"
			(mm1-proof
				(let*
					((e '(sylc ir_eqtr3 (Lsyl hn anl) anrl)) (qG '(Lsyl anl (Lsyl anr anrr)))
						(qY '(Lsyl anr (Lsyl anr anrr))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5)
						`(ibid
							(eord
								(eord (eord (Lcom12 (!! eex f2 (!! eex a2 (!! eex k2 (Lcom12 (exp (mpbid (Lsyl hd anl) (mpbid (Lsyl bkZ_Dcong (Lsyl anll (Lsyl sem_injO ,e))) anrr)))))))) (Lcom12 (!! eex x (Lcom12 (exp (sylc absurd (La1i sem_neOX) ,e)))))) (Lcom12 (!! eex x (!! eex a2 (Lcom12 (exp (sylc absurd (La1i sem_neOJ) ,e)))))))
								(Lcom12 (!! eex x (!! eex x1 (!! eex a1 (!! eex x2 (!! eex a3 (Lcom12 (exp (sylc absurd (La1i bkZ_neOB) ,e))))))))))
							(exp
								(orld (orld (orld (!! put f2 (exp (!! put a2 (exp (!! put k2 (exp (iand (mEqTrd (Lsyl hn ,qG) (bkN_opEq ,(bkZ-c '(Lsyl anl anrr)) ,(bkZ-c 'anrl) ,(bkZ-c 'anl))) (mpbid (Lsyl bkZ_Dcong (Lsyl eqcom (Lsyl anl anrr))) (mpbird (Lsyl hd ,qG) ,qY))))))))))))))))))
		(theorem F bkZ_exitIff ((G wff) (L J M class) (x y set) (hn #"G -> bk_node L J M = ir_exit x"))
			#"G -> (bkZ_P L J M y <-> y = Tb1 u1)"
			(mm1-proof
				(let* ((e '(sylc ir_eqtr3 (Lsyl hn anl) anrl)))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
						`(ibid
							(eord
								(eord (eord (Lcom12 (!! eex f2 (!! eex a2 (!! eex k2 (Lcom12 (exp (sylc absurd (La1i (mt ir_eqcom sem_neOX)) ,e))))))) (Lcom12 (!! eex x2 (Lcom12 (exp anrr))))) (Lcom12 (!! eex x2 (!! eex a2 (Lcom12 (exp (sylc absurd (La1i (mt ir_eqcom sem_neJX)) ,e)))))))
								(Lcom12 (!! eex x2 (!! eex x1 (!! eex a1 (!! eex x3 (!! eex a3 (Lcom12 (exp (sylc absurd (La1i bkZ_neXB) ,e))))))))))
							(exp
								(orld (orld (orrd (!! put x2 (exp (iand (mEqTrd (Lsyl hn (Lsyl anl anr)) (sylc ir_pairEq (La1i mEqId) ,(bkZ-c 'anl))) (Lsyl anr anr)))))))))))))
		(theorem F bkZ_jmpIff ((G wff) (L J M class) (x a y set) (hn #"G -> bk_node L J M = ir_jmp x a"))
			#"G -> (bkZ_P L J M y <-> y = bk_jsz a)"
			(mm1-proof
				(let* ((e '(sylc ir_eqtr3 (Lsyl hn anl) anrl)))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
						`(ibid
							(eord
								(eord (eord (Lcom12 (!! eex f2 (!! eex a2 (!! eex k2 (Lcom12 (exp (sylc absurd (La1i (mt ir_eqcom sem_neOJ)) ,e))))))) (Lcom12 (!! eex x2 (Lcom12 (exp (sylc absurd (La1i sem_neJX) ,e)))))) (Lcom12 (!! eex x2 (!! eex a2 (Lcom12 (exp (mEqTrd anrr (Lsyl bkZ_jszCong (Lsyl (bi2i mSetEq) (Lsyl anr (Lsyl sem_injJ ,e)))))))))))
								(Lcom12 (!! eex x2 (!! eex x1 (!! eex a1 (!! eex x3 (!! eex a3 (Lcom12 (exp (sylc absurd (La1i bkZ_neJB) ,e))))))))))
							(exp
								(orld (orrd (!! put x2 (exp (!! put a2 (exp (iand (mEqTrd (Lsyl hn (Lsyl anl (Lsyl anr anr))) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq ,(bkZ-c 'anrl) ,(bkZ-c 'anl)))) (mEqTrd (Lsyl anr (Lsyl anr anr)) (Lsyl bkZ_jszCong ,(bkZ-c 'anl))))))))))))))))
		(theorem F bkZ_brIff
			((G wff) (L J M class) (x x1 a1 x2 a2 y set)
				(hn #"G -> bk_node L J M = ir_br x (ir_jmp x1 a1) (ir_jmp x2 a2)"))
			#"G -> (bkZ_P L J M y <-> y = pAdd u2 (pAdd (bk_jsz a1) (bk_jsz a2)))"
			(mm1-proof
				(let* ((e '(sylc ir_eqtr3 (Lsyl hn anl) anrl)) (r4 '(Lsyl anrr anrr)))
					(with-dummies (aux1 aux2 aux3)
						`(ibid
							(eord
								(eord (eord (Lcom12 (!! eex f2 (!! eex a3 (!! eex k2 (Lcom12 (exp (sylc absurd (La1i (mt ir_eqcom bkZ_neOB)) ,e))))))) (Lcom12 (!! eex z (Lcom12 (exp (sylc absurd (La1i (mt ir_eqcom bkZ_neXB)) ,e)))))) (Lcom12 (!! eex z (!! eex a3 (Lcom12 (exp (sylc absurd (La1i (mt ir_eqcom bkZ_neJB)) ,e)))))))
								(Lcom12 (!! eex z (!! eex z1 (!! eex b1 (!! eex z2 (!! eex b2 (Lcom12 (exp (mEqTrd anrr (Taddeq2d (Taddeqd (Lsyl bkZ_jszCong (Lsyl (bi2i mSetEq) (Lsyl anl (Lsyl bkZ_brInj ,e)))) (Lsyl bkZ_jszCong (Lsyl (bi2i mSetEq) (Lsyl anr (Lsyl bkZ_brInj ,e))))))))))))))))
							(exp
								(orrd (!! put z (exp (!! put z1 (exp (!! put b1 (exp (!! put z2 (exp (!! put b2 (exp (iand (mEqTrd (Lsyl hn (Lsyl anrl ,r4)) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq ,(bkZ-c (list 'Lsyl 'anl r4)) (sylc ir_pairEq (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq ,(bkZ-c '(Lsyl anrl anrr)) ,(bkZ-c '(Lsyl anl anrr)))) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq ,(bkZ-c 'anrl) ,(bkZ-c 'anl))))))) (mEqTrd (Lsyl anrr ,r4) (Taddeq2d (Taddeqd (Lsyl bkZ_jszCong ,(bkZ-c '(Lsyl anl anrr))) (Lsyl bkZ_jszCong ,(bkZ-c 'anl)))))))))))))))))))))))
		(theorem F pub bk_sizeK1 ((L J M class) (f a k set) (bound l v s set))
			#"bk_node L J M = ir_op f a k -> (E. l f = ir_fConst1 l \/ E. l f = ir_fConst64 l \/ E. v E. s f = ir_fAddr v s) -> bk_size L J M = u1"
			'(exp @ sylc bkZ_eq (La1i tu1) @ !! iald y @ exp @ bkZ_opIff (Lsyl anl anl)
				(bkZ_dK1 (Lsyl anr anl))))
		(theorem F pub bk_sizeK3 ((L J M class) (f a k set))
			#"bk_node L J M = ir_op f a k -> (f = ir_fAdd64 \/ f = ir_fSub64) -> bk_size L J M = Tb1 u1"
			'(exp @ sylc bkZ_eq (La1i (gd1 tu1)) @ !! iald y @ exp @ bkZ_opIff (Lsyl anl anl)
				(bkZ_dK3 (Lsyl anr anl))))
		(theorem F pub bk_sizeK5 ((L J M class) (a k set))
			#"bk_node L J M = ir_op ir_fEq64 a k -> bk_size L J M = Tb1 u2"
			'(!! opsUse f (La1i (ir_pairIsSet ir_n2IsSet ir_czIsSet)) @ sylc bkZ_eq (La1i (gd1 tu2)) @ !!
				iald y @ exp @ bkZ_opIff
				(mEqTrd (Lsyl anl anl) (bkN_opEq (opsSym (Lsyl anr anl)) (La1i mEqId) (La1i mEqId)))
				(bkZ_dK5 (Lsyl anr anl))))
		(theorem F pub bk_sizeExit ((L J M class) (x set))
			#"bk_node L J M = ir_exit x -> bk_size L J M = Tb1 u1"
			'(sylc bkZ_eq (La1i (gd1 tu1)) @ !! iald y @ exp @ bkZ_exitIff anl))
		(theorem F pub bk_sizeJmp ((L J M class) (x a set))
			#"bk_node L J M = ir_jmp x a -> bk_size L J M = bk_jsz a"
			'(sylc bkZ_eq (La1i bkZ_jszNat) @ !! iald y @ exp @ bkZ_jmpIff anl))
		(theorem F pub bk_sizeBr ((L J M class) (x x1 a1 x2 a2 set))
			#"bk_node L J M = ir_br x (ir_jmp x1 a1) (ir_jmp x2 a2) -> bk_size L J M = pAdd u2 (pAdd (bk_jsz a1) (bk_jsz a2))"
			'(sylc bkZ_eq (La1i (pAddNat tu2 (pAddNat bkZ_jszNat bkZ_jszNat))) @ !! iald y @ exp @
				bkZ_brIff anl))
		# Positive slot counts. Congruences in the block index; `bkP_B` is what positivity needs of a supported block
		(theorem F bkP_atD ((G wff) (L J J2 class) (h #"G -> J = J2")) #"G -> bk_at L J = bk_at L J2"
			'(!! mAbsCond z @ !! exeqd j @ !! exeqd x @ aneq1d @ aneq1d @ Lsyl Teqeq2 h))
		(theorem F bkP_sndD ((G wff) (X Y class) (h #"G -> X = Y")) #"G -> bk_snd X = bk_snd Y"
			'(!! mAbsCond z @ !! exeqd x @ !! exeqd a @ !! exeqd b @ aneq1d @ aneq1d @ Lsyl Teqeq2 h))
		(theorem F bkP_nodeD ((G wff) (L J J2 M M2 class) (hj #"G -> J = J2") (hm #"G -> M = M2"))
			#"G -> bk_node L J M = bk_node L J2 M2"
			'(!! mAbsCond z @ !! exeqd b @ !! exeqd m @ !! exeqd t @ aneq1d @ aneqd
				(Lsyl Teqeq2 (bkP_sndD @ bkP_sndD @ bkP_atD hj)) (Lsyl Teqeq2 hm)))
		(theorem F bkP_chainD ((G wff) (L J J2 N N2 class) (hj #"G -> J = J2") (hn #"G -> N = N2"))
			#"G -> (bk_chain L J N <-> bk_chain L J2 N2)"
			'(aneqd (Lsyl bNatCong hn) @ aneqd (noteqd @ Lsyl bkN_isOpCong (bkP_nodeD hj hn))
				(!! aleqd i @ imeqd (Lsyl xBelowBound hn) (Lsyl bkN_isOpCong (bkP_nodeD hj (La1i mEqId))))))
		(theorem F bkP_nD ((G wff) (L J J2 class) (h #"G -> J = J2")) #"G -> bk_n L J = bk_n L J2"
			'(Lsyl wrCode_theCong @ !! mAbsCond m @ aneq2d @ bkP_chainD h (La1i mEqId)))
		(def F local bkP_W ((L J M class) (dummy a f k set)) wff
			#"E. f E. a E. k (bk_node L J M = ir_op f a k /\ (bkZ_k1 f \/ ((f = ir_fEq64 \/ f = ir_fAdd64) \/ f = ir_fSub64)))")
		(def F local bkP_T ((L J class) (dummy a a1 a2 x x1 x2 set)) wff
			#"(E. x bk_node L J (bk_n L J) = ir_exit x \/ E. x E. a bk_node L J (bk_n L J) = ir_jmp x a) \/ E. x E. x1 E. a1 E. x2 E. a2 bk_node L J (bk_n L J) = ir_br x (ir_jmp x1 a1) (ir_jmp x2 a2)")
		(def F local bkP_B ((L J class) (dummy m set)) wff
			#"A. m (word_below (bk_n L J) m -> bkP_W L J m) /\ bkP_T L J")
		(theorem F bkP_WD ((G wff) (L J J2 M M2 class) (hj #"G -> J = J2") (hm #"G -> M = M2"))
			#"G -> (bkP_W L J M <-> bkP_W L J2 M2)"
			'(!! exeqd f @ !! exeqd a @ !! exeqd k @ aneq1d @ Teqeq1d (bkP_nodeD hj hm)))
		(theorem F bkP_BD ((G wff) (L J J2 class) (h #"G -> J = J2")) #"G -> (bkP_B L J <-> bkP_B L J2)"
			(mm1-proof
				(let* ((N '(bkP_nodeD h (bkP_nD h))))
					(refine
						`(aneqd (!! aleqd m (imeqd (Lsyl xBelowBound (bkP_nD h)) (bkP_WD h (La1i mEqId))))
							(oreqd (oreqd (!! exeqd x (Teqeq1d ,N)) (!! exeqd x (!! exeqd a (Teqeq1d ,N))))
								(!! exeqd x (!! exeqd x1 (!! exeqd a1 (!! exeqd x2 (!! exeqd a2 (Teqeq1d ,N))))))))))))
		(theorem F bkP_opW ((L J M class)) #"bk_opOk L J M -> bkP_W L J M"
			(with-dummies (aux1 aux2 aux3 aux4)
				'(!! eximi f @ !! eximi a @ !! eximi k @ anim2 @ eori
					(eori
						(eori (Lsyl orl @ Lsyl orl @ Lsyl orl @ !! eximi l (Lsyl anl anl))
							(Lsyl orl @ Lsyl orl @ Lsyl orr @ !! eximi l (Lsyl anl anl))) (Lsyl orr anl))
					(Lsyl orl @ Lsyl orr @ !! eximi v @ !! eximi s (Lsyl anl anl)))))
		(theorem F bkP_termT ((L J class)) #"bk_termOk L J -> bkP_T L J"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
				'(eori
					(eori (Lsyl orl @ Lsyl orl @ !! eximi x anl)
						(Lsyl orl @ Lsyl orr @ !! eximi x @ !! eximi a anl))
					(Lsyl orr @ !! eximi x @ !! eex b @ !! eex c @ Lmpd anrr @ Lsyl
						(!! eximd x1 @ !! eximd a1 @ !! eximd x2 @ !! eximd a2 @ exp @ mEqTrd anl
							(sylc ir_pairEq (La1i mEqId)
								(sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (Lsyl anll anr) (Lsyl anlr anr)))))
						anl))))
		(theorem F bkP_ok ((L J class)) #"bk_blockOk L J -> bkP_B L J"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14) '(iand (Lsyl (alimi @ imim2i bkP_opW) (Lsyl anrl anr)) (Lsyl bkP_termT (Lsyl anrr anr)))))
		(theorem F bkP_srcAt ((L class) (j set)) #"bk_src L -> word_below (bk_nb L) j -> bkP_B L j"
			(with-dummies (aux1)
				'(Lsyl (!! get j2 @ bi1d @ imeqd xBelowIdx (bkP_BD (bi2i mSetEq)))
					(Lsyl (alimi @ imim2i bkP_ok) anrl))))
		(theorem F bkP_wAt ((L J class) (m set)) #"bkP_B L J -> word_below (bk_n L J) m -> bkP_W L J m"
			'(Lsyl (!! get m2 @ bi1d @ imeqd xBelowIdx (bkP_WD (La1i mEqId) (bi2i mSetEq))) anl))
		(theorem F bkT_posS ((A class)) #"pNat A -> paLT mz (ms A)"
			'(word_ltI Lid (Dadd11 Lid)))
		(theorem F bkT_lt0u2 () #"paLT mz u2"
			'(ordTrans pZeroNat (mpbi (ordLtCongR wrW_s0) (ordLtSuccSelf pZeroNat))
				(mpbi (ordLtCongR wrW_s1) (ordLtSuccSelf tu1))))
		(theorem F bkT_posAdd2 ((A class)) #"pNat A -> paLT mz (pAdd A u2)"
			'(mpbird (Lsyl ordLtCongR (Daddcom Lid (La1i tu2)))
				(bkT_syl3 wrW_ltAddR (La1i pZeroNat) Lid (La1i bkT_lt0u2))))
		(theorem F bkP_posW ((G wff) (L J class) (m set) (h #"G -> bkP_W L J m"))
			#"G -> paLT mz (bk_size L J m)"
			'(Lmpd h @ Lcom12 @ !! eex f @ !! eex a @ !! eex k @ Lcom12 @ exp @ Lmpd anrr @ eord
				(exp @ mpbird (Lsyl ordLtCongR (sylc (!! bk_sizeK1 aux1 aux2 aux3) (Lsyl anrl anl) anr))
					(La1i (bkT_posS (Tb0Nat pZeroNat))))
				(eord
					(eord
						(exp @ mpbird
							(Lsyl ordLtCongR (Lsyl bk_sizeK5 (mEqTrd (Lsyl anrl anl) (bkN_opEq anr (La1i mEqId) (La1i mEqId)))))
							(La1i (bkT_posS (Tb0Nat tu2))))
						(exp @ mpbird (Lsyl ordLtCongR (sylc bk_sizeK3 (Lsyl anrl anl) (Lsyl orl anr)))
							(La1i (bkT_posS (Tb0Nat tu1)))))
					(exp @ mpbird (Lsyl ordLtCongR (sylc bk_sizeK3 (Lsyl anrl anl) (Lsyl orr anr)))
						(La1i (bkT_posS (Tb0Nat tu1)))))))
		(theorem F bkP_posT ((G wff) (L J class) (m set) (h #"G -> bkP_T L J") (e #"G -> m = bk_n L J"))
			#"G -> paLT mz (bk_size L J m)"
			(mm1-proof
				(let* ((N '(mEqTrd (Lsyl bkN_cong (anwl e)) anr)))
					(with-dummies (aux1 aux2)
						`(Lmpd h
							(eord
								(eord (Lcom12 (!! eex x (Lcom12 (exp (mpbird (Lsyl ordLtCongR (Lsyl bk_sizeExit ,N)) (La1i (bkT_posS (Tb0Nat tu1)))))))) (Lcom12 (!! eex x (!! eex a (Lcom12 (exp (mpbird (Lsyl ordLtCongR (Lsyl bk_sizeJmp ,N)) (La1i (bkT_posAdd2 (Tb0Nat pTheNat))))))))))
								(Lcom12 (!! eex x (!! eex x1 (!! eex a1 (!! eex x2 (!! eex a2 (Lcom12 (exp (mpbird (Lsyl ordLtCongR (Lsyl bk_sizeBr ,N)) (La1i (wrW_ltAddR pZeroNat (pAddNat bkZ_jszNat bkZ_jszNat) bkT_lt0u2)))))))))))))))))
		(theorem F pub bk_sizePos ((L class) (j m set))
			#"bk_src L -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> pNat (bk_size L j m) /\ paLT mz (bk_size L j m)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14)
				'(exp @ exp @ iand (La1i pTheNat) @ Lmpd
					(mpbid (sylc bkT_ltSucc (Lsyl bNatCv (Lsyl anl anr)) (La1i pTheNat)) (Lsyl anr anr)) @
					eord
					(exp @ bkP_posW @ sylc bkP_wAt (Lsyl (sylc bkP_srcAt anll anlr) anl)
						(iand (Lsyl anl (Lsyl anr anl)) anr))
					(exp @ bkP_posT (Lsyl anr (Lsyl (sylc bkP_srcAt anll anlr) anl)) anr))))
		# Graph reads: a functional graph at a set index, nothing at a proper class
		(theorem F bkG_xatSet ((R V class) (i set) (bound c e set))
			#"E. e e = V -> A. c (bytes_at R i c <-> c = V) -> x_at R i = V"
			(mm1-proof
				(let*
					((gc '(!! get c (bi1d (bieqd edgeR (Lsyl Teqeq1 (bi2i mSetEq))))))
						(dv '(mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl anl (Lsyl anl anr)))))
					(refine
						`(!! eex e
							(exp
								(!! iald k (bitrd (La1i x_atEdge) (ibid (Lcom12 (!! eex d (Lcom12 (exp (mpbid (Lsyl (!! eal k) (mpbid (Lsyl ,gc (Lsyl anr anl)) (Lsyl anl anr))) (mpbird (La1i mMember) (Lsyl anr anr))))))) (exp (!! put d (exp (iand (mpbird (Lsyl ,gc (Lsyl anr (Lsyl anl anr))) ,dv) (mpbid (La1i mMember) (mpbird (Lsyl (!! eal k) ,dv) (Lsyl anr anr))))))))))))))))
		(theorem F bkG_xatNone ((R M class) (bound m set)) #"~ E. m m = M -> x_at R M = mz"
			'(!! iald k @ binthd
				(ax_mp (Lsyl (!! eximi m @ !! eex b @ Lsyl anl anl) (bi1i (!! xAtBit m b))) con3)
				(La1i bkT_noMz)))
		(theorem F bkT_theEmpty ((bound n y set) (P (wff n)) (Q (wff y)) (hs #"n =s y -> (P <-> Q)"))
			#"A. y (finiteNat y -> ~ Q) -> pThe (pAb n P) = mz"
			'(Lsyl (!! pThe0 aux1) @ Lsyl notnot1 @ alimi @ exp @ mtand (Lmpd anr anl) @ mpbid
				(Lsyl (syl5bb (bitr bElCv (!! mBeta n @ aneqd bFin hs)) bian1) (Lsyl anr anl)) @ mpbird
				(sylc bPEval anr (Lsyl anr anl)) (mpbird (Lsyl bSingleAt (Lsyl anr anl)) (La1i mEqId))))
		(theorem F bkT_pairNeMz ((A B class) (h #"ir_isSet A")) #"~ ir_pair A B = mz"
			'(mt (mEqTrd Lid (La1i bkT_mzCz)) (ir_pairNeCz h)))
		(theorem F bkZ_noneP ((L J M class) (y set)) #"bk_node L J M = mz -> ~ bkZ_P L J M y"
			(mm1-proof
				(let*
					((ne
							(lambda (s)
								(list 'mtand (list 'La1i (list 'bkT_pairNeMz s)) '(mEqTrd (opsSym (Lsyl anl anr)) anl))))
						(nor (lambda (a b) (list 'Lsyl '(bi2i notor) (list 'iand a b)))))
					(refine
						(nor
							(nor
								(nor (list '!! 'nexd 'f (list '!! 'nexd 'a (list '!! 'nexd 'k (ne 'ir_czIsSet)))) (list '!! 'nexd 'x (ne (sem-nS 4))))
								(list '!! 'nexd 'x (list '!! 'nexd 'a (ne (sem-nS 3)))))
							(list '!! 'nexd 'x
								(list '!! 'nexd 'x1 (list '!! 'nexd 'a1 (list '!! 'nexd 'x2 (list '!! 'nexd 'a2 (ne (sem-nS 2))))))))))))
		(theorem F bkZ_PD ((G wff) (L J J2 M M2 class) (n set) (hj #"G -> J = J2") (hm #"G -> M = M2"))
			#"G -> (bkZ_P L J M n <-> bkZ_P L J2 M2 n)"
			(mm1-proof
				(let* ((N '(aneq1d (Teqeq1d (bkP_nodeD hj hm)))))
					(refine
						`(oreqd
							(oreqd (oreqd (!! exeqd f (!! exeqd a (!! exeqd k ,N))) (!! exeqd x ,N))
								(!! exeqd x (!! exeqd a ,N)))
							(!! exeqd x (!! exeqd x1 (!! exeqd a1 (!! exeqd x2 (!! exeqd a2 ,N))))))))))
		(theorem F bkZ_sizeD ((G wff) (L J J2 M M2 class) (hj #"G -> J = J2") (hm #"G -> M = M2"))
			#"G -> bk_size L J M = bk_size L J2 M2"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22) '(Lsyl wrCode_theCong @ !! mAbsCond n @ aneq2d @ bkZ_PD hj hm)))
		# A proper class index: empty block, empty nodes, zero slots
		(theorem F bkB_atNone ((L J class) (bound j set)) #"~ E. j j = J -> bk_at L J = mz"
			'(!! iald z @ binthd
				(ax_mp
					(Lsyl (!! eximi j @ !! eex x @ Lsyl anl anl)
						(bi1i @ !! mBeta w @ !! exeqd j @ !! exeqd x @ aneq2d elemEq)) con3)
				(La1i bkT_noMz)))
		(theorem F bkB_sndMz () #"bk_snd mz = mz"
			'(bkT_sndNone @ !! nexi x @ !! nexi a @ !! nexi b @ bi2i notan2 @ Lsyl (Lcon2 opNonEmpty)
				(Lsyl (bi2i ir_emptyCz) (mEqTrd Lid (La1i bkT_mzCz)))))
		(theorem F bkB_bodyMz ((L J class) (bound j set)) #"~ E. j j = J -> bk_body L J = mz"
			'(mEqTrd (bkP_sndD (bkP_sndD bkB_atNone)) (mEqTrd (bkP_sndD (La1i bkB_sndMz)) (La1i bkB_sndMz))))
		(def F local bkB_eC ((dummy a b set)) class #"relationClass a b (zEmpty b)")
		(theorem F bkB_eAt ((n v set)) #"iterEdge n v bkB_eC <-> zEmpty v"
			'(!! relationAt a b @ exp @ Lsyl emptyEq anr))
		(theorem F bkB_opNe ((v f a w set)) #"v = ir_op f a w -> ~ zEmpty v"
			'(Lmpd (La1i (ir_pairNeCz ir_czIsSet))
				(con3d @ exp @ sylc ir_eqtr3 anl (Lsyl (bi1i ir_emptyCz) anr))))
		(theorem F bkB_stable ((z set)) #"zEmpty z -> foldStable z bk_nx bkB_eC"
			'(iand (!! iald e @ a1d @ Lsyl (bi2i bkB_eAt) Lid)
				(La1i @ !! ax_gen n @ !! ax_gen m @ !! ax_gen v @ !! ax_gen w @ exp @ exp @ sylc absurd
					(Lsyl (!! eex f @ !! eex a bkB_opNe) (Lsyl (bi1i bkN_edge) anr))
					(Lsyl (bi1i bkB_eAt) anll))))
		(theorem F bkB_foldEmpty ((z n t set)) #"zEmpty z -> foldVal z bk_nx n t -> zEmpty t"
			'(exp @ Lsyl (bi1i bkB_eAt) (sylc foldInduction (Lsyl bkB_stable anl) anr)))
		(theorem F bkB_nodeMz ((L J M class)) #"bk_body L J = mz -> bk_node L J M = mz"
			'(!! iald z @ ibid
				(syl5 (bi1i @ !! mBeta w @ !! exeqd b @ !! exeqd m @ !! exeqd t @ aneq2d @ aneq2d elemEq)
					@ Lcom12 @ !! eex b @ !! eex m @ !! eex t @ Lcom12 @ exp @ sylc absurd
					(Lsyl (!! eal z) @ sylc bkB_foldEmpty
						(Lsyl (bi2i ir_emptyCz) (mEqTrd (Lsyl anll anr) (mEqTrd anl (La1i bkT_mzCz))))
						(Lsyl anrl anr)) (Lsyl anrr anr)) (La1i (absurd bkT_noMz))))
		(theorem F bkB_sizeMz ((L J M class)) #"bk_node L J M = mz -> bk_size L J M = mz"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12) '(Lsyl (bkT_theEmpty bkZ_hs) (!! iald y @ a1d bkZ_noneP))))
		(theorem F pub bk_szAt ((L J M class)) #"x_at (bk_szG L J) M = bk_size L J M"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
				'(cases
					(!! eex m @ mEqTrd (Lsyl x_atCong (opsSym Lid)) @ mEqTrd
						(La1i @ bkG_xatSet (!! eximi e anr pTheNat) @ !! ax_gen c @ !! relationAt m2 s @ exp @
							Teqeqd (Lsyl (bi2i mSetEq) anr) (bkZ_sizeD (La1i mEqId) (Lsyl (bi2i mSetEq) anl)))
						(bkZ_sizeD (La1i mEqId) Lid))
					(mEqTrd bkG_xatNone @ opsSym @ Lsyl bkB_sizeMz @ Lsyl bkN_none @ ax_mp
						(!! eex b @ !! eximi m @ !! eex t @ Lsyl anr anl) con3))))
		(theorem F bkS_foldR ((G wff) (z set) (R R2 class) (n v set) (h #"G -> R = R2"))
			#"G -> (foldVal z R n v <-> foldVal z R2 n v)"
			(with-dummies (aux1)
				'(!! exeqd C @ aneq2d @ !! aleqd I @ imeq1d @ aneq2d @ !! aleqd n2 @ !! aleqd m2 @ !! aleqd v2
					@ !! aleqd w2 @ imeq2d @ imeq2d @ imeq1d @ !! exeqd p @ aneq2d @ Lsyl (!! eal p) h)))
		(theorem F bkS_congF ((G wff) (F F2 K class) (h #"G -> F = F2")) #"G -> bk_sum F K = bk_sum F2 K"
			'(!! mAbsCond i @ !! exeqd z @ !! exeqd e @ !! exeqd n @ !! exeqd v @ !! exeqd o @ aneq1d @
				aneq2d @ aneq2d @ bkS_foldR @ !! mAbsCond q @ !! exeqd s @ !! exeqd t @ aneq2d @ !! exeqd
				j @ !! exeqd o2 @ !! exeqd m @ !! exeqd p @ aneq2d @ aneq2d @ Lsyl Teqeq2 @ Taddeq2d @ !!
				mAbsCond k @ !! exeqd j2 @ !! exeqd b @ aneq1d @ aneq2d @ Lsyl wrW_atCongM h))
		(theorem F bkB_bszD ((G wff) (L J J2 class) (h #"G -> J = J2")) #"G -> bk_bsz L J = bk_bsz L J2"
			'(mEqTrd
				(bkS_congF @ !! mAbsCond q @ !! exeqd m @ !! exeqd s @ aneq2d @ Lsyl Teqeq2
					(bkZ_sizeD h (La1i mEqId))) (Lsyl bkS_cong (mSuccEqd (bkP_nD h)))))
		(theorem F bkS_zeros ((F K class) (bound i set)) #"A. i (x_at F i = mz) -> pNat K -> bk_sum F K = mz"
			'(!! interpIndD x y (Lsyl Teqeq1 bkS_cong) (Lsyl Teqeq1 bkS_cong) (Lsyl Teqeq1 bkS_cong)
				(Lsyl Teqeq1 bkS_cong) (La1i bk_sumZero)
				(exp @ mEqTrd (Lsyl bk_sumSucc anlr) @ mEqTrd
					(Taddeqd anr @ Lsyl (!! get i @ bi1d @ Teqeq1d (Lsyl x_atCong (bi2i mSetEq))) anll)
					(La1i (pAdd0 pZeroNat)))))
		(theorem F pub bk_bszAt ((L J class)) #"x_at (bk_bszG L) J = bk_bsz L J"
			(with-dummies (aux1 aux2)
				'(cases
					(!! eex j @ mEqTrd (Lsyl x_atCong (opsSym Lid)) @ mEqTrd
						(La1i @ bkG_xatSet (!! eximi e anr (bkS_nat (pSuccNat pTheNat))) @ !! ax_gen c @ !!
							relationAt j2 s @ exp @ Teqeqd (Lsyl (bi2i mSetEq) anr)
							(bkB_bszD (Lsyl (bi2i mSetEq) anl))) (bkB_bszD Lid))
					(mEqTrd bkG_xatNone @ opsSym @ Lsyl (mpi (pSuccNat pTheNat) bkS_zeros) @ !! iald i @
						mEqTrd (La1i bk_szAt) @ Lsyl bkB_sizeMz @ Lsyl bkB_nodeMz bkB_bodyMz))))
		# The slot table. Congruences of the slot forms
		(theorem F bkC_one ((G wff) (L L2 class) (h #"G -> L = L2")) #"G -> bytes_one L = bytes_one L2"
			'(!! mAbsCond p @ !! exeqd i @ !! exeqd b @ aneq2d @ aneq2d @ Lsyl Teqeq2 h))
		(theorem F bkC_cat ((G wff) (A A2 N B B2 class) (ha #"G -> A = A2") (hb #"G -> B = B2"))
			#"G -> bytes_cat A N B = bytes_cat A2 N B2"
			'(!! mAbsCond p @ !! exeqd i @ !! exeqd b @ aneq2d @ oreqd (Lsyl wrW_atCongM ha)
				(!! exeqd j @ aneq1d @ Lsyl wrW_atCongM hb)))
		(theorem F bkC_lo ((G wff) (X X2 class) (h #"G -> X = X2")) #"G -> wr_lo X = wr_lo X2"
			'(Lsyl wrCode_theCong @ !! mAbsCond r @ aneq2d @ Lsyl word_remCongT h))
		(theorem F bkC_hi ((G wff) (X X2 class) (h #"G -> X = X2")) #"G -> wr_hi X = wr_hi X2"
			'(Lsyl wrCode_theCong @ !! mAbsCond q @ aneq2d @ Teqeqd (Taddeqd (bkC_lo h) (La1i mEqId)) h))
		(define (bkC-H k) (if (= k 0) 'h (list 'bkC_hi (bkC-H (- k 1)))))
		(define (bkC-O k) (list 'bkC_one (if (= k 7) (bkC-H 7) (list 'bkC_lo (bkC-H k)))))
		(define (bkC-cat a b) (list 'bkC_cat a b))
		(theorem F bkC_le ((G wff) (X X2 class) (h #"G -> X = X2")) #"G -> wr_le64 X = wr_le64 X2"
			(bkC-cat (bkC-cat (bkC-cat (bkC-O 0) (bkC-O 1)) (bkC-cat (bkC-O 2) (bkC-O 3)))
				(bkC-cat (bkC-cat (bkC-O 4) (bkC-O 5)) (bkC-cat (bkC-O 6) (bkC-O 7)))))
		(theorem F bkC_movI ((G wff) (R X X2 class) (h #"G -> X = X2")) #"G -> bk_eMovI R X = bk_eMovI R X2"
			'(bkC_cat (La1i mEqId) (bkC_le h)))
		(theorem F bkC_hiG ((G wff) (S S2 class) (h #"G -> S = S2")) #"G -> bk_hi S = bk_hi S2"
			'(!! mAbsCond x @ oreqd (aneq1d (Lsyl word_ltCongL h)) (aneq1d (noteqd (Lsyl word_ltCongL h)))))
		(theorem F bkC_loG ((G wff) (S S2 class) (h #"G -> S = S2")) #"G -> bk_lo S = bk_lo S2"
			'(Lsyl wrCode_theCong @ !! mAbsCond l @ aneq2d @ Teqeqd
				(Taddeqd (Tmuleq2d (bkC_hiG h)) (La1i mEqId)) h))
		(theorem F bkC_e3 ((G wff) (B B2 C D D2 class) (hb #"G -> B = B2") (hd #"G -> D = D2"))
			#"G -> bk_e3 B C D = bk_e3 B2 C D2"
			'(bkC_cat (bkC_cat (bkC_cat (bkC_one hb) (La1i mEqId)) (bkC_one hd)) (La1i mEqId)))
		(theorem F bkC_movR ((G wff) (S S2 D D2 class) (hs #"G -> S = S2") (hd #"G -> D = D2"))
			#"G -> bk_eMovR S D = bk_eMovR S2 D2"
			'(bkC_e3 (Taddeq2d (Taddeqd (Tmuleq2d (bkC_hiG hs)) (bkC_hiG hd)))
				(Taddeq2d (Taddeqd (Tmuleq2d (bkC_loG hs)) (bkC_loG hd)))))
		(theorem F bkC_add ((G wff) (S S2 D class) (hs #"G -> S = S2")) #"G -> bk_eAdd S D = bk_eAdd S2 D"
			'(bkC_e3 (Taddeq2d (Taddeqd (Tmuleq2d (bkC_hiG hs)) (La1i mEqId)))
				(Taddeq2d (Taddeqd (Tmuleq2d (bkC_loG hs)) (La1i mEqId)))))
		(theorem F bkC_sub ((G wff) (S S2 D class) (hs #"G -> S = S2")) #"G -> bk_eSub S D = bk_eSub S2 D"
			'(bkC_e3 (Taddeq2d (Taddeqd (Tmuleq2d (bkC_hiG hs)) (La1i mEqId)))
				(Taddeq2d (Taddeqd (Tmuleq2d (bkC_loG hs)) (La1i mEqId)))))
		(theorem F bkC_jrcxz ((G wff) (B B2 class) (h #"G -> B = B2")) #"G -> bk_eJrcxz B = bk_eJrcxz B2"
			'(bkC_cat (bkC_cat (La1i mEqId) (bkC_one h)) (La1i mEqId)))
		(theorem F bkC_regOf ((G wff) (K M X X2 class) (h #"G -> X = X2"))
			#"G -> bk_regOf K M X = bk_regOf K M X2"
			'(Taddeq2d @ Lsyl wrCode_theCong @ !! mAbsCond s @ aneq2d @ !! exeqd n @ aneq1d @ Teqeq1d h))
		(theorem F bkC_atL ((G wff) (L L2 J class) (h #"G -> L = L2")) #"G -> bk_at L J = bk_at L2 J"
			'(!! mAbsCond z @ !! exeqd j @ !! exeqd x @ aneq1d @ aneq2d @ !! exeqd l @ !! exeqd r @ !!
				exeqd x2 @ aneq1d @ aneq1d @ !! exeqd z2 @ !! exeqd j2 @ aneq1d @ aneq1d @ Lsyl Teqeq2 h))
		(theorem F bkC_tgt ((G wff) (L J M X X2 class) (h #"G -> X = X2"))
			#"G -> bk_tgt L J M X = bk_tgt L J M X2"
			'(Lsyl wrCode_theCong @ !! mAbsCond j @ aneq2d @ aneq2d @ Lsyl Teqeq2 @ !! mAbsCond z @ !!
				exeqd n @ !! exeqd i @ !! exeqd v @ !! exeqd s @ !! exeqd k @ aneq1d @ aneq1d @ aneq1d @
				Teqeq1d h))
		(theorem F bkC_jcode
			((G wff) (L J M X X2 A A2 O O2 Q E class) (hx #"G -> X = X2") (ha #"G -> A = A2")
				(ho #"G -> O = O2"))
			#"G -> (bk_jcode L J M X A O Q E <-> bk_jcode L J M X2 A2 O2 Q E)"
			(mm1-proof
				(let*
					((N '(Lsyl bkZ_lenCong ha))
						(N2 '(sylc pAddEq (Lsyl bkZ_lenCong ha) (Lsyl bkZ_lenCong ha))))
					(refine
						`(oreqd
							(oreqd
								(oreqd (!! exeqd t (aneqd (aneqd (Lsyl xBelowBound ,N) (Lsyl Teqeq2 (Taddeqd ho (La1i mEqId)))) (Lsyl Teqeq2 (bkC_movR (bkC_regOf (bkC_atL ha)) (La1i mEqId))))) (!! exeqd t (aneq1d (aneqd (Lsyl xBelowBound ,N) (Lsyl Teqeq2 (Taddeqd ho (Taddeqd ,N (La1i mEqId))))))))
								(aneqd (Lsyl Teqeq2 (Taddeqd ho ,N2)) (Lsyl Teqeq2 (bkC_movI (Taddeq2d (Tmuleq2d (Lsyl bkS_cong (bkC_tgt hx))))))))
							(aneq1d (Lsyl Teqeq2 (Taddeqd ho (Taddeqd ,N2 (La1i mEqId))))))))))
		# Phase constants are distinct
		(theorem F bkT_neOf ((A B class) (na #"pNat A") (lt #"paLT A B")) #"~ A = B"
			'(mt (mpbird (Lsyl ordLtCongR Lid) (La1i lt)) (ordIrrefl na)))
		(define bkI-nat '(pZeroNat tu1 tu2 (gd1 tu1) tu4))
		(define bkI-s
			'((mpbi (ordLtCongR wrW_s0) (ordLtSuccSelf pZeroNat))
				(mpbi (ordLtCongR wrW_s1) (ordLtSuccSelf tu1)) (mpbi (ordLtCongR wrW_s2) (ordLtSuccSelf tu2))
				(mpbi (ordLtCongR wrW_s3) (ordLtSuccSelf (gd1 tu1)))))
		(define (bkI-lt a b)
			(if (= b (+ a 1)) (mm1-nth a bkI-s)
				(list 'ordTrans (mm1-nth a bkI-nat) (mm1-nth a bkI-s) (bkI-lt (+ a 1) b))))
		(define (bkI-ne a b)
			(if (< a b) (list 'bkT_neOf (mm1-nth a bkI-nat) (bkI-lt a b))
				(list 'mt 'ir_eqcom (list 'bkT_neOf (mm1-nth b bkI-nat) (bkI-lt b a)))))
		# `G -> C` from `Q = q_a` and `Q = q_b` for distinct phases
		(define (bkI-qne a b qa qb)
			(list 'sylc 'absurd (list 'La1i (bkI-ne a b)) (list 'sylc 'ir_eqtr3 qa qb)))
		(define (bkOr ps) (foldl (cdr ps) (car ps) (lambda (acc p) (list 'eord acc p))))
		(define (bkOri ps) (foldl (cdr ps) (car ps) (lambda (acc p) (list 'eori acc p))))
		(define (bkL acc g) (list 'Lsyl acc g))
		# The operation slots: phase `Q` and the tag of `f` select the slot, the arguments of `a` its registers
		(def F local bkI_op ((L J M Q E class) (f a set) (dummy l s v x y set)) wff
			#"(E. l ((f = ir_fConst1 l \/ f = ir_fConst64 l) /\ (Q = mz /\ E = bk_eMovI (bk_reg (pAdd (bk_k L J) M)) l)) \/ E. v E. s (f = ir_fAddr v s /\ (Q = mz /\ E = bk_eNop))) \/ E. x E. y (a = ir_l2 x y /\ ( (((f = ir_fAdd64 \/ f = ir_fSub64) \/ f = ir_fEq64) /\ (Q = mz /\ E = bk_eMovR (bk_regOf (bk_k L J) M x) x_rcx) \/ f = ir_fAdd64 /\ (Q = u1 /\ E = bk_eAdd (bk_regOf (bk_k L J) M y) x_rcx)) \/ (f = ir_fSub64 \/ f = ir_fEq64) /\ (Q = u1 /\ E = bk_eSub (bk_regOf (bk_k L J) M y) x_rcx) \/ (f = ir_fAdd64 \/ f = ir_fSub64) /\ (Q = u2 /\ E = bk_eMovR x_rcx (bk_reg (pAdd (bk_k L J) M)))) \/ f = ir_fEq64 /\ (((Q = u2 /\ E = bk_eMovI (bk_reg (pAdd (bk_k L J) M)) u1) \/ (Q = Tb1 u1 /\ E = bk_eJrcxz (Tb0 (Tb1 (Tb0 (Tb0 u1)))))) \/ (Q = u4 /\ E = bk_eMovI (bk_reg (pAdd (bk_k L J) M)) mz)))")
		(define (bkI-not2 i si j sj k sk)
			(list 'Lsyl '(bi2i notor) (list 'iand (bkZ-tne i si j sj) (bkZ-tne i si k sk))))
		(define (bkI-not3 i si)
			(list 'Lsyl '(bi2i notor)
				(list 'iand (bkI-not2 i si 3 'ir_czIsSet 4 'ir_czIsSet) (bkZ-tne i si 2 'ir_czIsSet))))
		(theorem F bkI_t01 ((f l v s set)) #"(f = ir_fConst1 l \/ f = ir_fConst64 l) -> ~ f = ir_fAddr v s"
			(list 'eori (bkZ-tne 0 'ir_setIsSet 8 sem-S2) (bkZ-tne 1 'ir_setIsSet 8 sem-S2)))
		(theorem F bkI_t02 ((f l set))
			#"(f = ir_fConst1 l \/ f = ir_fConst64 l) -> ~ ((f = ir_fAdd64 \/ f = ir_fSub64) \/ f = ir_fEq64)"
			(list 'eori (bkI-not3 0 'ir_setIsSet) (bkI-not3 1 'ir_setIsSet)))
		(theorem F bkI_t12 ((f v s set))
			#"f = ir_fAddr v s -> ~ ((f = ir_fAdd64 \/ f = ir_fSub64) \/ f = ir_fEq64)"
			(bkI-not3 8 sem-S2))
		(theorem F bkI_t34 ((f set)) #"f = ir_fAdd64 -> ~ (f = ir_fSub64 \/ f = ir_fEq64)"
			(bkI-not2 3 'ir_czIsSet 4 'ir_czIsSet 2 'ir_czIsSet))
		(theorem F bkI_lEq ((f l l2 set))
			#"(f = ir_fConst1 l \/ f = ir_fConst64 l) -> (f = ir_fConst1 l2 \/ f = ir_fConst64 l2) -> l = l2"
			(list 'eori
				(list 'eord
					'(exp
						(Lsyl anr
							(Lsyl (ir_pairInjC ir_czIsSet ir_setIsSet ir_czIsSet ir_setIsSet)
								(sylc ir_eqtr3 anl anr))))
					(list 'exp
						(list 'sylc 'absurd (list 'Lsyl (bkZ-tne 0 'ir_setIsSet 1 'ir_setIsSet) 'anl) 'anr)))
				(list 'eord
					(list 'exp
						(list 'sylc 'absurd (list 'Lsyl (bkZ-tne 1 'ir_setIsSet 0 'ir_setIsSet) 'anl) 'anr))
					'(exp
						(Lsyl anr
							(Lsyl (ir_pairInjC ir_n1IsSet ir_setIsSet ir_n1IsSet ir_setIsSet)
								(sylc ir_eqtr3 anl anr)))))))
		(theorem F bkI_l2 ((q a w a2 w2 set)) #"q = ir_l2 a w -> q = ir_l2 a2 w2 -> a2 = a /\ w2 = w"
			(let*
				((s1
						'(Lsyl
							(ir_pairInjC ir_setIsSet (ir_pairIsSet ir_setIsSet ir_czIsSet) ir_setIsSet
								(ir_pairIsSet ir_setIsSet ir_czIsSet)) (sylc ir_eqtr3 anl anr))))
				`(exp
					(iand (opsSym (Lsyl anl ,s1))
						(opsSym
							(Lsyl anl
								(Lsyl (ir_pairInjC ir_setIsSet ir_czIsSet ir_setIsSet ir_czIsSet) (Lsyl anr ,s1))))))))
		# `G -> bkI_op .. f a -> C`, from `(h j g q e t w)` proving each slot `j` with accessors to `G`, the phase, the slot
		# form, the tag of `f` and `a = ir_l2 x y`; `sfx` names the bound variables
		(define (bkI-opT sfx h)
			(let* ((n (lambda (s) (string->symbol (string-append s sfx)))))
				(list 'eord
					(list 'eord
						(list 'Lcom12
							(list '!! 'eex (n "l")
								(list 'Lcom12 (list 'exp (h 0 'anl '(Lsyl anrl anr) '(Lsyl anrr anr) '(Lsyl anl anr) #false)))))
						(list 'Lcom12
							(list '!! 'eex (n "v")
								(list '!! 'eex (n "s") (list 'Lcom12 (list 'exp (h 1 'anl '(Lsyl anrl anr) '(Lsyl anrr anr) '(Lsyl anl anr) #false)))))))
					(list 'Lcom12
						(list '!! 'eex (n "x")
							(list '!! 'eex (n "y")
								(list 'Lcom12 (list 'exp (list 'Lmpd 'anr (list 'eord (list 'exp (list 'Lmpd '(Lsyl anr anr) (bkOr (map (lambda (k) (list 'exp (h k 'an3l '(Lsyl anrl anr) '(Lsyl anrr anr) '(Lsyl anl anr) '(Lsyl anl anlr)))) '(2 3 4 5))))) (list 'exp (list 'Lmpd '(Lsyl anr anr) (bkOr (map (lambda (k) (list 'exp (h k 'an3l '(Lsyl anl anr) '(Lsyl anr anr) '(Lsyl anl anlr) #false))) '(6 7 8)))))))))))))))
		(define (bkI-opT%m sfx h)
			(mm1-lazy
				(let* ((n (lambda (s) (string->symbol (string-append s sfx)))))
					(tac-bind
						(tac-bind
							(tac-bind
								(tac-bind (tac-bind (tac-bind (mm1-call h 0 'anl '(Lsyl anrl anr) '(Lsyl anrr anr) '(Lsyl anl anr) #false) (lambda (%v1) (tac-return (list 'exp %v1)))) (lambda (%v2) (tac-return (list 'Lcom12 %v2)))) (lambda (%v3) (tac-return (list '!! 'eex (n "l") %v3))))
								(lambda (%v4) (tac-return (list 'Lcom12 %v4))))
							(lambda (%v10)
								(tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call h 1 'anl '(Lsyl anrl anr) '(Lsyl anrr anr) '(Lsyl anl anr) #false) (lambda (%v5) (tac-return (list 'exp %v5)))) (lambda (%v6) (tac-return (list 'Lcom12 %v6)))) (lambda (%v7) (tac-return (list '!! 'eex (n "s") %v7)))) (lambda (%v8) (tac-return (list '!! 'eex (n "v") %v8)))) (lambda (%v9) (tac-return (list 'Lcom12 %v9)))) (lambda (%v11) (tac-return (list 'eord %v10 %v11))))))
						(lambda (%v28)
							(tac-bind
								(tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (mm1-map (mm1-efn (lambda (k) (mm1-lazy (tac-bind (mm1-call h k 'an3l '(Lsyl anrl anr) '(Lsyl anrr anr) '(Lsyl anl anr) '(Lsyl anl anlr)) (lambda (%v12) (tac-return (list 'exp %v12))))))) '(2 3 4 5)) (lambda (%v13) (tac-return (bkOr %v13)))) (lambda (%v14) (tac-return (list 'Lmpd '(Lsyl anr anr) %v14)))) (lambda (%v15) (tac-return (list 'exp %v15)))) (lambda (%v20) (tac-bind (tac-bind (tac-bind (tac-bind (mm1-map (mm1-efn (lambda (k) (mm1-lazy (tac-bind (mm1-call h k 'an3l '(Lsyl anl anr) '(Lsyl anr anr) '(Lsyl anl anlr) #false) (lambda (%v16) (tac-return (list 'exp %v16))))))) '(6 7 8)) (lambda (%v17) (tac-return (bkOr %v17)))) (lambda (%v18) (tac-return (list 'Lmpd '(Lsyl anr anr) %v18)))) (lambda (%v19) (tac-return (list 'exp %v19)))) (lambda (%v21) (tac-return (list 'eord %v20 %v21)))))) (lambda (%v22) (tac-return (list 'Lmpd 'anr %v22)))) (lambda (%v23) (tac-return (list 'exp %v23)))) (lambda (%v24) (tac-return (list 'Lcom12 %v24)))) (lambda (%v25) (tac-return (list '!! 'eex (n "y") %v25)))) (lambda (%v26) (tac-return (list '!! 'eex (n "x") %v26)))) (lambda (%v27) (tac-return (list 'Lcom12 %v27))))
								(lambda (%v29) (tac-return (list 'eord %v28 %v29)))))))))
		(define bkI-opQ '(0 0 0 1 1 2 2 3 4))
		(define (bkI-opTag i j ti tj)
			(if (= i 0) (list 'sylc 'absurd (list 'Lsyl (if (= j 1) 'bkI_t01 'bkI_t02) ti) tj)
				(if (= i 1) (list 'sylc 'absurd (list 'Lsyl 'bkI_t12 ti) tj)
					(if (= i 3) (list 'sylc 'absurd (list 'Lsyl 'bkI_t34 ti) tj)
						(list 'sylc 'absurd (list 'Lsyl 'bkZ_asNotEq ti) tj)))))
		# `E = F` from slot `i` of `E` (accessors through `g`) and slot `j` of `F`
		(define (bkI-opPair i qe ee te we j g qf ef tf wf) (define qi (mm1-nth i bkI-opQ))
			(define qj (mm1-nth j bkI-opQ)) (define (up a) (bkL a g))
			(if (not (= qi qj)) (bkI-qne qi qj (up qe) qf)
				(if (< i j) (bkI-opTag i j (up te) tf)
					(if (< j i) (bkI-opTag j i tf (up te))
						(if (= i 0)
							(list 'mEqTrd (up ee)
								(list 'mEqTrd (list 'bkC_movI (list 'sylc 'bkI_lEq (up te) tf)) (list 'opsSym ef)))
							(if (= i 2)
								(list 'mEqTrd (up ee) (list 'mEqTrd (list 'bkC_movR (list 'bkC_regOf (list 'opsSym (list 'Lsyl 'anl (list 'sylc 'bkI_l2 (up we) wf)))) '(La1i mEqId)) (list 'opsSym ef)))
								(if (= i 3) (list 'mEqTrd (up ee) (list 'mEqTrd (list 'bkC_add (list 'bkC_regOf (list 'opsSym (list 'Lsyl 'anr (list 'sylc 'bkI_l2 (up we) wf))))) (list 'opsSym ef))) (if (= i 4) (list 'mEqTrd (up ee) (list 'mEqTrd (list 'bkC_sub (list 'bkC_regOf (list 'opsSym (list 'Lsyl 'anr (list 'sylc 'bkI_l2 (up we) wf))))) (list 'opsSym ef))) (list 'mEqTrd (up ee) (list 'opsSym ef))))))))))
		(theorem F bkI_opFun ((L J M Q E F class) (f a set))
			#"bkI_op L J M Q E f a -> bkI_op L J M Q F f a -> E = F"
			(list 'Lcom12
				(bkI-opT ""
					(lambda (i g qe ee te we)
						(list 'Lmpd g
							(bkI-opT "2" (lambda (j g2 qf ef tf wf) (bkI-opPair i (bkL qe 'Lid) (bkL ee 'Lid) (if te (bkL te 'Lid) #false) (if we (bkL we 'Lid) #false) j g2 qf ef tf wf))))))))
		# Jump slots: phase `O + r` with `r` below the jump size selects the slot
		(theorem F bkJ_ltAdd ((X Y class)) #"pNat X -> paLT mz Y -> paLT X (pAdd X Y)"
			'(exp @ mpbird (Lsyl word_ltCongL (opsSym (Lsyl pAdd0 anl)))
				(bkT_syl3 wrW_ltAddL (La1i pZeroNat) anl anr)))
		(define (bkJ-T sfx h)
			(let* ((t (string->symbol (string-append "t" sfx))))
				(bkOr
					(list
						(list 'Lcom12
							(list '!! 'eex t
								(list 'Lcom12 (list 'exp (h 1 'anl '(Lsyl anlr anr) '(Lsyl anr anr) '(Lsyl anll anr))))))
						(list 'Lcom12
							(list '!! 'eex t
								(list 'Lcom12 (list 'exp (h 2 'anl '(Lsyl anlr anr) '(Lsyl anr anr) '(Lsyl anll anr))))))
						(list 'exp (h 3 'anl '(Lsyl anl anr) '(Lsyl anr anr) #false))
						(list 'exp (h 4 'anl '(Lsyl anl anr) '(Lsyl anr anr) #false))))))
		(define (bkJ-T%m sfx h)
			(mm1-lazy
				(let* ((t (string->symbol (string-append "t" sfx))))
					(tac-bind
						(tac-bind
							(tac-bind
								(tac-bind (tac-bind (tac-bind (mm1-call h 1 'anl '(Lsyl anlr anr) '(Lsyl anr anr) '(Lsyl anll anr)) (lambda (%v30) (tac-return (list 'exp %v30)))) (lambda (%v31) (tac-return (list 'Lcom12 %v31)))) (lambda (%v32) (tac-return (list '!! 'eex t %v32))))
								(lambda (%v33) (tac-return (list 'Lcom12 %v33))))
							(lambda (%v40)
								(tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call h 2 'anl '(Lsyl anlr anr) '(Lsyl anr anr) '(Lsyl anll anr)) (lambda (%v34) (tac-return (list 'exp %v34)))) (lambda (%v35) (tac-return (list 'Lcom12 %v35)))) (lambda (%v36) (tac-return (list '!! 'eex t %v36)))) (lambda (%v37) (tac-return (list 'Lcom12 %v37)))) (lambda (%v41) (tac-bind (tac-bind (mm1-call h 3 'anl '(Lsyl anl anr) '(Lsyl anr anr) #false) (lambda (%v38) (tac-return (list 'exp %v38)))) (lambda (%v42) (tac-bind (tac-bind (mm1-call h 4 'anl '(Lsyl anl anr) '(Lsyl anr anr) #false) (lambda (%v39) (tac-return (list 'exp %v39)))) (lambda (%v43) (tac-return (list %v40 %v41 %v42 %v43))))))))))
						(lambda (%v44) (tac-return (bkOr %v44)))))))
		(define (bkJ-nt w) (list 'Lsyl 'bNatCv (list 'Lsyl 'anl w)))
		(define (bkJ-nr i w)
			(if (= i 1) (bkJ-nt w)
				(if (= i 2) (list 'sylc 'pAddNat '(La1i pTheNat) (bkJ-nt w))
					(if (= i 3) '(La1i (Tb0Nat pTheNat)) '(La1i (pAddNat (Tb0Nat pTheNat) tu1))))))
		(define (bkJ-lt i w)
			(if (= i 1)
				(list 'bkT_syl3 'wrW_ltAddR (bkJ-nt w) '(La1i tu2)
					(list 'bkT_syl3 'wrW_ltAddR (bkJ-nt w) '(La1i pTheNat) (list 'Lsyl 'anr w)))
				(if (= i 2)
					(list 'bkT_syl3 'wrW_ltAddR (bkJ-nr 2 w) '(La1i tu2)
						(list 'bkT_syl3 'wrW_ltAddL (bkJ-nt w) '(La1i pTheNat) (list 'Lsyl 'anr w)))
					(if (= i 3) '(La1i (bkJ_ltAdd (Tb0Nat pTheNat) bkT_lt0u2))
						(list 'La1i (list 'wrW_ltAddL 'tu1 '(Tb0Nat pTheNat) (mm1-nth 1 bkI-s)))))))
		(define (bkJ-con a b wl wh r) (define ntl (bkJ-nt wl)) (define ltl (list 'Lsyl 'anr wl))
			(define dA '(Daddass (La1i pTheNat) (La1i pTheNat) (La1i tu1)))
			(if (= a 1)
				(if (= b 2) (list 'word_noUp ntl (bkJ-nt wh) ltl (list 'opsSym r))
					(if (= b 3) (list 'word_noUp ntl '(La1i pTheNat) ltl (list 'opsSym r))
						(list 'word_noUp ntl '(La1i (pAddNat pTheNat tu1)) ltl
							(list 'mEqTrd (list 'opsSym dA) (list 'opsSym r)))))
				(if (= a 2)
					(if (= b 3)
						(list 'word_noUp ntl '(La1i pZeroNat) ltl
							(list 'mEqTrd '(Dadd02 (La1i pTheNat))
								(list 'opsSym (list 'wrLe_cancelD ntl '(La1i pTheNat) '(La1i pTheNat) r))))
						(list 'word_noUp ntl '(La1i tu1) ltl
							(list 'opsSym
								(list 'wrLe_cancelD ntl '(La1i (pAddNat pTheNat tu1)) '(La1i pTheNat) (list 'mEqTrd r dA)))))
					(list 'word_noUp '(La1i (Tb0Nat pTheNat)) '(La1i pZeroNat)
						(list 'La1i (list 'bkJ_ltAdd '(Tb0Nat pTheNat) (mm1-nth 0 bkI-s)))
						(list 'mEqTrd '(Dadd02 (La1i (pAddNat (Tb0Nat pTheNat) tu1))) (list 'opsSym r))))))
		(theorem F bkJ_range
			((G wff) (L J M X A O Q E class) (no #"G -> pNat O") (h #"G -> bk_jcode L J M X A O Q E"))
			#"G -> paLT Q (pAdd O (bk_jsz A)) /\ ~ paLT Q O"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28)
				(list 'Lmpd 'h
					(bkJ-T ""
						(lambda (i g q e w) (define nr (bkJ-nr i w)) (define nO (list 'Lsyl 'no g))
							(list 'iand
								(list 'mpbird (list 'Lsyl 'word_ltCongL q) (list 'bkT_syl3 'wrW_ltAddL nr nO (bkJ-lt i w)))
								(list 'inotda (list 'word_noUp (list 'anwl (list 'mpbird (list 'Lsyl 'bNatCong q) (list 'sylc 'pAddNat nO nr))) (list 'anwl nr) 'anr (list 'anwl (list 'opsSym q))))))))))
		(theorem F bkJ_fun
			((G wff) (L J M X A O Q E F class) (no #"G -> pNat O") (he #"G -> bk_jcode L J M X A O Q E")
				(hf #"G -> bk_jcode L J M X A O Q F"))
			#"G -> E = F"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30 aux31 aux32 aux33 aux34 aux35 aux36 aux37 aux38 aux39 aux40 aux41 aux42 aux43 aux44)
				(list 'Lmpd 'he
					(bkJ-T ""
						(lambda (i g qe ee we)
							(list 'Lmpd (bkL 'hf g)
								(bkJ-T "2" (lambda (j g2 qf ef wf) (define (up a) (bkL a g2)) (define r (list 'wrLe_cancelD (bkJ-nr i (if we (up we) #false)) (bkJ-nr j wf) (bkL (bkL 'no g) g2) (list 'sylc 'ir_eqtr3 (up qe) qf))) (if (= i j) (if (= i 1) (list 'mEqTrd (up ee) (list 'mEqTrd (list 'bkC_movR (list 'bkC_regOf (list 'bkP_atD r)) (list 'Taddeq2d (list 'Taddeq2d r))) (list 'opsSym ef))) (if (= i 2) (let* ((tt (list 'wrLe_cancelD (bkJ-nt (up we)) (bkJ-nt wf) '(La1i pTheNat) r))) (list 'mEqTrd (up ee) (list 'mEqTrd (list 'bkC_movR (list 'Taddeq2d (list 'Taddeq2d tt)) (list 'Taddeq2d tt)) (list 'opsSym ef)))) (list 'mEqTrd (up ee) (list 'opsSym ef)))) (if (< i j) (bkJ-con i j (if we (up we) #false) wf r) (bkJ-con j i wf (if we (up we) #false) (list 'opsSym r))))))))))))
		# Exit and branch slots
		(def F local bkI_ex ((L J M Q E class) (x set)) wff
			#"((Q = mz /\ E = bk_eMovR (bk_regOf (bk_k L J) M x) x_rdi) \/ (Q = u1 /\ E = bk_eMovI x_rax x_exitNr)) \/ (Q = u2 /\ E = bk_eSys)")
		(theorem F bkI_exFun ((L J M Q E F class) (x set))
			#"bkI_ex L J M Q E x -> bkI_ex L J M Q F x -> E = F"
			(bkOri
				(map
					(lambda (i)
						(bkOr
							(map
								(lambda (j) (list 'exp (if (= i j) '(mEqTrd (Lsyl anr anl) (opsSym (Lsyl anr anr))) (bkI-qne i j '(Lsyl anl anl) '(Lsyl anl anr)))))
								'(0 1 2)))) '(0 1 2))))
		(def F local bkI_br ((L J M Q E class) (x x1 a1 x2 a2 set)) wff
			#"(((Q = mz /\ E = bk_eMovR (bk_regOf (bk_k L J) M x) x_rcx) \/ (Q = u1 /\ E = bk_eJrcxz (pAdd (pMul (Tb0 (Tb0 (Tb1 (Tb0 u1)))) (bk_len a1)) (Tb0 (Tb0 (Tb1 (Tb1 u1))))))) \/ bk_jcode L J M x1 a1 u2 Q E) \/ bk_jcode L J M x2 a2 (pAdd u2 (bk_jsz a1)) Q E")
		(define bkI-bO '((La1i tu2) (La1i (pAddNat tu2 bkZ_jszNat))))
		(define (bkI-bLt q b)
			(if (= b 2) (list 'La1i (bkI-lt q 2))
				(list 'La1i (list 'wrW_ltAddR (mm1-nth q bkI-nat) 'bkZ_jszNat (bkI-lt q 2)))))
		(define (bkI-bQJ q x b y)
			(list 'sylc 'absurd (list 'Lsyl 'anr (list 'bkJ_range (mm1-nth (- b 2) bkI-bO) y))
				(list 'mpbird (list 'Lsyl 'word_ltCongL (list 'Lsyl 'anl x)) (bkI-bLt q b))))
		(define (bkI-bPair i x j y)
			(if (= i j)
				(if (< i 2) '(mEqTrd (Lsyl anr anl) (opsSym (Lsyl anr anr)))
					(list 'bkJ_fun (mm1-nth (- i 2) bkI-bO) x y))
				(if (< i 2) (if (< j 2) (bkI-qne i j '(Lsyl anl anl) '(Lsyl anl anr)) (bkI-bQJ i x j y))
					(if (< j 2) (bkI-bQJ j y i x)
						(if (= i 2)
							(list 'sylc 'absurd (list 'Lsyl 'anr (list 'bkJ_range (mm1-nth 1 bkI-bO) y))
								(list 'Lsyl 'anl (list 'bkJ_range (mm1-nth 0 bkI-bO) x)))
							(list 'sylc 'absurd (list 'Lsyl 'anr (list 'bkJ_range (mm1-nth 1 bkI-bO) x))
								(list 'Lsyl 'anl (list 'bkJ_range (mm1-nth 0 bkI-bO) y))))))))
		(theorem F bkI_brFun ((L J M Q E F class) (x x1 a1 x2 a2 set))
			#"bkI_br L J M Q E x x1 a1 x2 a2 -> bkI_br L J M Q F x x1 a1 x2 a2 -> E = F"
			(bkOri
				(map (lambda (i) (bkOr (map (lambda (j) (list 'exp (bkI-bPair i 'anl j 'anr))) '(0 1 2 3))))
					'(0 1 2 3))))
		# Slot bodies in the node arguments
		(theorem F bkI_opD ((G wff) (L J M Q E class) (f g a b set) (hf #"G -> f = g") (ha #"G -> a = b"))
			#"G -> (bkI_op L J M Q E f a <-> bkI_op L J M Q E g b)"
			(mm1-proof
				(let* ((F% '(Teqeq1d hf)) (A '(Teqeq1d ha)))
					(refine
						`(oreqd
							(oreqd (!! exeqd l (aneq1d (oreqd ,F% ,F%)))
								(!! exeqd v (!! exeqd s (aneq1d ,F%))))
							(!! exeqd x
								(!! exeqd y (oreqd (aneqd ,A (oreqd (oreqd (oreqd (aneq1d (oreqd (oreqd ,F% ,F%) ,F%)) (aneq1d ,F%)) (aneq1d (oreqd ,F% ,F%))) (aneq1d (oreqd ,F% ,F%)))) (aneq1d ,F%)))))))))
		(theorem F bkI_exD ((G wff) (L J M Q E class) (x y set) (h #"G -> x = y"))
			#"G -> (bkI_ex L J M Q E x <-> bkI_ex L J M Q E y)"
			'(oreqd (oreqd (aneq2d (Lsyl Teqeq2 (bkC_movR (bkC_regOf h) (La1i mEqId)))) biidd) biidd))
		(theorem F bkI_brD
			((G wff) (L J M Q E class) (x x1 a1 x2 a2 y y1 b1 y2 b2 set) (h0 #"G -> x = y")
				(h1 #"G -> x1 = y1") (h2 #"G -> a1 = b1") (h3 #"G -> x2 = y2") (h4 #"G -> a2 = b2"))
			#"G -> (bkI_br L J M Q E x x1 a1 x2 a2 <-> bkI_br L J M Q E y y1 b1 y2 b2)"
			'(oreqd
				(oreqd
					(oreqd (aneq2d (Lsyl Teqeq2 (bkC_movR (bkC_regOf h0) (La1i mEqId))))
						(aneq2d
							(Lsyl Teqeq2 (bkC_jrcxz (Taddeqd (Tmuleq2d (Lsyl bkZ_lenCong h2)) (La1i mEqId))))))
					(bkC_jcode h1 h2 (La1i mEqId))) (bkC_jcode h3 h4 (Taddeq2d (Lsyl bkZ_jszCong h2)))))
		(theorem F bkI_brInj ((x x1 a1 x2 a2 y y1 b1 y2 b2 set))
			#"ir_br x (ir_jmp x1 a1) (ir_jmp x2 a2) = ir_br y (ir_jmp y1 b1) (ir_jmp y2 b2) -> (y =s x /\ (y1 =s x1 /\ b1 =s a1)) /\ (y2 =s x2 /\ b2 =s a2)"
			(let*
				((s2
						(list 'Lsyl
							(list 'ir_pairInjC 'ir_setIsSet (list 'ir_pairIsSet bkZ-JS bkZ-JS) 'ir_setIsSet
								(list 'ir_pairIsSet bkZ-JS bkZ-JS))
							(list 'Lsyl 'anr (list 'ir_pairInjC (sem-nS 2) bkZ-BS (sem-nS 2) bkZ-BS)))))
				(let* ((s3 (list 'Lsyl (list 'ir_pairInjC bkZ-JS bkZ-JS bkZ-JS bkZ-JS) (list 'Lsyl 'anr s2))))
					(list 'iand
						(list 'iand (list 'Lsyl 'eqcom (list 'Lsyl '(bi1i mSetEq) (list 'Lsyl 'anl s2)))
							(list 'Lsyl 'sem_injJ (list 'Lsyl 'anl s3)))
						(list 'Lsyl 'sem_injJ (list 'Lsyl 'anr s3))))))
		(define (bkI-ex vs b) (if (null? vs) b (list '!! 'eex (car vs) (bkI-ex (cdr vs) b))))
		(define bkI-vE '((f a k) (x) (x a) (x x1 a1 x2 a2)))
		(define bkI-vF '((f2 a3 k2) (z) (z a3) (z z1 b1 z2 b2)))
		(define bkI-EQ '(sylc ir_eqtr3 (Lsyl anl anl) (Lsyl anl anr)))
		(define bkI-ne
			'((#false sem_neOX sem_neOJ bkZ_neOB)
				((mt ir_eqcom sem_neOX) #false (mt ir_eqcom sem_neJX) bkZ_neXB)
				((mt ir_eqcom sem_neOJ) sem_neJX #false bkZ_neJB)
				((mt ir_eqcom bkZ_neOB) (mt ir_eqcom bkZ_neXB) (mt ir_eqcom bkZ_neJB) #false)))
		(define (bkI-c a) (list 'Lsyl '(bi2i mSetEq) a))
		(define (bkI-same i) (define I (list 'Lsyl 'bkI_brInj bkI-EQ))
			(if (= i 0)
				(list 'sylc 'bkI_opFun '(Lsyl anr anl)
					(list 'mpbid
						(list 'bkI_opD (bkI-c (list 'Lsyl 'anll (list 'Lsyl 'sem_injO bkI-EQ)))
							(bkI-c (list 'Lsyl 'anlr (list 'Lsyl 'sem_injO bkI-EQ)))) '(Lsyl anr anr)))
				(if (= i 1)
					(list 'sylc 'bkI_exFun '(Lsyl anr anl)
						(list 'mpbid (list 'bkI_exD (bkI-c (list 'Lsyl 'sem_injX bkI-EQ))) '(Lsyl anr anr)))
					(if (= i 2)
						(list 'bkJ_fun '(La1i pZeroNat) '(Lsyl anr anl)
							(list 'mpbid
								(list 'bkC_jcode (bkI-c (list 'Lsyl 'anl (list 'Lsyl 'sem_injJ bkI-EQ))) (bkI-c (list 'Lsyl 'anr (list 'Lsyl 'sem_injJ bkI-EQ))) '(La1i mEqId))
								'(Lsyl anr anr)))
						(list 'sylc 'bkI_brFun '(Lsyl anr anl)
							(list 'mpbid
								(list 'bkI_brD (bkI-c (list 'Lsyl 'anll I)) (bkI-c (list 'Lsyl 'anl (list 'Lsyl 'anlr I))) (bkI-c (list 'Lsyl 'anr (list 'Lsyl 'anlr I))) (bkI-c (list 'Lsyl 'anrl I)) (bkI-c (list 'Lsyl 'anrr I)))
								'(Lsyl anr anr)))))))
		(theorem F pub bk_insFun ((L J M Q E F class)) #"bk_ins L J M Q E -> bk_ins L J M Q F -> E = F"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20)
				(bkOri
					(map
						(lambda (i)
							(bkI-ex (mm1-nth i bkI-vE)
								(bkOr (map (lambda (j) (list 'Lcom12 (bkI-ex (mm1-nth j bkI-vF) (list 'Lcom12 (list 'exp (if (= i j) (bkI-same i) (list 'sylc 'absurd (list 'La1i (mm1-nth j (mm1-nth i bkI-ne))) bkI-EQ))))))) '(0 1 2 3)))))
						'(0 1 2 3)))))
		# Slots in the node index, phase and form
		(theorem F bkC_fstD ((G wff) (X Y class) (h #"G -> X = Y")) #"G -> bk_fst X = bk_fst Y"
			'(!! mAbsCond z @ !! exeqd x @ !! exeqd a @ !! exeqd b @ aneq1d @ aneq1d @ Lsyl Teqeq2 h))
		(theorem F bkC_kD ((G wff) (L J J2 class) (h #"G -> J = J2")) #"G -> bk_k L J = bk_k L J2"
			'(Lsyl bkZ_lenCong (bkC_fstD (bkP_sndD (bkP_atD h)))))
		(theorem F bkC_regOfG
			((G wff) (K K2 M M2 X X2 class) (hk #"G -> K = K2") (hm #"G -> M = M2") (hx #"G -> X = X2"))
			#"G -> bk_regOf K M X = bk_regOf K2 M2 X2"
			'(Taddeq2d @ Lsyl wrCode_theCong @ !! mAbsCond s @ aneq2d @ !! exeqd n @ aneqd (Teqeq1d hx)
				(Lsyl Teqeq2 (Taddeqd hk hm))))
		(theorem F bkC_tgtG
			((G wff) (L J J2 M M2 X X2 class) (hj #"G -> J = J2") (hm #"G -> M = M2") (hx #"G -> X = X2"))
			#"G -> bk_tgt L J M X = bk_tgt L J2 M2 X2"
			'(Lsyl wrCode_theCong @ !! mAbsCond j @ aneq2d @ aneq2d @ Lsyl Teqeq2 @ !! mAbsCond z @ !!
				exeqd n @ !! exeqd i @ !! exeqd v @ !! exeqd s @ !! exeqd k @ aneq1d @ aneqd
				(aneqd (Teqeq1d hx) (Lsyl Teqeq2 hm)) (Teqeq1d (bkP_nodeD hj (La1i mEqId)))))
		(theorem F bkC_movIG ((G wff) (R R2 X X2 class) (hr #"G -> R = R2") (hx #"G -> X = X2"))
			#"G -> bk_eMovI R X = bk_eMovI R2 X2"
			'(bkC_cat (bkC_cat (bkC_one (Taddeq2d (Taddeq2d (bkC_hiG hr)))) (bkC_one (Taddeq2d (bkC_loG hr))))
				(bkC_le hx)))
		(theorem F bkC_jcodeG
			((G wff) (L J J2 M M2 X X2 A A2 O O2 Q Q2 E E2 class) (hj #"G -> J = J2") (hm #"G -> M = M2")
				(hx #"G -> X = X2") (ha #"G -> A = A2") (ho #"G -> O = O2") (hq #"G -> Q = Q2")
				(he #"G -> E = E2"))
			#"G -> (bk_jcode L J M X A O Q E <-> bk_jcode L J2 M2 X2 A2 O2 Q2 E2)"
			(mm1-proof
				(let*
					((N '(Lsyl bkZ_lenCong ha))
						(N2 '(sylc pAddEq (Lsyl bkZ_lenCong ha) (Lsyl bkZ_lenCong ha)))
						(KM '(Taddeqd (bkC_kD hj) hm)))
					(refine
						`(oreqd
							(oreqd
								(oreqd (!! exeqd t (aneqd (aneqd (Lsyl xBelowBound ,N) (Teqeqd hq (Taddeqd ho (La1i mEqId)))) (Teqeqd he (bkC_movR (bkC_regOfG (bkC_kD hj) hm (bkC_atL ha)) (Taddeq2d (Taddeqd ,KM (La1i mEqId))))))) (!! exeqd t (aneqd (aneqd (Lsyl xBelowBound ,N) (Teqeqd hq (Taddeqd ho (Taddeqd ,N (La1i mEqId))))) (Teqeqd he (bkC_movR (Taddeq2d (Taddeqd ,KM (La1i mEqId))) (La1i mEqId))))))
								(aneqd (Teqeqd hq (Taddeqd ho ,N2)) (Teqeqd he (bkC_movI (Taddeq2d (Tmuleq2d (Lsyl bkS_cong (bkC_tgtG hj hm hx))))))))
							(aneqd (Teqeqd hq (Taddeqd ho (Taddeqd ,N2 (La1i mEqId)))) (Teqeq1d he)))))))
		(theorem F bkC_insD
			((G wff) (L J J2 M M2 Q Q2 E E2 class) (hj #"G -> J = J2") (hm #"G -> M = M2") (hq #"G -> Q = Q2")
				(he #"G -> E = E2"))
			#"G -> (bk_ins L J M Q E <-> bk_ins L J2 M2 Q2 E2)"
			(mm1-proof
				(let*
					((N '(Teqeq1d (bkP_nodeD hj hm))) (K '(bkC_kD hj))
						(D '(Taddeq2d (Taddeqd (bkC_kD hj) hm))) (QQ '(Teqeq1d hq))
						(R '(bkC_regOfG (bkC_kD hj) hm (La1i mEqId))) (I '(La1i mEqId)))
					(refine
						`(oreqd
							(oreqd
								(oreqd (!! exeqd f (!! exeqd a (!! exeqd k (aneqd ,N (oreqd (oreqd (!! exeqd l (aneq2d (aneqd ,QQ (Teqeqd he (bkC_movIG ,D ,I))))) (!! exeqd v (!! exeqd s (aneq2d (aneqd ,QQ (Teqeq1d he)))))) (!! exeqd x (!! exeqd y (oreqd (aneq2d (oreqd (oreqd (oreqd (aneq2d (aneqd ,QQ (Teqeqd he (bkC_movR ,R ,I)))) (aneq2d (aneqd ,QQ (Teqeqd he (bkC_add ,R))))) (aneq2d (aneqd ,QQ (Teqeqd he (bkC_sub ,R))))) (aneq2d (aneqd ,QQ (Teqeqd he (bkC_movR ,I ,D)))))) (aneq2d (oreqd (oreqd (aneqd ,QQ (Teqeqd he (bkC_movIG ,D ,I))) (aneqd ,QQ (Teqeq1d he))) (aneqd ,QQ (Teqeqd he (bkC_movIG ,D ,I))))))))))))) (!! exeqd x (aneqd ,N (oreqd (oreqd (aneqd ,QQ (Teqeqd he (bkC_movR ,R ,I))) (aneqd ,QQ (Teqeqd he (bkC_movIG ,I ,I)))) (aneqd ,QQ (Teqeq1d he))))))
								(!! exeqd x (!! exeqd a (aneqd ,N (bkC_jcodeG hj hm ,I ,I ,I hq he)))))
							(!! exeqd x
								(!! exeqd x1 (!! exeqd a1 (!! exeqd x2 (!! exeqd a2 (aneqd ,N (oreqd (oreqd (oreqd (aneqd ,QQ (Teqeqd he (bkC_movR ,R ,I))) (aneqd ,QQ (Teqeq1d he))) (bkC_jcodeG hj hm ,I ,I ,I hq he)) (bkC_jcodeG hj hm ,I ,I ,I hq he)))))))))))))
		# The slot forms are sets: classes of pairs of naturals sit in a double power set of the naturals
		(def F local bkE_Q ((R class) (dummy b i p set)) wff
			#"A. p (p ec. R -> E. i E. b (zOp i b p /\ (finiteNat i /\ finiteNat b)))")
		(theorem F bkE_upSub ((a b u X set) (bound w set))
			#"upair a b u -> a es. X -> b es. X -> A. w (w es. u -> w es. X)"
			'(exp @ exp @ !! iald w @ exp @ Lmpd (mpbid (Lsyl (!! eal w) (Lsyl anll anl)) anr) @ eord
				(exp @ sylc ax_8 (Lsyl eqcom anr) an3lr) (exp @ sylc ax_8 (Lsyl eqcom anr) anllr)))
		(theorem F bkE_pairIn ((i b p O X1 X2 set) (bound y z set))
			#"zOp i b p -> i es. O -> b es. O -> A. y (A. z (z es. y -> z es. O) -> y es. X1) -> A. y (A. z (z es. y -> z es. X1) -> y es. X2) -> p es. X2"
			(mm1-proof
				(let*
					((gt '(!! get y (bi1d (imeqd (!! aleqd z (imeq1d elemEq2)) elemEq))))
						(sO `(bkT_syl3 bkE_upSub (Lsyl anll anr) ,(bkA 6 2) ,(bkA 6 2)))
						(tO `(bkT_syl3 bkE_upSub (Lsyl anlr anr) ,(bkA 6 2) ,(bkA 6 3)))
						(in1 (lambda (s) `(Lmpd ,s (Lsyl ,gt ,(bkA 6 4))))))
					(refine
						`(exp
							(exp
								(exp (exp (!! bkS_useTwo s t ,(bkA 5 1) (Lmpd (bkT_syl3 bkE_upSub (Lsyl anr anr) ,(in1 sO) ,(in1 tO)) (Lsyl ,gt ,(bkA 6 5))))))))))))
		(theorem F bkE_set ((R class) (bound r set)) #"bkE_Q R -> E. r r = R"
			(mm1-proof
				(let*
					((nO
							(lambda (v)
								`(mpbird (Lsyl (!! eal ,v) ,(bkA 7 2)) (Lsyl (bi1i finiteIffNatural) (Lsyl ,(if (equal? v 'i) 'anrl 'anrr) anr))))))
					(refine
						`(!! opsUse O (La1i omegaExists)
							(!! opsUse X1 (La1i (!! ax_pow X1 y w))
								(!! opsUse X2 (La1i (!! ax_pow X2 y w)) (Lmpd (La1i (!! separate r z)) (!! eximd r (exp (!! iald k (bitrd (La1i mMember) (bitrd (Lsyl (!! get z (bi1d (bieqd elemEq (aneqd elemEq clCong)))) anr) (Lsyl bian1a (exp (Lmpd (Lmpd anr (Lsyl (!! eal k) ,(bkA 6 1))) (Lcom12 (!! eex i (!! eex b (Lcom12 (exp (Lmpd ,(bkA 7 4) (Lmpd ,(bkA 7 3) (bkT_syl3 bkE_pairIn (Lsyl anl anr) ,(nO 'i) ,(nO 'b)))))))))))))))))))))))))
		# Octets of the slot forms sit at natural indices with natural values
		(def F local bkV_F ((R class) (dummy b i set)) wff
			#"A. i A. b (bytes_at R i b -> finiteNat i /\ finiteNat b)")
		(theorem F bkV_FUse ((R class) (bound i b set) (h #"bkV_F R"))
			#"bytes_at R i b -> finiteNat i /\ finiteNat b"
			'(ax_mp h (Lsyl (!! eal b) (!! eal i))))
		(theorem F bkV_addN ((A B class) (h #"pNat A")) #"pNat (pAdd A B)"
			'(ax_mp h bkT_addNat))
		(theorem F bkV_oneF ((L class) (h #"pNat L")) #"bkV_F (bytes_one L)"
			'(!! ax_gen i @ !! ax_gen b @ Lsyl
				(iand (Lsyl bkT_fin @ mpbird (Lsyl bNatCong anl) (La1i pZeroNat))
					(Lsyl bkT_fin @ mpbird (Lsyl bNatCong anr) (La1i h))) (bi1i bytes_oneAt)))
		(theorem F bkV_catF ((A N B class) (hn #"pNat N") (ha #"bkV_F A") (hb #"bkV_F B"))
			#"bkV_F (bytes_cat A N B)"
			(mm1-proof
				(let* ((fj '(Lsyl (bkV_FUse hb) anl)))
					(refine
						`(!! ax_gen i
							(!! ax_gen b
								(Lsyl (eori (bkV_FUse ha) (!! eex j (iand (bytes_catFin (sylc pAddNat (La1i hn) (Lsyl bNatCv (Lsyl anl ,fj))) anr) (Lsyl anr ,fj)))) (bi1i (!! bytes_catAt j)))))))))
		(theorem F bkV_padAt ((N class) (i b set))
			#"bytes_at (bk_pad N) i b <-> (word_below N i /\ b = bk_nopB)"
			'(!! relationAt j c @ exp @ aneqd (Lsyl xBelowIdx anl) (Lsyl bEqSet1 anr)))
		(theorem F bkV_padF ((N class)) #"bkV_F (bk_pad N)"
			'(!! ax_gen i @ !! ax_gen b @ Lsyl
				(iand (Lsyl anl anl)
					(Lsyl bkT_fin @ mpbird (Lsyl bNatCong anr)
						(La1i (gd0 @ gd0 @ gd0 @ gd0 @ gd1 @ gd0 tu2)))) (bi1i bkV_padAt)))
		(theorem F bkV_relQ
			((R class) (bound i b p set) (hp #"A. p (p ec. R -> E. i E. b zOp i b p)") (h #"bkV_F R"))
			#"bkE_Q R"
			'(!! ax_gen p @ Lmpd (ax_mp hp (!! eal p)) @ !! eximd i @ !! eximd b @ exp @ iand anr
				(Lsyl (bkV_FUse h) (Lsyl (!! iex p) (iand anr anl)))))
		(theorem F bkV_eq ((E F class) (bound r set) (h #"bkE_Q F")) #"E = F -> E. r r = E"
			'(Lmpd (La1i (!! bkE_set r h)) @ !! eximd r @ exp @ mEqTrd anr (opsSym anl)))
		(define bkV-rex '(bkV_addN (gd0 (gd0 (gd0 (gd1 tu4))))))
		(define bkV-modrm '(bkV_addN (gd0 (gd0 (gd0 (gd0 (gd0 (gd0 (gd1 tu1)))))))))
		(define bkV-one '(bkV_oneF pTheNat))
		(define bkV-two (list 'bkV_catF 'tu1 bkV-one bkV-one))
		(define bkV-four (list 'bkV_catF 'tu2 bkV-two bkV-two))
		(theorem F bkV_e2 ((B C class) (hb #"pNat B") (hc #"pNat C")) #"bkE_Q (bk_e2 B C)"
			(with-dummies (aux1 aux2 aux3)
				'(bkV_relQ (!! ax_gen p bytes_cleanRel)
					(bkV_catF tu2 (bkV_catF tu1 (bkV_oneF hb) (bkV_oneF hc)) bkV_padF))))
		(theorem F bkV_e3 ((B C D class) (hb #"pNat B") (hc #"pNat C") (hd #"pNat D")) #"bkE_Q (bk_e3 B C D)"
			(with-dummies (aux1 aux2 aux3)
				'(bkV_relQ (!! ax_gen p bytes_cleanRel)
					(bkV_catF (gd1 tu1)
						(bkV_catF tu2 (bkV_catF tu1 (bkV_oneF hb) (bkV_oneF hc)) (bkV_oneF hd)) bkV_padF))))
		(theorem F bkV_movI ((G X class)) #"bkE_Q (bk_eMovI G X)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
				`(bkV_relQ (!! ax_gen p bytes_cleanRel)
					(bkV_catF tu2
						(bkV_catF tu1 (bkV_oneF ,bkV-rex)
							(bkV_oneF (bkV_addN @ gd0 @ gd0 @ gd0 @ gd1 @ gd1 @ gd1 tu2)))
						(bkV_catF tu4 ,bkV-four ,bkV-four)))))
		(theorem F bkV_movR ((S D class)) #"bkE_Q (bk_eMovR S D)"
			`(bkV_e3 ,bkV-rex (gd1 @ gd0 @ gd0 @ gd1 @ gd0 @ gd0 tu2) ,bkV-modrm))
		(theorem F bkV_add ((S D class)) #"bkE_Q (bk_eAdd S D)"
			`(bkV_e3 ,bkV-rex tu1 ,bkV-modrm))
		(theorem F bkV_sub ((S D class)) #"bkE_Q (bk_eSub S D)"
			`(bkV_e3 ,bkV-rex (gd1 @ gd0 @ gd0 @ gd1 tu2) ,bkV-modrm))
		(theorem F bkV_jrcxz ((B class) (h #"pNat B")) #"bkE_Q (bk_eJrcxz B)"
			'(bkV_e2 (gd1 @ gd1 @ gd0 @ gd0 @ gd0 @ gd1 @ gd1 tu1) h))
		(theorem F bkV_jmp () #"bkE_Q bk_eJmp"
			'(bkV_e2 (gd1 @ gd1 @ gd1 @ gd1 @ gd1 @ gd1 @ gd1 tu1)
				(gd1 @ gd0 @ gd0 @ gd0 @ gd0 @ gd1 @ gd1 tu1)))
		(theorem F bkV_sys () #"bkE_Q bk_eSys"
			'(bkV_e2 (gd1 @ gd1 @ gd1 tu1) (gd1 tu2)))
		(theorem F bkV_nop () #"bkE_Q bk_eNop"
			'(!! bkV_relQ aux1 aux2 _ (!! ax_gen p bytes_cleanRel) bkV_padF))
		# Every slot is a set
		(theorem F bkV_jcode ((L J M X A O Q E class) (bound r set)) #"bk_jcode L J M X A O Q E -> E. r r = E"
			'(eori
				(eori
					(eori (!! eex t @ Lsyl (bkV_eq bkV_movR) anr) (!! eex t @ Lsyl (bkV_eq bkV_movR) anr))
					(Lsyl (bkV_eq bkV_movI) anr)) (Lsyl (bkV_eq bkV_jmp) anr)))
		(theorem F bkV_ins ((L J M Q E class) (bound r set)) #"bk_ins L J M Q E -> E. r r = E"
			(mm1-proof
				(let*
					((lf2 (lambda (t) (list 'Lsyl (list 'bkV_eq t) '(Lsyl anr anr))))
						(lf1 (lambda (t) (list 'Lsyl (list 'bkV_eq t) 'anr))))
					(with-dummies (aux1 aux2)
						`(eori
							(eori
								(eori (!! eex f (!! eex a (!! eex k (Lsyl (eori (eori (!! eex l ,(lf2 'bkV_movI)) (!! eex v (!! eex s ,(lf2 'bkV_nop)))) (!! eex x (!! eex y (eori (Lsyl (eori (eori (eori ,(lf2 'bkV_movR) ,(lf2 'bkV_add)) ,(lf2 'bkV_sub)) ,(lf2 'bkV_movR)) anr) (Lsyl (eori (eori ,(lf1 'bkV_movI) ,(lf1 '(bkV_jrcxz (gd0 (gd1 (gd0 (gd0 tu1))))))) ,(lf1 'bkV_movI)) anr))))) anr)))) (!! eex x (Lsyl (eori (eori ,(lf1 'bkV_movR) ,(lf1 'bkV_movI)) ,(lf1 'bkV_sys)) anr)))
								(!! eex x (!! eex a (Lsyl bkV_jcode anr))))
							(!! eex x
								(!! eex x1 (!! eex a1 (!! eex x2 (!! eex a2 (Lsyl (eori (eori (eori ,(lf1 'bkV_movR) ,(lf1 '(bkV_jrcxz (bkV_addN (pMulNat (gd0 (gd0 (gd1 (gd0 tu1)))) pTheNat))))) bkV_jcode) bkV_jcode) anr)))))))))))
		# Slot indices are injective on in-range triples
		(def F local bkV_P ((L class) (i e j m q set)) wff
			#"(i = bk_idx L j m q /\ (word_below (bk_nb L) j /\ (word_below (ms (bk_n L j)) m /\ word_below (bk_size L j m) q))) /\ bk_ins L j m q e")
		(theorem F bkV_noD ((G wff) (L J J2 M M2 class) (hj #"G -> J = J2") (hm #"G -> M = M2"))
			#"G -> bk_no L J M = bk_no L J2 M2"
			'(mEqTrd
				(bkS_congF @ !! mAbsCond q3 @ !! exeqd m3 @ !! exeqd s3 @ aneq2d @ Lsyl Teqeq2
					(bkZ_sizeD hj (La1i mEqId))) (Lsyl bkS_cong hm)))
		(theorem F bkV_PD
			((G wff) (L class) (i e j m q j2 m2 q2 set) (hj #"G -> j = j2") (hm #"G -> m = m2")
				(hq #"G -> q = q2"))
			#"G -> (bkV_P L i e j m q <-> bkV_P L i e j2 m2 q2)"
			(let* ((s (lambda (h) (list 'Lsyl '(bi1i mSetEq) h))))
				`(aneqd
					(aneqd (Lsyl Teqeq2 (Taddeqd (Lsyl bkS_cong hj) (Taddeqd (bkV_noD hj hm) hq)))
						(aneqd (Lsyl xBelowIdx ,(s 'hj))
							(aneqd
								(bitrd (aneq2d (Lsyl ordLtCongR (mSuccEqd (bkP_nD hj)))) (Lsyl xBelowIdx ,(s 'hm)))
								(bitrd (aneq2d (Lsyl ordLtCongR (bkZ_sizeD hj hm))) (Lsyl xBelowIdx ,(s 'hq))))))
					(bkC_insD hj hm hq (La1i mEqId)))))
		(theorem F bkV_Pex ((L class) (i e j m q set) (bound j2 m2 q2 set))
			#"bkV_P L i e j m q -> E. j2 E. m2 E. q2 bkV_P L i e j2 m2 q2"
			(let* ((c (lambda (h) (list 'Lsyl '(bi2i mSetEq) (list 'Lsyl 'eqcom h)))))
				`(Lmpd (La1i (! bkT_cp j j2))
					(!! eximd j2
						(exp
							(Lmpd (La1i (! bkT_cp m m2))
								(!! eximd m2 (exp (Lmpd (La1i (! bkT_cp q q2)) (!! eximd q2 (exp (mpbid (bkV_PD ,(c 'anllr) ,(c 'anlr) ,(c 'anr)) an3l))))))))))))
		(theorem F bkV_EAtIff ((L class) (i c set) (bound j m q set))
			#"bytes_at (bk_E L) i c <-> E. j E. m E. q bkV_P L i c j m q"
			'(!! relationAt a b @ exp @ !! exeqd j @ !! exeqd m @ !! exeqd q @ aneqd
				(aneq1d @ Lsyl Teqeq1 @ Lsyl (bi2i mSetEq) anl)
				(bkC_insD (La1i mEqId) (La1i mEqId) (La1i mEqId) (Lsyl (bi2i mSetEq) anr))))
		(theorem F bkV_inBlk ((L class) (j m q set))
			#"word_below (ms (bk_n L j)) m -> word_below (bk_size L j m) q -> pNat (pAdd (bk_no L j m) q) /\ paLT (pAdd (bk_no L j m) q) (x_at (bk_bszG L) j)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
				'(exp @ iand (sylc pAddNat (La1i bkS_natAll) (Lsyl bNatCv (Lsyl anl anr))) @ mpbird
					(La1i (ordLtCongR bk_bszAt)) @ Lmpd (mpbird (La1i (ordLtCongR bk_szAt)) (Lsyl anr anr)) @
					Lmpd (Lsyl bNatCv (Lsyl anl anr)) @ Lmpd (Lsyl anr anl) @ Lmpd
					(Lsyl bNatCv (Lsyl anl anl)) @ Lmpd
					(La1i (!! ax_gen i @ La1i (mpbir (bNatCong bk_szAt) pTheNat))) @ La1i
					(bk_sumLt (pSuccNat pTheNat)))))
		(theorem F bkV_idxInj ((L class) (j m q j2 m2 q2 set))
			#"word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> word_below (bk_size L j m) q -> word_below (bk_nb L) j2 -> word_below (ms (bk_n L j2)) m2 -> word_below (bk_size L j2 m2) q2 -> bk_idx L j m q = bk_idx L j2 m2 q2 -> (j = j2 /\ m = m2) /\ q = q2"
			(mm1-proof
				(let*
					((H1 (bkA 7 1)) (H2 (bkA 7 2)) (H3 (bkA 7 3)) (H4 (bkA 7 4)) (H5 (bkA 7 5)) (H6 (bkA 7 6))
						(H7 (bkA 7 7)) (nat (lambda (h) (list 'Lsyl 'bNatCv (list 'Lsyl 'anl h))))
						(lt (lambda (h) (list 'Lsyl 'anr h))))
					(let* ((B1 `(sylc bkV_inBlk ,H2 ,H3)) (B2 `(sylc bkV_inBlk ,H5 ,H6)))
						(let*
							((u1 `(Lmpd ,H7 (Lmpd (Lsyl anr ,B2) (Lmpd (Lsyl anl ,B2) (Lmpd (Lsyl anr ,B1) (Lmpd (Lsyl anl ,B1) (Lmpd ,(lt H4) (Lmpd ,(nat H4) (Lmpd ,(lt H1) (Lmpd ,(nat H1) (Lmpd (La1i (!! ax_gen i (La1i (mpbir (bNatCong bk_bszAt) bkS_natAll)))) (La1i (bk_sumUniq pTheNat))))))))))))))
							(let* ((jj `(Lsyl anl ,u1)))
								(let* ((u2 `(Lmpd (mEqTrd (Lsyl anr ,u1) (Lsyl Taddeq1 (bkV_noD (opsSym ,jj) (La1i mEqId)))) (Lmpd (mpbird (La1i (ordLtCongR bk_szAt)) (mpbird (Lsyl ordLtCongR (bkZ_sizeD ,jj (La1i mEqId))) ,(lt H6))) (Lmpd ,(nat H6) (Lmpd (mpbird (La1i (ordLtCongR bk_szAt)) ,(lt H3)) (Lmpd ,(nat H3) (Lmpd (mpbird (Lsyl ordLtCongR (mSuccEqd (bkP_nD ,jj))) ,(lt H5)) (Lmpd ,(nat H5) (Lmpd ,(lt H2) (Lmpd ,(nat H2) (Lmpd (La1i (!! ax_gen i (La1i (mpbir (bNatCong bk_szAt) pTheNat)))) (La1i (bk_sumUniq (pSuccNat pTheNat))))))))))))))) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30 aux31 aux32 aux33 aux34 aux35 aux36 aux37 aux38 aux39 aux40 aux41 aux42 aux43 aux44) (bkE 7 `(iand (iand ,jj (Lsyl anl ,u2)) (Lsyl anr ,u2)))))))))))
		(theorem F pub bk_EAt ((L E class) (j m q set))
			#"bk_src L -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> word_below (bk_size L j m) q -> bk_ins L j m q E -> x_at (bk_E L) (bk_idx L j m q) = E"
			(mm1-proof
				(let* ((h (lambda (k) (bkA 7 k))))
					(let* ((P (h 7)) (ie `(Lsyl anr ,(h 6))))
						(let*
							((inj `(Lmpd (mEqTrd (opsSym ,ie) (Lsyl anll ,P)) (Lmpd (Lsyl anrr (Lsyl anlr ,P)) (Lmpd (Lsyl anrl (Lsyl anlr ,P)) (Lmpd (Lsyl anl (Lsyl anlr ,P)) (Lmpd ,(h 4) (Lmpd ,(h 3) (Lmpd ,(h 2) (La1i bkV_idxInj))))))))))
							(with-dummies (aux1)
								(bkE 5 `(!! opsUseNat i (La1i (bkT_addNat bkS_natAll)) (mEqTrd (Lsyl x_atCong (opsSym (Lsyl anr anr))) (sylc bkG_xatSet (Lsyl bkV_ins ,(bkA 6 5)) (!! iald c (bitrd (La1i bkV_EAtIff) (ibid (Lcom12 (!! eex j3 (!! eex m3 (!! eex q3 (Lcom12 (exp (opsSym (sylc bk_insFun ,(h 5) (mpbird (bkC_insD (Lsyl anll ,inj) (Lsyl anlr ,inj) (Lsyl anr ,inj) (La1i mEqId)) (Lsyl anr ,P)))))))))) (exp (Lsyl bkV_Pex (iand (iand (Lsyl anr ,(h 6)) (iand ,(h 2) (iand ,(h 3) ,(h 4)))) (mpbird (bkC_insD (La1i mEqId) (La1i mEqId) (La1i mEqId) anr) ,(h 5))))))))))))))))))
		(theorem F pub bk_idxLt ((L class) (j m q set))
			#"bk_src L -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> word_below (bk_size L j m) q -> pNat (bk_idx L j m q) /\ paLT (bk_idx L j m q) (bk_total L)"
			(mm1-proof
				(let*
					((nq '(Lsyl bNatCv (Lsyl anl anr)))
						(nA '(sylc pAddNat (La1i bkS_natAll) (Lsyl bNatCv (Lsyl anl anr)))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15)
						`(exp
							(exp
								(exp (iand (sylc pAddNat (La1i bkS_natAll) ,nA) (Lmpd (mpbird (La1i (ordLtCongR bk_bszAt)) (Lmpd (mpbird (La1i (ordLtCongR bk_szAt)) (Lsyl anr anr)) (Lmpd ,nq (Lmpd (Lsyl anr anlr) (Lmpd (Lsyl bNatCv (Lsyl anl anlr)) (Lmpd (La1i (!! ax_gen i (La1i (mpbir (bNatCong bk_szAt) pTheNat)))) (La1i (bk_sumLt (pSuccNat pTheNat))))))))) (Lmpd ,nA (Lmpd (Lsyl anr anllr) (Lmpd (Lsyl bNatCv (Lsyl anl anllr)) (Lmpd (La1i (!! ax_gen i (La1i (mpbir (bNatCong bk_bszAt) bkS_natAll)))) (La1i (bk_sumLt pTheNat)))))))))))))))
		(theorem F pub bk_idxStep ((L J M Q class))
			#"pNat (bk_bs L J) -> pNat (bk_no L J M) -> pNat Q -> bk_idx L J M (ms Q) = ms (bk_idx L J M Q)"
			'(exp @ exp @ mEqTrd (Taddeq2d (sylc pAddS anlr anr)) (sylc pAddS anll (sylc pAddNat anlr anr))))
		# Elements of naturals are naturals
		(def F local bkT_hc ((dummy i n set)) class #"{n | finiteNat n /\ A. i (i es. n -> finiteNat i)}")
		(theorem F bkT_hcAt ((t set) (bound i set))
			#"t ec. bkT_hc <-> finiteNat t /\ A. i (i es. t -> finiteNat i)"
			'(!! mBeta x @ aneqd bFin (!! aleqd i @ imeq1d elemEq2)))
		(theorem F bkT_hcInd () #"zIndC bkT_hc"
			'(iani
				(!! ax_gen c @ Lsyl (bi2i bkT_hcAt) @ iand finiteZero (!! iald i @ Lsyl absurd (!! eal i)))
				(!! ax_gen a @ !! ax_gen b @ exp @ Lsyl (bi2i bkT_hcAt) @ iand
					(sylc finiteStep (Lsyl anl (Lsyl (bi1i (!! bkT_hcAt aux1)) anl)) anr)
					(!! iald i @ exp @ Lmpd (mpbid (Lsyl (!! eal i) (Lsyl anr anl)) anr) @ eord
						(exp @ Lmpd anr
							(Lsyl (!! eal i) (Lsyl anr (Lsyl (bi1i bkT_hcAt) (Lsyl anl anll)))))
						(exp @ mpbird (Lsyl bFin anr) (Lsyl anl (Lsyl (bi1i (!! bkT_hcAt aux2)) (Lsyl anl anll))))))))
		(theorem F bkT_elemFin ((i set) (bound n set)) #"finiteNat n -> i es. n -> finiteNat i"
			'(Lsyl (!! get i2 @ bi1d @ imeqd elemEq bFin)
				(Lsyl anr (Lsyl (bi1i bkT_hcAt) (finiteInduction bkT_hcInd)))))
		(theorem F bkT_succNat ((q set)) #"pNat (ms q) -> pNat q"
			'(!! opsUseNat n Lid @ Lsyl bNatCv @ sylc bkT_elemFin (Lsyl anl anr) @ mpbid (La1i mMember) @
				mpbird (Lsyl (!! get x @ bi1d @ bieqd wrOff_ecEq wrOff_ecEq) (Lsyl anr anr))
				(La1i (mpbir mSuccBit (orr eqid)))))
		(theorem F pub bk_idxNode ((L class) (j m q set))
			#"bk_src L -> word_below (bk_nb L) j -> word_below (bk_n L j) m -> ms q = bk_size L j m -> ms (bk_idx L j m q) = bk_idx L j (ms m) mz"
			(mm1-proof
				(let* ((nq '(Lsyl bkT_succNat (mpbird (Lsyl bNatCong anr) (La1i pTheNat)))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24)
						`(exp
							(exp
								(exp (mEqTrd (opsSym (sylc pAddS (La1i bkS_natAll) (sylc pAddNat (La1i bkS_natAll) ,nq))) (Taddeq2d (mEqTrd (opsSym (sylc pAddS (La1i bkS_natAll) ,nq)) (mEqTrd (Taddeq2d anr) (mEqTrd (Taddeq2d (La1i (Teqcom bk_szAt))) (mEqTrd (opsSym (Lsyl bk_sumSucc (Lsyl bNatCv (Lsyl anl anlr)))) (La1i (Teqcom (pAdd0 bkS_natAll))))))))))))))))
		(theorem F pub bk_idxPlus ((L class) (j m q d set))
			#"bk_src L -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> pNat q -> pNat d -> bk_idx L j m (pAdd q d) = pAdd (bk_idx L j m q) d"
			'(exp @ exp @ exp @ exp @ mEqTrd (Taddeq2d @ opsSym @ Daddass (La1i bkS_natAll) anlr anr)
				(opsSym @ Daddass (La1i bkS_natAll) (sylc pAddNat (La1i bkS_natAll) anlr) anr)))
		(theorem F pub bk_idxStart ((L J class)) #"bk_idx L J mz mz = bk_bs L J"
			'(Teqtr (Taddeq2 (Teqtr (Taddeq1 bk_sumZero) (pAdd0 pZeroNat))) (pAdd0 bkS_natAll)))))
