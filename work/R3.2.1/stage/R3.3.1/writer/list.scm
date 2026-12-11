# Transpiled once from R3.2.1/stage/R3.3.1/writer/list.mm1 at 970aedb02225; this is the source
(define-library (R3.2.1 stage R3.3.1 writer list)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.1 stage R3.3.1 writer le) F) R3.2.1/stage/R3.3.1/writer/le:))
	(export F)
	(begin
		(define F (unit "R3.2.1/stage/R3.3.1/writer/list"))
		(import-unit F R3.2.1/stage/R3.3.1/writer/le:F)
		# An instruction list is tags T, values V, relocation flags F, read with x_at at indexes below N
		(def F wr_ite ((p wff) (A B class) (dummy x set)) class #"{x | (p /\ x ec. A) \/ (~ p /\ x ec. B)}")
		(def F wr_sys ((T K class)) wff #"x_at T K = x_syscall")
		(def F wr_insLen ((T K class)) class #"wr_ite (wr_sys T K) u2 x_lenMov")
		# Fold state <j, o>: o is the code offset of instruction j
		(def F wr_offStep ((T class) (dummy j m o p s t set)) class
			#"relationClass s t (E. j E. o E. m E. p ((zOp j o s /\ zOp m p t) /\ (zSucc j m /\ p = pAdd o (wr_insLen T j))))")
		(def F wr_off ((T K class) (dummy e i n o v z set)) class
			#"{i | E. z E. e E. n E. v E. o (((zEmpty e /\ zOp e e z) /\ (n = K /\ foldVal z (wr_offStep T) n v)) /\ (zOp n o v /\ i es. o))}")
		(theorem F wrOff_ecEq ((a b set) (A class)) #"a =s b -> (a ec. A <-> b ec. A)"
			'(ibid ax_8b (Lsyl ax_8b eqcom)))
		(theorem F wr_iteT ((p wff) (A B class)) #"p -> wr_ite p A B = A"
			(fresh
				'(!! iald i @ syl5bb (!! mBeta x @ oreqd (aneq2d wrOff_ecEq) (aneq2d wrOff_ecEq))
					(bitrd (Lsyl bior2 @ sylibr notan2 absurdr) bian1))))
		(theorem F wr_iteF ((p wff) (A B class)) #"~ p -> wr_ite p A B = B"
			(fresh
				'(!! iald i @ syl5bb (!! mBeta x @ oreqd (aneq2d wrOff_ecEq) (aneq2d wrOff_ecEq))
					(bitrd (Lsyl bior1 @ sylibr notan2 absurd) bian1))))
		(theorem F pub wr_insLenSys ((T K class)) #"wr_sys T K -> wr_insLen T K = u2"
			'wr_iteT)
		(theorem F pub wr_insLenMov ((T K class)) #"~ wr_sys T K -> wr_insLen T K = x_lenMov"
			'wr_iteF)
		(theorem F wr_insLenNat ((T K class)) #"pNat (wr_insLen T K)"
			'(cases (mpbird (Lsyl bNatCong wr_insLenSys) (La1i tu2))
				(mpbird (Lsyl bNatCong wr_insLenMov) (La1i (gd0 (gd1 tu2))))))
		# 1 < 2X + 2 for every natural X; both lengths have this form
		(theorem F wrOff_ltOne ((X class)) #"pNat X -> paLT u1 (Tb0 (Tb1 X))"
			'(word_ltI (Lsyl Tb0Nat Tb0Nat) @ mEqTrd (La1i @ Taddeq1 @ Tsuceq Tb10) @ mEqTrd
				(DaddS1 (La1i @ pSuccNat pZeroNat) (Lsyl Tb0Nat Tb0Nat)) @ mEqTrd
				(Tsuceqd @ Dadd11 @ Lsyl Tb0Nat Tb0Nat) @ mEqTrd (Tsuceqd @ opsSym @ DaddS2 Tb0Nat Tb0Nat)
				(opsSym @ DaddS1 Tb0Nat (Lsyl pSuccNat Tb0Nat))))
		(theorem F wr_insLenPos ((T K class)) #"paLT u1 (wr_insLen T K)"
			'(cases (mpbird (Lsyl ordLtCongR wr_insLenSys) (La1i (wrOff_ltOne pZeroNat)))
				(mpbird (Lsyl ordLtCongR wr_insLenMov) (La1i (wrOff_ltOne tu2)))))
		# One fold step, from <j, o> to <m, p>
		(def F local wrOff_link ((T class) (u w set) (dummy j m o p set)) wff
			#"E. j E. o E. m E. p ((zOp j o u /\ zOp m p w) /\ (zSucc j m /\ p = pAdd o (wr_insLen T j)))")
		(theorem F wrOff_edge ((T class) (u w set)) #"iterEdge u w (wr_offStep T) <-> wrOff_link T u w"
			(fresh
				'(!! relationAt s t @ exp @ !! exeqd j @ !! exeqd o @ !! exeqd m @ !! exeqd p @ aneq1d @ aneqd
					(Lsyl opOut anl) (Lsyl opOut anr))))
		(theorem F wrOff_edgeIn ((T class) (v w set) (bound a o b p set))
			#"((zOp a o v /\ zOp b p w) /\ (zSucc a b /\ p = pAdd o (wr_insLen T a))) -> iterEdge v w (wr_offStep T)"
			'(sylibr wrOff_edge @ Lsyl (!! iex a) @ Lsyl (!! iex o) @ Lsyl (!! iex b) (!! iex p)))
		(theorem F wrOff_lenCong ((T K L class)) #"K = L -> wr_insLen T K = wr_insLen T L"
			(fresh '(!! mAbsCond x @ oreqd (aneq1d @ Teqeq1d x_atCong) (aneq1d @ noteqd @ Teqeq1d x_atCong))))
		(theorem F wrOff_funCore ((T class) (x u v j o m p j2 o2 m2 p2 set))
			#"((zOp j o x /\ zOp m p u) /\ (zSucc j m /\ p = pAdd o (wr_insLen T j))) -> ((zOp j2 o2 x /\ zOp m2 p2 v) /\ (zSucc j2 m2 /\ p2 = pAdd o2 (wr_insLen T j2))) -> u =s v"
			(let* ((ji '(sylc opInject (anwl anll) (anwr anll))))
				`(exp
					(sylc opUnique (anwl anlr)
						(mpbird
							(bitrd
								(Lsyl fOpL (sylc zSuccUnique (anwl anrl) (mpbird (Lsyl suL (anld ,ji)) (anwr anrl))))
								(Lsyl fOpR (opsSame (anwl anrr) (anwr anrr) (sylc pAddEq (Lsyl (bi2i mSetEq) (anrd ,ji)) (Lsyl wrOff_lenCong (Lsyl (bi2i mSetEq) (anld ,ji)))))))
							(anwr anlr))))))
		(theorem F wrOff_fun ((T class)) #"rightUnique (wr_offStep T)"
			(fresh
				'(!! ax_gen x @ !! ax_gen u @ !! ax_gen v @ syl5 (bi1i wrOff_edge) @ Lsyl
					(!! eex j @ !! eex o @ !! eex m @ !! eex p @ Lcom12 @ !! eex j2 @ !! eex o2 @ !! eex m2 @
						!! eex p2 @ Lcom12 wrOff_funCore) (bi1i wrOff_edge))))
		(theorem F wrOff_foldZ ((a b set) (R class) (n v set))
			#"a =s b -> (foldVal a R n v <-> foldVal b R n v)"
			(fresh
				'(!! exeqd C @ aneq2d @ !! aleqd I @ imeq1d @ aneq1d @ !! aleqd e @ imeq2d @ imeqd cellR cellR)))
		# A fold value <n, o> from <e, e> pins down wr_off T n
		(theorem F wrOff_val ((T K class) (bound z e n v o set))
			#"((zEmpty e /\ zOp e e z) /\ (finiteNat n /\ n = K)) /\ ((finiteNat o /\ foldVal z (wr_offStep T) n v) /\ zOp n o v) -> wr_off T K = o"
			(mm1-proof
				(let*
					((ee '(sylc zEmptyUnique (anwr (Lsyl anl anll)) (anwl (Lsyl anl anll))))
						(zz
							`(sylc opUnique
								(mpbid (bitrd (Lsyl fOpL ,ee) (Lsyl fOpR ,ee)) (anwr (Lsyl anr anll)))
								(anwl (Lsyl anr anll))))
						(nn '(opsSame (anwr (Lsyl anl anlr)) (anwl (Lsyl anr anlr)) (La1i mEqId)))
						(fv `(mpbid (bitrd (Lsyl wrOff_foldZ ,zz) (Lsyl foldL ,nn)) (anwr (Lsyl anr anlr))))
						(vv
							`(Lmpd (anwl (Lsyl anlr anr))
								(Lmpd ,fv (Lsyl (foldFunction wrOff_fun) (anwl (Lsyl anl anlr))))))
						(on `(mpbid (bitrd (Lsyl fOpL ,nn) (Lsyl opOut ,vv)) (anwr (Lsyl anl anr))))
						(oo `(anrd (sylc opInject ,on (anwl (Lsyl anr anr))))))
					(fresh
						`(!! iald i
							(syl6bbr mMember
								(ibid (syl5 (bi1i (!! mBeta x (!! exeqd z2 (!! exeqd e2 (!! exeqd n2 (!! exeqd v2 (!! exeqd o2 (aneq2d (aneq2d elemEq))))))))) (Lcom12 (!! eex z2 (!! eex e2 (!! eex n2 (!! eex v2 (!! eex o2 (Lcom12 (exp (mpbid (Lsyl memREq ,oo) (anwr (Lsyl anr anr)))))))))))) (syl6 (bi2i (!! mBeta x (!! exeqd z (!! exeqd e (!! exeqd n (!! exeqd v (!! exeqd o (aneq2d (aneq2d elemEq))))))))) (exp (Lsyl (!! iex z) (Lsyl (!! iex e) (Lsyl (!! iex n) (Lsyl (!! iex v) (Lsyl (!! iex o) (iand (iand (anwl anll) (iand (anwl (Lsyl anr anlr)) (anwl (Lsyl anlr anr)))) (iand (anwl (Lsyl anr anr)) anr))))))))))))))))
		# Every finite n has a fold value <n, o> with o finite
		(def F local wrOff_reach ((z set) (T class) (n set) (dummy o v set)) wff
			#"E. v E. o ((finiteNat o /\ foldVal z (wr_offStep T) n v) /\ zOp n o v)")
		(def F local wrOff_reachC ((z set) (T class) (dummy n set)) class #"{n | wrOff_reach z T n}")
		(theorem F wrOff_reachAt ((z set) (T class) (n set)) #"n ec. wrOff_reachC z T <-> wrOff_reach z T n"
			(fresh '(!! mBeta x @ !! exeqd v @ !! exeqd o @ aneqd (aneq2d foldL) fOpL)))
		(theorem F wrOff_reachBase ((T class) (z e set) (bound a set))
			#"(zOp e e z /\ zEmpty e) /\ zEmpty a -> wrOff_reach z T a"
			(mm1-proof
				(let* ((ze '(anwr (anwr anlr))) (za '(anwr (anwr anr))))
					(fresh
						`(!! put v
							(exp
								(!! put o (exp (iand (iand (Lsyl finiteZero (mpbird (Lsyl emptyEq anl) ,ze)) (mpbird (Lsyl foldR anrl) (Lsyl foldZero ,za))) (mpbird (bitrd (Lsyl fOpL (sylc zEmptyUnique ,za ,ze)) (bitrd (Lsyl fOpR anl) (Lsyl opOut anrl))) (anwr (anwr anll))))))))))))
		(def F local wrOff_after ((z set) (T class) (m o n set) (dummy p w set)) wff
			#"E. w E. p (((finiteNat p /\ foldVal z (wr_offStep T) m w) /\ zOp m p w) /\ p = pAdd o (wr_insLen T n))")
		(theorem F wrOff_next ((T class) (z set) (bound n m v o set))
			#"zSucc n m -> ((finiteNat o /\ foldVal z (wr_offStep T) n v) /\ zOp n o v) -> wrOff_after z T m o n"
			(fresh
				'(exp @ !! opsUseNat p (sylc pAddNat (Lsyl bNatCv @ anwr anll) (La1i wr_insLenNat)) @ !!
					opsUse w (La1i (! orderedPairExists m p w)) @ Lsyl (!! iex w) @ Lsyl (!! iex p) @ iand
					(iand
						(iand (anwl anrl)
							(Lmpd
								(Lsyl wrOff_edgeIn @ iand (iand (anwll @ anwr anr) anr) (iand (anwll anl) (anwl anrr)))
								@ Lmpd (anwll anl) (Lsyl foldSucc @ anwll @ anwr anlr))) anr) (anwl anrr))))
		(theorem F wrOff_reachStep ((T class) (z set) (bound a b set))
			#"zSucc a b -> wrOff_reach z T a -> wrOff_reach z T b"
			(fresh '(Lcom12 @ !! eex v @ !! eex o @ Lcom12 @ syl6 (!! eximi w @ !! eximi p anl) wrOff_next)))
		(theorem F wrOff_ind ((T class) (z e set)) #"(zOp e e z /\ zEmpty e) -> zIndC (wrOff_reachC z T)"
			(fresh
				'(iand (!! iald c @ exp @ Lsyl (bi2i wrOff_reachAt) wrOff_reachBase)
					(La1i @ !! ax_gen a @ !! ax_gen b @ Lcom12 @ syl6 (bi2i wrOff_reachAt) @ syl5
						(bi1i wrOff_reachAt) wrOff_reachStep))))
		(theorem F wrOff_exist ((T class) (z e set) (bound n set))
			#"(zOp e e z /\ zEmpty e) -> finiteNat n -> wrOff_reach z T n"
			'(syl6 (bi1i wrOff_reachAt) @ Lsyl finiteInduction wrOff_ind))
		(theorem F wrOff_cong ((T K L class)) #"K = L -> wr_off T K = wr_off T L"
			(fresh
				'(!! mAbsCond x @ !! exeqd z @ !! exeqd e @ !! exeqd n @ !! exeqd v @ !! exeqd o @ aneq1d @
					aneq2d @ aneq1d @ Teqeqd (La1i mEqId) Lid)))
		(theorem F wrOff_useTwo
			((bound x y set) (G Q wff) (P (wff x y)) (n #"G -> E. x E. y P") (h #"G /\ P -> Q"))
			#"G -> Q"
			'(Lmpd n @ !! opsElim x @ !! opsElim y @ exp h))
		(theorem F wrOff_succCore ((T K class) (bound z e n m v o w p set))
			#"(((zEmpty e /\ zOp e e z) /\ (finiteNat n /\ n = K)) /\ ((finiteNat o /\ foldVal z (wr_offStep T) n v) /\ zOp n o v)) /\ (zSucc n m /\ (((finiteNat p /\ foldVal z (wr_offStep T) m w) /\ zOp m p w) /\ p = pAdd o (wr_insLen T n))) -> wr_off T (ms K) = pAdd (wr_off T K) (wr_insLen T K)"
			'(mEqTrd
				(Lsyl wrOff_val @ iand
					(iand (Lsyl anll anl)
						(iand (sylc finiteStep (Lsyl anl @ Lsyl anlr anl) (anwr anl))
							(opsSucTag (anwr anl) (Lsyl anr @ Lsyl anlr anl)))) (anwr @ Lsyl anl anr)) @
				mEqTrd (anwr anrr) @ sylc pAddEq (opsSym @ Lsyl wrOff_val anl)
				(Lsyl wrOff_lenCong @ Lsyl anr @ Lsyl anlr anl)))
		(theorem F pub wr_offZero ((T class)) #"wr_off T mz = mz"
			(mm1-proof
				(let*
					((vz '(mpbid (Lsyl foldZeroEq anlr) (Lsyl anlr anr)))
						(oe `(anrd (sylc opInject (mpbid (Lsyl opOut ,vz) (Lsyl anr anr)) anllr))))
					(fresh
						`(!! eex e
							(!! opsUse z (La1i (! orderedPairExists e e z))
								(!! opsUseZero n (!! wrOff_useTwo v o (sylc wrOff_exist (iand anlr anll) (Lsyl finiteZero anr)) (mEqTrd (Lsyl wrOff_val (iand (iand (iand an3l anllr) (iand (Lsyl finiteZero anlr) (Lsyl mZeroBridge anlr))) anr)) (Lsyl mZeroBridge (mpbird (Lsyl emptyEq ,oe) an3l))))))
							emptySet)))))
		(theorem F pub wr_offSucc ((T K class))
			#"pNat K -> wr_off T (ms K) = pAdd (wr_off T K) (wr_insLen T K)"
			(fresh
				'(!! opsUseNat n Lid @ !! opsUseZero e @ !! opsUse z (La1i (! orderedPairExists e e z)) @ !!
					wrOff_useTwo v o (sylc wrOff_exist (iand anr anlr) (anwll anrl)) @ ! opsUseSucc n m _ _ @
					!! wrOff_useTwo w p (sylc wrOff_next anr anlr) @ Lsyl wrOff_succCore @ iand
					(iand (iand (iand an4lr an3lr) an5lr) anllr) (iand anlr anr))))
		(theorem F wr_offNat ((T K class)) #"pNat K -> pNat (wr_off T K)"
			(fresh
				'(!! opsUseNat n Lid @ !! opsUseZero e @ !! opsUse z (La1i (! orderedPairExists e e z)) @ !!
					wrOff_useTwo v o (sylc wrOff_exist (iand anr anlr) (anwll anrl)) @ !! opsNatI o
					(Lsyl anll anr) (opsSym @ Lsyl wrOff_val @ iand (iand (iand anllr anlr) an3lr) anr))))
		(def F local wrOff_gap ((T K X class) (dummy d set)) wff
			#"E. d (finiteNat d /\ pAdd (wr_off T K) d = wr_off T (pAdd K X))")
		(theorem F wrOff_gapCong ((T K A B class)) #"A = B -> (wrOff_gap T K A <-> wrOff_gap T K B)"
			(fresh '(!! exeqd d @ aneq2d @ Teqeqd (La1i mEqId) (Lsyl wrOff_cong Taddeq2))))
		(theorem F wrOff_gapZero ((T K class)) #"pNat K -> wrOff_gap T K mz"
			(fresh
				'(!! opsUseZero d @ Lsyl (!! iex d) @ iand (Lsyl finiteZero anr) @ mEqTrd
					(Taddeq2d @ Lsyl mZeroBridge anr) @ mEqTrd (Lsyl pAdd0 @ Lsyl wr_offNat anl) @ Lsyl
					wrOff_cong @ opsSym @ Lsyl pAdd0 anl)))
		(theorem F wrOff_gapStep ((T K Y class))
			#"(pNat K /\ pNat Y) -> wrOff_gap T K Y -> wrOff_gap T K (ms Y)"
			(fresh
				'(!! opsElim d @ exp @ !! opsUseNat c (sylc pAddNat (Lsyl bNatCv anrl) (La1i wr_insLenNat)) @
					Lsyl (!! iex c) @ iand anrl @ mEqTrd (Taddeq2d anrr) @ mEqTrd
					(opsSym @ Daddass (Lsyl wr_offNat an3l) (Lsyl bNatCv @ Lsyl anl anlr) (La1i wr_insLenNat))
					@ mEqTrd (Taddeqd (Lsyl anr anlr) (La1i mEqId)) @ mEqTrd
					(opsSym @ Lsyl wr_offSucc @ sylc pAddNat an3l anllr) @ Lsyl wrOff_cong @ opsSym @ sylc
					pAddS an3l anllr)))
		(theorem F wr_offMono ((T K D class) (bound d set))
			#"pNat K -> pNat D -> E. d (finiteNat d /\ pAdd (wr_off T K) d = wr_off T (pAdd K D))"
			(fresh
				'(!! interpIndD x y wrOff_gapCong wrOff_gapCong wrOff_gapCong wrOff_gapCong wrOff_gapZero
					wrOff_gapStep)))))
