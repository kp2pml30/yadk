# Transpiled once from R3.2.2/bk/src.mm1 at eb542aff0297; this is the source
(define-library (R3.2.2 bk src)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.2 bk defs) F) R3.2.2/bk/defs:)
		(prefix (only (R3.2.2 stage R2.3.2b yair irCat) F) R3.2.2/stage/R2.3.2b/yair/irCat:))
	(export F bkd-pth bkd-mp3 bkd-mp2 bks-an bks-ar bks-W2)
	(begin
		(define F (unit "R3.2.2/bk/src"))
		(import-unit F R3.2.2/bk/defs:F)
		(import-unit F R3.2.2/stage/R2.3.2b/yair/irCat:F)
		# Lists
		(theorem F bkL_tlAt ((a b set) (bound w set)) #"iterEdge a b bk_tl <-> E. w zOp w b a"
			(fresh '(!! relationAt u v @ exp @ !! exeqd w @ bitrd (Lsyl fOpR anr) (Lsyl opOut anl))))
		(theorem F bkL_tlI ((a b w set)) #"zOp w b a -> iterEdge a b bk_tl"
			(fresh '(sylibr bkL_tlAt (!! put x (bi2d fOpL)))))
		(theorem F bkL_tlFun () #"rightUnique bk_tl"
			(fresh
				'(!! ax_gen x @ !! ax_gen u @ !! ax_gen v @ Lsyl
					(!! eex w @ syl5 (bi1i bkL_tlAt) @ Lcom12 @ !! eex w2 @ Lcom12 @ syl6 anr opInject)
					(bi1i bkL_tlAt))))
		(def F local bkL_finC ((dummy a b set)) class #"relationClass a b (finiteNat a)")
		(theorem F bkL_finAt ((n v set)) #"iterEdge n v bkL_finC <-> finiteNat n"
			(fresh '(!! relationAt a b @ exp @ Lsyl bFin anl)))
		(theorem F bkL_finStable ((z set) (R class)) #"foldStable z R bkL_finC"
			(fresh
				'(iani (!! ax_gen e (Lsyl (bi2i bkL_finAt) finiteZero))
					(!! ax_gen n @ !! ax_gen m @ !! ax_gen v @ !! ax_gen w @ exp @ a1d @ Lsyl (bi2i bkL_finAt)
						@ sylc finiteStep (Lsyl (bi1i bkL_finAt) anl) anr))))
		(theorem F bkL_foldFin ((z set) (R class) (n v set)) #"foldVal z R n v -> finiteNat n"
			'(Lsyl (bi1i bkL_finAt) (foldInduction bkL_finStable)))
		(theorem F bkL_funB ((bound a b c set) (z set) (R class))
			#"rightUnique R -> foldVal z R a b -> foldVal z R a c -> b =s c"
			'(exp @ exp @ Lmpd anr @ Lmpd anlr @ Lmpd (Lsyl bkL_foldFin anlr) @ Lsyl foldFunction anll))
		(theorem F bkL_cp ((t set) (bound x set)) #"E. x x =s t"
			'(!! put1 x Lid))
		(theorem F bkL_funW ((bound a b c set) (z set) (R class) (n u v set))
			#"a =s n -> b =s u -> c =s v -> rightUnique R -> foldVal z R n u -> foldVal z R n v -> u =s v"
			'(exp @ exp @ mpbid
				(imeqd biidd @ imeqd (bitrd (Lsyl foldL anll) (Lsyl foldR anlr)) @ imeqd
					(bitrd (Lsyl foldL anll) (Lsyl foldR anr)) (eqeqd anlr anr)) (La1i bkL_funB)))
		(theorem F bkL_funR ((z set) (R class) (n u v set))
			#"rightUnique R -> foldVal z R n u -> foldVal z R n v -> u =s v"
			(fresh
				'(!! opsUse a (La1i bkL_cp) @ !! opsUse b (La1i bkL_cp) @ !! opsUse c (La1i bkL_cp) @ Lmpd
					an3l @ Lmpd anr @ Lmpd anlr @ Lsyl bkL_funW anllr)))
		(theorem F bkL_tlFunR ((z n u v set)) #"foldVal z bk_tl n u -> foldVal z bk_tl n v -> u =s v"
			'(ax_mp bkL_tlFun bkL_funR))
		(theorem F bkL_foldBase ((a b set) (R class) (n v set))
			#"a =s b -> (foldVal a R n v <-> foldVal b R n v)"
			(fresh
				'(!! exeqd C @ aneq2d @ !! aleqd I @ imeq1d @ aneq1d @ !! aleqd e @ imeq2d @ imeqd cellR cellR)))
		(theorem F bkL_dropI ((L J class) (z j l set))
			#"z = L -> j = J -> foldVal z bk_tl j l -> bk_drop L J l"
			(fresh
				'(exp @ exp @ !! put z2 @ exp @ !! put j2 @ exp @ iand
					(iand (mEqTrd (Lsyl (bi2i mSetEq) anrl) (Lsyl anll (Lsyl anr anr)))
						(mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl anlr (Lsyl anr anr))))
					(mpbird (Lsyl foldL anl) (mpbird (Lsyl bkL_foldBase anrl) (Lsyl anr (Lsyl anr anr)))))))
		(theorem F bkL_dropE ((L J class) (z j l set))
			#"z = L -> j = J -> bk_drop L J l -> foldVal z bk_tl j l"
			(fresh
				'(exp @ Lcom12 @ !! eex z2 @ !! eex j2 @ Lcom12 @ exp @ mpbid
					(Lsyl foldL (opsSame (Lsyl anlr anr) anlr (La1i mEqId)))
					(mpbid (Lsyl bkL_foldBase (opsSame (Lsyl anll anr) anll (La1i mEqId))) (Lsyl anr anr)))))
		(theorem F bkL_dropCong ((L J class) (a b set)) #"a =s b -> (bk_drop L J a <-> bk_drop L J b)"
			(fresh '(!! exeqd z @ !! exeqd j @ aneq2d foldR)))
		(theorem F bkL_mzCz () #"mz = cz"
			(fresh '(ax_mp emptySet (!! eex e (sylc ir_eqtr3 mZeroBridge (bi1i ir_emptyCz))))))
		(theorem F pub bk_dropZero ((L class) (l set)) #"bk_drop L mz l <-> l = L"
			(fresh
				'(ibii
					(!! eex z @ !! eex j @ mEqTrd
						(Lsyl (bi2i mSetEq) @ sylc bkL_tlFunR anr
							(Lsyl foldZero @ Lsyl (bi2i ir_emptyCz) @ mEqTrd anlr (La1i bkL_mzCz))) anll)
					(!! opsUse e (La1i emptySet) @ Lmpd (Lsyl foldZero anr) @ Lmpd (Lsyl mZeroBridge anr) @
						Lsyl bkL_dropI anl))))
		(theorem F bkL_dropCongJ ((L J K class) (l set)) #"J = K -> (bk_drop L J l <-> bk_drop L K l)"
			(fresh '(!! exeqd z @ !! exeqd j @ aneq1d @ aneq2d ir_eqeq2)))
		(theorem F bkL_dropBase ((L J class) (l set) (bound z set)) #"bk_drop L J l -> E. z z = L"
			(fresh '(!! eex z2 @ !! eex j @ !! put z @ exp @ mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl anll anr))))
		(theorem F bkL_succW ((bound a b c d set) (z set) (R class) (n m v w set))
			#"a =s n -> b =s m -> c =s v -> d =s w -> foldVal z R n v -> zSucc n m -> iterEdge v w R -> foldVal z R m w"
			'(exp @ exp @ exp @ mpbid
				(imeqd (bitrd (Lsyl foldL an3l) (Lsyl foldR anlr)) @ imeqd
					(bitrd (Lsyl succEqL an3l) (Lsyl succEqR anllr)) @ imeqd
					(bitrd (Lsyl edgeL anlr) (Lsyl edgeR anr)) (bitrd (Lsyl foldL anllr) (Lsyl foldR anr)))
				(La1i foldSucc)))
		(theorem F bkL_foldSuccR ((z set) (R class) (n m v w set))
			#"foldVal z R n v -> zSucc n m -> iterEdge v w R -> foldVal z R m w"
			(fresh
				'(!! opsUse a (La1i bkL_cp) @ !! opsUse b (La1i bkL_cp) @ !! opsUse c (La1i bkL_cp) @ !!
					opsUse d (La1i bkL_cp) @ Lmpd an4l @ Lmpd anr @ Lmpd anlr @ Lmpd anllr @ Lsyl bkL_succW
					an3lr)))
		(theorem F bkL_succEW ((bound a b c v set) (z set) (R class) (n m w set))
			#"a =s n -> b =s m -> c =s w -> zSucc n m -> foldVal z R m w -> E. v (foldVal z R n v /\ iterEdge v w R)"
			'(exp @ exp @ mpbid
				(imeqd (bitrd (Lsyl succEqL anll) (Lsyl succEqR anlr)) @ imeqd
					(bitrd (Lsyl foldL anlr) (Lsyl foldR anr)) @ !! exeqd v @ aneqd (Lsyl foldL anll)
					(Lsyl edgeR anr)) (La1i (bi1d foldSuccEq))))
		(theorem F bkL_foldSuccE ((z set) (R class) (n m w set) (bound v set))
			#"zSucc n m -> foldVal z R m w -> E. v (foldVal z R n v /\ iterEdge v w R)"
			(fresh
				'(!! opsUse a (La1i bkL_cp) @ !! opsUse b (La1i bkL_cp) @ !! opsUse c (La1i bkL_cp) @ Lmpd
					an3l @ Lmpd anr @ Lmpd anlr @ Lsyl bkL_succEW anllr)))
		(theorem F bkL_dropSuccS ((L class) (n s l set) (bound m x set))
			#"zSucc n s -> (bk_drop L s l <-> E. m (bk_drop L n m /\ E. x zOp x l m))"
			(fresh
				(begin (define FOLD '(mpbid (Lsyl foldL (Lsyl (bi1i mSetEq) (Lsyl anlr anr))) (Lsyl anr anr)))
					(define DROP
						'(Lmpd (Lsyl anl anr) (Lmpd (La1i mEqId) (Lsyl bkL_dropI (Lsyl anll (Lsyl anr anl))))))
					(define FOLDn '(Lmpd (Lsyl anl (Lsyl anr anl)) (Lmpd (La1i mEqId) (Lsyl bkL_dropE anr))))
					(define FOLDs
						`(Lmpd (Lsyl (bi2i bkL_tlAt) (Lsyl anr (Lsyl anr anl)))
							(Lmpd (Lsyl anl anl) (Lsyl bkL_foldSuccR ,FOLDn))))
					`(ibid
						(Lcom12
							(!! eex z
								(!! eex j (Lcom12 (exp (Lmpd (sylc bkL_foldSuccE anl ,FOLD) (!! eximd m (exp (iand ,DROP (Lsyl (bi1i bkL_tlAt) (Lsyl anr anr)))))))))))
						(Lcom12
							(!! eex m
								(Lcom12 (exp (!! opsUse z (Lsyl bkL_dropBase (Lsyl anl anr)) (Lmpd ,FOLDs (Lmpd (La1i mEqId) (Lsyl bkL_dropI anr))))))))))))
		(theorem F pub bk_dropSucc ((L N class) (l set) (bound m x set))
			#"pNat N -> (bk_drop L (ms N) l <-> E. m (bk_drop L N m /\ E. x zOp x l m))"
			(fresh
				'(!! eex n @ !! opsUse s (La1i successorExists) @ bitrd
					(Lsyl bkL_dropCongJ @ Lsyl ir_eqcom @ mEqTrd (Lsyl mSuccBridge anr)
						(mSuccEqd (Lsyl anr anl)))
					(bitrd (Lsyl bkL_dropSuccS anr) (!! exeqd m @ aneq1d @ Lsyl bkL_dropCongJ (Lsyl anr anl))))))
		(theorem F pub bk_dropFun ((L N class) (l m set)) #"bk_drop L N l -> bk_drop L N m -> l = m"
			(fresh
				'(!! eex z @ !! eex j @ exp @ Lsyl (bi2i mSetEq) @ sylc bkL_tlFunR (Lsyl anr anl)
					(Lmpd anr @ Lmpd (Lsyl anlr anl) @ Lsyl bkL_dropE (Lsyl anll anl)))))
		(theorem F bkL_nthI ((L J X class) (l r x set)) #"bk_drop L J l -> x = X -> zOp x r l -> bk_nth L J X"
			(fresh
				(begin (define P3 '(Lsyl anr (Lsyl anr anr)))
					`(exp
						(exp
							(!! put l2
								(exp (!! put r2 (exp (!! put x2 (exp (iand (iand (mpbird (Lsyl bkL_dropCong (Lsyl anl (Lsyl anr anr))) (Lsyl anll ,P3)) (mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl anlr ,P3))) (mpbird (Lsyl opCongA anl) (mpbird (Lsyl opCongB anrl) (mpbird (Lsyl opCongP (Lsyl anl (Lsyl anr anr))) (Lsyl anr ,P3))))))))))))))))
		(theorem F pub bk_nthFun ((L N X Y class)) #"bk_nth L N X -> bk_nth L N Y -> X = Y"
			(fresh
				(begin (define ll2 '(Lsyl (bi1i mSetEq) (sylc bk_dropFun (Lsyl anll anl) (Lsyl anll anr))))
					(define xx2
						`(Lsyl anl (sylc opInject (Lsyl anr anl) (mpbird (Lsyl opCongP ,ll2) (Lsyl anr anr)))))
					`(!! eex l
						(!! eex r
							(!! eex x
								(Lcom12 (!! eex l2 (!! eex r2 (!! eex x2 (Lcom12 (exp (mEqTrd (Lsyl ir_eqcom (Lsyl anlr anl)) (mEqTrd (Lsyl (bi2i mSetEq) ,xx2) (Lsyl anlr anr)))))))))))))))
		(theorem F pub bk_nthZero ((x r l set)) #"zOp x r l -> bk_nth l mz x"
			'(ax_mp mEqId (ax_mp (mpbir bk_dropZero mEqId) bkL_nthI)))
		(def F local bkL_shP ((l r set) (N class) (dummy m set)) wff
			#"A. m (bk_drop l (ms N) m <-> bk_drop r N m)")
		(theorem F bkL_shCong ((l r set) (N K class)) #"N = K -> (bkL_shP l r N <-> bkL_shP l r K)"
			(fresh '(!! aleqd m @ bieqd (Lsyl bkL_dropCongJ Tsuceq) bkL_dropCongJ)))
		(theorem F bkL_shGet ((l r set) (N class) (a set))
			#"bkL_shP l r N -> (bk_drop l (ms N) a <-> bk_drop r N a)"
			(fresh '(get @ exp @ mpbid (bieqd (Lsyl bkL_dropCong anl) (Lsyl bkL_dropCong anl)) anr)))
		(theorem F bkL_b1 ((x r l m m2 set) (bound t set))
			#"zOp x r l -> m2 =s l -> E. t zOp t m m2 -> m =s r"
			'(exp @ Lcom12 @ !! eex t @ Lcom12 @ exp @ Lsyl anr @ sylc opInject
				(mpbid (Lsyl opCongP anlr) anr) anll))
		(theorem F bkL_shInd ((x r l set) (N class)) #"zOp x r l -> pNat N -> bkL_shP l r N"
			(fresh
				(begin (define M2L '(Lsyl (bi1i mSetEq) (Lsyl (bi1i bk_dropZero) (Lsyl anl anr))))
					(define B1
						`(Lcom12
							(!! eex m2 (Lcom12 (exp (Lmpd (Lsyl anr anr) (Lmpd ,M2L (Lsyl bkL_b1 anl))))))))
					(define B2
						'(exp
							(!! put m2
								(exp (iand (mpbird (Lsyl bkL_dropCong anl) (La1i (mpbir bk_dropZero mEqId))) (!! put t (exp (mpbird (Lsyl opCongA anl) (mpbird (Lsyl opCongB (Lsyl anr (Lsyl anr anr))) (mpbird (Lsyl opCongP (Lsyl anl anr)) (Lsyl anl (Lsyl anr anr))))))))))))
					`(!! interpIndD k y bkL_shCong bkL_shCong bkL_shCong bkL_shCong
						(!! iald m
							(bitrd (La1i (bk_dropSucc pZeroNat))
								(bitr4d (ibid ,B1 ,B2) (La1i (bitr bk_dropZero mSetEq)))))
						(exp
							(!! iald m
								(bitr4d (bitrd (Lsyl bk_dropSucc (Lsyl pSuccNat anlr)) (!! exeqd m2 (aneq1d (Lsyl bkL_shGet anr)))) (Lsyl bk_dropSucc anlr))))))))
		(theorem F pub bk_nthSucc ((N X class) (x r l set))
			#"pNat N -> zOp x r l -> (bk_nth l (ms N) X <-> bk_nth r N X)"
			(fresh
				'(exp @ !! exeqd a @ !! exeqd b @ !! exeqd c @ aneq1d @ aneq1d @ Lsyl bkL_shGet
					(sylc bkL_shInd anr anl))))
		(theorem F bkL_nthCongJ ((L J K X class)) #"J = K -> (bk_nth L J X <-> bk_nth L K X)"
			(fresh '(!! exeqd l @ !! exeqd r @ !! exeqd x @ aneq1d @ aneq1d bkL_dropCongJ)))
		(theorem F bkL_nthCongX ((L J X Y class)) #"X = Y -> (bk_nth L J X <-> bk_nth L J Y)"
			(fresh '(!! exeqd l @ !! exeqd r @ !! exeqd x @ aneq1d @ aneq2d ir_eqeq2)))
		(theorem F bkL_nthSet ((L J X class) (bound j set)) #"bk_nth L J X -> E. j j = J"
			(fresh
				'(!! eex l @ !! eex r @ !! eex x @ Lsyl
					(!! eex z @ !! eex j2 @ !! put j @ exp @ mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl anlr anr))
					anll)))
		(theorem F pub bk_nthAt ((L N class) (x set)) #"bk_nth L N x -> bk_at L N = x"
			(fresh
				(begin (define NY '(mpbid (Lsyl bkL_nthCongJ (Lsyl anll anr)) (Lsyl anlr anr)))
					(define YX (list 'Lsyl '(bi1i mSetEq) (list 'sylc 'bk_nthFun NY 'anl)))
					(define JN '(mEqTrd (Lsyl (bi2i mSetEq) (Lsyl anl anr)) (Lsyl anr (Lsyl anr anr))))
					(define NJY
						(list 'mpbird
							(list 'bitrd (list 'Lsyl 'bkL_nthCongJ JN)
								'(Lsyl bkL_nthCongX (Lsyl (bi2i mSetEq) anl)))
							'(Lsyl anl (Lsyl anl (Lsyl anr anr)))))
					`(!! iald i
						(bitr4d
							(bitrd (La1i (!! mBeta z (!! exeqd j (!! exeqd y (aneq2d elemEq)))))
								(ibid (Lcom12 (!! eex j (!! eex y (Lcom12 (exp (mpbid (Lsyl memREq ,YX) (Lsyl anr anr))))))) (exp (Lmpd (Lsyl bkL_nthSet anl) (Lcom12 (!! eex j2 (Lcom12 (exp (!! put j (exp (!! put y (exp (iand (iand ,JN ,NJY) (mpbird (Lsyl memREq anl) (Lsyl anr (Lsyl anl (Lsyl anr anr)))))))))))))))))
							(La1i mMember))))))
		(theorem F bkL_ltSucc ((Y N class)) #"pNat Y -> pNat N -> paLT Y (ms N) -> Y = N \/ paLT Y N"
			'(exp @ exp @ Lmpd (sylc ordSuccBound anll anr)
				(orimd (bi1d (sylc pPeano2 anll anlr)) (bi1d (sylc ordSucc anll anlr)))))
		(theorem F bkL_zeroLe ((B class)) #"pNat B -> (mz = B \/ paLT mz B)"
			'(syl5 (con3 ir_eqcom) ordNonzero))
		(def F local bkL_tr ((A B class)) wff #"(A = B \/ paLT A B) \/ paLT B A")
		(theorem F bkL_trCong ((A C B class)) #"A = C -> (bkL_tr A B <-> bkL_tr C B)"
			'(oreqd (oreqd Teqeq1 word_ltCongL) ordLtCongR))
		(theorem F bkL_tri ((A B class)) #"pNat B -> pNat A -> bkL_tr A B"
			(fresh
				'(!! interpIndD x y bkL_trCong bkL_trCong bkL_trCong bkL_trCong (Lsyl orl bkL_zeroLe)
					(eord
						(eord (exp @ orrd @ mpbid (Lsyl word_ltCongL anr) (Lsyl ordLtSuccSelf anlr))
							(exp @ Lsyl orl @ sylc ordSuccBound anlr anr))
						(exp @ orrd @ Lmpd (Lsyl ordLtSuccSelf anlr) @ Lmpd anr @ Lsyl ordTrans anll)))))
		(def F local bkL_preP ((L Y N class) (dummy l r u x set)) wff
			#"A. l (bk_drop L N l -> paLT Y N -> E. u (bk_drop L Y u /\ E. x E. r zOp x r u))")
		(theorem F bkL_prePCong ((L Y N K class)) #"N = K -> (bkL_preP L Y N <-> bkL_preP L Y K)"
			(fresh '(!! aleqd l @ imeqd bkL_dropCongJ (imeq1d ordLtCongR))))
		(theorem F bkL_pairRenU ((l m u set) (bound t x r set))
			#"u =s m -> E. t zOp t l m -> E. x E. r zOp x r u"
			'(Lcom12 @ !! eex t @ Lcom12 @ exp @ Lsyl ir_consRen (mpbird (Lsyl opCongP anl) anr)))
		(theorem F bkL_preW ((L Y class) (l m set) (bound u x r t set))
			#"bk_drop L Y m -> E. t zOp t l m -> E. u (bk_drop L Y u /\ E. x E. r zOp x r u)"
			'(exp @ !! put u @ exp @ iand (mpbird (Lsyl bkL_dropCong anl) (Lsyl anl anr))
				(sylc bkL_pairRenU anl (Lsyl anr anr))))
		(theorem F bkL_preInd ((L Y N class)) #"pNat Y -> pNat N -> bkL_preP L Y N"
			(fresh
				(begin (define A0 '(Lsyl anl (Lsyl anl (Lsyl anl anl))))
					(define A1 '(Lsyl anr (Lsyl anl (Lsyl anl anl)))) (define A2 '(Lsyl anr (Lsyl anl anl)))
					(define CASES (list 'Lmpd 'anr (list 'sylc 'bkL_ltSucc A0 A1)))
					(define EXM (list 'mpbid (list 'Lsyl 'bk_dropSucc A1) '(Lsyl anr anl)))
					(define INST '(get (exp (mpbid (imeq1d (Lsyl bkL_dropCong anl)) anr))))
					(define C1
						'(exp (Lsyl (mpbird (Lsyl bkL_dropCongJ anr) (Lsyl anl (Lsyl anr anl))) bkL_preW)))
					(define C1b
						'(exp
							(Lmpd (Lsyl anr (Lsyl anr anl))
								(Lsyl bkL_preW (mpbird (Lsyl bkL_dropCongJ anr) (Lsyl anl (Lsyl anr anl)))))))
					(define C2
						(list 'exp
							(list 'Lmpd 'anr
								(list 'Lmpd '(Lsyl anl (Lsyl anr anl)) (list 'Lsyl INST (list 'Lsyl A2 '(Lsyl anl anl)))))))
					(list '!! 'interpIndD 'k 'y 'bkL_prePCong 'bkL_prePCong 'bkL_prePCong 'bkL_prePCong
						'(!! iald l (exp (exp (sylc absurd (Lsyl ordZeroLeast anll) anr))))
						(list 'exp
							(list '!! 'iald 'l2
								(list 'exp (list 'exp (list 'Lmpd EXM (list 'Lcom12 (list '!! 'eex 'm (list 'Lcom12 (list 'exp (list 'Lmpd (list 'Lsyl CASES 'anl) (list 'eord C1b C2)))))))))))))))
		(theorem F bkL_pre ((L Y N class) (l set) (bound u x r set))
			#"pNat Y -> pNat N -> bk_drop L N l -> paLT Y N -> E. u (bk_drop L Y u /\ E. x E. r zOp x r u)"
			(fresh
				'(exp @ Lsyl (get @ exp @ mpbid (imeq1d (Lsyl bkL_dropCong anl)) anr)
					(sylc bkL_preInd anl anr))))
		(theorem F bkL_exPairNE ((u set) (bound x r set)) #"E. x E. r zOp x r u -> ~ zEmpty u"
			'(!! eex x @ !! eex r opNonEmpty))
		(theorem F bkL_preNo ((L Y N class) (l0 l1 set))
			#"pNat Y -> pNat N -> bk_drop L N l0 -> paLT Y N -> bk_drop L Y l1 -> ~ zEmpty l1"
			(fresh
				'(exp @ exp @ exp @ Lmpd (Lmpd anr @ Lmpd anlr @ sylc bkL_pre an3l anllr) @ Lcom12 @ !! eex u
					@ Lcom12 @ exp @ exp @ mpbid
					(noteqd @ Lsyl emptyCong @ Lsyl (bi1i mSetEq) @ sylc bk_dropFun (Lsyl anl (Lsyl anr anl))
						anr) (Lsyl bkL_exPairNE (Lsyl anr (Lsyl anr anl))))))
		(theorem F bkL_lenAt ((L class) (y set) (bound n l set))
			#"finiteNat y -> (pEl y (pAb n (E. l (bk_drop L n l /\ zEmpty l))) <-> E. l (bk_drop L y l /\ zEmpty l))"
			'(syl5bb
				(bitr bElCv (!! mBeta n @ aneqd bFin (!! exeqd l @ aneq1d (Lsyl bkL_dropCongJ (bi2i mSetEq)))))
				bian1))
		(theorem F pub bk_listLen ((L N class)) #"bk_list L N -> bk_len L = N"
			(fresh
				(begin (define pN '(Lsyl anl (Lsyl anl (Lsyl anl anl))))
					(define py '(Lsyl bNatCv (Lsyl anr (Lsyl anl anl))))
					(define C1
						(list 'exp
							(list 'sylc 'absurd
								(list 'Lmpd '(Lsyl anl (Lsyl anr (Lsyl anl anl))) (list 'Lmpd 'anr (list 'Lmpd '(Lsyl anl (Lsyl anr anl)) (list 'sylc 'bkL_preNo (list 'Lsyl py 'anl) (list 'Lsyl pN 'anl)))))
								'(Lsyl anr (Lsyl anr (Lsyl anl anl))))))
					(define C2
						(list 'exp
							(list 'sylc 'absurd
								(list 'Lmpd '(Lsyl anl (Lsyl anr anl)) (list 'Lmpd 'anr (list 'Lmpd '(Lsyl anl (Lsyl anr (Lsyl anl anl))) (list 'sylc 'bkL_preNo (list 'Lsyl pN 'anl) (list 'Lsyl py 'anl)))))
								'(Lsyl anr (Lsyl anr anl)))))
					(define FWD
						(list 'Lcom12
							(list '!! 'eex 'l1
								(list 'Lcom12 (list 'exp (list 'Lmpd '(Lsyl anr (Lsyl anl anl)) (list 'Lcom12 (list '!! 'eex 'l0 (list 'Lcom12 (list 'exp (list 'Lmpd (list 'sylc 'bkL_tri pN py) (list 'eord (list 'eord 'idd C1) C2))))))))))))
					(define BWD
						'(exp (mpbird (exeqd (aneq1d (Lsyl bkL_dropCongJ anr))) (Lsyl anr (Lsyl anl anl)))))
					(list 'sylc '(!! pTheid x) 'anl
						(list '!! 'iald 'y
							(list 'exp
								(list 'bitrd '(Lsyl bkL_lenAt anr) (list 'bitrd (list 'ibid FWD BWD) '(bicomd (Lsyl bSingleAt anr))))))))))
		(theorem F bkL_nthEx ((L J class) (bound u x r set))
			#"E. u (bk_drop L J u /\ E. x E. r zOp x r u) -> E. x bk_nth L J x"
			'(!! eex u (imp (!! eximd x (Lcom12 (!! eex r (Lcom12 (mpi mEqId bkL_nthI))))))))
		(theorem F pub bk_listNth ((bound x set) (L N I class))
			#"bk_list L N -> pNat I -> paLT I N -> E. x bk_nth L I x"
			(fresh
				'(exp @ exp @ Lmpd (Lsyl anr anll) @ Lcom12 @ !! eex l0 @ Lcom12 @ exp @ Lsyl bkL_nthEx @ Lmpd
					(Lsyl anr anl) @ Lmpd (Lsyl anl anr) @ sylc bkL_pre (Lsyl anlr anl)
					(Lsyl anl (Lsyl anll anl)))))
		# De Bruijn numerals
		(theorem F bkN_irsAt ((a b set)) #"iterEdge a b bk_irs <-> b = ir_s a"
			(fresh
				'(!! relationAt u v @ exp @ bitrd (Lsyl ir_eqeq1 (Lsyl (bi2i mSetEq) anr))
					(Lsyl ir_eqeq2 (sylc ir_pairEq (La1i mEqId) (Lsyl (bi2i mSetEq) anl))))))
		(theorem F bkN_irsFun () #"rightUnique bk_irs"
			(fresh
				'(!! ax_gen x @ !! ax_gen u @ !! ax_gen v @ exp @ Lsyl (bi1i mSetEq) @ sylc ir_eqtr4
					(Lsyl (bi1i bkN_irsAt) anl) (Lsyl (bi1i bkN_irsAt) anr))))
		(theorem F bkN_irsTotal () #"totalEdge bk_irs"
			(fresh '(!! ax_gen v @ eximi (bi2i bkN_irsAt) (ir_sIsSet ir_setIsSet))))
		(theorem F bks_numVal ((N class) (z n v set))
			#"z = cz -> n = N -> foldVal z bk_irs n v -> bk_num N = v"
			(fresh
				(begin (define ZZ '(opsSame (Lsyl anll anr) (Lsyl anll anl) (La1i mEqId)))
					(define NN '(opsSame (Lsyl anlr anr) (Lsyl anlr anl) (La1i mEqId)))
					(define VV
						`(sylc (bkL_funR bkN_irsFun)
							(mpbid (Lsyl foldL ,NN) (mpbid (Lsyl bkL_foldBase ,ZZ) (Lsyl anl (Lsyl anr anr))))
							(Lsyl anr anl))) (define D '(Lsyl anr (Lsyl anr anr)))
					`(exp
						(exp
							(!! iald i
								(bitr4d (bitrd (La1i (!! mBeta y (!! exeqd z2 (!! exeqd n2 (!! exeqd v2 (aneq2d (aneq2d elemEq))))))) (ibid (Lcom12 (!! eex z2 (!! eex n2 (!! eex v2 (Lcom12 (exp (mpbid (Lsyl memREq ,VV) (Lsyl anr (Lsyl anr anr))))))))) (exp (!! put z2 (exp (!! put n2 (exp (!! put v2 (exp (iand (iand (mEqTrd (Lsyl (bi2i mSetEq) (Lsyl anl (Lsyl anr anr))) (Lsyl anll (Lsyl anl ,D))) (mEqTrd (Lsyl (bi2i mSetEq) (Lsyl anl anr)) (Lsyl anlr (Lsyl anl ,D)))) (iand (mpbird (Lsyl bkL_foldBase (Lsyl anl (Lsyl anr anr))) (mpbird (Lsyl foldL (Lsyl anl anr)) (mpbird (Lsyl foldR anl) (Lsyl anr (Lsyl anl ,D))))) (mpbird (Lsyl memREq anl) (Lsyl anr ,D))))))))))))) (La1i mMember))))))))
		(theorem F bkN_ex ((N class) (bound z n v set))
			#"pNat N -> E. z E. n E. v ((z = cz /\ n = N) /\ foldVal z bk_irs n v)"
			(fresh
				(begin (define C '(Lsyl anr (Lsyl anr anr)))
					`(!! eex n0
						(!! opsUse z0 (La1i emptySet)
							(Lmpd (Lsyl (ax_mp bkN_irsTotal foldTotal) (Lsyl anl anl))
								(Lcom12 (!! eex v0 (Lcom12 (exp (!! put z (exp (!! put n (exp (!! put v (exp (iand (iand (mEqTrd (Lsyl (bi2i mSetEq) (Lsyl anl (Lsyl anr anr))) (Lsyl (bi1i ir_emptyCz) (Lsyl anr (Lsyl anl ,C)))) (mEqTrd (Lsyl (bi2i mSetEq) (Lsyl anl anr)) (Lsyl anr (Lsyl anl (Lsyl anl ,C))))) (mpbird (Lsyl bkL_foldBase (Lsyl anl (Lsyl anr anr))) (mpbird (Lsyl foldL (Lsyl anl anr)) (mpbird (Lsyl foldR anl) (Lsyl anr ,C)))))))))))))))))))))
		(theorem F bkN_valE ((N class) (z n v set))
			#"(z = cz /\ n = N) /\ foldVal z bk_irs n v -> bk_num N = v"
			'(Lmpd anr @ Lmpd anlr @ Lsyl bks_numVal anll))
		(theorem F pub bk_numZero () #"bk_num mz = cz"
			(fresh
				'(ax_mp emptySet @ !! eex e @ ax_mp emptySet @ !! eex e2 @ Lcom12 @ exp @ sylc ir_eqtr
					(Lmpd (Lsyl foldZero anr) @ Lmpd (Lsyl mZeroBridge anr) @ Lsyl bks_numVal
						(Lsyl (bi1i ir_emptyCz) anl)) (Lsyl (bi1i ir_emptyCz) anl))))
		(theorem F pub bk_numSucc ((N class)) #"pNat N -> bk_num (ms N) = ir_s (bk_num N)"
			(fresh
				(begin (define Q '(Lsyl anl anl))
					(define BW
						(list 'Lmpd
							(list 'Lmpd '(Lsyl (bi2i bkN_irsAt) anr)
								(list 'Lmpd '(Lsyl anr anl) (list 'Lsyl 'bkL_foldSuccR (list 'Lsyl 'anr Q))))
							(list 'Lmpd
								'(mEqTrd (Lsyl mSuccBridge (Lsyl anr anl)) (mSuccEqd (Lsyl anlr (Lsyl anl anl))))
								(list 'Lsyl 'bks_numVal (list 'Lsyl 'anll Q)))))
					(define BV (list 'Lsyl 'bkN_valE Q))
					(list 'Lsyl
						(list '!! 'eex 'z
							(list '!! 'eex 'n
								(list '!! 'eex 'v (list '!! 'opsUse 's '(La1i successorExists) (list '!! 'opsUse 'w '(La1i (ir_sIsSet ir_setIsSet)) (list 'mEqTrd BW (list 'mEqTrd 'anr (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'Lsyl 'ir_eqcom BV)))))))))
						'bkN_ex))))
		(theorem F pub bk_numSet ((N class)) #"pNat N -> ir_isSet (bk_num N)"
			(fresh
				'(Lsyl
					(!! eex z @ !! eex n @ !! eex v @ !! put a @ exp @ mEqTrd (Lsyl (bi2i mSetEq) anl)
						(Lsyl ir_eqcom (Lsyl bkN_valE anr))) bkN_ex)))
		(theorem F bkN_numCong ((M K class)) #"M = K -> bk_num M = bk_num K"
			(fresh '(!! mAbsCond y @ !! exeqd z @ !! exeqd n @ !! exeqd v @ aneq1d @ aneq2d ir_eqeq2)))
		(def F local bkN_injP ((M class) (dummy n set)) wff #"A. n (pNat n -> bk_num M = bk_num n -> M = n)")
		(theorem F bkN_injPCong ((M K class)) #"M = K -> (bkN_injP M <-> bkN_injP K)"
			(fresh '(!! aleqd n @ imeq2d @ imeqd (Lsyl Teqeq1 bkN_numCong) Teqeq1)))
		(def F local bkN_caseQ ((M X class)) wff #"bk_num M = bk_num X -> M = X")
		(theorem F bkN_caseQCong ((M X K class)) #"X = K -> (bkN_caseQ M X <-> bkN_caseQ M K)"
			'(imeqd (Lsyl Teqeq2 bkN_numCong) Teqeq2))
		(theorem F bkN_injPGet ((Y class) (a set)) #"bkN_injP Y -> pNat a -> bk_num Y = bk_num a -> Y = a"
			(fresh
				'(get @ exp @ mpbid
					(imeqd (Lsyl bNatCong (Lsyl (bi2i mSetEq) anl))
						(imeqd (Lsyl Teqeq2 (Lsyl bkN_numCong (Lsyl (bi2i mSetEq) anl)))
							(Lsyl Teqeq2 (Lsyl (bi2i mSetEq) anl)))) anr)))
		(theorem F bkN_injInd ((M class)) #"pNat M -> bkN_injP M"
			(fresh
				(begin
					(define B0
						'(!! interpIndD k2 y2 bkN_caseQCong bkN_caseQCong bkN_caseQCong bkN_caseQCong
							(La1i (La1i mEqId))
							(a1d
								(exp (sylc absurd (La1i ir_czNeS) (mEqTrd (La1i (ir_eqcom bk_numZero)) (mEqTrd anr (Lsyl bk_numSucc (Lsyl anr anl)))))))))
					(define PY '(Lsyl anr (Lsyl anl (Lsyl anl (Lsyl anl anl))))) (define PY2 '(Lsyl anr anl))
					(define IH '(Lsyl anr (Lsyl anl (Lsyl anl anl))))
					(define SEQ
						(list 'mEqTrd (list 'Lsyl 'ir_eqcom (list 'Lsyl 'bk_numSucc PY))
							(list 'mEqTrd 'anr (list 'Lsyl 'bk_numSucc PY2))))
					(define S1
						(list '!! 'interpIndD 'k2 'y2 'bkN_caseQCong 'bkN_caseQCong 'bkN_caseQCong
							'bkN_caseQCong
							'(exp
								(sylc absurd (La1i ir_sNeCz) (mEqTrd (Lsyl ir_eqcom (Lsyl bk_numSucc (Lsyl anlr (Lsyl anl anl)))) (mEqTrd anr (La1i bk_numZero)))))
							(list 'a1d
								(list 'exp (list 'Lsyl 'Tsuceq (list 'Lmpd (list 'Lmpd SEQ (list 'sylc 'ir_sInj (list 'Lsyl 'bk_numSet PY) (list 'Lsyl 'bk_numSet PY2))) (list 'Lmpd PY2 (list 'Lsyl 'bkN_injPGet IH))))))))
					(list 'Lmpd 'Lid
						(list '!! 'interpIndD 'k 'y 'bkN_injPCong 'bkN_injPCong 'bkN_injPCong 'bkN_injPCong
							(list '!! 'iald 'n (list 'exp (list 'Lmpd 'anr B0)))
							(list 'exp (list '!! 'iald 'n (list 'exp (list 'Lmpd 'anr S1)))))))))
		(theorem F pub bk_numInj ((M N class)) #"pNat M -> pNat N -> bk_num M = bk_num N -> M = N"
			(fresh
				'(Lsyl
					(Lcom12 @ !! eex n0 @ exp @ exp @ mEqTrd
						(Lmpd (mEqTrd anr (Lsyl bkN_numCong (Lsyl ir_eqcom (Lsyl anlr anl)))) @ Lmpd
							(Lsyl bNatCv (Lsyl anll anl)) @ Lsyl bkN_injPGet (Lsyl anr anl)) (Lsyl anlr anl))
					bkN_injInd)))
		(theorem F bkL_dropCongL ((L K J class) (l set)) #"L = K -> (bk_drop L J l <-> bk_drop K J l)"
			(fresh '(!! exeqd z @ !! exeqd j @ aneq1d @ aneq1d ir_eqeq2)))
		(theorem F bkL_nthCongL ((L K J X class)) #"L = K -> (bk_nth L J X <-> bk_nth K J X)"
			(fresh '(!! exeqd l @ !! exeqd r @ !! exeqd x @ aneq1d @ aneq1d bkL_dropCongL)))
		(def F local bkN_lkP ((x set) (K class) (dummy g i set)) wff
			#"A. g A. i (i = bk_num K -> (ir_look g i x <-> bk_nth g K x))")
		(theorem F bkN_lkPCong ((x set) (K K2 class)) #"K = K2 -> (bkN_lkP x K <-> bkN_lkP x K2)"
			(fresh '(!! aleqd g @ !! aleqd i @ imeqd (Lsyl ir_eqeq2 bkN_numCong) (bieq2d bkL_nthCongJ))))
		(theorem F bkN_lkGet ((x set) (K class) (g i set))
			#"bkN_lkP x K -> i = bk_num K -> (ir_look g i x <-> bk_nth g K x)"
			(fresh
				'(Lsyl
					(get @ exp @ mpbid (Lsyl (imeqd (Lsyl ir_eqeq1 (bi2i mSetEq)) (bieq1d sem_lookCi)) anl)
						anr)
					(get @ exp @ mpbid
						(Lsyl (!! aleqd i0 @ imeq2d @ bieqd sem_lookCg (Lsyl bkL_nthCongL (bi2i mSetEq))) anl)
						anr))))
		(theorem F bkN_look0 ((g i x set)) #"zEmpty i -> (ir_look g i x <-> bk_nth g mz x)"
			(fresh
				(begin (define XU '(mpbid (sylc ir_lookZero (Lsyl anl anl) anr) (Lsyl anr anl)))
					(define LG '(Lsyl (bi1i mSetEq) (Lsyl (bi1i bk_dropZero) (Lsyl anll anr))))
					`(ibid
						(exp
							(Lmpd (Lsyl ir_lookNE anr)
								(Lcom12 (!! eex u (!! eex H (Lcom12 (exp (Lsyl bk_nthZero (mpbird (Lsyl opCongA ,XU) anr)))))))))
						(Lcom12
							(!! eex l
								(!! eex r (!! eex y (Lcom12 (exp (mpbird (sylc ir_lookZero anl (mpbid (Lsyl opCongP ,LG) (Lsyl anr anr))) (Lsyl (bi1i mSetEq) (Lsyl ir_eqcom (Lsyl anlr anr))))))))))))))
		(theorem F bkN_zLtS ((N class)) #"pNat N -> paLT mz (ms N)"
			'(Lmpd bkL_zeroLe
				(eord (exp @ mpbird (Lsyl word_ltCongL anr) (Lsyl ordLtSuccSelf anl))
					(exp @ Lmpd (Lsyl ordLtSuccSelf anl) @ Lmpd anr @ Lsyl ordTrans (La1i pZeroNat)))))
		(theorem F bkN_pairRen2 ((g m set) (bound x r u h set))
			#"m =s g -> E. x E. r zOp x r m -> E. u E. h zOp u h g"
			'(Lcom12 @ !! eex x @ !! eex r @ Lcom12 @ exp @ Lsyl ir_consRen (mpbid (Lsyl opCongP anl) anr)))
		(theorem F bkN_nthPair ((g set) (N X class) (bound u h set))
			#"pNat N -> bk_nth g (ms N) X -> E. u E. h zOp u h g"
			(fresh
				'(Lcom12 @ !! eex l1 @ !! eex r1 @ !! eex y1 @ Lcom12 @ exp @ Lmpd
					(Lmpd (Lsyl bkN_zLtS anl) @ Lmpd (Lsyl anll anr) @ sylc bkL_pre (La1i pZeroNat)
						(Lsyl pSuccNat anl)) @ Lcom12 @ !! eex u2 @ Lcom12 @ exp @ sylc bkN_pairRen2
					(Lsyl (bi1i mSetEq) (Lsyl (bi1i bk_dropZero) (Lsyl anl anr))) (Lsyl anr anr))))
		(theorem F bkN_lkPair ((x set) (K class) (g i j u h set))
			#"pNat K -> bkN_lkP x K -> i = ir_s j -> j = bk_num K -> zOp u h g -> (ir_look g i x <-> bk_nth g (ms K) x)"
			(fresh
				'(exp @ exp @ exp @ exp @ bitrd (sylc ir_lookSucc (Lsyl anr (Lsyl anl anl)) anr)
					(bitrd (Lmpd (Lsyl anr anl) (Lsyl bkN_lkGet (Lsyl anr (Lsyl anl (Lsyl anl anl)))))
						(bicomd (sylc bk_nthSucc (Lsyl anl (Lsyl anl (Lsyl anl anl))) anr))))))
		(theorem F bkN_lkStep ((x set) (K class) (g i j set))
			#"pNat K -> bkN_lkP x K -> i = ir_s j -> j = bk_num K -> (ir_look g i x <-> bk_nth g (ms K) x)"
			(fresh
				(begin (define C '(Lsyl anl anl))
					(define LKP
						(list 'Lmpd 'anr
							(list 'Lmpd (list 'Lsyl 'anr C)
								(list 'Lmpd (list 'Lsyl 'anr (list 'Lsyl 'anl C)) (list 'Lmpd (list 'Lsyl 'anr (list 'Lsyl 'anl (list 'Lsyl 'anl C))) (list 'Lsyl 'bkN_lkPair (list 'Lsyl 'anl (list 'Lsyl 'anl (list 'Lsyl 'anl C)))))))))
					(list 'exp
						(list 'exp
							(list 'exp
								(list 'ibid (list 'exp (list 'Lmpd '(Lsyl ir_lookNE anr) (list 'Lcom12 (list '!! 'eex 'u (list '!! 'eex 'h (list 'Lcom12 (list 'exp (list 'mpbid LKP '(Lsyl anr anl))))))))) (list 'exp (list 'Lmpd '(sylc bkN_nthPair (Lsyl anl (Lsyl anl (Lsyl anl anl))) anr) (list 'Lcom12 (list '!! 'eex 'u (list '!! 'eex 'h (list 'Lcom12 (list 'exp (list 'mpbird LKP '(Lsyl anr anl))))))))))))))))
		(theorem F bkN_lkInd ((x set) (N class)) #"pNat N -> bkN_lkP x N"
			(fresh
				(begin (define PY '(Lsyl anr (Lsyl anl (Lsyl anl anl))))
					(define I2SJ
						`(mEqTrd (Lsyl anr anl)
							(mEqTrd (Lsyl bk_numSucc ,PY) (sylc ir_pairEq (La1i mEqId) (Lsyl ir_eqcom anr)))))
					`(Lmpd Lid
						(!! interpIndD k y bkN_lkPCong bkN_lkPCong bkN_lkPCong bkN_lkPCong
							(!! iald g
								(!! iald i (exp (Lsyl bkN_look0 (Lsyl (bi2i ir_emptyCz) (mEqTrd anr (La1i bk_numZero)))))))
							(exp
								(!! iald g2 (!! iald i2 (exp (!! opsUse j (Lsyl bk_numSet (Lsyl anr (Lsyl anl anl))) (Lmpd anr (Lmpd ,I2SJ (Lmpd (Lsyl anr (Lsyl anl anl)) (Lsyl bkN_lkStep ,PY))))))))))))))
		(theorem F pub bk_lookNth ((N class) (g i x set))
			#"pNat N -> i = bk_num N -> (ir_look g i x <-> bk_nth g N x)"
			(fresh '(exp @ Lmpd anr @ Lsyl bkN_lkGet @ Lsyl bkN_lkInd anl)))
		# Word types in the R1.1.1 model
		(theorem F pub bk_valW64 ((P class) (t x set))
			#"t = ir_tWord ir_w64 -> (ir_val word_V P t x <-> word_below word_mod64 x)"
			'(syl6bb word_W64 ir_valW64))
		(theorem F pub bk_valW1 ((P class) (t x set))
			#"t = ir_tWord ir_w1 -> (ir_val word_V P t x <-> word_below word_mod1 x)"
			'(syl6bb word_W1 ir_valW1))
		# Evaluation steps of the value machine, after R2.3.2b's `sumDen.mm1`
		(theorem F bkd_use ((bound f set) (G Z wff) (F class) (hF #"ir_isSet F") (h #"G -> f = F -> Z"))
			#"G -> Z"
			'(ax_mp hF (!! eex f (Lcom12 h))))
		(theorem F bkd_pull1 ((bound y d set) (Q (wff y d)) (O (wff d)))
			#"E. y E. d (Q /\ O) -> E. d (E. y Q /\ O)"
			'(Lsyl (eximi @ iand (eximi anl) (!! eex y anr)) excom))
		(theorem F bkd_det4
			((bound y c m n d set) (X R wff) (A (wff y c m n)) (S (wff y c m n d)) (O (wff d))
				(h #"X /\ A -> S -> (O <-> R)") (hx #"X -> E. y E. c E. m E. n (A /\ E. d S)"))
			#"X -> (E. d (E. y E. c E. m E. n (A /\ S) /\ O) <-> R)"
			'(ibid
				(Lcom12 @ !! eex d @ imp @ !! eex y @ !! eex c @ !! eex m @ !! eex n @ exp @ exp @ mpbid
					(sylc h (iand anr (Lsyl anl anll)) (Lsyl anr anll)) anlr)
				(exp @ Lsyl
					(Lsyl bkd_pull1 @ Lsyl (eximi bkd_pull1) @ Lsyl (eximi @ eximi bkd_pull1)
						(eximi @ eximi @ eximi bkd_pull1)) @ Lmpd (Lsyl hx anl) @ !! eximd y @ !! eximd c @ !!
					eximd m @ !! eximd n @ exp @ Lmpd anrr
					(Lsyl
						(!! eximd d @ exp @ iand (iand (Lsyl anr anl) anr)
							(mpbird (sylc h (iand (Lsyl anll anl) (Lsyl anr anl)) anr) (Lsyl anlr anl)))
						(iand anl anrl)))))
		(theorem F bkd_det3
			((bound y c m d set) (X R wff) (A (wff y c m)) (S (wff y c m d)) (O (wff d))
				(h #"X /\ A -> S -> (O <-> R)") (hx #"X -> E. y E. c E. m (A /\ E. d S)"))
			#"X -> (E. d (E. y E. c E. m (A /\ S) /\ O) <-> R)"
			'(ibid
				(Lcom12 @ !! eex d @ imp @ !! eex y @ !! eex c @ !! eex m @ exp @ exp @ mpbid
					(sylc h (iand anr (Lsyl anl anll)) (Lsyl anr anll)) anlr)
				(exp @ Lsyl (Lsyl bkd_pull1 @ Lsyl (eximi bkd_pull1) (eximi @ eximi bkd_pull1)) @ Lmpd
					(Lsyl hx anl) @ !! eximd y @ !! eximd c @ !! eximd m @ exp @ Lmpd anrr
					(Lsyl
						(!! eximd d @ exp @ iand (iand (Lsyl anr anl) anr)
							(mpbird (sylc h (iand (Lsyl anll anl) (Lsyl anr anl)) anr) (Lsyl anlr anl)))
						(iand anl anrl)))))
		(theorem F bkd_kpull ((bound x d set) (Gs wff) (Rs (wff x)) (T (wff x d)) (O (wff d)))
			#"E. d ((Gs /\ E. x (Rs /\ T)) /\ O) <-> Gs /\ E. x (Rs /\ E. d (T /\ O))"
			'(ibii
				(iand (!! eex d @ Lsyl anl anl)
					(Lsyl (eximi @ iand (!! eex d @ Lsyl anl anl) (eximi @ iand (Lsyl anr anl) anr))
						(Lsyl excom (eximi @ Lsyl (Lsyl exanal (anim2 ial)) (iand (Lsyl anr anl) anr)))))
				(Lsyl (eximi @ iand (iand anl (Lsyl (eximi @ iand anl anrl) anr)) (Lsyl (!! eex x anrr) anr))
					(Lsyl (Lsyl alanex (anim1 ial)) (anim2 (Lsyl excom (eximi @ Lsyl alanex (anim1 ial))))))))
		(theorem F bkd_opEq ((f a k set) (F A K class))
			#"f = F -> a = A -> k = K -> ir_op f a k = ir_op F A K"
			'(exp @ exp @ sylc ir_pairEq (La1i mEqId) @ sylc ir_pairEq anll @ sylc ir_pairEq anlr anr))
		(theorem F bkd_kOpEq ((f a k set) (F A K class))
			#"f = F -> a = A -> k = K -> ir_pair a (ir_kOp f k) = ir_pair A (ir_kOp F K)"
			'(exp @ exp @ sylc ir_pairEq anlr @ sylc ir_pairEq (La1i mEqId) @ sylc ir_pairEq anll anr))
		(theorem F bkd_jmpEq ((i a set) (I A class)) #"i = I -> a = A -> ir_jmp i a = ir_jmp I A"
			'(exp @ sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq anl anr)))
		(theorem F bkd_kJmpEq ((i a set) (I A class))
			#"i = I -> a = A -> ir_pair a (ir_kJmp i) = ir_pair A (ir_kJmp I)"
			'(exp @ sylc ir_pairEq anr (sylc ir_pairEq (La1i mEqId) anl)))
		(theorem F bkd_eqR ((b set) (X Y class)) #"b = X -> Y = X -> b = Y"
			'(exp @ sylc ir_eqtr anl (Lsyl ir_eqcom anr)))
		(theorem F bkd_t1Ex ((bound y set)) #"E. y yT1 y"
			(fresh '(ax_mp emptySet @ Lsyl excom @ eximi @ mpi pairExists @ !! eximd y ian)))
		(theorem F bkd_exCode ((bound y c m n d set) (C class) (g w set) (hC #"ir_isSet C"))
			#"E. y E. c E. m E. n (yT1 y /\ zEmpty n /\ zOp w n m /\ c = C /\ E. d ir_state y c g w m d)"
			'(ax_mp bkd_t1Ex @ eximi @ mpi hC @ !! eximd c @ exp @ Lsyl excom @ mpi emptySet @ !! eximd n @
				exp @ mpi orderedPairExists @ !! eximd m @ exp @ iand
				(iand (iand (iand (Lsyl anl anll) anlr) anr) (Lsyl anr anll)) (La1i ir_stateExists)))
		(define bkd-pth
			(mm1-fix-variadic
				(lambda (bkd-pth %args)
					(let* ((x (list-ref %args 0)) (xs (list-tail %args 1)))
						(if (null? xs) x (list 'Lsyl x (mm1-apply-spread bkd-pth xs)))))))
		(define (bkd-mp3 t a b c) (list 'Lmpd c (list 'Lmpd b (list 'Lsyl t a))))
		(define (bkd-mp2 t a b) (list 'Lmpd b (list 'Lsyl t a)))
		(theorem F bkd_rCode
			((bound y c m n d set) (V P F A K class) (G R wff) (p b g w q s o set) (hF #"ir_isSet F")
				(hA #"ir_isSet A") (hK #"ir_isSet K")
				(h
					#"G /\ zEmpty n /\ zOp w n m -> yT1 y -> c = ir_pair A (ir_kOp F K) -> ir_state y c g w m d -> (ir_out V P d o <-> R)"))
			#"G -> zEmpty p -> b = ir_op F A K -> ir_state p b g w q s -> (ir_out V P s o <-> R)"
			(fresh
				(begin (define XH '(Lsyl anl anll)) (define Xf '(Lsyl anr anll)) (define Xa 'anlr)
					(define Xk 'anr) (define HG (bkd-pth 'anl 'anll XH)) (define Hp (bkd-pth 'anr 'anll XH))
					(define Hb (bkd-pth 'anlr XH)) (define Hs (bkd-pth 'anr XH))
					(define bop (list 'sylc 'bkd_eqR Hb (bkd-mp3 'bkd_opEq Xf Xa Xk)))
					(define ceq
						(list 'sylc 'ir_eqtr '(Lsyl anr anr)
							(bkd-mp3 'bkd_kOpEq (bkd-pth Xf 'anl) (bkd-pth Xa 'anl) (bkd-pth Xk 'anl))))
					(define hdet
						(list 'Lmpd ceq
							(list 'Lmpd '(Lsyl anl (Lsyl anll anr))
								(list 'Lsyl 'h (list 'iand (list 'iand (bkd-pth HG 'anl) '(Lsyl anr (Lsyl anll anr))) '(Lsyl anlr anr))))))
					`(exp
						(exp
							(exp
								(bkd_use hF (exp (bkd_use hA (exp (bkd_use hK (exp (bitrd (La1i ir_outUnfold) (bitrd (Lsyl bior1 ,(bkd-mp3 'ir_termOp Hs Hp bop)) (bitrd (exeqd (aneq1d ,(bkd-mp3 'ir_stepOp Hs Hp bop))) (bkd_det4 ,hdet (La1i (bkd_exCode (ir_pairIsSet ir_setIsSet (ir_pairIsSet ir_czIsSet (ir_pairIsSet ir_setIsSet ir_setIsSet)))))))))))))))))))))
		(theorem F bkd_rJmp
			((bound y c m n d set) (V P I A class) (G R wff) (p b g w q s o set) (hI #"ir_isSet I")
				(hA #"ir_isSet A")
				(h
					#"G /\ zEmpty n /\ zOp w n m -> yT1 y -> c = ir_pair A (ir_kJmp I) -> ir_state y c g w m d -> (ir_out V P d o <-> R)"))
			#"G -> zEmpty p -> b = ir_jmp I A -> ir_state p b g w q s -> (ir_out V P s o <-> R)"
			(fresh
				(begin (define XH '(Lsyl anl anl)) (define Xi '(Lsyl anr anl)) (define Xa 'anr)
					(define HG (bkd-pth 'anl 'anll XH)) (define Hp (bkd-pth 'anr 'anll XH))
					(define Hb (bkd-pth 'anlr XH)) (define Hs (bkd-pth 'anr XH))
					(define bop (list 'sylc 'bkd_eqR Hb (bkd-mp2 'bkd_jmpEq Xi Xa)))
					(define ceq
						(list 'sylc 'ir_eqtr '(Lsyl anr anr)
							(bkd-mp2 'bkd_kJmpEq (bkd-pth Xi 'anl) (bkd-pth Xa 'anl))))
					(define hdet
						(list 'Lmpd ceq
							(list 'Lmpd '(Lsyl anl (Lsyl anll anr))
								(list 'Lsyl 'h (list 'iand (list 'iand (bkd-pth HG 'anl) '(Lsyl anr (Lsyl anll anr))) '(Lsyl anlr anr))))))
					`(exp
						(exp
							(exp
								(bkd_use hI (exp (bkd_use hA (exp (bitrd (La1i ir_outUnfold) (bitrd (Lsyl bior1 ,(bkd-mp3 'ir_termJmp Hs Hp bop)) (bitrd (exeqd (aneq1d ,(bkd-mp3 'ir_stepJmp Hs Hp bop))) (bkd_det4 ,hdet (La1i (bkd_exCode (ir_pairIsSet ir_setIsSet (ir_pairIsSet ir_n2IsSet ir_setIsSet))))))))))))))))))
		(theorem F bkd_argEq ((i a k set) (I A K class))
			#"i = I -> a = A -> k = K -> ir_pair (ir_pair i a) k = ir_pair (ir_pair I A) K"
			'(exp @ exp @ sylc ir_pairEq (sylc ir_pairEq anll anlr) anr))
		(theorem F bkd_rArg
			((bound x c m d i set) (V P I A K class) (G R wff) (p b g w q s o v set) (hI #"ir_isSet I")
				(hA #"ir_isSet A") (hK #"ir_isSet K") (hl #"G -> i = I -> (ir_look g i x <-> x =s v)")
				(h
					#"G /\ zOp v q m -> yT1 p -> c = ir_pair A K -> ir_state p c g w m d -> (ir_out V P d o <-> R)"))
			#"G -> yT1 p -> b = ir_pair (ir_pair I A) K -> ir_state p b g w q s -> (ir_out V P s o <-> R)"
			(fresh
				(begin (define XH '(Lsyl anl anll)) (define Xi '(Lsyl anr anll)) (define Xa 'anlr)
					(define Xk 'anr) (define HG (bkd-pth 'anl 'anll XH)) (define Hp (bkd-pth 'anr 'anll XH))
					(define Hb (bkd-pth 'anlr XH)) (define Hs (bkd-pth 'anr XH))
					(define bop (list 'sylc 'bkd_eqR Hb (bkd-mp3 'bkd_argEq Xi Xa Xk)))
					(define xv
						(list 'mpbid (list 'sylc 'hl (bkd-pth HG 'anl) (bkd-pth Xi 'anl))
							'(Lsyl anl (Lsyl anl anr))))
					(define ceq
						(list 'sylc 'ir_eqtr '(Lsyl anr (Lsyl anl anr))
							(list 'sylc 'ir_pairEq (bkd-pth Xa 'anl) (bkd-pth Xk 'anl))))
					(define hdet
						(list 'Lmpd ceq
							(list 'Lmpd (bkd-pth Hp 'anl)
								(list 'Lsyl 'h (list 'iand (bkd-pth HG 'anl) (list 'mpbid (list 'Lsyl 'opCongA xv) '(Lsyl anr anr)))))))
					(define look
						(list 'mpbird (list 'sylc 'hl (bkd-pth HG 'anl 'anll) (bkd-pth Xi 'anl 'anll))
							'(Lsyl anr anll)))
					`(exp
						(exp
							(exp
								(bkd_use hI (exp (bkd_use hA (exp (bkd_use hK (exp (bitrd (La1i ir_outUnfold) (bitrd (Lsyl bior1 ,(bkd-mp3 'ir_termArg Hs Hp bop)) (bitrd (exeqd (aneq1d ,(bkd-mp3 'ir_stepArg Hs Hp bop))) (bkd_det3 ,hdet (mpi ax_6 (!! eximd x (exp (mpi (ir_pairIsSet ir_setIsSet ir_setIsSet) (!! eximd c (exp (mpi orderedPairExists (!! eximd m (exp (iand (iand (iand ,look anlr) anr) (La1i ir_stateExists)))))))))))))))))))))))))))
		(theorem F bkd_kopEq ((f k set) (F K class))
			#"f = F -> k = K -> ir_pair cz (ir_kOp f k) = ir_pair cz (ir_kOp F K)"
			'(exp @ sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq anl anr))))
		(theorem F bkd_rKop
			((bound x z h n d f bb set) (V P F K class) (G G0 Gs wff) (Rs R (wff x)) (p b g w q s o set)
				(hF #"ir_isSet F") (hK #"ir_isSet K") (hg #"G -> f = F -> (ir_opG V f q <-> Gs)")
				(hr #"G -> f = F -> (ir_opR V f q x /\ ir_gate V P f x <-> Rs)") (hG #"G -> G0")
				(hn
					#"(G0 /\ Rs) /\ zOp x g h -> zEmpty z -> zEmpty n -> bb = K -> ir_state z bb h w n d -> (ir_out V P d o <-> R)"))
			#"G -> yT1 p -> b = ir_pair cz (ir_kOp F K) -> ir_state p b g w q s -> (ir_out V P s o <-> yRes o Gs x Rs R)"
			(fresh
				(begin (define XH '(Lsyl anl anl)) (define Xf '(Lsyl anr anl)) (define Xk 'anr)
					(define HG (bkd-pth 'anl 'anll XH)) (define Hp (bkd-pth 'anr 'anll XH))
					(define Hb (bkd-pth 'anlr XH)) (define Hs (bkd-pth 'anr XH))
					(define bop (list 'sylc 'bkd_eqR Hb (bkd-mp2 'bkd_kopEq Xf Xk)))
					(define hgX (list 'sylc 'hg HG Xf)) (define hrX (list 'sylc 'hr HG Xf))
					(define hdet
						(list 'Lmpd (bkd-pth Xk 'anll)
							(list 'Lmpd '(Lsyl anr anr)
								(list 'Lmpd '(Lsyl anll anr) (list 'Lsyl 'hn (list 'iand (list 'iand (list 'Lsyl 'hG (bkd-pth HG 'anll)) '(Lsyl anr anl)) '(Lsyl anlr anr)))))))
					`(exp
						(exp
							(exp
								(bkd_use hF (exp (bkd_use hK (exp (bitrd (La1i ir_outUnfold) (Lsyl (Lcom12 bitr orcomb) (oreqd (bitrd ,(bkd-mp3 'ir_termKOp Hs Hp bop) (aneq1d (noteqd (aneqd ,hgX (exeqd ,hrX))))) (bitrd (exeqd (aneq1d ,(bkd-mp3 'ir_stepKOp Hs Hp bop))) (bitrd (exeqd (aneq1d (aneqd ,hgX (exeqd (aneq1d ,hrX))))) (bitrd (La1i bkd_kpull) (aneq2d (rexeqda (bkd_det3 ,hdet (mpi emptySet (!! eximd z (exp (mpi orderedPairExists (!! eximd h (exp (mpi emptySet (!! eximd n (exp (iand (iand (iand (Lsyl anr anll) anlr) anr) (La1i ir_stateExists))))))))))))))))))))))))))))))
		(theorem F bkd_det0
			((bound d set) (X R wff) (S O (wff d)) (h #"X -> S -> (O <-> R)") (hx #"X -> E. d S"))
			#"X -> (E. d (S /\ O) <-> R)"
			'(ibid (Lcom12 @ !! eex d @ Lcom12 @ exp @ mpbid (sylc h anl anrl) anrr)
				(exp @ Lmpd (Lsyl hx anl) (!! eximd d @ exp @ iand anr (mpbird (sylc h anll anr) anlr)))))
		(theorem F bkd_exAnc ((bound d set) (a wff) (B (wff d))) #"E. d (a /\ B) <-> a /\ E. d B"
			'(ibii (iand (!! eex d anl) (eximi anr)) (Lsyl alanex (anim1 ial))))
		(theorem F bkd_exSub
			((bound v set) (G S wff) (F (wff v)) (u set) (hc #"G -> v =s u -> (F <-> S)")
				(hL #"G -> F -> v =s u"))
			#"G -> (E. v F <-> S)"
			'(ibid (Lcom12 @ !! eex v @ Lcom12 @ exp @ mpbid (sylc hc anl (sylc hL anl anr)) anr)
				(exp @ mpi ax_6 @ !! eximd v @ exp @ mpbird (sylc hc anll anr) anlr)))
		(theorem F bkd_jmpCong ((o v u e set)) #"v =s u -> (yJmp o v e <-> yJmp o u e)"
			(fresh '(exeqd @ aneq1d opCongA)))
		(theorem F bkd_upCong ((a b u set)) #"a =s b -> (upair a a u <-> upair b b u)"
			(fresh '(aleqd @ bieq2d @ oreqd eqeq2 eqeq2)))
		(theorem F bkd_xCong ((o r u set)) #"r =s u -> (yX o r <-> yX o u)"
			(fresh '(exeqd @ aneq2d @ exeqd @ aneq1d bkd_upCong)))
		(theorem F bkd_exitCong ((V class) (o r u set)) #"r =s u -> (yExit V o r <-> yExit V o u)"
			'(oreqd (oreqd (aneqd wNumCong bkd_xCong) (aneqd wNumCong bkd_xCong))
				(aneq1d @ aneqd (noteqd wNumCong) (noteqd wNumCong))))
		(theorem F bkd_kJmpEq2 ((i set) (I class)) #"i = I -> ir_pair cz (ir_kJmp i) = ir_pair cz (ir_kJmp I)"
			'(sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (La1i mEqId) Lid)))
		(theorem F bkd_exitEq ((i set) (I class)) #"i = I -> ir_exit i = ir_exit I"
			'(sylc ir_pairEq (La1i mEqId) Lid))
		(theorem F bkd_rKJmp
			((bound v i set) (V P I class) (G wff) (p b g w q s o u set) (hI #"ir_isSet I")
				(hl #"G -> i = I -> (ir_look g i v <-> v =s u)"))
			#"G -> yT1 p -> b = ir_pair cz (ir_kJmp I) -> ir_state p b g w q s -> (ir_out V P s o <-> yJmp o u q)"
			(fresh
				(begin (define XH 'anl) (define Xi 'anr) (define HG (bkd-pth 'anl 'anll XH))
					(define Hp (bkd-pth 'anr 'anll XH)) (define Hb (bkd-pth 'anlr XH))
					(define Hs (bkd-pth 'anr XH))
					(define bop (list 'sylc 'bkd_eqR Hb (list 'Lsyl 'bkd_kJmpEq2 Xi)))
					`(exp
						(exp
							(exp
								(bkd_use hI (exp (bitrd (La1i ir_outUnfold) (bitrd (Lsyl bior2 (nexd (Lsyl (con3 anl) ,(bkd-mp3 'ir_stepKJmp Hs Hp bop)))) (bitrd ,(bkd-mp3 'ir_termKJmp Hs Hp bop) (bkd_exSub (exp (ibid (exp (mpbid (Lsyl bkd_jmpCong anlr) anrr)) (exp (iand (mpbird (sylc hl ,(bkd-pth HG 'anll) ,(bkd-pth Xi 'anll)) anlr) (mpbird (Lsyl bkd_jmpCong anlr) anr))))) (exp (mpbid (sylc hl ,(bkd-pth HG 'anl) ,(bkd-pth Xi 'anl)) anrl))))))))))))))
		(theorem F bkd_rExit
			((bound v i set) (V P I class) (G wff) (p b g w q s o u set) (hI #"ir_isSet I")
				(hl #"G -> i = I -> (ir_look g i v <-> v =s u)"))
			#"G -> zEmpty p -> b = ir_exit I -> ir_state p b g w q s -> (ir_out V P s o <-> yExit V o u)"
			(fresh
				(begin (define XH 'anl) (define Xi 'anr) (define HG (bkd-pth 'anl 'anll XH))
					(define Hp (bkd-pth 'anr 'anll XH)) (define Hb (bkd-pth 'anlr XH))
					(define Hs (bkd-pth 'anr XH))
					(define bop (list 'sylc 'bkd_eqR Hb (list 'Lsyl 'bkd_exitEq Xi)))
					`(exp
						(exp
							(exp
								(bkd_use hI (exp (bitrd (La1i ir_outUnfold) (bitrd (Lsyl bior2 (nexd (Lsyl (con3 anl) ,(bkd-mp3 'ir_stepExit Hs Hp bop)))) (bitrd ,(bkd-mp3 'ir_termExit Hs Hp bop) (bkd_exSub (exp (ibid (exp (mpbid (Lsyl bkd_exitCong anlr) anrr)) (exp (iand (mpbird (sylc hl ,(bkd-pth HG 'anll) ,(bkd-pth Xi 'anll)) anlr) (mpbird (Lsyl bkd_exitCong anlr) anr))))) (exp (mpbid (sylc hl ,(bkd-pth HG 'anl) ,(bkd-pth Xi 'anl)) anrl))))))))))))))
		(theorem F bkd_brEq ((i k1 k2 set) (I K1 K2 class))
			#"i = I -> k1 = K1 -> k2 = K2 -> ir_br i k1 k2 = ir_br I K1 K2"
			'(exp @ exp @ sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq anll (sylc ir_pairEq anlr anr))))
		(theorem F bkd_rBr
			((bound d v i b1 b2 set) (V P I K1 K2 class) (G R1 R2 wff) (p b g w q s o u set)
				(hI #"ir_isSet I") (hK1 #"ir_isSet K1") (hK2 #"ir_isSet K2")
				(hl #"G -> i = I -> (ir_look g i v <-> v =s u)")
				(h1 #"G -> zEmpty p -> b1 = K1 -> ir_state p b1 g w q d -> (ir_out V P d o <-> R1)")
				(h2 #"G -> zEmpty p -> b2 = K2 -> ir_state p b2 g w q d -> (ir_out V P d o <-> R2)"))
			#"G -> zEmpty p -> b = ir_br I K1 K2 -> ir_state p b g w q s -> (ir_out V P s o <-> yBr V o u R1 R2)"
			(fresh
				(begin (define XH '(Lsyl anl anll)) (define Xi '(Lsyl anr anll)) (define X1 'anlr)
					(define X2 'anr) (define HG (bkd-pth 'anl 'anll XH)) (define Hp (bkd-pth 'anr 'anll XH))
					(define Hb (bkd-pth 'anlr XH)) (define Hs (bkd-pth 'anr XH))
					(define bop (list 'sylc 'bkd_eqR Hb (bkd-mp3 'bkd_brEq Xi X1 X2)))
					(define (lk ctx) (list 'sylc 'hl (bkd-pth HG ctx) (bkd-pth Xi ctx)))
					(define (nc vu) (list 'Lsyl 'wNumCong vu))
					(define term%
						(list 'bkd_exSub
							(list 'exp
								(list 'ibid (list 'exp (list 'iand (list 'iand (list 'mpbid (list 'noteqd (nc '(Lsyl anr anl))) '(Lsyl anr (Lsyl anll anr))) (list 'mpbid (list 'noteqd (nc '(Lsyl anr anl))) '(Lsyl anlr anr))) '(Lsyl anr anr))) (list 'exp (list 'iand (list 'iand (list 'iand (list 'mpbird (lk 'anll) '(Lsyl anr anl)) (list 'mpbird (list 'noteqd (nc '(Lsyl anr anl))) '(Lsyl anll anr))) (list 'mpbird (list 'noteqd (nc '(Lsyl anr anl))) '(Lsyl anlr anr))) '(Lsyl anr anr)))))
							(list 'exp (list 'mpbid (lk 'anl) '(Lsyl anl (Lsyl anll anr))))))
					(define step
						(list 'bkd_exSub
							(list 'exp
								(list 'ibid (list 'exp (list 'Lmpd '(Lsyl anr anr) (list 'orimd (list 'anim1d (list 'bi1d (nc '(Lsyl anr anl)))) (list 'anim1d (list 'bi1d (nc '(Lsyl anr anl))))))) (list 'exp (list 'iand (list 'mpbird (lk 'anll) '(Lsyl anr anl)) (list 'Lmpd 'anr (list 'orimd (list 'anim1d (list 'bi2d (nc '(Lsyl anr anl)))) (list 'anim1d (list 'bi2d (nc '(Lsyl anr anl))))))))))
							(list 'exp (list 'mpbid (lk 'anl) '(Lsyl anl anr)))))
					(define (det hh X)
						(list 'bkd_det0 (list 'Lmpd X (list 'Lmpd Hp (list 'Lsyl hh HG)))
							'(La1i ir_stateExists)))
					`(exp
						(exp
							(exp
								(bkd_use hI (exp (bkd_use hK1 (exp (bkd_use hK2 (exp (bitrd (La1i ir_outUnfold) (Lsyl (Lcom12 bitr orcomb) (oreqd (bitrd ,(bkd-mp3 'ir_termBr Hs Hp bop) ,term%) (bitrd (exeqd (aneq1d ,(bkd-mp3 'ir_stepBr Hs Hp bop))) (bitrd (exeqd (aneq1d ,step)) (bitrd (exeqd (La1i andir)) (bitrd (La1i exor) (oreqd (bitrd (exeqd (La1i anass)) (bitrd (La1i bkd_exAnc) (aneq2d ,(det 'h1 X1)))) (bitrd (exeqd (La1i anass)) (bitrd (La1i bkd_exAnc) (aneq2d ,(det 'h2 X2))))))))))))))))))))))))
		(theorem F bkd_tr4
			((G P1 P2 P3 X A B wff) (h1 #"G -> P1 -> P2 -> P3 -> (X <-> A)") (h2 #"G -> (A <-> B)"))
			#"G -> P1 -> P2 -> P3 -> (X <-> B)"
			'(exp @ exp @ exp @ bitrd (imp @ imp @ imp h1) (Lsyl h2 (Lsyl anl anll))))
		(theorem F bkd_emptyEq ((a b set)) #"zEmpty a -> zEmpty b -> a =s b"
			'(exp @ Lsyl (bi1i mSetEq) @ sylc ir_eqtr (Lsyl (bi1i ir_emptyCz) anl)
				(Lsyl ir_eqcom @ Lsyl (bi1i ir_emptyCz) anr)))
		(theorem F bkd_l1 ((n w m0 set)) #"zEmpty n -> zOp w n m0 -> m0 = ir_l1 w"
			'(exp @ sylc ir_eqtr (Lsyl (bi1i ir_pairOp) anr)
				(sylc ir_pairEq (La1i mEqId) (Lsyl (bi1i ir_emptyCz) anl))))
		(theorem F bkd_l2 ((n w a m0 m1 set)) #"zEmpty n -> zOp w n m0 -> zOp a m0 m1 -> m1 = ir_l2 a w"
			'(exp @ exp @ sylc ir_eqtr (Lsyl (bi1i ir_pairOp) anr)
				(sylc ir_pairEq (La1i mEqId) (sylc bkd_l1 anll anlr))))
		(theorem F bkd_l3 ((n w a b m0 m1 m2 set))
			#"zEmpty n -> zOp w n m0 -> zOp a m0 m1 -> zOp b m1 m2 -> m2 = ir_l3 b a w"
			'(exp @ exp @ exp @ sylc ir_eqtr (Lsyl (bi1i ir_pairOp) anr)
				(sylc ir_pairEq (La1i mEqId) (Lmpd anlr @ Lmpd (Lsyl anlr anl) (Lsyl bkd_l2 (Lsyl anl anll))))))
		(theorem F bkd_gateE ((bound x set) (o set) (H Gs wff) (Rs T K (wff x)) (h #"H -> Rs -> T"))
			#"H -> (yRes o Gs x (Rs /\ T) K <-> yRes o Gs x Rs K)"
			'(oreqd (aneq2d @ exeqd @ aneq1d @ Lsyl bian2a h)
				(aneq1d @ noteqd @ aneq2d @ exeqd @ Lsyl bian2a h)))
		(theorem F bkd_resEq ((bound x set) (o a set) (K wff)) #"yRes o T. x (x =s a) K <-> K"
			'(ibii (eor (Lsyl (!! eex x anr) anr) (sylc absurd anl (La1i @ iani tru ax_6)))
				(orld @ iand (La1i tru) @ mpi ax_6 @ !! eximd x @ Lcom12 ian)))
		# One node of the value machine, from the code phase at node `t` with environment `g` to the code phase at the
		# continuation; the outcomes of the two states are the same
		(define (bks-an k) (if (= k 0) 'Lid (if (= k 1) 'anl (list 'Lsyl 'anl (bks-an (- k 1))))))
		(define (bks-ar k) (if (= k 0) 'Lid (if (= k 1) 'anr (list 'Lsyl 'anr (bks-ar (- k 1))))))
		(theorem F bks_stFun ((p b g w q s s2 set))
			#"ir_state p b g w q s -> ir_state p b g w q s2 -> s =s s2"
			(fresh
				(begin (define (A4 X) (list 'Lsyl 'anr X))
					(define (A3 X) (list 'Lsyl 'anr (list 'Lsyl 'anl X)))
					(define (A2 X) (list 'Lsyl 'anr (list 'Lsyl 'anl (list 'Lsyl 'anl X))))
					(define (A1 X) (list 'Lsyl 'anl (list 'Lsyl 'anl (list 'Lsyl 'anl X))))
					(define XX (list 'sylc 'opUnique (A1 'anl) (A1 'anr)))
					(define YY
						(list 'sylc 'opUnique (A2 'anl) (list 'mpbird (list 'Lsyl 'opCongB XX) (A2 'anr))))
					(define ZZ
						(list 'sylc 'opUnique (A3 'anl) (list 'mpbird (list 'Lsyl 'opCongB YY) (A3 'anr))))
					`(!! eex x
						(!! eex y
							(!! eex z
								(Lcom12 (!! eex x2 (!! eex y2 (!! eex z2 (Lcom12 (exp (sylc opUnique ,(A4 'anl) (mpbird (Lsyl opCongB ,ZZ) ,(A4 'anr)))))))))))))))
		(theorem F bks_outCong ((V P class) (s s2 o set)) #"s =s s2 -> (ir_out V P s o <-> ir_out V P s2 o)"
			(fresh '(exeqd @ aneq1d reachCongL)))
		(theorem F bks_outSt ((V P class) (p b g w q s p2 b2 g2 w2 q2 s2 o set))
			#"p =s p2 -> b =s b2 -> g =s g2 -> w =s w2 -> q =s q2 -> ir_state p b g w q s -> ir_state p2 b2 g2 w2 q2 s2 -> (ir_out V P s o <-> ir_out V P s2 o)"
			(fresh
				`(exp @ exp @ exp @ exp @ exp @ exp @ Lsyl bks_outCong @ sylc bks_stFun (Lsyl anr anl) @
					mpbird
					(bitrd (Lsyl sem_stCp ,(bks-an 6)) @ bitrd (Lsyl sem_stCb (Lsyl anr ,(bks-an 5))) @ bitrd
						(Lsyl sem_stCg (Lsyl anr ,(bks-an 4))) @ bitrd (Lsyl sem_stCw (Lsyl anr ,(bks-an 3)))
						(Lsyl sem_stCq (Lsyl anr ,(bks-an 2)))) anr)))
		(theorem F bks_belowCong ((M class) (a b set)) #"a =s b -> (word_below M a <-> word_below M b)"
			'(aneqd bFin (Lsyl word_ltCongL (bi2i mSetEq))))
		(theorem F bks_core0
			((bound f m x set) (V P F class) (G wff) (l k t g w s z n g2 s2 o set) (hF #"ir_isSet F")
				(hs
					#"G -> f = F -> m = ir_l1 w -> ir_opG V f m /\ (ir_opR V f m x /\ ir_gate V P f x <-> x =s l)"))
			#"G /\ ((zEmpty z /\ zEmpty n) /\ (zOp l g g2 /\ ir_state z k g2 w n s2)) -> zEmpty z -> t = ir_op F cz k -> ir_state z t g w n s -> (ir_out V P s o <-> ir_out V P s2 o)"
			(fresh
				(begin
					(define SEM
						'(Lmpd (sylc bkd_l1 (Lsyl anr (Lsyl anl anl)) (Lsyl anr anl))
							(Lmpd anr (Lsyl hs (Lsyl anl (Lsyl anl (Lsyl anl anl))))))) (define A (bks-an 4))
					(define GP (list 'Lsyl 'anl (list 'Lsyl 'anl A)))
					(define H (list 'Lsyl 'anl (list 'Lsyl 'anl GP))) (define R (list 'Lsyl 'anr H))
					(define ZOPH
						(list 'mpbid (list 'Lsyl 'opCongA (list 'Lsyl 'anr (list 'Lsyl 'anl A)))
							(list 'Lsyl 'anr A))) (define HH (list 'sylc 'opUnique ZOPH (list 'Lsyl 'anrl R)))
					(define HN
						(list 'exp
							(list 'exp
								(list 'exp (list 'exp (list 'Lmpd (list 'Lsyl 'anrr R) (list 'Lmpd 'anr (list 'Lmpd (list 'sylc 'bkd_emptyEq '(Lsyl anr (Lsyl anl anl)) (list 'Lsyl 'anlr R)) (list 'Lmpd '(La1i eqid) (list 'Lmpd HH (list 'Lmpd '(Lsyl (bi1i mSetEq) (Lsyl anr anl)) (list 'Lsyl 'bks_outSt (list 'sylc 'bkd_emptyEq (list 'Lsyl 'anr (bks-an 3)) (list 'Lsyl 'anll R))))))))))))))
					(list 'bkd_tr4
						(list '!! 'bkd_rCode 'y1 'c1 'm 'n1 'd1 'hF 'ir_czIsSet 'ir_setIsSet
							(list '!! 'bkd_rKop 'x 'z2 'h2 'n2 'd2 'f 'bb 'hF 'ir_setIsSet
								(list 'exp (list 'bithd (list 'Lsyl 'anl SEM) '(La1i tru)))
								(list 'exp (list 'Lsyl 'anr SEM)) 'Lid HN)) '(La1i bkd_resEq)))))
		(theorem F bks_lkEq ((g i xi x a set)) #"ir_look g xi a -> i = xi -> (ir_look g i x <-> x =s a)"
			'(exp @ bitrd (Lsyl sem_lookCi (Lsyl (bi1i mSetEq) anr))
				(ibid (exp @ Lsyl eqcom (sylc ir_lookFun (Lsyl anl anl) anr))
					(exp @ mpbird (Lsyl (ax_mp eqid (ax_mp eqid ir_lookCong)) anr) (Lsyl anl anl)))))
		(theorem F bks_core2
			((bound f m x set) (V P F class) (G wff) (xi yi a b c k t g w s z n g2 s2 o set)
				(hF #"ir_isSet F")
				(hs
					#"G -> f = F -> m = ir_l3 b a w -> ir_opG V f m /\ (ir_opR V f m x /\ ir_gate V P f x <-> x =s c)"))
			#"G /\ ((ir_look g xi a /\ ir_look g yi b) /\ ((zEmpty z /\ zEmpty n) /\ (zOp c g g2 /\ ir_state z k g2 w n s2))) -> zEmpty z -> t = ir_op F (ir_l2 xi yi) k -> ir_state z t g w n s -> (ir_out V P s o <-> ir_out V P s2 o)"
			(fresh
				(begin
					(define L3
						(list 'Lmpd '(Lsyl anr anl)
							(list 'Lmpd (list 'Lsyl 'anr (bks-an 2))
								(list 'Lmpd (list 'Lsyl 'anr (bks-an 3)) (list 'Lsyl 'bkd_l3 (list 'Lsyl 'anr (bks-an 4)))))))
					(define SEM
						(list 'Lmpd L3 (list 'Lmpd 'anr (list 'Lsyl 'hs (list 'Lsyl 'anl (bks-an 5))))))
					(define A (bks-an 4)) (define GP (list 'Lsyl 'anl (list 'Lsyl 'anl A)))
					(define H (list 'Lsyl (bks-an 4) GP)) (define R (list 'Lsyl 'anr (list 'Lsyl 'anr H)))
					(define ZOPH
						(list 'mpbid (list 'Lsyl 'opCongA (list 'Lsyl 'anr (list 'Lsyl 'anl A)))
							(list 'Lsyl 'anr A))) (define HH (list 'sylc 'opUnique ZOPH (list 'Lsyl 'anrl R)))
					(define HN
						(list 'exp
							(list 'exp
								(list 'exp (list 'exp (list 'Lmpd (list 'Lsyl 'anrr R) (list 'Lmpd 'anr (list 'Lmpd (list 'sylc 'bkd_emptyEq '(Lsyl anr (Lsyl anl anl)) (list 'Lsyl 'anlr R)) (list 'Lmpd '(La1i eqid) (list 'Lmpd HH (list 'Lmpd '(Lsyl (bi1i mSetEq) (Lsyl anr anl)) (list 'Lsyl 'bks_outSt (list 'sylc 'bkd_emptyEq (list 'Lsyl 'anr (bks-an 3)) (list 'Lsyl 'anll R))))))))))))))
					(define HL1 (list 'Lsyl 'bks_lkEq (list 'Lsyl 'anll (list 'Lsyl 'anr (bks-an 2)))))
					(define HL2 (list 'Lsyl 'bks_lkEq (list 'Lsyl 'anlr (list 'Lsyl 'anr (bks-an 3)))))
					(define hK1 '(ir_pairIsSet ir_czIsSet (ir_pairIsSet hF ir_setIsSet)))
					(list 'bkd_tr4
						(list '!! 'bkd_rCode 'y1 'c1 'm0 'n1 'd1 'hF
							'(ir_pairIsSet ir_setIsSet (ir_pairIsSet ir_setIsSet ir_czIsSet)) 'ir_setIsSet
							(list '!! 'bkd_rArg 'xa 'ca 'm2 'da 'ia 'ir_setIsSet
								'(ir_pairIsSet ir_setIsSet ir_czIsSet) hK1 HL1
								(list '!! 'bkd_rArg 'xb 'cb 'm 'db 'ib 'ir_setIsSet 'ir_czIsSet hK1 HL2 (list '!! 'bkd_rKop 'x 'z2 'h2 'n2 'd2 'f 'bb 'hF 'ir_setIsSet (list 'exp (list 'bithd (list 'Lsyl 'anl SEM) '(La1i tru))) (list 'exp (list 'Lsyl 'anr SEM)) 'Lid HN))))
						'(La1i bkd_resEq)))))
		(theorem F bks_node2
			((bound f m x c g2 s2 o set) (V P F class) (Ga Gb wff) (Q (wff c)) (xi yi a b k t g w s z n set)
				(hF #"ir_isSet F") (hc #"Ga /\ Gb -> E. c Q")
				(hs
					#"(Ga /\ Gb) /\ Q -> f = F -> m = ir_l3 b a w -> ir_opG V f m /\ (ir_opR V f m x /\ ir_gate V P f x <-> x =s c)"))
			#"zEmpty z -> zEmpty n -> ir_look g xi a -> ir_look g yi b -> Ga -> Gb -> t = ir_op F (ir_l2 xi yi) k -> ir_state z t g w n s -> E. c E. g2 E. s2 ((Q /\ zOp c g g2) /\ (ir_state z k g2 w n s2 /\ A. o (ir_out V P s o <-> ir_out V P s2 o)))"
			(fresh
				(begin (define (X k) (list 'Lsyl 'anr (bks-an k)))
					`(exp
						(exp
							(exp
								(exp (exp (exp (exp (Lmpd (Lsyl hc (iand ,(X 3) ,(X 2))) (!! eximd c (exp (mpi orderedPairExists (!! eximd g2 (exp (mpi ir_stateExists (!! eximd s2 (exp (iand (iand ,(X 2) (Lsyl anr anl)) (iand anr (!! iald o (Lmpd ,(X 3) (Lmpd ,(X 4) (Lmpd ,(bks-an 10) (Lsyl (bks_core2 hF hs) (iand (iand (iand ,(X 6) ,(X 5)) ,(X 2)) (iand (iand ,(X 8) ,(X 7)) (iand (iand ,(bks-an 10) ,(X 9)) (iand (Lsyl anr anl) anr))))))))))))))))))))))))))))))
		(theorem F bks_node0
			((bound f m x g2 s2 o set) (V P F class) (G wff) (l k t g w s z n set) (hF #"ir_isSet F")
				(hs
					#"G -> f = F -> m = ir_l1 w -> ir_opG V f m /\ (ir_opR V f m x /\ ir_gate V P f x <-> x =s l)"))
			#"zEmpty z -> zEmpty n -> G -> t = ir_op F cz k -> ir_state z t g w n s -> E. g2 E. s2 ((zOp l g g2 /\ ir_state z k g2 w n s2) /\ A. o (ir_out V P s o <-> ir_out V P s2 o))"
			(fresh
				`(exp @ exp @ exp @ exp @ mpi orderedPairExists @ !! eximd g2 @ exp @ mpi ir_stateExists @ !!
					eximd s2 @ exp @ iand (iand anlr anr) @ !! iald o @ Lmpd (Lsyl anr ,(bks-an 2)) @ Lmpd
					(Lsyl anr ,(bks-an 3)) @ Lmpd ,(bks-an 6) @ Lsyl (bks_core0 hF hs)
					(iand (Lsyl anr ,(bks-an 4))
						(iand (iand ,(bks-an 6) (Lsyl anr ,(bks-an 5))) (iand anlr anr))))))
		(theorem F bks_hs64 ((bound f m x set) (P class) (l w set))
			#"word_below word_mod64 l -> f = ir_fConst64 l -> m = ir_l1 w -> ir_opG word_V f m /\ (ir_opR word_V f m x /\ ir_gate word_V P f x <-> x =s l)"
			(fresh
				(begin (define SEM '(Lmpd anr (Lmpd anlr (La1i (ax_mp ir_setIsSet ir_semConst64)))))
					(define B '(mpbird (Lsyl bks_belowCong anr) (Lsyl anll anl)))
					`(exp
						(exp
							(iand (Lsyl anl ,SEM)
								(bitrd (aneqd (bitrd (Lsyl anr ,SEM) (La1i word_Num64)) (bitrd (Lsyl (ax_mp ir_setIsSet ir_gateConst64) anlr) (La1i word_W64))) (ibid (exp (Lsyl (bi1i mSetEq) (Lsyl anr (Lsyl anl anr)))) (exp (iand (iand ,B (Lsyl (bi2i mSetEq) anr)) ,B))))))))))
		(theorem F bks_hs1 ((bound f m x set) (P class) (l w set))
			#"word_below word_mod1 l -> f = ir_fConst1 l -> m = ir_l1 w -> ir_opG word_V f m /\ (ir_opR word_V f m x /\ ir_gate word_V P f x <-> x =s l)"
			(fresh
				(begin (define SEM '(Lmpd anr (Lmpd anlr (La1i (ax_mp ir_setIsSet ir_semConst1)))))
					(define B '(mpbird (Lsyl bks_belowCong anr) (Lsyl anll anl)))
					`(exp
						(exp
							(iand (Lsyl anl ,SEM)
								(bitrd (aneqd (bitrd (Lsyl anr ,SEM) (La1i word_Num1)) (bitrd (Lsyl (ax_mp ir_setIsSet ir_gateConst1) anlr) (La1i word_W1))) (ibid (exp (Lsyl (bi1i mSetEq) (Lsyl anr (Lsyl anl anr)))) (exp (iand (iand ,B (Lsyl (bi2i mSetEq) anr)) ,B))))))))))
		(theorem F bks_blkCong ((P S class) (x v set) (bound b set))
			#"x =s v -> (E. b ir_block x S b e. P <-> E. b ir_block v S b e. P)"
			'(exeqd @ Lsyl ir_elCong @ sylc ir_pairEq (bi2i mSetEq) (La1i mEqId)))
		(theorem F bks_hsA ((bound f m x b set) (P class) (v S w set))
			#"E. b ir_block v S b e. P -> f = ir_fAddr v S -> m = ir_l1 w -> ir_opG word_V f m /\ (ir_opR word_V f m x /\ ir_gate word_V P f x <-> x =s v)"
			(fresh
				(begin (define SEM '(Lmpd anr (Lmpd anlr (La1i (ax_mp ir_setIsSet ir_semAddr)))))
					`(exp
						(exp
							(iand (Lsyl anl ,SEM)
								(bitrd (aneqd (Lsyl anr ,SEM) (Lsyl (ax_mp ir_setIsSet ir_gateAddr) anlr)) (ibid (exp (Lsyl anl anr)) (exp (iand anr (a1d (mpbird (Lsyl bks_blkCong anr) (Lsyl anll anl)))))))))))))
		(theorem F pub bk_srcConst64 ((P class) (l k t g w s z n set) (bound g2 s2 o set))
			#"zEmpty z -> zEmpty n -> word_below word_mod64 l -> t = ir_op (ir_fConst64 l) cz k -> ir_state z t g w n s -> E. g2 E. s2 ((zOp l g g2 /\ ir_state z k g2 w n s2) /\ A. o (ir_out word_V P s o <-> ir_out word_V P s2 o))"
			(fresh '(bks_node0 (ir_pairIsSet ir_n1IsSet ir_setIsSet) bks_hs64)))
		(theorem F pub bk_srcConst1 ((P class) (l k t g w s z n set) (bound g2 s2 o set))
			#"zEmpty z -> zEmpty n -> word_below word_mod1 l -> t = ir_op (ir_fConst1 l) cz k -> ir_state z t g w n s -> E. g2 E. s2 ((zOp l g g2 /\ ir_state z k g2 w n s2) /\ A. o (ir_out word_V P s o <-> ir_out word_V P s2 o))"
			(fresh '(bks_node0 (ir_pairIsSet ir_czIsSet ir_setIsSet) bks_hs1)))
		(theorem F pub bk_srcAddr ((P class) (v S k t g w s z n set) (bound b g2 s2 o set))
			#"zEmpty z -> zEmpty n -> E. b (ir_block v S b e. P) -> t = ir_op (ir_fAddr v S) cz k -> ir_state z t g w n s -> E. g2 E. s2 ((zOp v g g2 /\ ir_state z k g2 w n s2) /\ A. o (ir_out word_V P s o <-> ir_out word_V P s2 o))"
			(fresh '(bks_node0 (ir_pairIsSet ir_n8IsSet (ir_pairIsSet ir_setIsSet ir_setIsSet)) bks_hsA)))
		(theorem F bks_addCong ((M class) (a b c d set))
			#"c =s d -> (word_addAt M a b c <-> word_addAt M a b d)"
			'(aneqd (aneq2d bks_belowCong) (Lsyl word_remCongR (bi2i mSetEq))))
		(theorem F bks_subCong ((M class) (a b c d set))
			#"c =s d -> (word_subAt M a b c <-> word_subAt M a b d)"
			'(aneqd (aneq1d (aneq2d bks_belowCong))
				(Lsyl word_remCongT (sylc pAddEq (La1i mEqId) (bi2i mSetEq)))))
		(theorem F bks_addFun ((M class) (a b x c set))
			#"pNat M -> word_addAt M a b x -> word_addAt M a b c -> x = c"
			'(exp @ exp @ Lmpd (Lsyl anr anr) @ Lmpd (Lsyl anr anlr) @ Lmpd
				(Lsyl indNatCv (Lsyl anl (Lsyl anr (Lsyl anl anr)))) @ Lmpd
				(Lsyl indNatCv (Lsyl anl (Lsyl anr (Lsyl anl anlr)))) @ Lsyl word_remUnique anll))
		(theorem F bks_modCancel
			((G wff) (M B X Y class) (nm #"G -> pNat M") (nb #"G -> pNat B") (nx #"G -> pNat X")
				(ny #"G -> pNat Y") (h #"G -> word_modEq M (pAdd B X) (pAdd B Y)"))
			#"G -> word_modEq M X Y"
			(fresh
				(begin (define NK '(Lsyl indNatCv (Lsyl anll anr)))
					(define NL '(Lsyl indNatCv (Lsyl anlr anr)))
					(define KM (list 'sylc 'pMulNat NK '(anwl nm)))
					(define LM (list 'sylc 'pMulNat NL '(anwl nm)))
					(list '!! 'word_modElim 'k 'l 'h
						(list 'word_modI NK NL
							(list 'Lmpd
								(list 'mEqTrd (list 'opsSym (list 'Daddlass KM '(anwl nb) '(anwl nx))) (list 'mEqTrd 'anrr (list 'Daddlass LM '(anwl nb) '(anwl ny))))
								(list 'Lmpd '(anwl nb) (list 'Lmpd (list 'sylc 'pAddNat LM '(anwl ny)) (list 'Lsyl 'word_cancel (list 'sylc 'pAddNat KM '(anwl nx)))))))))))
		(theorem F bks_subFun ((a b x c set))
			#"word_subAt word_mod64 a b x -> word_subAt word_mod64 a b c -> x = c"
			(fresh
				(begin (define (BB S) (list 'Lsyl 'anl (list 'Lsyl 'anl (list 'Lsyl 'anl S))))
					(define (BX S) (list 'Lsyl 'anr (list 'Lsyl 'anl (list 'Lsyl 'anl S))))
					(define (BA S) (list 'Lsyl 'anr (list 'Lsyl 'anl S)))
					(define (NAT B) (list 'Lsyl 'indNatCv (list 'Lsyl 'anl B)))
					(define NM '(La1i word_mod64Nat)) (define NB (NAT (BB 'anl))) (define NX (NAT (BX 'anl)))
					(define NC (NAT (BX 'anr))) (define NA (NAT (BA 'anl)))
					(define M1 (list 'word_modRem NM (list 'sylc 'pAddNat NB NX) '(Lsyl anr anl)))
					(define M2 (list 'word_modRem NM (list 'sylc 'pAddNat NB NC) '(Lsyl anr anr)))
					(list 'exp
						(list 'word_canon NM NX NC (list 'Lsyl 'anr (BX 'anl)) (list 'Lsyl 'anr (BX 'anr))
							(list 'bks_modCancel NM NB NX NC
								(list 'word_modTr NM (list 'sylc 'pAddNat NB NX) NA (list 'sylc 'pAddNat NB NC) (list 'word_modSym M1) M2)))))))
		(theorem F bks_c1Below ((x set)) #"x = c1 -> word_below word_mod1 x"
			(fresh
				'(ax_mp (ax_mp word_lawNum1U anl) @ !! eex x0 @ Lsyl
					(exp @ mpbird
						(Lsyl bks_belowCong @ Lsyl (bi1i mSetEq) @ mEqTrd anr (Lsyl ir_eqcom (Lsyl anr anl)))
						(Lsyl anl anl)) (bi1i word_Num1))))
		(theorem F bks_czBelow ((x set)) #"x = cz -> word_below word_mod1 x"
			(fresh
				'(ax_mp (ax_mp word_lawNum1Z anl) @ !! eex x0 @ Lsyl
					(exp @ mpbird
						(Lsyl bks_belowCong @ Lsyl (bi1i mSetEq) @ mEqTrd anr (Lsyl ir_eqcom (Lsyl anr anl)))
						(Lsyl anl anl)) (bi1i word_Num1))))
		(theorem F bks_hcAdd ((bound c set) (a b set))
			#"word_below word_mod64 a /\ word_below word_mod64 b -> E. c word_addAt word_mod64 a b c"
			'(imp (ax_mp word_m64Positive (ax_mp word_mod64Nat word_addTotal))))
		(theorem F bks_hcSub ((bound c set) (a b set))
			#"word_below word_mod64 a /\ word_below word_mod64 b -> E. c word_subAt word_mod64 a b c"
			'(imp (ax_mp word_mod64Nat word_subTotal)))
		(theorem F bks_hcEq ((bound c set) (a b set) (G wff))
			#"G -> E. c (a = b /\ c = c1 \/ ~ a = b /\ c = cz)"
			'(Lmpd (La1i Lid)
				(eord (exp @ mpi word_tag1Set @ !! eximd c @ exp @ orld @ iand (Lsyl anr anl) anr)
					(exp @ mpi word_tag0Set @ !! eximd c @ exp @ orrd @ iand (Lsyl anr anl) anr))))
		(define bks-W2 '(iand (Lsyl (bi2i word_W64) (Lsyl anll anll)) (Lsyl (bi2i word_W64) (Lsyl anlr anll))))
		(theorem F bks_hsAdd ((bound f m x set) (P class) (a b c w set))
			#"(word_below word_mod64 a /\ word_below word_mod64 b) /\ word_addAt word_mod64 a b c -> f = ir_fAdd64 -> m = ir_l3 b a w -> ir_opG word_V f m /\ (ir_opR word_V f m x /\ ir_gate word_V P f x <-> x =s c)"
			(fresh
				(begin (define SEM '(sylc ir_semAdd64 anlr anr)) (define Q '(Lsyl anr (Lsyl anll anl)))
					`(exp
						(exp
							(iand (mpbird (Lsyl anl ,SEM) ,bks-W2)
								(bitrd (aneqd (bitrd (Lsyl anr ,SEM) (La1i word_Add64)) (bitrd (Lsyl ir_gateAdd64 anlr) (La1i word_W64))) (ibid (exp (Lsyl (bi1i mSetEq) (Lmpd ,Q (Lmpd (Lsyl anl anr) (La1i (ax_mp word_mod64Nat bks_addFun)))))) (exp (iand (mpbird (Lsyl bks_addCong anr) ,Q) (mpbird (Lsyl bks_belowCong anr) (Lsyl anr (Lsyl anl ,Q)))))))))))))
		(theorem F bks_hsSub ((bound f m x set) (P class) (a b c w set))
			#"(word_below word_mod64 a /\ word_below word_mod64 b) /\ word_subAt word_mod64 a b c -> f = ir_fSub64 -> m = ir_l3 b a w -> ir_opG word_V f m /\ (ir_opR word_V f m x /\ ir_gate word_V P f x <-> x =s c)"
			(fresh
				(begin (define SEM '(sylc ir_semSub64 anlr anr)) (define Q '(Lsyl anr (Lsyl anll anl)))
					`(exp
						(exp
							(iand (mpbird (Lsyl anl ,SEM) ,bks-W2)
								(bitrd (aneqd (bitrd (Lsyl anr ,SEM) (La1i word_Sub64)) (bitrd (Lsyl ir_gateSub64 anlr) (La1i word_W64))) (ibid (exp (Lsyl (bi1i mSetEq) (sylc bks_subFun (Lsyl anl anr) ,Q))) (exp (iand (mpbird (Lsyl bks_subCong anr) ,Q) (mpbird (Lsyl bks_belowCong anr) (Lsyl anr (Lsyl anl (Lsyl anl ,Q))))))))))))))
		(theorem F bks_hsEq ((bound f m x set) (P class) (a b c w set))
			#"(word_below word_mod64 a /\ word_below word_mod64 b) /\ (a = b /\ c = c1 \/ ~ a = b /\ c = cz) -> f = ir_fEq64 -> m = ir_l3 b a w -> ir_opG word_V f m /\ (ir_opR word_V f m x /\ ir_gate word_V P f x <-> x =s c)"
			(fresh
				(begin (define SEM '(sylc ir_semEq64 anlr anr))
					(define AB '(Lsyl (bi1i mSetEq) (Lsyl anl anr)))
					(define NAB '(Lsyl (con3 (bi2i mSetEq)) (Lsyl anl anr)))
					(define (K OR BEL)
						(list 'exp
							(list 'bitrd (list 'aneq1d OR)
								(list 'ibid '(exp (Lsyl (bi1i mSetEq) (mEqTrd (Lsyl anr (Lsyl anl anr)) (Lsyl ir_eqcom (Lsyl anr (Lsyl anr anl)))))) (list 'exp (list 'iand (list 'iand (list 'Lsyl BEL '(mEqTrd (Lsyl (bi2i mSetEq) anr) (Lsyl anr (Lsyl anr anl)))) '(mEqTrd (Lsyl (bi2i mSetEq) anr) (Lsyl anr (Lsyl anr anl)))) (list 'Lsyl BEL '(mEqTrd (Lsyl (bi2i mSetEq) anr) (Lsyl anr (Lsyl anr anl))))))))))
					(define K1
						(K
							(list 'bitrd (list 'sem_orF (list 'sem_nanl (list 'Lsyl 'notnot1 AB)))
								(list 'sem_anTl AB)) 'bks_c1Below))
					(define K2
						(K (list 'bitrd (list 'sem_orFl (list 'sem_nanl NAB)) (list 'sem_anTl NAB))
							'bks_czBelow))
					`(exp
						(exp
							(iand (mpbird (Lsyl anl ,SEM) ,bks-W2)
								(bitrd (aneqd (bitrd (Lsyl anr ,SEM) (La1i (oreqi (aneq2i word_Num1) (aneq2i word_Num1)))) (bitrd (Lsyl ir_gateEq64 anlr) (La1i word_W1))) (Lmpd (Lsyl anr anll) (eord ,K1 ,K2)))))))))
		(theorem F pub bk_srcAdd ((P class) (x y a b k t g w s z n set) (bound c g2 s2 o set))
			#"zEmpty z -> zEmpty n -> ir_look g x a -> ir_look g y b -> word_below word_mod64 a -> word_below word_mod64 b -> t = ir_op ir_fAdd64 (ir_l2 x y) k -> ir_state z t g w n s -> E. c E. g2 E. s2 ((word_addAt word_mod64 a b c /\ zOp c g g2) /\ (ir_state z k g2 w n s2 /\ A. o (ir_out word_V P s o <-> ir_out word_V P s2 o)))"
			(fresh '(bks_node2 (ir_pairIsSet ir_n3IsSet ir_czIsSet) bks_hcAdd bks_hsAdd)))
		(theorem F pub bk_srcSub ((P class) (x y a b k t g w s z n set) (bound c g2 s2 o set))
			#"zEmpty z -> zEmpty n -> ir_look g x a -> ir_look g y b -> word_below word_mod64 a -> word_below word_mod64 b -> t = ir_op ir_fSub64 (ir_l2 x y) k -> ir_state z t g w n s -> E. c E. g2 E. s2 ((word_subAt word_mod64 a b c /\ zOp c g g2) /\ (ir_state z k g2 w n s2 /\ A. o (ir_out word_V P s o <-> ir_out word_V P s2 o)))"
			(fresh '(bks_node2 (ir_pairIsSet ir_n4IsSet ir_czIsSet) bks_hcSub bks_hsSub)))
		(theorem F pub bk_srcEq ((P class) (x y a b k t g w s z n set) (bound c g2 s2 o set))
			#"zEmpty z -> zEmpty n -> ir_look g x a -> ir_look g y b -> word_below word_mod64 a -> word_below word_mod64 b -> t = ir_op ir_fEq64 (ir_l2 x y) k -> ir_state z t g w n s -> E. c E. g2 E. s2 (((a = b /\ c = c1 \/ ~ a = b /\ c = cz) /\ zOp c g g2) /\ (ir_state z k g2 w n s2 /\ A. o (ir_out word_V P s o <-> ir_out word_V P s2 o)))"
			(fresh '(bks_node2 (ir_pairIsSet ir_n2IsSet ir_czIsSet) bks_hcEq bks_hsEq)))
		(theorem F bks_brCore ((V P class) (x c B C t g w s z n s2 s3 o set))
			#"ir_look g x c /\ (ir_state z B g w n s2 /\ ir_state z C g w n s3) -> zEmpty z -> t = ir_br x B C -> ir_state z t g w n s -> (ir_out V P s o <-> yBr V o c (ir_out V P s2 o) (ir_out V P s3 o))"
			(fresh
				(begin
					(define (HB S)
						(list 'exp
							(list 'exp
								(list 'exp (list 'Lmpd (list 'Lsyl S (bks-an 3)) (list 'Lmpd 'anr (list 'Lmpd '(La1i eqid) (list 'Lmpd '(La1i eqid) (list 'Lmpd '(La1i eqid) (list 'Lmpd '(Lsyl (bi1i mSetEq) (Lsyl anr anl)) '(La1i (ax_mp eqid bks_outSt))))))))))))
					(list 'bkd_rBr 'ir_setIsSet 'ir_setIsSet 'ir_setIsSet '(Lsyl bks_lkEq anl) (HB 'anrl)
						(HB 'anrr)))))
		(theorem F bks_brSel1 ((o c set) (R1 R2 wff)) #"c = c1 -> (yBr word_V o c R1 R2 <-> R1)"
			(fresh
				(begin (define N1 '(mpbird (La1i word_Num1) (iand bks_c1Below Lid)))
					(define NN0
						'(Lsyl (con3 (bi1i word_Num1))
							(sem_nanr (mtd (La1i word_width0Ne1) (exp (mEqTrd (Lsyl ir_eqcom anr) anl))))))
					`(bitrd (sem_orF (sem_nanl (sem_nanl (Lsyl notnot1 ,N1))))
						(bitrd (sem_orF (sem_nanl ,NN0)) (sem_anTl ,N1))))))
		(theorem F bks_brSel0 ((o c set) (R1 R2 wff)) #"c = cz -> (yBr word_V o c R1 R2 <-> R2)"
			(fresh
				(begin (define N0 '(mpbird (La1i word_Num1) (iand bks_czBelow Lid)))
					(define NN1
						'(Lsyl (con3 (bi1i word_Num1))
							(sem_nanr (mtd (La1i word_width0Ne1) (exp (mEqTrd (Lsyl ir_eqcom anl) anr))))))
					`(bitrd (sem_orF (sem_nanl (sem_nanr (Lsyl notnot1 ,N0))))
						(bitrd (sem_orFl (sem_nanl ,NN1)) (sem_anTl ,N0))))))
		(theorem F pub bk_srcBr ((P class) (x c B C t g w s z n set) (bound s2 o set))
			#"zEmpty z -> zEmpty n -> ir_look g x c -> word_below word_mod1 c -> t = ir_br x B C -> ir_state z t g w n s -> (c = c1 -> E. s2 (ir_state z B g w n s2 /\ A. o (ir_out word_V P s o <-> ir_out word_V P s2 o))) /\ (c = cz -> E. s2 (ir_state z C g w n s2 /\ A. o (ir_out word_V P s o <-> ir_out word_V P s2 o)))"
			(fresh
				(begin
					(define (CORE SB SC)
						(list 'Lmpd '(Lsyl anr (Lsyl anl (Lsyl anl anl)))
							(list 'Lmpd (list 'Lsyl 'anr (bks-an 4))
								(list 'Lmpd (bks-an 8) (list 'Lsyl 'bks_brCore (list 'iand (list 'Lsyl 'anr (bks-an 6)) (list 'iand SB SC)))))))
					`(exp
						(exp
							(exp
								(exp (exp (iand (exp (!! opsUse s3 (La1i ir_stateExists) (mpi ir_stateExists (!! eximd s2 (exp (iand anr (!! iald o (bitrd ,(CORE 'anr '(Lsyl anr anl)) (Lsyl bks_brSel1 (Lsyl anr (Lsyl anl anl))))))))))) (exp (!! opsUse s3 (La1i ir_stateExists) (mpi ir_stateExists (!! eximd s2 (exp (iand anr (!! iald o (bitrd ,(CORE '(Lsyl anr anl) 'anr) (Lsyl bks_brSel0 (Lsyl anr (Lsyl anl anl))))))))))))))))))))
		(theorem F pub bk_srcExit ((P class) (x c t g w s z n o set))
			#"zEmpty z -> zEmpty n -> ir_look g x c -> t = ir_exit x -> ir_state z t g w n s -> (ir_out word_V P s o <-> yExit word_V o c)"
			(fresh '(a1d (Lcom12 (bkd_rExit ir_setIsSet bks_lkEq)))))
		(theorem F bks_lastCongE ((e e2 w set)) #"e =s e2 -> (ir_last e w <-> ir_last e2 w)"
			(fresh '(exeqd @ exeqd @ aneq2d reachCongL)))
		(theorem F bks_dlStep ((q l m u set) (bound x set))
			#"(~ zEmpty m -> ir_last m u -> ir_last q u) -> E. x zOp x l m -> ~ zEmpty l -> ir_last l u -> ir_last q u"
			'(Lcom12 @ !! eex x @ Lcom12 @ exp @ exp @ exp @ Lmpd
				(mpbird (sylc ir_lastCons (Lsyl anr (Lsyl anl anl)) (Lsyl anr anl)) anr) @ Lmpd
				(Lsyl opNonEmpty (Lsyl anr (Lsyl anl anl))) (Lsyl anl (Lsyl anl anl))))
		(def F local bks_dlP ((q u set) (N class) (dummy l set)) wff
			#"A. l (bk_drop q N l -> ~ zEmpty l -> ir_last l u -> ir_last q u)")
		(theorem F bks_dlPCong ((q u set) (N K class)) #"N = K -> (bks_dlP q u N <-> bks_dlP q u K)"
			(fresh '(!! aleqd l @ imeq1d bkL_dropCongJ)))
		(theorem F bks_dlGet ((q u set) (N class) (a set))
			#"bks_dlP q u N -> bk_drop q N a -> ~ zEmpty a -> ir_last a u -> ir_last q u"
			(fresh
				'(get @ exp @ mpbid
					(Lsyl (imeqd bkL_dropCong (imeqd (noteqd emptyCong) (imeq1d bks_lastCongE))) anl) anr)))
		(theorem F bks_dlInd ((q u set) (N class)) #"pNat N -> bks_dlP q u N"
			(fresh
				'(Lmpd Lid @ !! interpIndD k y bks_dlPCong bks_dlPCong bks_dlPCong bks_dlPCong
					(!! iald l @ exp @ a1d @ bi1d @ Lsyl bks_lastCongE @ Lsyl (bi1i mSetEq) @ Lsyl
						(bi1i bk_dropZero) anr)
					(exp @ !! iald l2 @ exp @ Lmpd (mpbid (Lsyl bk_dropSucc (Lsyl anr (Lsyl anl anl))) anr) @
						Lcom12 @ !! eex m @ Lcom12 @ exp @ sylc bks_dlStep
						(Lmpd (Lsyl anl anr) (Lsyl bks_dlGet (Lsyl anr (Lsyl anl anl)))) (Lsyl anr anr)))))
		(theorem F pub bk_argvLast ((g A w q set)) #"bk_argv g A w q -> ir_last q w"
			(fresh
				'(Lsyl
					(!! eex l @ !! eex n @ Lmpd
						(mpbird (sylc ir_lastOne (Lsyl anr anr) (Lsyl anl anr)) (La1i eqid)) @ Lmpd
						(Lsyl opNonEmpty (Lsyl anl anr)) @ Lmpd anl
						(La1i (ax_mp (ax_mp pTheNat bks_dlInd) bks_dlGet))) anr)))
		# Blocks: typed entries, starts, runs, reachability
		(theorem F bks_tyStepE ((bound x l set) (V P class) (c w e q set))
			#"ir_tyStep V P c w -> zOp e q c -> E. x E. l zOp x l e"
			(fresh
				'(!! eex a1 @ !! eex b1 @ !! eex x1 @ !! eex l1 @ !! eex t1 @ !! eex m1 @ exp @ Lsyl
					ir_consRen @ mpbid
					(Lsyl opCongP
						(Lsyl anl (sylc opInject (Lsyl anl (Lsyl anl (Lsyl anl (Lsyl anl anl)))) anr)))
					(Lsyl anr (Lsyl anl (Lsyl anl (Lsyl anl anl)))))))
		(theorem F bks_typedPair ((bound x l set) (V P class) (e q set))
			#"ir_typed V P e q -> ~ zEmpty q -> E. x E. l zOp x l e"
			(fresh
				(begin (define ZEQ (list 'Lsyl (bks-an 5) 'anl)) (define R '(Lsyl anr anl))
					(define ZY '(Lsyl anr (Lsyl anl anl))) (define EZ '(Lsyl anr (Lsyl anl (Lsyl anl anl))))
					(define (B X) (list 'Lsyl X 'anl))
					(define QZ
						(list 'Lsyl 'anr
							(list 'sylc 'opInject (B ZEQ) (list 'mpbird '(Lsyl opCongP anr) (B ZY)))))
					`(!! eex c
						(!! eex d
							(!! eex s
								(!! eex n (!! eex y (!! eex z (exp (Lmpd (Lsyl ir_reachCases ,R) (eord (exp (sylc absurd (Lsyl anr anl) (mpbird (Lsyl emptyCong ,QZ) ,(B EZ)))) (Lcom12 (!! eex w1 (Lcom12 (exp (sylc bks_tyStepE (Lsyl (bi1i ir_tyStepE) (Lsyl anl anr)) ,(B ZEQ))))))))))))))))))
		(theorem F bks_nth0E ((S t set) (bound r set)) #"bk_nth S mz t -> E. r zOp t r S"
			(fresh
				'(!! eex l @ !! eex r2 @ !! eex y @ !! put r @ exp @ mpbid
					(Lsyl opCongP (Lsyl (bi1i mSetEq) (Lsyl (bi1i bk_dropZero) (Lsyl anll anr)))) @ mpbid
					(Lsyl opCongB (Lsyl eqcom anl)) @ mpbid
					(Lsyl opCongA (Lsyl (bi1i mSetEq) (Lsyl anlr anr))) (Lsyl anr anr))))
		(theorem F bks_nthNat ((L J X class)) #"bk_nth L J X -> pNat J"
			(fresh
				'(!! eex l @ !! eex r @ !! eex x @ Lsyl
					(!! eex z @ !! eex j @ !! put n @ exp @ iand
						(mpbird (Lsyl bFin anl) (Lsyl bkL_foldFin (Lsyl anr anr)))
						(mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl anlr anr))) anll)))
		(def F local bks_tnP ((P class) (t set) (I class) (dummy S e x set)) wff
			#"A. e A. S (ir_typed word_V P e S -> bk_nth S I t -> E. x (bk_nth e I x /\ ir_val word_V P t x))")
		(theorem F bks_tnPCong ((P class) (t set) (I K class)) #"I = K -> (bks_tnP P t I <-> bks_tnP P t K)"
			(fresh '(!! aleqd e @ !! aleqd S @ imeq2d @ imeqd bkL_nthCongJ (!! exeqd x @ aneq1d bkL_nthCongJ))))
		(theorem F bks_tnGet ((P class) (t set) (I class) (e S set) (bound x set))
			#"bks_tnP P t I -> ir_typed word_V P e S -> bk_nth S I t -> E. x (bk_nth e I x /\ ir_val word_V P t x)"
			(fresh
				'(Lsyl
					(get @ exp @ mpbid
						(Lsyl (imeqd (ax_mp eqid ir_typedCong) (imeq1d (Lsyl bkL_nthCongL (bi2i mSetEq)))) anl)
						anr)
					(get @ exp @ mpbid
						(Lsyl
							(!! aleqd S0 @ imeqd (Lmpd (La1i eqid) ir_typedCong)
								(imeq2d @ !! exeqd x @ aneq1d @ Lsyl bkL_nthCongL (bi2i mSetEq))) anl) anr))))
		(theorem F bks_tn0 ((P class) (e S t set) (bound x set))
			#"ir_typed word_V P e S -> bk_nth S mz t -> E. x (bk_nth e mz x /\ ir_val word_V P t x)"
			(fresh
				(begin (define ZXE '(Lsyl anr anr)) (define ZTS '(Lsyl anr (Lsyl anl anr)))
					(define TY (list 'Lsyl (bks-an 3) 'anr))
					`(exp
						(Lmpd (Lsyl bks_nth0E anr)
							(Lcom12
								(!! eex r (Lcom12 (exp (Lmpd (sylc bks_typedPair (Lsyl anl anl) (Lsyl opNonEmpty anr)) (Lcom12 (!! eex x1 (!! eex l1 (Lcom12 (exp (!! put x (exp (iand (Lsyl bk_nthZero (mpbird (Lsyl opCongA anl) ,ZXE)) (mpbird (sylc ir_valCong (La1i eqid) anl) (Lsyl anl (mpbid (sylc ir_typedCons ,ZXE ,ZTS) ,TY)))))))))))))))))))))
		(theorem F bks_tnS ((P y class) (t e S set) (bound x set))
			#"pNat y -> bks_tnP P t y -> ir_typed word_V P e S -> bk_nth S (ms y) t -> E. x (bk_nth e (ms y) x /\ ir_val word_V P t x)"
			(fresh
				(begin (define (C0 k) (list 'Lsyl 'anr (bks-an k)))
					(define TYL (list 'Lsyl 'anr (list 'mpbid '(sylc ir_typedCons anr (Lsyl anr anl)) (C0 3))))
					(define NR (list 'mpbid (list 'sylc 'bk_nthSucc (bks-an 5) '(Lsyl anr anl)) (C0 2)))
					(define EX (list 'Lmpd NR (list 'Lmpd TYL (list 'Lsyl 'bks_tnGet (C0 4)))))
					`(exp
						(exp
							(exp
								(Lmpd (sylc bkN_nthPair ,(bks-an 3) anr) (Lcom12 (!! eex u1 (!! eex r1 (Lcom12 (exp (Lmpd (sylc bks_typedPair ,(C0 2) (Lsyl opNonEmpty anr)) (Lcom12 (!! eex x1 (!! eex l1 (Lcom12 (exp (Lmpd ,EX (!! eximd x (anim1d (bi2d (sylc bk_nthSucc ,(bks-an 5) anr)))))))))))))))))))))))
		(theorem F bks_tnInd ((P class) (t set) (I class)) #"pNat I -> bks_tnP P t I"
			(fresh
				'(Lmpd Lid @ !! interpIndD k y bks_tnPCong bks_tnPCong bks_tnPCong bks_tnPCong
					(!! iald e @ !! iald S @ La1i bks_tn0)
					(exp @ !! iald e @ !! iald S @ sylc bks_tnS (Lsyl anr anl) anr))))
		(theorem F pub bk_typedNth ((bound x set) (P class) (e S t set) (I class))
			#"ir_typed word_V P e S -> bk_nth S I t -> E. x (bk_nth e I x /\ ir_val word_V P t x)"
			'(exp @ Lmpd anr @ Lmpd anl @ Lsyl bks_tnGet @ Lsyl bks_tnInd (Lsyl bks_nthNat anr)))
		(theorem F bks_lastCong ((e a b set)) #"a =s b -> (ir_last e a <-> ir_last e b)"
			(fresh '(exeqd @ exeqd @ aneq1d @ aneq1d opCongA)))
		(def F local bks_tlI ((e set) (dummy a b t set)) class
			#"{t | E. a E. b (zOp a b t /\ (~ zEmpty a -> yReach ir_tailW e a))}")
		(theorem F bks_tlIMem ((e c set) (bound a b set))
			#"c ec. bks_tlI e <-> E. a E. b (zOp a b c /\ (~ zEmpty a -> yReach ir_tailW e a))"
			(fresh '(clabE @ exeqd @ exeqd @ aneq1d opCongP)))
		(theorem F bks_tlIStep ((V P class) (e a2 b2 set))
			#"a2 ec. bks_tlI e -> yStep (ir_tyW V P) a2 b2 -> b2 ec. bks_tlI e"
			(fresh
				(begin (define D '(Lsyl anr anr)) (define T6 (list 'Lsyl 'anr D))
					(define Q0 (list 'Lsyl 'anl (list 'Lsyl 'anl D))) (define ZL (list 'Lsyl 'anr T6))
					(define ZXA (list 'Lsyl 'anr (list 'Lsyl 'anl (list 'Lsyl 'anl (list 'Lsyl 'anl T6)))))
					(define ZAB (list 'Lsyl 'anl (list 'Lsyl 'anl (list 'Lsyl 'anl (list 'Lsyl 'anl T6)))))
					(define A01 (list 'Lsyl 'anl (list 'sylc 'opInject (list 'Lsyl 'anl Q0) ZAB)))
					(define NE0
						(list 'mpbird (list 'noteqd (list 'Lsyl 'emptyCong A01)) (list 'Lsyl 'opNonEmpty ZXA)))
					(define RA1
						(list 'mpbid (list 'Lsyl 'reachCongR A01) (list 'Lmpd NE0 (list 'Lsyl 'anr Q0))))
					(define AL '(Lsyl anl (Lsyl anr anl)))
					(define NEL (list 'mpbid (list 'noteqd (list 'Lsyl 'emptyCong AL)) 'anr))
					(define STEP
						(list 'Lsyl '(bi2i ir_tailStepE)
							(list 'iand (list 'Lsyl '(!! iex x1) (list 'Lsyl ZXA 'anl)) NEL)))
					(define IMP
						(list 'mpbird (list 'Lsyl 'reachCongR AL)
							(list 'sylc 'ir_reachSnoc (list 'Lsyl RA1 'anl) STEP)))
					`(sylbi bks_tlIMem
						(!! eex a0
							(!! eex b0
								(exp (Lsyl (bi2i bks_tlIMem) (Lmpd (Lsyl (bi1i ir_tyStepE) anr) (Lcom12 (!! eex a1 (!! eex b1 (!! eex x1 (!! eex l1 (!! eex t1 (!! eex m1 (Lcom12 (exp (!! put a (exp (!! put b (exp (iand (mpbird (Lsyl opCongA (Lsyl anl anr)) (mpbird (Lsyl opCongB anl) ,ZL)) (exp ,IMP))))))))))))))))))))))))
		(theorem F bks_lastI ((e s n y set)) #"zOp s n y -> zEmpty n -> yReach ir_tailW e y -> ir_last e s"
			(fresh
				(begin (define C '(Lsyl anr anr))
					`(exp
						(exp
							(!! put d
								(exp (!! put n2 (exp (iand (iand (mpbird (Lsyl opCongB anl) (mpbird (Lsyl opCongP (Lsyl anl anr)) (Lsyl anll ,C))) (mpbird (Lsyl emptyCong anl) (Lsyl anlr ,C))) (mpbird (Lsyl reachCongR (Lsyl anl anr)) (Lsyl anr ,C))))))))))))
		(theorem F pub bk_typedLast ((P class) (e S set) (bound w set))
			#"ir_typed word_V P e S -> E. w ir_last e w"
			(fresh
				(begin (define (QR k) (list 'Lsyl 'anr (bks-an k)))
					(define BASE
						(list 'sylibr 'bks_tlIMem
							(list '!! 'put 'a
								(list 'exp (list '!! 'put 'b (list 'exp (list 'iand (list 'mpbird '(Lsyl opCongA (Lsyl anl anr)) (list 'mpbird '(Lsyl opCongB anl) (list 'Lsyl (bks-an 5) '(Lsyl anr anr)))) '(a1d (mpbiri reachRefl (Lsyl reachCongR (Lsyl anl anr)))))))))))
					(define MEM (list 'sylc '(reachInd bks_tlIStep) BASE (QR 0)))
					(define (B X) (list 'Lsyl X 'anl))
					(define A3Y (list 'Lsyl 'anl (list 'sylc 'opInject '(Lsyl anl anr) (B (QR 1)))))
					(define NE3
						(list 'mpbird (list 'noteqd (list 'Lsyl 'emptyCong A3Y))
							(list 'Lsyl 'opNonEmpty (B (QR 4)))))
					(define RY (list 'mpbid (list 'Lsyl 'reachCongR A3Y) (list 'Lmpd NE3 '(Lsyl anr anr))))
					(define LAST0 (list 'Lmpd RY (list 'Lmpd (B (QR 3)) (list 'Lsyl 'bks_lastI (B (QR 4))))))
					(list '!! 'eex 'c0
						(list '!! 'eex 'd0
							(list '!! 'eex 's0
								(list '!! 'eex 'n0 (list '!! 'eex 'y0 (list '!! 'eex 'z0 (list 'Lmpd MEM (list 'Lcom12 (list 'sylbi 'bks_tlIMem (list '!! 'eex 'a3 (list '!! 'eex 'b3 (list 'Lcom12 (list 'exp (list '!! 'put 'w (list 'exp (list 'mpbird '(Lsyl bks_lastCong anl) (list 'Lsyl LAST0 'anr))))))))))))))))))))
		(theorem F bks_tlDet ((c w w2 set)) #"ir_tailStep c w -> ir_tailStep c w2 -> w =s w2"
			(fresh
				'(exp @ Lmpd (Lsyl anl anr) @ Lmpd (Lsyl anl anl) @ La1i @ !! eex x @ Lcom12 @ !! eex x2 @
					Lcom12 @ exp @ Lsyl anr @ sylc opInject anl anr)))
		(theorem F bks_tlDetMem ((bound x u set) (e c set))
			#"c ec. {x | A. u ~ yStep ir_tailW e u -> yReach ir_tailW x e} <-> (A. u ~ yStep ir_tailW e u -> yReach ir_tailW c e)"
			'(clabE @ imeq2d reachCongL))
		(theorem F bks_tlClosed ((bound x u set) (e a b set))
			#"a ec. {x | A. u ~ yStep ir_tailW e u -> yReach ir_tailW x e} -> yStep ir_tailW a b -> b ec. {x | A. u ~ yStep ir_tailW e u -> yReach ir_tailW x e}"
			(fresh
				'(sylbi bks_tlDetMem @ syl6 (bi2i bks_tlDetMem) @ exp @ exp @ Lmpd
					(Lsyl ir_reachCases (Lmpd anr anll)) @ eord
					(exp @ sylc absurd (Lsyl (!! get u @ bi1d @ noteqd stepCongR) (Lsyl anr anl))
						(mpbid (Lsyl stepCongL anr) (Lsyl anlr anl)))
					(Lcom12 @ !! eex w @ Lcom12 @ exp @ mpbid
						(Lsyl reachCongL @ sylc bks_tlDet (Lsyl (bi1i ir_tailStepE) anrl)
							(Lsyl (bi1i ir_tailStepE) (Lsyl anlr anl))) anrr))))
		(theorem F bks_tlEnd ((w n d e set)) #"zEmpty n -> zOp w n d -> yReach ir_tailW d e -> d =s e"
			(fresh
				'(exp @ syl5 ir_reachCases @ eord idd
					(Lsyl absurd @ nexd @ Lsyl (con3 anl) @ sylc ir_tailStop anl anr))))
		(theorem F bks_lastFun ((e w w2 set)) #"ir_last e w -> ir_last e w2 -> w =s w2"
			(fresh
				(begin (define Z1 '(Lsyl anll anl)) (define E1 '(Lsyl anlr anl)) (define R1 '(Lsyl anr anl))
					(define Z2 '(Lsyl anll anr)) (define E2 '(Lsyl anlr anr)) (define R2 '(Lsyl anr anr))
					(define STK (list '!! 'iald 'u (list 'sylc 'ir_tailStop E1 Z1)))
					(define MEM
						(list 'sylc '(reachInd bks_tlClosed) (list 'sylibr 'bks_tlDetMem (list 'a1d R1)) R2))
					(define R21 (list 'Lmpd STK (list 'Lsyl '(bi1i bks_tlDetMem) MEM)))
					(define D21 (list 'Lmpd R21 (list 'sylc 'bks_tlEnd E2 Z2)))
					`(!! eex d1
						(!! eex n1
							(Lcom12
								(!! eex d2 (!! eex n2 (Lcom12 (exp (Lsyl eqcom (Lsyl anl (sylc opInject ,Z2 (mpbird (Lsyl opCongP ,D21) ,Z1))))))))))))))
		(theorem F pub bk_startExists ((bound s set) (b e w set)) #"ir_last e w -> E. s ir_start b e s"
			(fresh
				(begin (define C '(Lsyl anr (Lsyl anr anr)))
					`(!! opsUse z0 (La1i emptySet)
						(!! opsUse n0 (La1i emptySet)
							(Lmpd (La1i ir_stateExists)
								(!! eximd s (exp (!! put z (exp (!! put w2 (exp (!! put n (exp (iand (iand (iand (mpbird (Lsyl emptyCong (Lsyl anl (Lsyl anr anr))) (Lsyl anr (Lsyl anl (Lsyl anl ,C)))) (mpbird (Lsyl emptyCong anl) (Lsyl anr (Lsyl anl ,C)))) (mpbird (Lsyl bks_lastCong (Lsyl anl anr)) (Lsyl anl (Lsyl anl (Lsyl anl ,C))))) (mpbird (bitrd (Lsyl sem_stCp (Lsyl anl (Lsyl anr anr))) (bitrd (Lsyl sem_stCw (Lsyl anl anr)) (Lsyl sem_stCq anl))) (Lsyl anr ,C)))))))))))))))))
		(theorem F pub bk_startState ((bound z n set) (b e w s set))
			#"ir_start b e s -> ir_last e w -> E. z E. n (zEmpty z /\ (zEmpty n /\ ir_state z b e w n s))"
			(fresh
				(begin (define C '(Lsyl anr anr)) (define Q (list 'Lsyl 'anl C))
					(define W0W
						(list 'sylc 'bks_lastFun (list 'Lsyl 'anr (list 'Lsyl 'anl Q)) (list 'Lsyl 'anr C)))
					(list '!! 'eex 'z0
						(list '!! 'eex 'w0
							(list '!! 'eex 'n0
								(list 'exp (list '!! 'put 'z (list 'exp (list '!! 'put 'n (list 'exp (list 'iand (list 'mpbird '(Lsyl emptyCong (Lsyl anl anr)) (list 'Lsyl 'anl (list 'Lsyl 'anl (list 'Lsyl 'anl Q)))) (list 'iand (list 'mpbird '(Lsyl emptyCong anl) (list 'Lsyl 'anr (list 'Lsyl 'anl (list 'Lsyl 'anl Q)))) (list 'mpbird (list 'bitrd '(Lsyl sem_stCp (Lsyl anl anr)) (list 'bitrd (list 'Lsyl 'sem_stCw (list 'Lsyl 'eqcom W0W)) '(Lsyl sem_stCq anl))) (list 'Lsyl 'anr Q)))))))))))))))
		(theorem F bks_startCong ((b e b2 e2 s set))
			#"b =s b2 -> e =s e2 -> (ir_start b e s <-> ir_start b2 e2 s)"
			(fresh
				'(exp @ exeqd @ exeqd @ exeqd @ aneqd (aneq2d (Lsyl bks_lastCongE anr))
					(bitrd (Lsyl sem_stCb anl) (Lsyl sem_stCg anr)))))
		(theorem F bks_startCongS ((b e s s2 set)) #"s =s s2 -> (ir_start b e s <-> ir_start b e s2)"
			(fresh '(exeqd @ exeqd @ exeqd @ aneq2d sem_stCs)))
		(theorem F bks_startFun ((b e s s2 set)) #"ir_start b e s -> ir_start b e s2 -> s =s s2"
			(fresh
				(begin (define (ST X) (list 'Lsyl 'anr X))
					(define (LA X) (list 'Lsyl 'anr (list 'Lsyl 'anl X)))
					(define (EN X) (list 'Lsyl 'anr (list 'Lsyl 'anl (list 'Lsyl 'anl X))))
					(define (EZ X) (list 'Lsyl 'anl (list 'Lsyl 'anl (list 'Lsyl 'anl X))))
					(list '!! 'eex 'z1
						(list '!! 'eex 'w1
							(list '!! 'eex 'n1
								(list 'Lcom12 (list '!! 'eex 'z2 (list '!! 'eex 'w2 (list '!! 'eex 'n2 (list 'Lcom12 (list 'exp (list 'sylc 'bks_stFun (ST 'anl) (list 'mpbird (list 'bitrd (list 'Lsyl 'sem_stCp (list 'sylc 'bkd_emptyEq (EZ 'anl) (EZ 'anr))) (list 'bitrd (list 'Lsyl 'sem_stCw (list 'sylc 'bks_lastFun (LA 'anl) (LA 'anr))) (list 'Lsyl 'sem_stCq (list 'sylc 'bkd_emptyEq (EN 'anl) (EN 'anr))))) (ST 'anr)))))))))))))))
		(theorem F bks_exel
			((bound q b s set) (G Z R wff) (X (wff q b)) (Y (wff q b s)) (h #"((G /\ Z) /\ X) /\ Y -> R"))
			#"G -> Z /\ E. q E. b (X /\ E. s Y) -> R"
			'(impd @ exp @ Lcom12 @ !! eex q @ !! eex b @ Lcom12 @ impd @ exp @ Lcom12 @ !! eex s @ Lcom12 @
				exp h))
		(theorem F bks_uniqGet ((bound S2 b2 set) (P class) (v S b q1 b1 set))
			#"A. S2 A. b2 (ir_block v S2 b2 e. P -> S2 = S /\ b2 = b) -> ir_block v q1 b1 e. P -> q1 = S /\ b1 = b"
			'(Lsyl
				(get @ exp @ mpbid
					(Lsyl
						(imeqd
							(Lsyl ir_elCong
								(sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (La1i mEqId) (bi2i mSetEq))))
							(aneq2d (Lsyl Teqeq1 (bi2i mSetEq)))) anl) anr)
				(get @ exp @ mpbid
					(Lsyl
						(aleqd @ imeqd
							(Lsyl ir_elCong
								(sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (bi2i mSetEq) (La1i mEqId))))
							(aneq1d (Lsyl Teqeq1 (bi2i mSetEq)))) anl) anr)))
		(theorem F pub bk_runIff ((bound S2 b2 set) (P class) (v e c S b s o set))
			#"ir_valid P -> ir_block v S b e. P -> A. S2 A. b2 (ir_block v S2 b2 e. P -> S2 = S /\ b2 = b) -> zOp v e c -> ir_typed word_V P e S -> ir_start b e s -> (yRun (ir_machine word_V P) c o <-> ir_out word_V P s o)"
			(mm1-proof
				(tac-bind
					(let ((rr bks-ar))
						(letrec
							((GA (lambda (c0 k) (list 'Lsyl 'anr (list 'Lsyl (bks-an k) (list 'Lsyl 'anl c0))))))
							(let ((F3 '(Lsyl anl anl)))
								(let ((OI (list 'sylc 'opInject '(Lsyl anr (Lsyl anl anl)) (GA F3 2)))) (let ((BLKV (list 'mpbid (list 'Lsyl 'ir_elCong (list 'sylc 'ir_pairEq (list 'Lsyl '(bi2i mSetEq) (list 'Lsyl 'anl OI)) '(La1i mEqId))) '(Lsyl anl (Lsyl anr anl))))) (let ((Q1S (list 'sylc 'bks_uniqGet (GA F3 3) BLKV))) (let ((START1 (list 'mpbid (list 'sylc 'bks_startCong (list 'Lsyl '(bi1i mSetEq) (list 'Lsyl 'anr Q1S)) (list 'Lsyl 'anr OI)) '(Lsyl anl anr)))) (let ((S1S (list 'sylc 'bks_startFun START1 (GA F3 0)))) (let ((FWD (list 'Lcom12 (list '!! 'eex 'v1 (list '!! 'eex 'e1 (list 'Lcom12 (list '!! 'bks_exel 'q1 'b1 's1 (list 'mpbid (list 'Lsyl 'bks_outCong S1S) '(Lsyl anr anr))))))))) (tac-bind (mm1-call rr 2) (lambda (C2) (tac-bind (mm1-call rr 4) (lambda (C4) (tac-bind (mm1-call rr 5) (lambda (C5) (letrec ((V1 (lambda (d) (mm1-lazy (tac-bind (mm1-call rr d) (lambda (%v2) (tac-return (list 'Lsyl 'anl %v2)))))))) (tac-bind (tac-bind (tac-bind (V1 1) (lambda (%v3) (tac-return (list 'Lsyl 'opCongA %v3)))) (lambda (%v4) (tac-return (list 'mpbird %v4 (list 'mpbird '(Lsyl opCongB anl) (GA C2 2)))))) (lambda (ZOP) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (V1 3) (lambda (%v5) (tac-return (list 'Lsyl '(bi2i mSetEq) %v5)))) (lambda (%v8) (tac-bind (tac-bind (tac-bind (V1 1) (lambda (%v6) (tac-return (list 'Lsyl '(bi2i mSetEq) %v6)))) (lambda (%v7) (tac-return (list 'sylc 'ir_pairEq %v7 '(Lsyl (bi2i mSetEq) anl))))) (lambda (%v9) (tac-return (list 'sylc 'ir_pairEq %v8 %v9)))))) (lambda (%v10) (tac-return (list 'Lsyl 'ir_elCong %v10)))) (lambda (%v11) (tac-return (list 'mpbird %v11 (GA C4 4))))) (lambda (BLK) (tac-bind (tac-bind (tac-bind (V1 2) (lambda (%v12) (tac-bind (V1 1) (lambda (%v13) (tac-return (list 'sylc 'ir_typedCong %v12 %v13)))))) (lambda (%v14) (tac-return (list 'mpbird %v14 (GA C4 1))))) (lambda (TY) (tac-bind (tac-bind (tac-bind (tac-bind (V1 1) (lambda (%v15) (tac-bind (V1 3) (lambda (%v16) (tac-return (list 'sylc 'bks_startCong %v15 %v16)))))) (lambda (%v17) (tac-return (list 'bitrd %v17 '(Lsyl bks_startCongS anl))))) (lambda (%v18) (tac-return (list 'mpbird %v18 (GA C5 0))))) (lambda (START) (let ((OUT (list 'mpbird '(Lsyl bks_outCong anl) (list 'Lsyl 'anr C5)))) (let ((BWD (list 'exp (list '!! 'put 'v1 (list 'exp (list '!! 'put 'e1 (list 'exp (list 'iand ZOP (list '!! 'put 'q1 (list 'exp (list '!! 'put 'b1 (list 'exp (list 'iand (list 'iand BLK TY) (list '!! 'put 's1 (list 'exp (list 'iand START OUT)))))))))))))))) (tac-return (list 'exp (list 'exp (list 'exp (list 'exp (list 'exp (list 'bitrd '(La1i ir_machineRun) (list 'bitrd (list 'Lsyl 'bian1 (bks-an 5)) (list 'bitrd '(La1i ir_denRun) (list 'ibid FWD BWD))))))))))))))))))))))))))))))))))))
					(lambda (%v19) (fresh %v19)))))
		(theorem F bks_jmpJc ((o v q c2 set)) #"yJmp o v q -> zOp v q c2 -> yJc o c2"
			(fresh '(!! eex c3 @ exp @ mpbid (Lsyl yJcCong (sylc opUnique anll anr)) anlr)))
		(theorem F pub bk_reachRefl ((Pc class) (c set)) #"yReach Pc c c"
			'reachRefl)
		(theorem F pub bk_reachJump ((Pc class) (c0 c o v q c2 set))
			#"yReach Pc c0 c -> yRun Pc c o -> yJmp o v q -> zOp v q c2 -> yReach Pc c0 c2"
			(fresh
				(begin (define JC '(sylc bks_jmpJc (Lsyl anr anl) anr))
					`(exp
						(exp
							(exp
								(sylc ir_reachSnoc (Lsyl anll anl) (!! put o2 (exp (iand (mpbird (Lsyl runCongO anl) (Lsyl anlr (Lsyl anl anr))) (mpbird (Lsyl yJcCongO anl) (Lsyl ,JC anr))))))))))))
		(theorem F bks_tyStepS ((bound t L set) (V P class) (c w e q set))
			#"ir_tyStep V P c w -> zOp e q c -> E. t E. L zOp t L q"
			(fresh
				'(!! eex a1 @ !! eex b1 @ !! eex x1 @ !! eex l1 @ !! eex t1 @ !! eex m1 @ exp @ Lsyl
					ir_consRen @ mpbid
					(Lsyl opCongP
						(Lsyl anr (sylc opInject (Lsyl anl (Lsyl anl (Lsyl anl (Lsyl anl anl)))) anr)))
					(Lsyl anr (Lsyl anl (Lsyl anl anl))))))
		(theorem F bks_typedPairS ((bound t L set) (V P class) (e q set))
			#"ir_typed V P e q -> ~ zEmpty q -> E. t E. L zOp t L q"
			(fresh
				(begin (define ZEQ (list 'Lsyl (bks-an 5) 'anl)) (define R '(Lsyl anr anl))
					(define ZY '(Lsyl anr (Lsyl anl anl))) (define EZ '(Lsyl anr (Lsyl anl (Lsyl anl anl))))
					(define (B X) (list 'Lsyl X 'anl))
					(define QZ
						(list 'Lsyl 'anr
							(list 'sylc 'opInject (B ZEQ) (list 'mpbird '(Lsyl opCongP anr) (B ZY)))))
					`(!! eex c
						(!! eex d
							(!! eex s
								(!! eex n (!! eex y (!! eex z (exp (Lmpd (Lsyl ir_reachCases ,R) (eord (exp (sylc absurd (Lsyl anr anl) (mpbird (Lsyl emptyCong ,QZ) ,(B EZ)))) (Lcom12 (!! eex w1 (Lcom12 (exp (sylc bks_tyStepS (Lsyl (bi1i ir_tyStepE) (Lsyl anl anr)) ,(B ZEQ))))))))))))))))))
		(theorem F bks_typedNE ((V P class) (e S set)) #"ir_typed V P e S -> ~ zEmpty e"
			(fresh
				(begin (define ZEQ (bks-an 5)) (define ZS (list 'Lsyl 'anr (bks-an 4)))
					(define ZY '(Lsyl anr anl)) (define (B X) (list 'Lsyl X 'anl))
					(define EY
						(list 'Lsyl 'anl
							(list 'sylc 'opInject (B ZEQ) (list 'mpbird '(Lsyl opCongP anr) (B ZY)))))
					`(!! eex c
						(!! eex d
							(!! eex s
								(!! eex n (!! eex y (!! eex z (Lmpd (Lsyl ir_reachCases anr) (eord (exp (mpbird (noteqd (Lsyl emptyCong ,EY)) (Lsyl opNonEmpty ,(B ZS)))) (Lcom12 (!! eex w1 (Lcom12 (exp (Lsyl (!! eex x (!! eex l (opNonEmpty))) (sylc bks_tyStepE (Lsyl (bi1i ir_tyStepE) (Lsyl anl anr)) ,(B ZEQ))))))))))))))))))
		# A typed entry `a` with a non-empty tail has a non-empty signature
		(theorem F bks_tsNE ((V P class) (x l a m set))
			#"zOp x l a -> ~ zEmpty l -> ir_typed V P a m -> ~ zEmpty m"
			(fresh
				`(exp @ exp @ mtd (Lsyl anr anl) @ exp @ Lmpd (mpbid (Lsyl ir_typedEnd anr) (Lsyl anr anl)) @
					Lcom12 @ !! eex s @ !! eex n @ Lcom12 @ exp @ mpbird
					(Lsyl emptyCong @ Lsyl anr @ sylc opInject ,(bks-an 4) (Lsyl anr anr)) (Lsyl anl anr))))
		# A singleton entry has an empty signature
		(theorem F bks_tsEnd ((V P class) (w n l m set))
			#"zOp w n l -> zEmpty n -> ir_typed V P l m -> zEmpty m"
			(fresh
				`(exp @ exp @ Lsyl dne @ mtd (Lsyl notnot1 (Lsyl anr anl)) @ exp @ Lmpd
					(sylc bks_typedPairS (Lsyl anr anl) anr) @ Lcom12 @ !! eex t @ !! eex L @ Lcom12 @ exp @
					Lsyl bks_typedNE @ Lsyl anr @ mpbid (sylc ir_typedCons ,(bks-an 4) anr)
					(Lsyl anr (Lsyl anl anl)))))
		# Dropping `N` cells of a typed entry and `N` types of its signature keeps it typed
		(def F local bks_tsP ((P class) (e S set) (N class) (dummy l m set)) wff
			#"A. l (bk_drop e N l -> ~ zEmpty l -> E. m (bk_drop S N m /\ ir_typed word_V P l m))")
		(theorem F bks_tsPCong ((P class) (e S set) (N K class))
			#"N = K -> (bks_tsP P e S N <-> bks_tsP P e S K)"
			(fresh '(!! aleqd l @ imeqd bkL_dropCongJ @ imeq2d @ !! exeqd m @ aneq1d bkL_dropCongJ)))
		(theorem F bks_tsGet ((bound m set) (P class) (e S set) (N class) (a set))
			#"bks_tsP P e S N -> bk_drop e N a -> ~ zEmpty a -> E. m (bk_drop S N m /\ ir_typed word_V P a m)"
			(fresh
				'(get @ exp @ mpbid
					(Lsyl
						(imeqd bkL_dropCong
							(imeqd (noteqd emptyCong) (!! exeqd m @ aneq2d @ Lmpd (La1i eqid) ir_typedCong)))
						anl) anr)))
		(theorem F bks_tsInd ((P class) (e S set) (N class))
			#"ir_typed word_V P e S -> pNat N -> bks_tsP P e S N"
			(fresh
				(begin (define (C k) (bks-an k)) (define NY (list 'Lsyl 'anr (C 3)))
					(define PY (list 'Lsyl 'anr (C 2))) (define (X2 p) (list 'Lsyl p '(Lsyl anl anl)))
					(define BASE
						'(!! iald l
							(exp
								(a1d (!! put m (exp (iand (mpbird (La1i bk_dropZero) (Lsyl (bi2i mSetEq) anl)) (mpbird (sylc ir_typedCong (Lsyl (bi1i mSetEq) (Lsyl (bi1i bk_dropZero) (Lsyl anr anr))) anl) (Lsyl anl anr)))))))))
					(define IH
						(list 'Lmpd '(Lsyl opNonEmpty anr) (list 'sylc 'bks_tsGet (X2 PY) '(Lsyl anr anl))))
					(define NEM2
						(list 'Lmpd '(Lsyl anr anr)
							(list 'sylc 'bks_tsNE '(Lsyl anr anl) (list 'Lsyl 'anr (C 3)))))
					(define TL
						'(Lsyl anr
							(mpbid (sylc ir_typedCons (Lsyl anr (Lsyl anl anl)) anr) (Lsyl anr (Lsyl anr anl)))))
					(define DS
						(list 'mpbird (list 'Lsyl 'bk_dropSucc (list 'Lsyl NY (C 4)))
							'(Lsyl (!! iex m2) (iand (Lsyl anl (Lsyl anr anl)) (Lsyl (!! iex t1) anr)))))
					`(!! interpIndD k y bks_tsPCong bks_tsPCong bks_tsPCong bks_tsPCong ,BASE
						(exp
							(!! iald l
								(exp (exp (Lmpd (mpbid (Lsyl bk_dropSucc ,NY) (Lsyl anr anl)) (Lcom12 (!! eex m1 (Lcom12 (impd (exp (Lcom12 (!! eex x1 (Lcom12 (exp (Lmpd ,IH (Lcom12 (!! eex m2 (Lcom12 (exp (Lmpd (sylc bks_typedPairS (Lsyl anr anr) ,NEM2) (Lcom12 (!! eex t1 (!! eex L1 (Lcom12 (exp (!! put m3 (exp (iand (mpbird (Lsyl bkL_dropCong anl) (Lsyl ,DS anr)) (mpbird (sylc ir_typedCong (La1i eqid) anl) (Lsyl ,TL anr))))))))))))))))))))))))))))))))))
		(theorem F pub bk_argvLen ((P class) (g A w q S set))
			#"bk_list A (bk_len A) -> bk_argv g A w q -> ir_typed word_V P q S -> bk_len S = bk_len A"
			(fresh
				(begin (define PN (bks-an 3)) (define ZW '(Lsyl anl (Lsyl anr anr)))
					(define ZN '(Lsyl anr (Lsyl anr anr)))
					(define GET
						(list 'Lmpd (list 'Lsyl 'opNonEmpty ZW)
							(list 'sylc 'bks_tsGet (list 'Lsyl (list 'sylc 'bks_tsInd 'anr PN) 'anl)
								'(Lsyl anl anr))))
					(define ZM
						(list 'Lmpd '(Lsyl anr anr)
							(list 'sylc 'bks_tsEnd (list 'Lsyl ZW 'anl) (list 'Lsyl ZN 'anl))))
					`(exp
						(exp
							(Lmpd (Lsyl anr (Lsyl anr anl))
								(Lcom12 (!! eex l (!! eex n (Lcom12 (exp (Lmpd ,GET (Lcom12 (!! eex m (Lcom12 (exp (Lsyl bk_listLen (iand (Lsyl ,PN (Lsyl anl anl)) (Lsyl (!! iex m) (iand (Lsyl anl anr) ,ZM))))))))))))))))))))
		# Jumps: the argument phase pushes the looked-up arguments one by one, then jumps
		(theorem F bks_natFin ((y set)) #"pNat y -> finiteNat y"
			(fresh '(!! eex n @ mpbid (Lsyl bFin (Lsyl (bi1i mSetEq) anr)) anl)))
		(theorem F bks_u1Nat () #"pNat u1"
			'(mpbi (bNatCong wrW_s0) (ax_mp pZeroNat pSuccNat)))
		(theorem F bks_arS ((I Y K class))
			#"pNat I -> pNat Y -> pAdd (pAdd I Y) u1 = K -> pAdd (pAdd I (ms Y)) u1 = ms K"
			'(exp @ exp @ mEqTrd (Lsyl Taddeq1 (DaddS2 (Lsyl anl anl) (Lsyl anr anl))) @ mEqTrd
				(DaddS1 (Lsyl (sylc pAddNat anl anr) anl) (La1i bks_u1Nat)) (Lsyl Tsuceq anr)))
		(theorem F bks_ar0 ((K class)) #"pNat K -> pAdd (pAdd K mz) u1 = ms K"
			'(mEqTrd (Lsyl Taddeq1 (Dadd02 Lid)) @ mEqTrd (La1i (ax_mp (ax_mp wrW_s0 Teqcom) Taddeq2))
				(Dadd12 Lid)))
		# Argument `T` of the list `r` is looked up in `g` and sits at entry cell `K - 1 - T` of `e`
		(def F local bks_avE ((g r e set) (K T class) (dummy i u y set)) wff
			#"E. y E. u ((bk_nth r T y /\ ir_look g y u) /\ E. i (pAdd (pAdd i T) u1 = K /\ bk_nth e i u))")
		# `e` is `q` with the `K` arguments of `r` pushed in order
		(def F local bks_avR ((g r q e set) (K class) (dummy t set)) wff
			#"A. t (word_below K t -> bks_avE g r e K t) /\ bk_drop e K q")
		(theorem F bks_avECong ((g r e set) (K T T2 class))
			#"T = T2 -> (bks_avE g r e K T <-> bks_avE g r e K T2)"
			(fresh
				'(!! exeqd y @ !! exeqd u @ aneqd (aneq1d bkL_nthCongJ)
					(!! exeqd i @ aneq1d @ Lsyl Teqeq1 (Lsyl Taddeq1 Taddeq2)))))
		(theorem F bks_avE0 ((bound y0 u0 set) (g r1 r q q1 e k set))
			#"pNat k -> zOp y0 r1 r -> ir_look g y0 u0 -> zOp u0 q q1 -> bk_drop e k q1 -> bks_avE g r e (ms k) mz"
			(fresh
				`(exp @ exp @ exp @ exp @ Lsyl (!! iex y0) @ Lsyl (!! iex u0) @ iand
					(iand (Lsyl bk_nthZero ,(list 'Lsyl 'anr (bks-an 3))) (Lsyl anr (Lsyl anl anl)))
					(!! put i @ exp @ iand
						(mpbird (Lsyl Teqeq1 @ Lsyl Taddeq1 @ Lsyl Taddeq1 @ Lsyl (bi2i mSetEq) anl)
							(Lsyl (Lsyl bks_ar0 ,(bks-an 4)) anr))
						(mpbird (Lsyl bkL_nthCongJ @ Lsyl (bi2i mSetEq) anl)
							(Lsyl (Lmpd (Lsyl anr anl) @ Lmpd (La1i mEqId) @ Lsyl bkL_nthI anr) anr))))))
		(theorem F bks_avES ((g r1 r e y0 set) (K Y class))
			#"pNat Y -> zOp y0 r1 r -> bks_avE g r1 e K Y -> bks_avE g r e (ms K) (ms Y)"
			(fresh
				(begin
					(define EI
						'(!! eximd i
							(exp
								(iand (Lmpd (Lsyl anl anr) (sylc bks_arS (Lsyl bks_nthNat (Lsyl anr anr)) (Lsyl anl anl))) (Lsyl anr anr)))))
					(define NTH
						'(mpbird (sylc bk_nthSucc (Lsyl anl anl) (Lsyl anr anl)) (Lsyl anl (Lsyl anl anr))))
					`(exp
						(!! eximd y
							(!! eximd u
								(exp (iand (iand ,NTH (Lsyl anr (Lsyl anl anr))) (Lmpd (Lsyl anr anr) (Lsyl ,EI anl))))))))))
		(def F local bks_ixP ((g r e set) (K T class)) wff #"paLT T (ms K) -> bks_avE g r e (ms K) T")
		(theorem F bks_ixPCong ((g r e set) (K T T2 class))
			#"T = T2 -> (bks_ixP g r e K T <-> bks_ixP g r e K T2)"
			'(imeqd word_ltCongL bks_avECong))
		(theorem F bks_ixInd ((bound y0 u0 k set) (g r1 r q q1 e set) (T class))
			#"pNat k /\ zOp y0 r1 r /\ ir_look g y0 u0 /\ zOp u0 q q1 /\ bks_avR g r1 q1 e k -> pNat T -> bks_ixP g r e k T"
			(fresh
				(begin (define NK (bks-an 4)) (define Z1 (list 'Lsyl 'anr (bks-an 3)))
					(define LK (list 'Lsyl 'anr (bks-an 2)))
					(define BASE
						(list 'a1d
							(list 'Lmpd '(Lsyl anr anr)
								(list 'Lmpd '(Lsyl anr anl) (list 'Lmpd LK (list 'sylc 'bks_avE0 NK Z1))))))
					(define (G X) (list 'Lsyl X '(Lsyl anl anl)))
					(define GETAV
						'(get
							(exp (mpbid (Lsyl (imeqd bks_belowCong (Lsyl bks_avECong (bi2i mSetEq))) anl) anr))))
					(define WB
						(list 'iand '(Lsyl bks_natFin (Lsyl anr anl))
							(list 'mpbid (list 'sylc 'ordSucc '(Lsyl anr anl) (G NK)) 'anr)))
					(define AVE (list 'Lmpd WB (list 'Lsyl GETAV (G '(Lsyl anl anr)))))
					(list '!! 'interpIndD 'x 'y 'bks_ixPCong 'bks_ixPCong 'bks_ixPCong 'bks_ixPCong BASE
						(list 'a1d (list 'exp (list 'Lmpd AVE (list 'sylc 'bks_avES '(Lsyl anr anl) (G Z1)))))))))
		(theorem F bks_avS ((bound y0 u0 k q1 set) (g r1 r q e set))
			#"pNat k -> zOp y0 r1 r -> ir_look g y0 u0 -> zOp u0 q q1 -> bks_avR g r1 q1 e k -> bks_avR g r q e (ms k)"
			(fresh
				`(exp @ exp @ exp @ exp @ iand
					(!! iald t @ exp @ Lmpd (Lsyl anr anr) (sylc bks_ixInd anl (Lsyl indNatCv (Lsyl anl anr))))
					(mpbird (Lsyl bk_dropSucc ,(bks-an 4))
						(Lsyl (!! iex q1) (iand (Lsyl anr anr) (Lsyl (!! iex u0) (Lsyl anr anl))))))))
		# Every argument index below `K` of `r` names a list element with a value in `g`
		(def F local bks_lk ((g r set) (K class) (dummy i u y set)) wff
			#"A. i (word_below K i -> E. y E. u (bk_nth r i y /\ ir_look g y u))")
		(theorem F bks_lkGet ((bound y u set) (g r set) (K class) (a set))
			#"bks_lk g r K -> word_below K a -> E. y E. u (bk_nth r a y /\ ir_look g y u)"
			(fresh
				'(get @ exp @ mpbid
					(Lsyl (imeqd bks_belowCong (exeqd @ exeqd @ aneq1d @ Lsyl bkL_nthCongJ (bi2i mSetEq))) anl)
					anr)))
		(theorem F bks_lk0 ((bound y u set) (g r set) (Y class))
			#"bks_lk g r (ms Y) -> pNat Y -> E. y E. u (bk_nth r mz y /\ ir_look g y u)"
			(fresh
				(begin
					(define WB
						'(iand (Lsyl anl anr)
							(mpbird (Lsyl word_ltCongL (Lsyl anr anr))
								(word_ltI (Lsyl anr anl) (Dadd11 (Lsyl anr anl))))))
					`(exp
						(Lmpd (La1i pZeroNat)
							(Lcom12
								(!! eex n (Lcom12 (exp (Lmpd (Lmpd ,WB (Lsyl bks_lkGet (Lsyl anl anl))) (!! eximd y (!! eximd u (anim1d (bi1d (Lsyl bkL_nthCongJ (Lsyl anr anr))))))))))))))))
		(theorem F bks_lkS ((g r r1 y0 set) (Y class))
			#"bks_lk g r (ms Y) -> pNat Y -> zOp y0 r1 r -> bks_lk g r1 Y"
			(fresh
				(begin (define NI '(Lsyl indNatCv (Lsyl anl (Lsyl anr anl))))
					(define WB
						(list 'iand '(Lsyl anl anr)
							(list 'mpbird '(Lsyl word_ltCongL (Lsyl anr anr))
								(list 'mpbird (list 'sylc 'ordSucc NI (list 'Lsyl 'anr (bks-an 3))) '(Lsyl anr (Lsyl anr anl))))))
					`(exp
						(exp
							(!! iald i
								(exp (Lmpd (Lsyl pSuccNat (Lsyl indNatCv (Lsyl anl anr))) (Lcom12 (!! eex j (Lcom12 (exp (Lmpd (Lmpd ,WB (Lsyl bks_lkGet ,(bks-an 4))) (eximd (eximd (anim1d (bi1d (bitrd (Lsyl bkL_nthCongJ (Lsyl anr anr)) (sylc bk_nthSucc ,NI ,(list 'Lsyl 'anr (bks-an 2)))))))))))))))))))))
		(theorem F bks_lkCong ((g r r2 set) (K class)) #"r =s r2 -> (bks_lk g r K <-> bks_lk g r2 K)"
			(fresh '(aleqd @ imeq2d @ exeqd @ exeqd @ aneq1d @ Lsyl bkL_nthCongL (bi2i mSetEq))))
		(theorem F bks_listCong ((r r2 set) (K class)) #"r =s r2 -> (bk_list r K <-> bk_list r2 K)"
			(fresh '(aneq2d @ exeqd @ aneq1d @ Lsyl bkL_dropCongL (bi2i mSetEq))))
		(theorem F bks_list0 ((r set)) #"bk_list r mz -> r = cz"
			(fresh
				'(Lsyl
					(!! eex l @ Lsyl (bi1i ir_emptyCz) @ mpbid
						(Lsyl emptyCong (Lsyl (bi1i mSetEq) (Lsyl (bi1i bk_dropZero) anl))) anr) anr)))
		(theorem F bks_listS ((y0 r1 r set) (Y class))
			#"pNat Y -> zOp y0 r1 r -> bk_list r (ms Y) -> bk_list r1 Y"
			(fresh
				'(exp @ exp @ iand (Lsyl anl anl) @ Lmpd (Lsyl anr anr) @ !! eximd l @ anim1d @ bi1d @ Lsyl
					bkL_shGet (sylc bkL_shInd (Lsyl anr anl) (Lsyl anl anl)))))
		(theorem F bks_avRCong ((g r q e r2 q2 e2 set) (K class))
			#"r =s r2 -> q =s q2 -> e =s e2 -> (bks_avR g r q e K <-> bks_avR g r2 q2 e2 K)"
			(fresh
				'(exp @ exp @ aneqd
					(aleqd @ imeq2d @ exeqd @ exeqd @ aneqd
						(aneq1d @ Lsyl bkL_nthCongL @ Lsyl (bi2i mSetEq) (Lsyl anl anl))
						(exeqd @ aneq2d @ Lsyl bkL_nthCongL @ Lsyl (bi2i mSetEq) anr))
					(bitrd (Lsyl bkL_dropCongL @ Lsyl (bi2i mSetEq) anr) (Lsyl bkL_dropCong (Lsyl anr anl))))))
		# From the argument phase at the arguments `r`, every state of the machine ends in the jump to `v` with entry `e`
		(def F local bks_jA ((P class) (g x v w r q e set) (dummy b o p s set)) wff
			#"A. p A. b A. s (yT1 p -> b = ir_pair r (ir_kJmp x) -> ir_state p b g w q s -> A. o (ir_out word_V P s o <-> yJmp o v e))")
		(theorem F bks_jACong ((P class) (g x v w r q e r2 q2 e2 set))
			#"r =s r2 -> q =s q2 -> e =s e2 -> (bks_jA P g x v w r q e <-> bks_jA P g x v w r2 q2 e2)"
			(fresh
				'(exp @ exp @ aleqd @ aleqd @ aleqd @ imeq2d @ imeqd
					(Lsyl ir_catEqR @ sylc ir_pairEq (Lsyl (bi2i mSetEq) (Lsyl anl anl)) (La1i mEqId)) @ imeqd
					(Lsyl sem_stCq (Lsyl anr anl)) @ aleqd @ bieqd biidd (Lsyl sem_jmpCe anr))))
		(theorem F bks_jAGet ((bound o set) (P class) (g x v w r q e p b s set))
			#"bks_jA P g x v w r q e -> yT1 p -> b = ir_pair r (ir_kJmp x) -> ir_state p b g w q s -> A. o (ir_out word_V P s o <-> yJmp o v e)"
			(fresh
				'(Lsyl
					(get @ exp @ mpbid
						(Lsyl (imeq2d @ imeq2d @ imeqd sem_stCs (aleqd @ bieq1d bks_outCong)) anl) anr) @ Lsyl
					(get @ exp @ mpbid
						(Lsyl (aleqd @ imeq2d @ imeqd (Lsyl Teqeq1 (bi2i mSetEq)) (imeq1d sem_stCb)) anl) anr)
					@ get @ exp @ mpbid (Lsyl (aleqd @ aleqd @ imeqd sem_t1C @ imeq2d @ imeq1d sem_stCp) anl)
					anr)))
		(def F local bks_jQ ((P class) (g x v w set) (K class) (dummy e q r set)) wff
			#"A. r A. q (bk_list r K -> bks_lk g r K -> E. e (bks_avR g r q e K /\ bks_jA P g x v w r q e))")
		(theorem F bks_jQCong ((P class) (g x v w set) (K K2 class))
			#"K = K2 -> (bks_jQ P g x v w K <-> bks_jQ P g x v w K2)"
			(fresh
				'(aleqd @ aleqd @ imeqd (aneqd bNatCong (exeqd @ aneq1d bkL_dropCongJ)) @ imeqd
					(aleqd @ imeq1d @ aneq2d ordLtCongR) @ exeqd @ aneq1d @ aneqd
					(aleqd @ imeqd (aneq2d ordLtCongR) (exeqd @ exeqd @ aneq2d @ exeqd @ aneq1d Teqeq2))
					bkL_dropCongJ)))
		(theorem F bks_jQGet ((bound e set) (P class) (g x v w r q set) (K class))
			#"bks_jQ P g x v w K -> bk_list r K -> bks_lk g r K -> E. e (bks_avR g r q e K /\ bks_jA P g x v w r q e)"
			(fresh
				'(Lsyl
					(get @ exp @ mpbid
						(Lsyl
							(imeq2d @ imeq2d @ exeqd @ aneqd
								(Lmpd (La1i eqid) @ sylc bks_avRCong (La1i eqid) Lid)
								(Lmpd (La1i eqid) @ sylc bks_jACong (La1i eqid) Lid)) anl) anr)
					(get @ exp @ mpbid
						(Lsyl
							(aleqd @ imeqd bks_listCong @ imeqd bks_lkCong @ exeqd @ aneqd
								(Lmpd (La1i eqid) @ Lmpd (La1i eqid) bks_avRCong)
								(Lmpd (La1i eqid) @ Lmpd (La1i eqid) bks_jACong)) anl) anr))))
		(theorem F bks_jInd ((P class) (g x v w set) (K class))
			#"ir_look g x v -> pNat K -> bks_jQ P g x v w K"
			(fresh
				(begin
					(define AV0
						'(iand
							(iald
								(exp (sylc absurd (Lsyl ordZeroLeast (Lsyl indNatCv (Lsyl anl anr))) (Lsyl anr anr))))
							(La1i (mpbir bk_dropZero mEqId))))
					(define RK0
						(list 'bkd_rKJmp 'ir_setIsSet (list 'Lsyl 'bks_lkEq (list 'Lsyl (bks-an 2) 'anr))))
					(define BEQ0
						(list 'mEqTrd '(Lsyl anr anl)
							(list 'sylc 'ir_pairEq
								(list 'Lsyl 'bks_list0 (list 'Lsyl 'anr (list 'Lsyl 'anl (list 'Lsyl 'anr (bks-an 3)))))
								'(La1i mEqId))))
					(define JA0
						`(!! iald p
							(!! iald b
								(!! iald s (exp (exp (exp (!! iald o (Lmpd anr (Lmpd ,BEQ0 (Lmpd (Lsyl anr ,(bks-an 2)) (Lsyl ,RK0 ,(bks-an 3)))))))))))))
					(define BASE
						`(!! iald r
							(!! iald q
								(exp (exp (!! put e (exp (iand (mpbird (Lmpd anl (Lmpd (La1i eqid) (Lmpd (La1i eqid) (La1i bks_avRCong)))) ,AV0) (mpbird (Lmpd anl (Lmpd (La1i eqid) (Lmpd (La1i eqid) (La1i bks_jACong)))) ,JA0)))))))))
					(define NY (list 'Lsyl 'anr (bks-an 3))) (define (C3 X) (list 'Lsyl X (bks-an 3)))
					(define (C4 X) (list 'Lsyl X (bks-an 4))) (define Z3 '(Lsyl anr anl))
					(define IHR
						(list 'Lmpd (list 'Lmpd Z3 (list 'sylc 'bks_lkS (C3 'anr) (C3 NY)))
							(list 'sylc 'bks_jQGet (C3 (list 'Lsyl 'anr (bks-an 2)))
								(list 'Lmpd (C3 '(Lsyl anr anl)) (list 'sylc 'bks_listS (C3 NY) Z3)))))
					(define Z4 (list 'Lsyl 'anr (bks-an 2)))
					(define LOOK4 (list 'Lsyl 'anr (list 'Lsyl 'anr (bks-an 3))))
					(define AVR
						(list 'Lmpd '(Lsyl anl anr)
							(list 'Lmpd '(Lsyl anr anl) (list 'Lmpd LOOK4 (list 'sylc 'bks_avS (C4 NY) Z4)))))
					(define MQ
						(list 'sylc 'opUnique (list 'Lsyl 'anr (bks-an 3))
							(list 'Lsyl '(Lsyl anr anl) (bks-an 4))))
					(define H1
						(list 'exp
							(list 'exp
								(list 'exp (list 'Lsyl 'eal (list 'Lmpd (list 'mpbid (list 'Lsyl 'sem_stCq MQ) 'anr) (list 'Lmpd '(Lsyl anr anl) (list 'Lmpd (list 'Lsyl 'anr (bks-an 2)) (list 'Lsyl 'bks_jAGet (list 'Lsyl '(Lsyl anr anr) (bks-an 4)))))))))))
					(define RARG
						(list 'bkd_rArg 'ir_setIsSet 'ir_setIsSet '(ir_pairIsSet ir_n2IsSet ir_setIsSet)
							(list 'Lsyl 'bks_lkEq LOOK4) H1))
					(define BEQ1
						(list 'mEqTrd '(Lsyl anr anl)
							(list 'sylc 'ir_pairEq (list 'Lsyl '(bi1i ir_pairOp) (list 'Lsyl Z4 (bks-an 3)))
								'(La1i mEqId))))
					(define JA
						`(!! iald p
							(!! iald b
								(!! iald s (exp (exp (exp (!! iald o (Lmpd anr (Lmpd ,BEQ1 (Lmpd (Lsyl anr ,(bks-an 2)) (Lsyl ,RARG ,(bks-an 3)))))))))))))
					`(!! interpIndD k y bks_jQCong bks_jQCong bks_jQCong bks_jQCong ,BASE
						(exp
							(!! iald r
								(!! iald q (exp (exp (Lmpd (sylc bks_lk0 anr ,NY) (Lcom12 (!! eex y1 (!! eex u1 (Lcom12 (exp (Lmpd (Lsyl bks_nth0E (Lsyl anl anr)) (Lcom12 (!! eex r1 (Lcom12 (exp (Lmpd (La1i orderedPairExists) (Lcom12 (!! eex q1 (Lcom12 (exp (Lmpd ,IHR (!! eximd e (exp (iand ,AVR ,JA)))))))))))))))))))))))))))))
		(theorem F pub bk_srcJmp ((P class) (x v A t g w s z n set) (bound i y u q o set))
			#"zEmpty z -> zEmpty n -> ir_look g x v -> bk_list A (bk_len A) -> A. i (word_below (bk_len A) i -> E. y E. u (bk_nth A i y /\ ir_look g y u)) -> t = ir_jmp x A -> ir_state z t g w n s -> E. q (bk_argv g A w q /\ A. o (ir_out word_V P s o <-> yJmp o v q))"
			(fresh
				(begin (define (HP X) (list 'Lsyl X 'anl)) (define (H2P X) (list 'Lsyl X '(Lsyl anl anl)))
					(define N (list 'Lsyl 'anr (bks-an 5))) (define LI (list 'Lsyl 'anr (bks-an 3)))
					(define GET
						(list 'Lmpd (HP (list 'Lsyl 'anr (bks-an 2)))
							(list 'sylc 'bks_jQGet
								(list 'sylc 'bks_jInd (HP (list 'Lsyl 'anr (bks-an 4))) (list 'Lsyl 'anl (HP LI)))
								(HP LI)))) (define ZM0 '(Lsyl anr anl))
					(define ARGV
						(list 'iand '(Lsyl anl (Lsyl anl anr))
							(list '!! 'put 'l
								(list 'exp (list '!! 'put 'n9 (list 'exp (list 'iand '(mpbird (Lsyl bkL_dropCong (Lsyl anl anr)) (Lsyl (Lsyl anr (Lsyl anl anr)) (Lsyl anr anr))) (list 'iand (list 'mpbird '(bitrd (Lsyl opCongB anl) (Lsyl opCongP (Lsyl anl anr))) (list 'Lsyl ZM0 '(Lsyl anr anr))) (list 'mpbird '(Lsyl emptyCong anl) (list 'Lsyl (H2P N) '(Lsyl anr anr)))))))))))
					(define NN
						(list 'sylc 'bkd_emptyEq (list 'Lsyl 'anr (bks-an 4)) (list 'Lsyl (H2P N) (bks-an 5))))
					(define MM0
						(list 'sylc 'opUnique
							(list 'mpbid (list 'Lsyl 'opCongB NN) (list 'Lsyl 'anr (bks-an 3)))
							(list 'Lsyl ZM0 (bks-an 5))))
					(define HJ
						(list 'exp
							(list 'exp
								(list 'exp (list 'Lsyl 'eal (list 'Lmpd (list 'mpbid (list 'Lsyl 'sem_stCq MM0) 'anr) (list 'Lmpd '(Lsyl anr anl) (list 'Lmpd (list 'Lsyl 'anr (bks-an 2)) (list 'Lsyl 'bks_jAGet (list 'Lsyl '(Lsyl anr anr) (bks-an 5)))))))))))
					(define MAIN
						(list 'Lmpd (H2P 'anr)
							(list 'Lmpd (H2P '(Lsyl anr anl))
								(list 'Lmpd (H2P (bks-an 6)) (list 'bkd_rJmp 'ir_setIsSet 'ir_setIsSet HJ)))))
					`(exp
						(exp
							(exp
								(exp (exp (exp (Lmpd (La1i orderedPairExists) (Lcom12 (!! eex m0 (Lcom12 (exp (Lmpd ,GET (!! eximd q (exp (iand ,ARGV (!! iald o ,MAIN)))))))))))))))))))))
