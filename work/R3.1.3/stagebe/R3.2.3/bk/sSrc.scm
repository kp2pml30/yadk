# Transpiled once from R3.1.3/stagebe/R3.2.3/bk/sSrc.mm1 at 53d8059; this is the source
(define-library (R3.1.3 stagebe R3.2.3 bk sSrc)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 stagebe R3.2.3 bk defs) F) R3.1.3/stagebe/R3.2.3/bk/defs:)
		(prefix (only (R3.1.3 yair irCat) F) R3.1.3/yair/irCat:))
	(export F bkd-pth bkd-mp3 bkd-mp2 bks-an bks-ar bks-W2)
	(begin
		(define F (unit "R3.1.3/stagebe/R3.2.3/bk/sSrc"))
		(import-unit F R3.1.3/stagebe/R3.2.3/bk/defs:F)
		(import-unit F R3.1.3/yair/irCat:F)
		# Lists
		(theorem F bkS_LtlAt ((a b set) (bound w set)) #"iterEdge a b bk_tl <-> E. w zOp w b a"
			(fresh '(!! relationAt u v @ exp @ !! exeqd w @ bitrd (Lsyl fOpR anr) (Lsyl opOut anl))))
		(theorem F bkS_LtlI ((a b w set)) #"zOp w b a -> iterEdge a b bk_tl"
			(fresh '(sylibr bkS_LtlAt (!! put x (bi2d fOpL)))))
		(theorem F bkS_LtlFun () #"rightUnique bk_tl"
			(fresh
				'(!! ax_gen x @ !! ax_gen u @ !! ax_gen v @ Lsyl
					(!! eex w @ syl5 (bi1i bkS_LtlAt) @ Lcom12 @ !! eex w2 @ Lcom12 @ syl6 anr opInject)
					(bi1i bkS_LtlAt))))
		(def F local bkS_LfinC ((dummy a b set)) class #"relationClass a b (finiteNat a)")
		(theorem F bkS_LfinAt ((n v set)) #"iterEdge n v bkS_LfinC <-> finiteNat n"
			(fresh '(!! relationAt a b @ exp @ Lsyl bFin anl)))
		(theorem F bkS_LfinStable ((z set) (R class)) #"foldStable z R bkS_LfinC"
			(fresh
				'(iani (!! ax_gen e (Lsyl (bi2i bkS_LfinAt) finiteZero))
					(!! ax_gen n @ !! ax_gen m @ !! ax_gen v @ !! ax_gen w @ exp @ a1d @ Lsyl
						(bi2i bkS_LfinAt) @ sylc finiteStep (Lsyl (bi1i bkS_LfinAt) anl) anr))))
		(theorem F bkS_LfoldFin ((z set) (R class) (n v set)) #"foldVal z R n v -> finiteNat n"
			'(Lsyl (bi1i bkS_LfinAt) (foldInduction bkS_LfinStable)))
		(theorem F bkS_LfunB ((bound a b c set) (z set) (R class))
			#"rightUnique R -> foldVal z R a b -> foldVal z R a c -> b =s c"
			'(exp @ exp @ Lmpd anr @ Lmpd anlr @ Lmpd (Lsyl bkS_LfoldFin anlr) @ Lsyl foldFunction anll))
		(theorem F bkS_Lcp ((t set) (bound x set)) #"E. x x =s t"
			'(!! put1 x Lid))
		(theorem F bkS_LfunW ((bound a b c set) (z set) (R class) (n u v set))
			#"a =s n -> b =s u -> c =s v -> rightUnique R -> foldVal z R n u -> foldVal z R n v -> u =s v"
			'(exp @ exp @ mpbid
				(imeqd biidd @ imeqd (bitrd (Lsyl foldL anll) (Lsyl foldR anlr)) @ imeqd
					(bitrd (Lsyl foldL anll) (Lsyl foldR anr)) (eqeqd anlr anr)) (La1i bkS_LfunB)))
		(theorem F bkS_LfunR ((z set) (R class) (n u v set))
			#"rightUnique R -> foldVal z R n u -> foldVal z R n v -> u =s v"
			(fresh
				'(!! opsUse a (La1i bkS_Lcp) @ !! opsUse b (La1i bkS_Lcp) @ !! opsUse c (La1i bkS_Lcp) @ Lmpd
					an3l @ Lmpd anr @ Lmpd anlr @ Lsyl bkS_LfunW anllr)))
		(theorem F bkS_LtlFunR ((z n u v set)) #"foldVal z bk_tl n u -> foldVal z bk_tl n v -> u =s v"
			'(ax_mp bkS_LtlFun bkS_LfunR))
		(theorem F bkS_LfoldBase ((a b set) (R class) (n v set))
			#"a =s b -> (foldVal a R n v <-> foldVal b R n v)"
			(fresh
				'(!! exeqd C @ aneq2d @ !! aleqd I @ imeq1d @ aneq1d @ !! aleqd e @ imeq2d @ imeqd cellR cellR)))
		(theorem F bkS_LdropI ((L J class) (z j l set))
			#"z = L -> j = J -> foldVal z bk_tl j l -> bk_drop L J l"
			(fresh
				'(exp @ exp @ !! put z2 @ exp @ !! put j2 @ exp @ iand
					(iand (mEqTrd (Lsyl (bi2i mSetEq) anrl) (Lsyl anll (Lsyl anr anr)))
						(mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl anlr (Lsyl anr anr))))
					(mpbird (Lsyl foldL anl) (mpbird (Lsyl bkS_LfoldBase anrl) (Lsyl anr (Lsyl anr anr)))))))
		(theorem F bkS_LdropE ((L J class) (z j l set))
			#"z = L -> j = J -> bk_drop L J l -> foldVal z bk_tl j l"
			(fresh
				'(exp @ Lcom12 @ !! eex z2 @ !! eex j2 @ Lcom12 @ exp @ mpbid
					(Lsyl foldL (opsSame (Lsyl anlr anr) anlr (La1i mEqId)))
					(mpbid (Lsyl bkS_LfoldBase (opsSame (Lsyl anll anr) anll (La1i mEqId))) (Lsyl anr anr)))))
		(theorem F bkS_LdropCong ((L J class) (a b set)) #"a =s b -> (bk_drop L J a <-> bk_drop L J b)"
			(fresh '(!! exeqd z @ !! exeqd j @ aneq2d foldR)))
		(theorem F bkS_LmzCz () #"mz = cz"
			(fresh '(ax_mp emptySet (!! eex e (sylc ir_eqtr3 mZeroBridge (bi1i ir_emptyCz))))))
		(theorem F bkS_dropZero ((L class) (l set)) #"bk_drop L mz l <-> l = L"
			(fresh
				'(ibii
					(!! eex z @ !! eex j @ mEqTrd
						(Lsyl (bi2i mSetEq) @ sylc bkS_LtlFunR anr
							(Lsyl foldZero @ Lsyl (bi2i ir_emptyCz) @ mEqTrd anlr (La1i bkS_LmzCz))) anll)
					(!! opsUse e (La1i emptySet) @ Lmpd (Lsyl foldZero anr) @ Lmpd (Lsyl mZeroBridge anr) @
						Lsyl bkS_LdropI anl))))
		(theorem F bkS_LdropCongJ ((L J K class) (l set)) #"J = K -> (bk_drop L J l <-> bk_drop L K l)"
			(fresh '(!! exeqd z @ !! exeqd j @ aneq1d @ aneq2d ir_eqeq2)))
		(theorem F bkS_LdropBase ((L J class) (l set) (bound z set)) #"bk_drop L J l -> E. z z = L"
			(fresh '(!! eex z2 @ !! eex j @ !! put z @ exp @ mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl anll anr))))
		(theorem F bkS_LsuccW ((bound a b c d set) (z set) (R class) (n m v w set))
			#"a =s n -> b =s m -> c =s v -> d =s w -> foldVal z R n v -> zSucc n m -> iterEdge v w R -> foldVal z R m w"
			'(exp @ exp @ exp @ mpbid
				(imeqd (bitrd (Lsyl foldL an3l) (Lsyl foldR anlr)) @ imeqd
					(bitrd (Lsyl succEqL an3l) (Lsyl succEqR anllr)) @ imeqd
					(bitrd (Lsyl edgeL anlr) (Lsyl edgeR anr)) (bitrd (Lsyl foldL anllr) (Lsyl foldR anr)))
				(La1i foldSucc)))
		(theorem F bkS_LfoldSuccR ((z set) (R class) (n m v w set))
			#"foldVal z R n v -> zSucc n m -> iterEdge v w R -> foldVal z R m w"
			(fresh
				'(!! opsUse a (La1i bkS_Lcp) @ !! opsUse b (La1i bkS_Lcp) @ !! opsUse c (La1i bkS_Lcp) @ !!
					opsUse d (La1i bkS_Lcp) @ Lmpd an4l @ Lmpd anr @ Lmpd anlr @ Lmpd anllr @ Lsyl bkS_LsuccW
					an3lr)))
		(theorem F bkS_LsuccEW ((bound a b c v set) (z set) (R class) (n m w set))
			#"a =s n -> b =s m -> c =s w -> zSucc n m -> foldVal z R m w -> E. v (foldVal z R n v /\ iterEdge v w R)"
			'(exp @ exp @ mpbid
				(imeqd (bitrd (Lsyl succEqL anll) (Lsyl succEqR anlr)) @ imeqd
					(bitrd (Lsyl foldL anlr) (Lsyl foldR anr)) @ !! exeqd v @ aneqd (Lsyl foldL anll)
					(Lsyl edgeR anr)) (La1i (bi1d foldSuccEq))))
		(theorem F bkS_LfoldSuccE ((z set) (R class) (n m w set) (bound v set))
			#"zSucc n m -> foldVal z R m w -> E. v (foldVal z R n v /\ iterEdge v w R)"
			(fresh
				'(!! opsUse a (La1i bkS_Lcp) @ !! opsUse b (La1i bkS_Lcp) @ !! opsUse c (La1i bkS_Lcp) @ Lmpd
					an3l @ Lmpd anr @ Lmpd anlr @ Lsyl bkS_LsuccEW anllr)))
		(theorem F bkS_LdropSuccS ((L class) (n s l set) (bound m x set))
			#"zSucc n s -> (bk_drop L s l <-> E. m (bk_drop L n m /\ E. x zOp x l m))"
			(fresh
				(begin (define FOLD '(mpbid (Lsyl foldL (Lsyl (bi1i mSetEq) (Lsyl anlr anr))) (Lsyl anr anr)))
					(define DROP
						'(Lmpd (Lsyl anl anr) (Lmpd (La1i mEqId) (Lsyl bkS_LdropI (Lsyl anll (Lsyl anr anl))))))
					(define FOLDn '(Lmpd (Lsyl anl (Lsyl anr anl)) (Lmpd (La1i mEqId) (Lsyl bkS_LdropE anr))))
					(define FOLDs
						`(Lmpd (Lsyl (bi2i bkS_LtlAt) (Lsyl anr (Lsyl anr anl)))
							(Lmpd (Lsyl anl anl) (Lsyl bkS_LfoldSuccR ,FOLDn))))
					`(ibid
						(Lcom12
							(!! eex z
								(!! eex j (Lcom12 (exp (Lmpd (sylc bkS_LfoldSuccE anl ,FOLD) (!! eximd m (exp (iand ,DROP (Lsyl (bi1i bkS_LtlAt) (Lsyl anr anr)))))))))))
						(Lcom12
							(!! eex m
								(Lcom12 (exp (!! opsUse z (Lsyl bkS_LdropBase (Lsyl anl anr)) (Lmpd ,FOLDs (Lmpd (La1i mEqId) (Lsyl bkS_LdropI anr))))))))))))
		(theorem F bkS_dropSucc ((L N class) (l set) (bound m x set))
			#"pNat N -> (bk_drop L (ms N) l <-> E. m (bk_drop L N m /\ E. x zOp x l m))"
			(fresh
				'(!! eex n @ !! opsUse s (La1i successorExists) @ bitrd
					(Lsyl bkS_LdropCongJ @ Lsyl ir_eqcom @ mEqTrd (Lsyl mSuccBridge anr)
						(mSuccEqd (Lsyl anr anl)))
					(bitrd (Lsyl bkS_LdropSuccS anr)
						(!! exeqd m @ aneq1d @ Lsyl bkS_LdropCongJ (Lsyl anr anl))))))
		(theorem F bkS_dropFun ((L N class) (l m set)) #"bk_drop L N l -> bk_drop L N m -> l = m"
			(fresh
				'(!! eex z @ !! eex j @ exp @ Lsyl (bi2i mSetEq) @ sylc bkS_LtlFunR (Lsyl anr anl)
					(Lmpd anr @ Lmpd (Lsyl anlr anl) @ Lsyl bkS_LdropE (Lsyl anll anl)))))
		(theorem F bkS_LnthI ((L J X class) (l r x set))
			#"bk_drop L J l -> x = X -> zOp x r l -> bk_nth L J X"
			(fresh
				(begin (define P3 '(Lsyl anr (Lsyl anr anr)))
					`(exp
						(exp
							(!! put l2
								(exp (!! put r2 (exp (!! put x2 (exp (iand (iand (mpbird (Lsyl bkS_LdropCong (Lsyl anl (Lsyl anr anr))) (Lsyl anll ,P3)) (mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl anlr ,P3))) (mpbird (Lsyl opCongA anl) (mpbird (Lsyl opCongB anrl) (mpbird (Lsyl opCongP (Lsyl anl (Lsyl anr anr))) (Lsyl anr ,P3))))))))))))))))
		(theorem F bkS_nthFun ((L N X Y class)) #"bk_nth L N X -> bk_nth L N Y -> X = Y"
			(fresh
				(begin (define ll2 '(Lsyl (bi1i mSetEq) (sylc bkS_dropFun (Lsyl anll anl) (Lsyl anll anr))))
					(define xx2
						`(Lsyl anl (sylc opInject (Lsyl anr anl) (mpbird (Lsyl opCongP ,ll2) (Lsyl anr anr)))))
					`(!! eex l
						(!! eex r
							(!! eex x
								(Lcom12 (!! eex l2 (!! eex r2 (!! eex x2 (Lcom12 (exp (mEqTrd (Lsyl ir_eqcom (Lsyl anlr anl)) (mEqTrd (Lsyl (bi2i mSetEq) ,xx2) (Lsyl anlr anr)))))))))))))))
		(theorem F bkS_nthZero ((x r l set)) #"zOp x r l -> bk_nth l mz x"
			'(ax_mp mEqId (ax_mp (mpbir bkS_dropZero mEqId) bkS_LnthI)))
		(def F local bkS_LshP ((l r set) (N class) (dummy m set)) wff
			#"A. m (bk_drop l (ms N) m <-> bk_drop r N m)")
		(theorem F bkS_LshCong ((l r set) (N K class)) #"N = K -> (bkS_LshP l r N <-> bkS_LshP l r K)"
			(fresh '(!! aleqd m @ bieqd (Lsyl bkS_LdropCongJ Tsuceq) bkS_LdropCongJ)))
		(theorem F bkS_LshGet ((l r set) (N class) (a set))
			#"bkS_LshP l r N -> (bk_drop l (ms N) a <-> bk_drop r N a)"
			(fresh '(get @ exp @ mpbid (bieqd (Lsyl bkS_LdropCong anl) (Lsyl bkS_LdropCong anl)) anr)))
		(theorem F bkS_Lb1 ((x r l m m2 set) (bound t set))
			#"zOp x r l -> m2 =s l -> E. t zOp t m m2 -> m =s r"
			'(exp @ Lcom12 @ !! eex t @ Lcom12 @ exp @ Lsyl anr @ sylc opInject
				(mpbid (Lsyl opCongP anlr) anr) anll))
		(theorem F bkS_LshInd ((x r l set) (N class)) #"zOp x r l -> pNat N -> bkS_LshP l r N"
			(fresh
				(begin (define M2L '(Lsyl (bi1i mSetEq) (Lsyl (bi1i bkS_dropZero) (Lsyl anl anr))))
					(define B1
						`(Lcom12
							(!! eex m2 (Lcom12 (exp (Lmpd (Lsyl anr anr) (Lmpd ,M2L (Lsyl bkS_Lb1 anl))))))))
					(define B2
						'(exp
							(!! put m2
								(exp (iand (mpbird (Lsyl bkS_LdropCong anl) (La1i (mpbir bkS_dropZero mEqId))) (!! put t (exp (mpbird (Lsyl opCongA anl) (mpbird (Lsyl opCongB (Lsyl anr (Lsyl anr anr))) (mpbird (Lsyl opCongP (Lsyl anl anr)) (Lsyl anl (Lsyl anr anr))))))))))))
					`(!! interpIndD k y bkS_LshCong bkS_LshCong bkS_LshCong bkS_LshCong
						(!! iald m
							(bitrd (La1i (bkS_dropSucc pZeroNat))
								(bitr4d (ibid ,B1 ,B2) (La1i (bitr bkS_dropZero mSetEq)))))
						(exp
							(!! iald m
								(bitr4d (bitrd (Lsyl bkS_dropSucc (Lsyl pSuccNat anlr)) (!! exeqd m2 (aneq1d (Lsyl bkS_LshGet anr)))) (Lsyl bkS_dropSucc anlr))))))))
		(theorem F bkS_nthSucc ((N X class) (x r l set))
			#"pNat N -> zOp x r l -> (bk_nth l (ms N) X <-> bk_nth r N X)"
			(fresh
				'(exp @ !! exeqd a @ !! exeqd b @ !! exeqd c @ aneq1d @ aneq1d @ Lsyl bkS_LshGet
					(sylc bkS_LshInd anr anl))))
		(theorem F bkS_LnthCongJ ((L J K X class)) #"J = K -> (bk_nth L J X <-> bk_nth L K X)"
			(fresh '(!! exeqd l @ !! exeqd r @ !! exeqd x @ aneq1d @ aneq1d bkS_LdropCongJ)))
		(theorem F bkS_LnthCongX ((L J X Y class)) #"X = Y -> (bk_nth L J X <-> bk_nth L J Y)"
			(fresh '(!! exeqd l @ !! exeqd r @ !! exeqd x @ aneq1d @ aneq2d ir_eqeq2)))
		(theorem F bkS_LnthSet ((L J X class) (bound j set)) #"bk_nth L J X -> E. j j = J"
			(fresh
				'(!! eex l @ !! eex r @ !! eex x @ Lsyl
					(!! eex z @ !! eex j2 @ !! put j @ exp @ mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl anlr anr))
					anll)))
		(theorem F bkS_nthAt ((L N class) (x set)) #"bk_nth L N x -> bk_at L N = x"
			(fresh
				(begin (define NY '(mpbid (Lsyl bkS_LnthCongJ (Lsyl anll anr)) (Lsyl anlr anr)))
					(define YX (list 'Lsyl '(bi1i mSetEq) (list 'sylc 'bkS_nthFun NY 'anl)))
					(define JN '(mEqTrd (Lsyl (bi2i mSetEq) (Lsyl anl anr)) (Lsyl anr (Lsyl anr anr))))
					(define NJY
						(list 'mpbird
							(list 'bitrd (list 'Lsyl 'bkS_LnthCongJ JN)
								'(Lsyl bkS_LnthCongX (Lsyl (bi2i mSetEq) anl)))
							'(Lsyl anl (Lsyl anl (Lsyl anr anr)))))
					`(!! iald i
						(bitr4d
							(bitrd (La1i (!! mBeta z (!! exeqd j (!! exeqd y (aneq2d elemEq)))))
								(ibid (Lcom12 (!! eex j (!! eex y (Lcom12 (exp (mpbid (Lsyl memREq ,YX) (Lsyl anr anr))))))) (exp (Lmpd (Lsyl bkS_LnthSet anl) (Lcom12 (!! eex j2 (Lcom12 (exp (!! put j (exp (!! put y (exp (iand (iand ,JN ,NJY) (mpbird (Lsyl memREq anl) (Lsyl anr (Lsyl anl (Lsyl anr anr)))))))))))))))))
							(La1i mMember))))))
		(theorem F bkS_LltSucc ((Y N class)) #"pNat Y -> pNat N -> paLT Y (ms N) -> Y = N \/ paLT Y N"
			'(exp @ exp @ Lmpd (sylc ordSuccBound anll anr)
				(orimd (bi1d (sylc pPeano2 anll anlr)) (bi1d (sylc ordSucc anll anlr)))))
		(theorem F bkS_LzeroLe ((B class)) #"pNat B -> (mz = B \/ paLT mz B)"
			'(syl5 (con3 ir_eqcom) ordNonzero))
		(def F local bkS_Ltr ((A B class)) wff #"(A = B \/ paLT A B) \/ paLT B A")
		(theorem F bkS_LtrCong ((A C B class)) #"A = C -> (bkS_Ltr A B <-> bkS_Ltr C B)"
			'(oreqd (oreqd Teqeq1 word_ltCongL) ordLtCongR))
		(theorem F bkS_Ltri ((A B class)) #"pNat B -> pNat A -> bkS_Ltr A B"
			(fresh
				'(!! interpIndD x y bkS_LtrCong bkS_LtrCong bkS_LtrCong bkS_LtrCong (Lsyl orl bkS_LzeroLe)
					(eord
						(eord (exp @ orrd @ mpbid (Lsyl word_ltCongL anr) (Lsyl ordLtSuccSelf anlr))
							(exp @ Lsyl orl @ sylc ordSuccBound anlr anr))
						(exp @ orrd @ Lmpd (Lsyl ordLtSuccSelf anlr) @ Lmpd anr @ Lsyl ordTrans anll)))))
		(def F local bkS_LpreP ((L Y N class) (dummy l r u x set)) wff
			#"A. l (bk_drop L N l -> paLT Y N -> E. u (bk_drop L Y u /\ E. x E. r zOp x r u))")
		(theorem F bkS_LprePCong ((L Y N K class)) #"N = K -> (bkS_LpreP L Y N <-> bkS_LpreP L Y K)"
			(fresh '(!! aleqd l @ imeqd bkS_LdropCongJ (imeq1d ordLtCongR))))
		(theorem F bkS_LpairRenU ((l m u set) (bound t x r set))
			#"u =s m -> E. t zOp t l m -> E. x E. r zOp x r u"
			'(Lcom12 @ !! eex t @ Lcom12 @ exp @ Lsyl ir_consRen (mpbird (Lsyl opCongP anl) anr)))
		(theorem F bkS_LpreW ((L Y class) (l m set) (bound u x r t set))
			#"bk_drop L Y m -> E. t zOp t l m -> E. u (bk_drop L Y u /\ E. x E. r zOp x r u)"
			'(exp @ !! put u @ exp @ iand (mpbird (Lsyl bkS_LdropCong anl) (Lsyl anl anr))
				(sylc bkS_LpairRenU anl (Lsyl anr anr))))
		(theorem F bkS_LpreInd ((L Y N class)) #"pNat Y -> pNat N -> bkS_LpreP L Y N"
			(fresh
				(begin (define A0 '(Lsyl anl (Lsyl anl (Lsyl anl anl))))
					(define A1 '(Lsyl anr (Lsyl anl (Lsyl anl anl)))) (define A2 '(Lsyl anr (Lsyl anl anl)))
					(define CASES (list 'Lmpd 'anr (list 'sylc 'bkS_LltSucc A0 A1)))
					(define EXM (list 'mpbid (list 'Lsyl 'bkS_dropSucc A1) '(Lsyl anr anl)))
					(define INST '(get (exp (mpbid (imeq1d (Lsyl bkS_LdropCong anl)) anr))))
					(define C1
						'(exp (Lsyl (mpbird (Lsyl bkS_LdropCongJ anr) (Lsyl anl (Lsyl anr anl))) bkS_LpreW)))
					(define C1b
						'(exp
							(Lmpd (Lsyl anr (Lsyl anr anl))
								(Lsyl bkS_LpreW (mpbird (Lsyl bkS_LdropCongJ anr) (Lsyl anl (Lsyl anr anl)))))))
					(define C2
						(list 'exp
							(list 'Lmpd 'anr
								(list 'Lmpd '(Lsyl anl (Lsyl anr anl)) (list 'Lsyl INST (list 'Lsyl A2 '(Lsyl anl anl)))))))
					(list '!! 'interpIndD 'k 'y 'bkS_LprePCong 'bkS_LprePCong 'bkS_LprePCong 'bkS_LprePCong
						'(!! iald l (exp (exp (sylc absurd (Lsyl ordZeroLeast anll) anr))))
						(list 'exp
							(list '!! 'iald 'l2
								(list 'exp (list 'exp (list 'Lmpd EXM (list 'Lcom12 (list '!! 'eex 'm (list 'Lcom12 (list 'exp (list 'Lmpd (list 'Lsyl CASES 'anl) (list 'eord C1b C2)))))))))))))))
		(theorem F bkS_Lpre ((L Y N class) (l set) (bound u x r set))
			#"pNat Y -> pNat N -> bk_drop L N l -> paLT Y N -> E. u (bk_drop L Y u /\ E. x E. r zOp x r u)"
			(fresh
				'(exp @ Lsyl (get @ exp @ mpbid (imeq1d (Lsyl bkS_LdropCong anl)) anr)
					(sylc bkS_LpreInd anl anr))))
		(theorem F bkS_LexPairNE ((u set) (bound x r set)) #"E. x E. r zOp x r u -> ~ zEmpty u"
			'(!! eex x @ !! eex r opNonEmpty))
		(theorem F bkS_LpreNo ((L Y N class) (l0 l1 set))
			#"pNat Y -> pNat N -> bk_drop L N l0 -> paLT Y N -> bk_drop L Y l1 -> ~ zEmpty l1"
			(fresh
				'(exp @ exp @ exp @ Lmpd (Lmpd anr @ Lmpd anlr @ sylc bkS_Lpre an3l anllr) @ Lcom12 @ !! eex u
					@ Lcom12 @ exp @ exp @ mpbid
					(noteqd @ Lsyl emptyCong @ Lsyl (bi1i mSetEq) @ sylc bkS_dropFun (Lsyl anl (Lsyl anr anl))
						anr) (Lsyl bkS_LexPairNE (Lsyl anr (Lsyl anr anl))))))
		(theorem F bkS_LlenAt ((L class) (y set) (bound n l set))
			#"finiteNat y -> (pEl y (pAb n (E. l (bk_drop L n l /\ zEmpty l))) <-> E. l (bk_drop L y l /\ zEmpty l))"
			'(syl5bb
				(bitr bElCv
					(!! mBeta n @ aneqd bFin (!! exeqd l @ aneq1d (Lsyl bkS_LdropCongJ (bi2i mSetEq))))) bian1))
		(theorem F bkS_listLen ((L N class)) #"bk_list L N -> bk_len L = N"
			(fresh
				(begin (define pN '(Lsyl anl (Lsyl anl (Lsyl anl anl))))
					(define py '(Lsyl bNatCv (Lsyl anr (Lsyl anl anl))))
					(define C1
						(list 'exp
							(list 'sylc 'absurd
								(list 'Lmpd '(Lsyl anl (Lsyl anr (Lsyl anl anl))) (list 'Lmpd 'anr (list 'Lmpd '(Lsyl anl (Lsyl anr anl)) (list 'sylc 'bkS_LpreNo (list 'Lsyl py 'anl) (list 'Lsyl pN 'anl)))))
								'(Lsyl anr (Lsyl anr (Lsyl anl anl))))))
					(define C2
						(list 'exp
							(list 'sylc 'absurd
								(list 'Lmpd '(Lsyl anl (Lsyl anr anl)) (list 'Lmpd 'anr (list 'Lmpd '(Lsyl anl (Lsyl anr (Lsyl anl anl))) (list 'sylc 'bkS_LpreNo (list 'Lsyl pN 'anl) (list 'Lsyl py 'anl)))))
								'(Lsyl anr (Lsyl anr anl)))))
					(define FWD
						(list 'Lcom12
							(list '!! 'eex 'l1
								(list 'Lcom12 (list 'exp (list 'Lmpd '(Lsyl anr (Lsyl anl anl)) (list 'Lcom12 (list '!! 'eex 'l0 (list 'Lcom12 (list 'exp (list 'Lmpd (list 'sylc 'bkS_Ltri pN py) (list 'eord (list 'eord 'idd C1) C2))))))))))))
					(define BWD
						'(exp (mpbird (exeqd (aneq1d (Lsyl bkS_LdropCongJ anr))) (Lsyl anr (Lsyl anl anl)))))
					(list 'sylc '(!! pTheid x) 'anl
						(list '!! 'iald 'y
							(list 'exp
								(list 'bitrd '(Lsyl bkS_LlenAt anr) (list 'bitrd (list 'ibid FWD BWD) '(bicomd (Lsyl bSingleAt anr))))))))))
		(theorem F bkS_LnthEx ((L J class) (bound u x r set))
			#"E. u (bk_drop L J u /\ E. x E. r zOp x r u) -> E. x bk_nth L J x"
			'(!! eex u (imp (!! eximd x (Lcom12 (!! eex r (Lcom12 (mpi mEqId bkS_LnthI))))))))
		(theorem F bkS_listNth ((bound x set) (L N I class))
			#"bk_list L N -> pNat I -> paLT I N -> E. x bk_nth L I x"
			(fresh
				'(exp @ exp @ Lmpd (Lsyl anr anll) @ Lcom12 @ !! eex l0 @ Lcom12 @ exp @ Lsyl bkS_LnthEx @
					Lmpd (Lsyl anr anl) @ Lmpd (Lsyl anl anr) @ sylc bkS_Lpre (Lsyl anlr anl)
					(Lsyl anl (Lsyl anll anl)))))
		# De Bruijn numerals
		(theorem F bkS_NirsAt ((a b set)) #"iterEdge a b bk_irs <-> b = ir_s a"
			(fresh
				'(!! relationAt u v @ exp @ bitrd (Lsyl ir_eqeq1 (Lsyl (bi2i mSetEq) anr))
					(Lsyl ir_eqeq2 (sylc ir_pairEq (La1i mEqId) (Lsyl (bi2i mSetEq) anl))))))
		(theorem F bkS_NirsFun () #"rightUnique bk_irs"
			(fresh
				'(!! ax_gen x @ !! ax_gen u @ !! ax_gen v @ exp @ Lsyl (bi1i mSetEq) @ sylc ir_eqtr4
					(Lsyl (bi1i bkS_NirsAt) anl) (Lsyl (bi1i bkS_NirsAt) anr))))
		(theorem F bkS_NirsTotal () #"totalEdge bk_irs"
			(fresh '(!! ax_gen v @ eximi (bi2i bkS_NirsAt) (ir_sIsSet ir_setIsSet))))
		(theorem F bkS_snumVal ((N class) (z n v set))
			#"z = cz -> n = N -> foldVal z bk_irs n v -> bk_num N = v"
			(fresh
				(begin (define ZZ '(opsSame (Lsyl anll anr) (Lsyl anll anl) (La1i mEqId)))
					(define NN '(opsSame (Lsyl anlr anr) (Lsyl anlr anl) (La1i mEqId)))
					(define VV
						`(sylc (bkS_LfunR bkS_NirsFun)
							(mpbid (Lsyl foldL ,NN) (mpbid (Lsyl bkS_LfoldBase ,ZZ) (Lsyl anl (Lsyl anr anr))))
							(Lsyl anr anl))) (define D '(Lsyl anr (Lsyl anr anr)))
					`(exp
						(exp
							(!! iald i
								(bitr4d (bitrd (La1i (!! mBeta y (!! exeqd z2 (!! exeqd n2 (!! exeqd v2 (aneq2d (aneq2d elemEq))))))) (ibid (Lcom12 (!! eex z2 (!! eex n2 (!! eex v2 (Lcom12 (exp (mpbid (Lsyl memREq ,VV) (Lsyl anr (Lsyl anr anr))))))))) (exp (!! put z2 (exp (!! put n2 (exp (!! put v2 (exp (iand (iand (mEqTrd (Lsyl (bi2i mSetEq) (Lsyl anl (Lsyl anr anr))) (Lsyl anll (Lsyl anl ,D))) (mEqTrd (Lsyl (bi2i mSetEq) (Lsyl anl anr)) (Lsyl anlr (Lsyl anl ,D)))) (iand (mpbird (Lsyl bkS_LfoldBase (Lsyl anl (Lsyl anr anr))) (mpbird (Lsyl foldL (Lsyl anl anr)) (mpbird (Lsyl foldR anl) (Lsyl anr (Lsyl anl ,D))))) (mpbird (Lsyl memREq anl) (Lsyl anr ,D))))))))))))) (La1i mMember))))))))
		(theorem F bkS_Nex ((N class) (bound z n v set))
			#"pNat N -> E. z E. n E. v ((z = cz /\ n = N) /\ foldVal z bk_irs n v)"
			(fresh
				(begin (define C '(Lsyl anr (Lsyl anr anr)))
					`(!! eex n0
						(!! opsUse z0 (La1i emptySet)
							(Lmpd (Lsyl (ax_mp bkS_NirsTotal foldTotal) (Lsyl anl anl))
								(Lcom12 (!! eex v0 (Lcom12 (exp (!! put z (exp (!! put n (exp (!! put v (exp (iand (iand (mEqTrd (Lsyl (bi2i mSetEq) (Lsyl anl (Lsyl anr anr))) (Lsyl (bi1i ir_emptyCz) (Lsyl anr (Lsyl anl ,C)))) (mEqTrd (Lsyl (bi2i mSetEq) (Lsyl anl anr)) (Lsyl anr (Lsyl anl (Lsyl anl ,C))))) (mpbird (Lsyl bkS_LfoldBase (Lsyl anl (Lsyl anr anr))) (mpbird (Lsyl foldL (Lsyl anl anr)) (mpbird (Lsyl foldR anl) (Lsyl anr ,C)))))))))))))))))))))
		(theorem F bkS_NvalE ((N class) (z n v set))
			#"(z = cz /\ n = N) /\ foldVal z bk_irs n v -> bk_num N = v"
			'(Lmpd anr @ Lmpd anlr @ Lsyl bkS_snumVal anll))
		(theorem F bkS_numZero () #"bk_num mz = cz"
			(fresh
				'(ax_mp emptySet @ !! eex e @ ax_mp emptySet @ !! eex e2 @ Lcom12 @ exp @ sylc ir_eqtr
					(Lmpd (Lsyl foldZero anr) @ Lmpd (Lsyl mZeroBridge anr) @ Lsyl bkS_snumVal
						(Lsyl (bi1i ir_emptyCz) anl)) (Lsyl (bi1i ir_emptyCz) anl))))
		(theorem F bkS_numSucc ((N class)) #"pNat N -> bk_num (ms N) = ir_s (bk_num N)"
			(fresh
				(begin (define Q '(Lsyl anl anl))
					(define BW
						(list 'Lmpd
							(list 'Lmpd '(Lsyl (bi2i bkS_NirsAt) anr)
								(list 'Lmpd '(Lsyl anr anl) (list 'Lsyl 'bkS_LfoldSuccR (list 'Lsyl 'anr Q))))
							(list 'Lmpd
								'(mEqTrd (Lsyl mSuccBridge (Lsyl anr anl)) (mSuccEqd (Lsyl anlr (Lsyl anl anl))))
								(list 'Lsyl 'bkS_snumVal (list 'Lsyl 'anll Q)))))
					(define BV (list 'Lsyl 'bkS_NvalE Q))
					(list 'Lsyl
						(list '!! 'eex 'z
							(list '!! 'eex 'n
								(list '!! 'eex 'v (list '!! 'opsUse 's '(La1i successorExists) (list '!! 'opsUse 'w '(La1i (ir_sIsSet ir_setIsSet)) (list 'mEqTrd BW (list 'mEqTrd 'anr (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'Lsyl 'ir_eqcom BV)))))))))
						'bkS_Nex))))
		(theorem F bkS_numSet ((N class)) #"pNat N -> ir_isSet (bk_num N)"
			(fresh
				'(Lsyl
					(!! eex z @ !! eex n @ !! eex v @ !! put a @ exp @ mEqTrd (Lsyl (bi2i mSetEq) anl)
						(Lsyl ir_eqcom (Lsyl bkS_NvalE anr))) bkS_Nex)))
		(theorem F bkS_NnumCong ((M K class)) #"M = K -> bk_num M = bk_num K"
			(fresh '(!! mAbsCond y @ !! exeqd z @ !! exeqd n @ !! exeqd v @ aneq1d @ aneq2d ir_eqeq2)))
		(def F local bkS_NinjP ((M class) (dummy n set)) wff #"A. n (pNat n -> bk_num M = bk_num n -> M = n)")
		(theorem F bkS_NinjPCong ((M K class)) #"M = K -> (bkS_NinjP M <-> bkS_NinjP K)"
			(fresh '(!! aleqd n @ imeq2d @ imeqd (Lsyl Teqeq1 bkS_NnumCong) Teqeq1)))
		(def F local bkS_NcaseQ ((M X class)) wff #"bk_num M = bk_num X -> M = X")
		(theorem F bkS_NcaseQCong ((M X K class)) #"X = K -> (bkS_NcaseQ M X <-> bkS_NcaseQ M K)"
			'(imeqd (Lsyl Teqeq2 bkS_NnumCong) Teqeq2))
		(theorem F bkS_NinjPGet ((Y class) (a set)) #"bkS_NinjP Y -> pNat a -> bk_num Y = bk_num a -> Y = a"
			(fresh
				'(get @ exp @ mpbid
					(imeqd (Lsyl bNatCong (Lsyl (bi2i mSetEq) anl))
						(imeqd (Lsyl Teqeq2 (Lsyl bkS_NnumCong (Lsyl (bi2i mSetEq) anl)))
							(Lsyl Teqeq2 (Lsyl (bi2i mSetEq) anl)))) anr)))
		(theorem F bkS_NinjInd ((M class)) #"pNat M -> bkS_NinjP M"
			(fresh
				(begin
					(define B0
						'(!! interpIndD k2 y2 bkS_NcaseQCong bkS_NcaseQCong bkS_NcaseQCong bkS_NcaseQCong
							(La1i (La1i mEqId))
							(a1d
								(exp (sylc absurd (La1i ir_czNeS) (mEqTrd (La1i (ir_eqcom bkS_numZero)) (mEqTrd anr (Lsyl bkS_numSucc (Lsyl anr anl)))))))))
					(define PY '(Lsyl anr (Lsyl anl (Lsyl anl (Lsyl anl anl))))) (define PY2 '(Lsyl anr anl))
					(define IH '(Lsyl anr (Lsyl anl (Lsyl anl anl))))
					(define SEQ
						(list 'mEqTrd (list 'Lsyl 'ir_eqcom (list 'Lsyl 'bkS_numSucc PY))
							(list 'mEqTrd 'anr (list 'Lsyl 'bkS_numSucc PY2))))
					(define S1
						(list '!! 'interpIndD 'k2 'y2 'bkS_NcaseQCong 'bkS_NcaseQCong 'bkS_NcaseQCong
							'bkS_NcaseQCong
							'(exp
								(sylc absurd (La1i ir_sNeCz) (mEqTrd (Lsyl ir_eqcom (Lsyl bkS_numSucc (Lsyl anlr (Lsyl anl anl)))) (mEqTrd anr (La1i bkS_numZero)))))
							(list 'a1d
								(list 'exp (list 'Lsyl 'Tsuceq (list 'Lmpd (list 'Lmpd SEQ (list 'sylc 'ir_sInj (list 'Lsyl 'bkS_numSet PY) (list 'Lsyl 'bkS_numSet PY2))) (list 'Lmpd PY2 (list 'Lsyl 'bkS_NinjPGet IH))))))))
					(list 'Lmpd 'Lid
						(list '!! 'interpIndD 'k 'y 'bkS_NinjPCong 'bkS_NinjPCong 'bkS_NinjPCong
							'bkS_NinjPCong (list '!! 'iald 'n (list 'exp (list 'Lmpd 'anr B0)))
							(list 'exp (list '!! 'iald 'n (list 'exp (list 'Lmpd 'anr S1)))))))))
		(theorem F bkS_numInj ((M N class)) #"pNat M -> pNat N -> bk_num M = bk_num N -> M = N"
			(fresh
				'(Lsyl
					(Lcom12 @ !! eex n0 @ exp @ exp @ mEqTrd
						(Lmpd (mEqTrd anr (Lsyl bkS_NnumCong (Lsyl ir_eqcom (Lsyl anlr anl)))) @ Lmpd
							(Lsyl bNatCv (Lsyl anll anl)) @ Lsyl bkS_NinjPGet (Lsyl anr anl)) (Lsyl anlr anl))
					bkS_NinjInd)))
		(theorem F bkS_LdropCongL ((L K J class) (l set)) #"L = K -> (bk_drop L J l <-> bk_drop K J l)"
			(fresh '(!! exeqd z @ !! exeqd j @ aneq1d @ aneq1d ir_eqeq2)))
		(theorem F bkS_LnthCongL ((L K J X class)) #"L = K -> (bk_nth L J X <-> bk_nth K J X)"
			(fresh '(!! exeqd l @ !! exeqd r @ !! exeqd x @ aneq1d @ aneq1d bkS_LdropCongL)))
		(def F local bkS_NlkP ((x set) (K class) (dummy g i set)) wff
			#"A. g A. i (i = bk_num K -> (ir_look g i x <-> bk_nth g K x))")
		(theorem F bkS_NlkPCong ((x set) (K K2 class)) #"K = K2 -> (bkS_NlkP x K <-> bkS_NlkP x K2)"
			(fresh '(!! aleqd g @ !! aleqd i @ imeqd (Lsyl ir_eqeq2 bkS_NnumCong) (bieq2d bkS_LnthCongJ))))
		(theorem F bkS_NlkGet ((x set) (K class) (g i set))
			#"bkS_NlkP x K -> i = bk_num K -> (ir_look g i x <-> bk_nth g K x)"
			(fresh
				'(Lsyl
					(get @ exp @ mpbid (Lsyl (imeqd (Lsyl ir_eqeq1 (bi2i mSetEq)) (bieq1d sem_lookCi)) anl)
						anr)
					(get @ exp @ mpbid
						(Lsyl (!! aleqd i0 @ imeq2d @ bieqd sem_lookCg (Lsyl bkS_LnthCongL (bi2i mSetEq))) anl)
						anr))))
		(theorem F bkS_Nlook0 ((g i x set)) #"zEmpty i -> (ir_look g i x <-> bk_nth g mz x)"
			(fresh
				(begin (define XU '(mpbid (sylc ir_lookZero (Lsyl anl anl) anr) (Lsyl anr anl)))
					(define LG '(Lsyl (bi1i mSetEq) (Lsyl (bi1i bkS_dropZero) (Lsyl anll anr))))
					`(ibid
						(exp
							(Lmpd (Lsyl ir_lookNE anr)
								(Lcom12 (!! eex u (!! eex H (Lcom12 (exp (Lsyl bkS_nthZero (mpbird (Lsyl opCongA ,XU) anr)))))))))
						(Lcom12
							(!! eex l
								(!! eex r (!! eex y (Lcom12 (exp (mpbird (sylc ir_lookZero anl (mpbid (Lsyl opCongP ,LG) (Lsyl anr anr))) (Lsyl (bi1i mSetEq) (Lsyl ir_eqcom (Lsyl anlr anr))))))))))))))
		(theorem F bkS_NzLtS ((N class)) #"pNat N -> paLT mz (ms N)"
			'(Lmpd bkS_LzeroLe
				(eord (exp @ mpbird (Lsyl word_ltCongL anr) (Lsyl ordLtSuccSelf anl))
					(exp @ Lmpd (Lsyl ordLtSuccSelf anl) @ Lmpd anr @ Lsyl ordTrans (La1i pZeroNat)))))
		(theorem F bkS_NpairRen2 ((g m set) (bound x r u h set))
			#"m =s g -> E. x E. r zOp x r m -> E. u E. h zOp u h g"
			'(Lcom12 @ !! eex x @ !! eex r @ Lcom12 @ exp @ Lsyl ir_consRen (mpbid (Lsyl opCongP anl) anr)))
		(theorem F bkS_NnthPair ((g set) (N X class) (bound u h set))
			#"pNat N -> bk_nth g (ms N) X -> E. u E. h zOp u h g"
			(fresh
				'(Lcom12 @ !! eex l1 @ !! eex r1 @ !! eex y1 @ Lcom12 @ exp @ Lmpd
					(Lmpd (Lsyl bkS_NzLtS anl) @ Lmpd (Lsyl anll anr) @ sylc bkS_Lpre (La1i pZeroNat)
						(Lsyl pSuccNat anl)) @ Lcom12 @ !! eex u2 @ Lcom12 @ exp @ sylc bkS_NpairRen2
					(Lsyl (bi1i mSetEq) (Lsyl (bi1i bkS_dropZero) (Lsyl anl anr))) (Lsyl anr anr))))
		(theorem F bkS_NlkPair ((x set) (K class) (g i j u h set))
			#"pNat K -> bkS_NlkP x K -> i = ir_s j -> j = bk_num K -> zOp u h g -> (ir_look g i x <-> bk_nth g (ms K) x)"
			(fresh
				'(exp @ exp @ exp @ exp @ bitrd (sylc ir_lookSucc (Lsyl anr (Lsyl anl anl)) anr)
					(bitrd (Lmpd (Lsyl anr anl) (Lsyl bkS_NlkGet (Lsyl anr (Lsyl anl (Lsyl anl anl)))))
						(bicomd (sylc bkS_nthSucc (Lsyl anl (Lsyl anl (Lsyl anl anl))) anr))))))
		(theorem F bkS_NlkStep ((x set) (K class) (g i j set))
			#"pNat K -> bkS_NlkP x K -> i = ir_s j -> j = bk_num K -> (ir_look g i x <-> bk_nth g (ms K) x)"
			(fresh
				(begin (define C '(Lsyl anl anl))
					(define LKP
						(list 'Lmpd 'anr
							(list 'Lmpd (list 'Lsyl 'anr C)
								(list 'Lmpd (list 'Lsyl 'anr (list 'Lsyl 'anl C)) (list 'Lmpd (list 'Lsyl 'anr (list 'Lsyl 'anl (list 'Lsyl 'anl C))) (list 'Lsyl 'bkS_NlkPair (list 'Lsyl 'anl (list 'Lsyl 'anl (list 'Lsyl 'anl C)))))))))
					(list 'exp
						(list 'exp
							(list 'exp
								(list 'ibid (list 'exp (list 'Lmpd '(Lsyl ir_lookNE anr) (list 'Lcom12 (list '!! 'eex 'u (list '!! 'eex 'h (list 'Lcom12 (list 'exp (list 'mpbid LKP '(Lsyl anr anl))))))))) (list 'exp (list 'Lmpd '(sylc bkS_NnthPair (Lsyl anl (Lsyl anl (Lsyl anl anl))) anr) (list 'Lcom12 (list '!! 'eex 'u (list '!! 'eex 'h (list 'Lcom12 (list 'exp (list 'mpbird LKP '(Lsyl anr anl))))))))))))))))
		(theorem F bkS_NlkInd ((x set) (N class)) #"pNat N -> bkS_NlkP x N"
			(fresh
				(begin (define PY '(Lsyl anr (Lsyl anl (Lsyl anl anl))))
					(define I2SJ
						`(mEqTrd (Lsyl anr anl)
							(mEqTrd (Lsyl bkS_numSucc ,PY) (sylc ir_pairEq (La1i mEqId) (Lsyl ir_eqcom anr)))))
					`(Lmpd Lid
						(!! interpIndD k y bkS_NlkPCong bkS_NlkPCong bkS_NlkPCong bkS_NlkPCong
							(!! iald g
								(!! iald i (exp (Lsyl bkS_Nlook0 (Lsyl (bi2i ir_emptyCz) (mEqTrd anr (La1i bkS_numZero)))))))
							(exp
								(!! iald g2 (!! iald i2 (exp (!! opsUse j (Lsyl bkS_numSet (Lsyl anr (Lsyl anl anl))) (Lmpd anr (Lmpd ,I2SJ (Lmpd (Lsyl anr (Lsyl anl anl)) (Lsyl bkS_NlkStep ,PY))))))))))))))
		(theorem F bkS_lookNth ((N class) (g i x set))
			#"pNat N -> i = bk_num N -> (ir_look g i x <-> bk_nth g N x)"
			(fresh '(exp @ Lmpd anr @ Lsyl bkS_NlkGet @ Lsyl bkS_NlkInd anl)))
		# Word types in the R1.1.1 model
		(theorem F bkS_valW64 ((P class) (t x set))
			#"t = ir_tWord ir_w64 -> (ir_val word_V P t x <-> word_below word_mod64 x)"
			'(syl6bb word_W64 ir_valW64))
		(theorem F bkS_valW1 ((P class) (t x set))
			#"t = ir_tWord ir_w1 -> (ir_val word_V P t x <-> word_below word_mod1 x)"
			'(syl6bb word_W1 ir_valW1))
		# Evaluation steps of the value machine, after R2.3.2b's `sumDen.mm1`
		(theorem F bkS_duse ((bound f set) (G Z wff) (F class) (hF #"ir_isSet F") (h #"G -> f = F -> Z"))
			#"G -> Z"
			'(ax_mp hF (!! eex f (Lcom12 h))))
		(theorem F bkS_dpull1 ((bound y d set) (Q (wff y d)) (O (wff d)))
			#"E. y E. d (Q /\ O) -> E. d (E. y Q /\ O)"
			'(Lsyl (eximi @ iand (eximi anl) (!! eex y anr)) excom))
		(theorem F bkS_ddet4
			((bound y c m n d set) (X R wff) (A (wff y c m n)) (S (wff y c m n d)) (O (wff d))
				(h #"X /\ A -> S -> (O <-> R)") (hx #"X -> E. y E. c E. m E. n (A /\ E. d S)"))
			#"X -> (E. d (E. y E. c E. m E. n (A /\ S) /\ O) <-> R)"
			'(ibid
				(Lcom12 @ !! eex d @ imp @ !! eex y @ !! eex c @ !! eex m @ !! eex n @ exp @ exp @ mpbid
					(sylc h (iand anr (Lsyl anl anll)) (Lsyl anr anll)) anlr)
				(exp @ Lsyl
					(Lsyl bkS_dpull1 @ Lsyl (eximi bkS_dpull1) @ Lsyl (eximi @ eximi bkS_dpull1)
						(eximi @ eximi @ eximi bkS_dpull1)) @ Lmpd (Lsyl hx anl) @ !! eximd y @ !! eximd c @
					!! eximd m @ !! eximd n @ exp @ Lmpd anrr
					(Lsyl
						(!! eximd d @ exp @ iand (iand (Lsyl anr anl) anr)
							(mpbird (sylc h (iand (Lsyl anll anl) (Lsyl anr anl)) anr) (Lsyl anlr anl)))
						(iand anl anrl)))))
		(theorem F bkS_ddet3
			((bound y c m d set) (X R wff) (A (wff y c m)) (S (wff y c m d)) (O (wff d))
				(h #"X /\ A -> S -> (O <-> R)") (hx #"X -> E. y E. c E. m (A /\ E. d S)"))
			#"X -> (E. d (E. y E. c E. m (A /\ S) /\ O) <-> R)"
			'(ibid
				(Lcom12 @ !! eex d @ imp @ !! eex y @ !! eex c @ !! eex m @ exp @ exp @ mpbid
					(sylc h (iand anr (Lsyl anl anll)) (Lsyl anr anll)) anlr)
				(exp @ Lsyl (Lsyl bkS_dpull1 @ Lsyl (eximi bkS_dpull1) (eximi @ eximi bkS_dpull1)) @ Lmpd
					(Lsyl hx anl) @ !! eximd y @ !! eximd c @ !! eximd m @ exp @ Lmpd anrr
					(Lsyl
						(!! eximd d @ exp @ iand (iand (Lsyl anr anl) anr)
							(mpbird (sylc h (iand (Lsyl anll anl) (Lsyl anr anl)) anr) (Lsyl anlr anl)))
						(iand anl anrl)))))
		(theorem F bkS_dkpull ((bound x d set) (Gs wff) (Rs (wff x)) (T (wff x d)) (O (wff d)))
			#"E. d ((Gs /\ E. x (Rs /\ T)) /\ O) <-> Gs /\ E. x (Rs /\ E. d (T /\ O))"
			'(ibii
				(iand (!! eex d @ Lsyl anl anl)
					(Lsyl (eximi @ iand (!! eex d @ Lsyl anl anl) (eximi @ iand (Lsyl anr anl) anr))
						(Lsyl excom (eximi @ Lsyl (Lsyl exanal (anim2 ial)) (iand (Lsyl anr anl) anr)))))
				(Lsyl (eximi @ iand (iand anl (Lsyl (eximi @ iand anl anrl) anr)) (Lsyl (!! eex x anrr) anr))
					(Lsyl (Lsyl alanex (anim1 ial)) (anim2 (Lsyl excom (eximi @ Lsyl alanex (anim1 ial))))))))
		(theorem F bkS_dopEq ((f a k set) (F A K class))
			#"f = F -> a = A -> k = K -> ir_op f a k = ir_op F A K"
			'(exp @ exp @ sylc ir_pairEq (La1i mEqId) @ sylc ir_pairEq anll @ sylc ir_pairEq anlr anr))
		(theorem F bkS_dkOpEq ((f a k set) (F A K class))
			#"f = F -> a = A -> k = K -> ir_pair a (ir_kOp f k) = ir_pair A (ir_kOp F K)"
			'(exp @ exp @ sylc ir_pairEq anlr @ sylc ir_pairEq (La1i mEqId) @ sylc ir_pairEq anll anr))
		(theorem F bkS_djmpEq ((i a set) (I A class)) #"i = I -> a = A -> ir_jmp i a = ir_jmp I A"
			'(exp @ sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq anl anr)))
		(theorem F bkS_dkJmpEq ((i a set) (I A class))
			#"i = I -> a = A -> ir_pair a (ir_kJmp i) = ir_pair A (ir_kJmp I)"
			'(exp @ sylc ir_pairEq anr (sylc ir_pairEq (La1i mEqId) anl)))
		(theorem F bkS_deqR ((b set) (X Y class)) #"b = X -> Y = X -> b = Y"
			'(exp @ sylc ir_eqtr anl (Lsyl ir_eqcom anr)))
		(theorem F bkS_dt1Ex ((bound y set)) #"E. y yT1 y"
			(fresh '(ax_mp emptySet @ Lsyl excom @ eximi @ mpi pairExists @ !! eximd y ian)))
		(theorem F bkS_dexCode ((bound y c m n d set) (C class) (g w set) (hC #"ir_isSet C"))
			#"E. y E. c E. m E. n (yT1 y /\ zEmpty n /\ zOp w n m /\ c = C /\ E. d ir_state y c g w m d)"
			'(ax_mp bkS_dt1Ex @ eximi @ mpi hC @ !! eximd c @ exp @ Lsyl excom @ mpi emptySet @ !! eximd n @
				exp @ mpi orderedPairExists @ !! eximd m @ exp @ iand
				(iand (iand (iand (Lsyl anl anll) anlr) anr) (Lsyl anr anll)) (La1i ir_stateExists)))
		(define bkd-pth
			(mm1-fix-variadic
				(lambda (bkd-pth %args)
					(let* ((x (list-ref %args 0)) (xs (list-tail %args 1)))
						(if (mm1-null? xs) x (list 'Lsyl x (mm1-apply-variadic bkd-pth xs)))))))
		(define (bkd-mp3 t a b c) (list 'Lmpd c (list 'Lmpd b (list 'Lsyl t a))))
		(define (bkd-mp2 t a b) (list 'Lmpd b (list 'Lsyl t a)))
		(theorem F bkS_drCode
			((bound y c m n d set) (V P F A K class) (G R wff) (p b g w q s o set) (hF #"ir_isSet F")
				(hA #"ir_isSet A") (hK #"ir_isSet K")
				(h
					#"G /\ zEmpty n /\ zOp w n m -> yT1 y -> c = ir_pair A (ir_kOp F K) -> ir_state y c g w m d -> (ir_out V P d o <-> R)"))
			#"G -> zEmpty p -> b = ir_op F A K -> ir_state p b g w q s -> (ir_out V P s o <-> R)"
			(fresh
				(begin (define XH '(Lsyl anl anll)) (define Xf '(Lsyl anr anll)) (define Xa 'anlr)
					(define Xk 'anr) (define HG (bkd-pth 'anl 'anll XH)) (define Hp (bkd-pth 'anr 'anll XH))
					(define Hb (bkd-pth 'anlr XH)) (define Hs (bkd-pth 'anr XH))
					(define bop (list 'sylc 'bkS_deqR Hb (bkd-mp3 'bkS_dopEq Xf Xa Xk)))
					(define ceq
						(list 'sylc 'ir_eqtr '(Lsyl anr anr)
							(bkd-mp3 'bkS_dkOpEq (bkd-pth Xf 'anl) (bkd-pth Xa 'anl) (bkd-pth Xk 'anl))))
					(define hdet
						(list 'Lmpd ceq
							(list 'Lmpd '(Lsyl anl (Lsyl anll anr))
								(list 'Lsyl 'h (list 'iand (list 'iand (bkd-pth HG 'anl) '(Lsyl anr (Lsyl anll anr))) '(Lsyl anlr anr))))))
					`(exp
						(exp
							(exp
								(bkS_duse hF (exp (bkS_duse hA (exp (bkS_duse hK (exp (bitrd (La1i ir_outUnfold) (bitrd (Lsyl bior1 ,(bkd-mp3 'ir_termOp Hs Hp bop)) (bitrd (exeqd (aneq1d ,(bkd-mp3 'ir_stepOp Hs Hp bop))) (bkS_ddet4 ,hdet (La1i (bkS_dexCode (ir_pairIsSet ir_setIsSet (ir_pairIsSet ir_czIsSet (ir_pairIsSet ir_setIsSet ir_setIsSet)))))))))))))))))))))
		(theorem F bkS_drJmp
			((bound y c m n d set) (V P I A class) (G R wff) (p b g w q s o set) (hI #"ir_isSet I")
				(hA #"ir_isSet A")
				(h
					#"G /\ zEmpty n /\ zOp w n m -> yT1 y -> c = ir_pair A (ir_kJmp I) -> ir_state y c g w m d -> (ir_out V P d o <-> R)"))
			#"G -> zEmpty p -> b = ir_jmp I A -> ir_state p b g w q s -> (ir_out V P s o <-> R)"
			(fresh
				(begin (define XH '(Lsyl anl anl)) (define Xi '(Lsyl anr anl)) (define Xa 'anr)
					(define HG (bkd-pth 'anl 'anll XH)) (define Hp (bkd-pth 'anr 'anll XH))
					(define Hb (bkd-pth 'anlr XH)) (define Hs (bkd-pth 'anr XH))
					(define bop (list 'sylc 'bkS_deqR Hb (bkd-mp2 'bkS_djmpEq Xi Xa)))
					(define ceq
						(list 'sylc 'ir_eqtr '(Lsyl anr anr)
							(bkd-mp2 'bkS_dkJmpEq (bkd-pth Xi 'anl) (bkd-pth Xa 'anl))))
					(define hdet
						(list 'Lmpd ceq
							(list 'Lmpd '(Lsyl anl (Lsyl anll anr))
								(list 'Lsyl 'h (list 'iand (list 'iand (bkd-pth HG 'anl) '(Lsyl anr (Lsyl anll anr))) '(Lsyl anlr anr))))))
					`(exp
						(exp
							(exp
								(bkS_duse hI (exp (bkS_duse hA (exp (bitrd (La1i ir_outUnfold) (bitrd (Lsyl bior1 ,(bkd-mp3 'ir_termJmp Hs Hp bop)) (bitrd (exeqd (aneq1d ,(bkd-mp3 'ir_stepJmp Hs Hp bop))) (bkS_ddet4 ,hdet (La1i (bkS_dexCode (ir_pairIsSet ir_setIsSet (ir_pairIsSet ir_n2IsSet ir_setIsSet))))))))))))))))))
		(theorem F bkS_dargEq ((i a k set) (I A K class))
			#"i = I -> a = A -> k = K -> ir_pair (ir_pair i a) k = ir_pair (ir_pair I A) K"
			'(exp @ exp @ sylc ir_pairEq (sylc ir_pairEq anll anlr) anr))
		(theorem F bkS_drArg
			((bound x c m d i set) (V P I A K class) (G R wff) (p b g w q s o v set) (hI #"ir_isSet I")
				(hA #"ir_isSet A") (hK #"ir_isSet K") (hl #"G -> i = I -> (ir_look g i x <-> x =s v)")
				(h
					#"G /\ zOp v q m -> yT1 p -> c = ir_pair A K -> ir_state p c g w m d -> (ir_out V P d o <-> R)"))
			#"G -> yT1 p -> b = ir_pair (ir_pair I A) K -> ir_state p b g w q s -> (ir_out V P s o <-> R)"
			(fresh
				(begin (define XH '(Lsyl anl anll)) (define Xi '(Lsyl anr anll)) (define Xa 'anlr)
					(define Xk 'anr) (define HG (bkd-pth 'anl 'anll XH)) (define Hp (bkd-pth 'anr 'anll XH))
					(define Hb (bkd-pth 'anlr XH)) (define Hs (bkd-pth 'anr XH))
					(define bop (list 'sylc 'bkS_deqR Hb (bkd-mp3 'bkS_dargEq Xi Xa Xk)))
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
								(bkS_duse hI (exp (bkS_duse hA (exp (bkS_duse hK (exp (bitrd (La1i ir_outUnfold) (bitrd (Lsyl bior1 ,(bkd-mp3 'ir_termArg Hs Hp bop)) (bitrd (exeqd (aneq1d ,(bkd-mp3 'ir_stepArg Hs Hp bop))) (bkS_ddet3 ,hdet (mpi ax_6 (!! eximd x (exp (mpi (ir_pairIsSet ir_setIsSet ir_setIsSet) (!! eximd c (exp (mpi orderedPairExists (!! eximd m (exp (iand (iand (iand ,look anlr) anr) (La1i ir_stateExists)))))))))))))))))))))))))))
		(theorem F bkS_dkopEq ((f k set) (F K class))
			#"f = F -> k = K -> ir_pair cz (ir_kOp f k) = ir_pair cz (ir_kOp F K)"
			'(exp @ sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq anl anr))))
		(theorem F bkS_drKop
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
					(define bop (list 'sylc 'bkS_deqR Hb (bkd-mp2 'bkS_dkopEq Xf Xk)))
					(define hgX (list 'sylc 'hg HG Xf)) (define hrX (list 'sylc 'hr HG Xf))
					(define hdet
						(list 'Lmpd (bkd-pth Xk 'anll)
							(list 'Lmpd '(Lsyl anr anr)
								(list 'Lmpd '(Lsyl anll anr) (list 'Lsyl 'hn (list 'iand (list 'iand (list 'Lsyl 'hG (bkd-pth HG 'anll)) '(Lsyl anr anl)) '(Lsyl anlr anr)))))))
					`(exp
						(exp
							(exp
								(bkS_duse hF (exp (bkS_duse hK (exp (bitrd (La1i ir_outUnfold) (Lsyl (Lcom12 bitr orcomb) (oreqd (bitrd ,(bkd-mp3 'ir_termKOp Hs Hp bop) (aneq1d (noteqd (aneqd ,hgX (exeqd ,hrX))))) (bitrd (exeqd (aneq1d ,(bkd-mp3 'ir_stepKOp Hs Hp bop))) (bitrd (exeqd (aneq1d (aneqd ,hgX (exeqd (aneq1d ,hrX))))) (bitrd (La1i bkS_dkpull) (aneq2d (rexeqda (bkS_ddet3 ,hdet (mpi emptySet (!! eximd z (exp (mpi orderedPairExists (!! eximd h (exp (mpi emptySet (!! eximd n (exp (iand (iand (iand (Lsyl anr anll) anlr) anr) (La1i ir_stateExists))))))))))))))))))))))))))))))
		(theorem F bkS_ddet0
			((bound d set) (X R wff) (S O (wff d)) (h #"X -> S -> (O <-> R)") (hx #"X -> E. d S"))
			#"X -> (E. d (S /\ O) <-> R)"
			'(ibid (Lcom12 @ !! eex d @ Lcom12 @ exp @ mpbid (sylc h anl anrl) anrr)
				(exp @ Lmpd (Lsyl hx anl) (!! eximd d @ exp @ iand anr (mpbird (sylc h anll anr) anlr)))))
		(theorem F bkS_dexAnc ((bound d set) (a wff) (B (wff d))) #"E. d (a /\ B) <-> a /\ E. d B"
			'(ibii (iand (!! eex d anl) (eximi anr)) (Lsyl alanex (anim1 ial))))
		(theorem F bkS_dexSub
			((bound v set) (G S wff) (F (wff v)) (u set) (hc #"G -> v =s u -> (F <-> S)")
				(hL #"G -> F -> v =s u"))
			#"G -> (E. v F <-> S)"
			'(ibid (Lcom12 @ !! eex v @ Lcom12 @ exp @ mpbid (sylc hc anl (sylc hL anl anr)) anr)
				(exp @ mpi ax_6 @ !! eximd v @ exp @ mpbird (sylc hc anll anr) anlr)))
		(theorem F bkS_djmpCong ((o v u e set)) #"v =s u -> (yJmp o v e <-> yJmp o u e)"
			(fresh '(exeqd @ aneq1d opCongA)))
		(theorem F bkS_dupCong ((a b u set)) #"a =s b -> (upair a a u <-> upair b b u)"
			(fresh '(aleqd @ bieq2d @ oreqd eqeq2 eqeq2)))
		(theorem F bkS_dxCong ((o r u set)) #"r =s u -> (yX o r <-> yX o u)"
			(fresh '(exeqd @ aneq2d @ exeqd @ aneq1d bkS_dupCong)))
		(theorem F bkS_dexitCong ((V class) (o r u set)) #"r =s u -> (yExit V o r <-> yExit V o u)"
			'(oreqd (oreqd (aneqd wNumCong bkS_dxCong) (aneqd wNumCong bkS_dxCong))
				(aneq1d @ aneqd (noteqd wNumCong) (noteqd wNumCong))))
		(theorem F bkS_dkJmpEq2 ((i set) (I class))
			#"i = I -> ir_pair cz (ir_kJmp i) = ir_pair cz (ir_kJmp I)"
			'(sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (La1i mEqId) Lid)))
		(theorem F bkS_dexitEq ((i set) (I class)) #"i = I -> ir_exit i = ir_exit I"
			'(sylc ir_pairEq (La1i mEqId) Lid))
		(theorem F bkS_drKJmp
			((bound v i set) (V P I class) (G wff) (p b g w q s o u set) (hI #"ir_isSet I")
				(hl #"G -> i = I -> (ir_look g i v <-> v =s u)"))
			#"G -> yT1 p -> b = ir_pair cz (ir_kJmp I) -> ir_state p b g w q s -> (ir_out V P s o <-> yJmp o u q)"
			(fresh
				(begin (define XH 'anl) (define Xi 'anr) (define HG (bkd-pth 'anl 'anll XH))
					(define Hp (bkd-pth 'anr 'anll XH)) (define Hb (bkd-pth 'anlr XH))
					(define Hs (bkd-pth 'anr XH))
					(define bop (list 'sylc 'bkS_deqR Hb (list 'Lsyl 'bkS_dkJmpEq2 Xi)))
					`(exp
						(exp
							(exp
								(bkS_duse hI (exp (bitrd (La1i ir_outUnfold) (bitrd (Lsyl bior2 (nexd (Lsyl (con3 anl) ,(bkd-mp3 'ir_stepKJmp Hs Hp bop)))) (bitrd ,(bkd-mp3 'ir_termKJmp Hs Hp bop) (bkS_dexSub (exp (ibid (exp (mpbid (Lsyl bkS_djmpCong anlr) anrr)) (exp (iand (mpbird (sylc hl ,(bkd-pth HG 'anll) ,(bkd-pth Xi 'anll)) anlr) (mpbird (Lsyl bkS_djmpCong anlr) anr))))) (exp (mpbid (sylc hl ,(bkd-pth HG 'anl) ,(bkd-pth Xi 'anl)) anrl))))))))))))))
		(theorem F bkS_drExit
			((bound v i set) (V P I class) (G wff) (p b g w q s o u set) (hI #"ir_isSet I")
				(hl #"G -> i = I -> (ir_look g i v <-> v =s u)"))
			#"G -> zEmpty p -> b = ir_exit I -> ir_state p b g w q s -> (ir_out V P s o <-> yExit V o u)"
			(fresh
				(begin (define XH 'anl) (define Xi 'anr) (define HG (bkd-pth 'anl 'anll XH))
					(define Hp (bkd-pth 'anr 'anll XH)) (define Hb (bkd-pth 'anlr XH))
					(define Hs (bkd-pth 'anr XH))
					(define bop (list 'sylc 'bkS_deqR Hb (list 'Lsyl 'bkS_dexitEq Xi)))
					`(exp
						(exp
							(exp
								(bkS_duse hI (exp (bitrd (La1i ir_outUnfold) (bitrd (Lsyl bior2 (nexd (Lsyl (con3 anl) ,(bkd-mp3 'ir_stepExit Hs Hp bop)))) (bitrd ,(bkd-mp3 'ir_termExit Hs Hp bop) (bkS_dexSub (exp (ibid (exp (mpbid (Lsyl bkS_dexitCong anlr) anrr)) (exp (iand (mpbird (sylc hl ,(bkd-pth HG 'anll) ,(bkd-pth Xi 'anll)) anlr) (mpbird (Lsyl bkS_dexitCong anlr) anr))))) (exp (mpbid (sylc hl ,(bkd-pth HG 'anl) ,(bkd-pth Xi 'anl)) anrl))))))))))))))
		(theorem F bkS_dbrEq ((i k1 k2 set) (I K1 K2 class))
			#"i = I -> k1 = K1 -> k2 = K2 -> ir_br i k1 k2 = ir_br I K1 K2"
			'(exp @ exp @ sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq anll (sylc ir_pairEq anlr anr))))
		(theorem F bkS_drBr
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
					(define bop (list 'sylc 'bkS_deqR Hb (bkd-mp3 'bkS_dbrEq Xi X1 X2)))
					(define (lk ctx) (list 'sylc 'hl (bkd-pth HG ctx) (bkd-pth Xi ctx)))
					(define (nc vu) (list 'Lsyl 'wNumCong vu))
					(define term%
						(list 'bkS_dexSub
							(list 'exp
								(list 'ibid (list 'exp (list 'iand (list 'iand (list 'mpbid (list 'noteqd (nc '(Lsyl anr anl))) '(Lsyl anr (Lsyl anll anr))) (list 'mpbid (list 'noteqd (nc '(Lsyl anr anl))) '(Lsyl anlr anr))) '(Lsyl anr anr))) (list 'exp (list 'iand (list 'iand (list 'iand (list 'mpbird (lk 'anll) '(Lsyl anr anl)) (list 'mpbird (list 'noteqd (nc '(Lsyl anr anl))) '(Lsyl anll anr))) (list 'mpbird (list 'noteqd (nc '(Lsyl anr anl))) '(Lsyl anlr anr))) '(Lsyl anr anr)))))
							(list 'exp (list 'mpbid (lk 'anl) '(Lsyl anl (Lsyl anll anr))))))
					(define step
						(list 'bkS_dexSub
							(list 'exp
								(list 'ibid (list 'exp (list 'Lmpd '(Lsyl anr anr) (list 'orimd (list 'anim1d (list 'bi1d (nc '(Lsyl anr anl)))) (list 'anim1d (list 'bi1d (nc '(Lsyl anr anl))))))) (list 'exp (list 'iand (list 'mpbird (lk 'anll) '(Lsyl anr anl)) (list 'Lmpd 'anr (list 'orimd (list 'anim1d (list 'bi2d (nc '(Lsyl anr anl)))) (list 'anim1d (list 'bi2d (nc '(Lsyl anr anl))))))))))
							(list 'exp (list 'mpbid (lk 'anl) '(Lsyl anl anr)))))
					(define (det hh X)
						(list 'bkS_ddet0 (list 'Lmpd X (list 'Lmpd Hp (list 'Lsyl hh HG)))
							'(La1i ir_stateExists)))
					`(exp
						(exp
							(exp
								(bkS_duse hI (exp (bkS_duse hK1 (exp (bkS_duse hK2 (exp (bitrd (La1i ir_outUnfold) (Lsyl (Lcom12 bitr orcomb) (oreqd (bitrd ,(bkd-mp3 'ir_termBr Hs Hp bop) ,term%) (bitrd (exeqd (aneq1d ,(bkd-mp3 'ir_stepBr Hs Hp bop))) (bitrd (exeqd (aneq1d ,step)) (bitrd (exeqd (La1i andir)) (bitrd (La1i exor) (oreqd (bitrd (exeqd (La1i anass)) (bitrd (La1i bkS_dexAnc) (aneq2d ,(det 'h1 X1)))) (bitrd (exeqd (La1i anass)) (bitrd (La1i bkS_dexAnc) (aneq2d ,(det 'h2 X2))))))))))))))))))))))))
		(theorem F bkS_dtr4
			((G P1 P2 P3 X A B wff) (h1 #"G -> P1 -> P2 -> P3 -> (X <-> A)") (h2 #"G -> (A <-> B)"))
			#"G -> P1 -> P2 -> P3 -> (X <-> B)"
			'(exp @ exp @ exp @ bitrd (imp @ imp @ imp h1) (Lsyl h2 (Lsyl anl anll))))
		(theorem F bkS_demptyEq ((a b set)) #"zEmpty a -> zEmpty b -> a =s b"
			'(exp @ Lsyl (bi1i mSetEq) @ sylc ir_eqtr (Lsyl (bi1i ir_emptyCz) anl)
				(Lsyl ir_eqcom @ Lsyl (bi1i ir_emptyCz) anr)))
		(theorem F bkS_dl1 ((n w m0 set)) #"zEmpty n -> zOp w n m0 -> m0 = ir_l1 w"
			'(exp @ sylc ir_eqtr (Lsyl (bi1i ir_pairOp) anr)
				(sylc ir_pairEq (La1i mEqId) (Lsyl (bi1i ir_emptyCz) anl))))
		(theorem F bkS_dl2 ((n w a m0 m1 set)) #"zEmpty n -> zOp w n m0 -> zOp a m0 m1 -> m1 = ir_l2 a w"
			'(exp @ exp @ sylc ir_eqtr (Lsyl (bi1i ir_pairOp) anr)
				(sylc ir_pairEq (La1i mEqId) (sylc bkS_dl1 anll anlr))))
		(theorem F bkS_dl3 ((n w a b m0 m1 m2 set))
			#"zEmpty n -> zOp w n m0 -> zOp a m0 m1 -> zOp b m1 m2 -> m2 = ir_l3 b a w"
			'(exp @ exp @ exp @ sylc ir_eqtr (Lsyl (bi1i ir_pairOp) anr)
				(sylc ir_pairEq (La1i mEqId) (Lmpd anlr @ Lmpd (Lsyl anlr anl) (Lsyl bkS_dl2 (Lsyl anl anll))))))
		(theorem F bkS_dgateE ((bound x set) (o set) (H Gs wff) (Rs T K (wff x)) (h #"H -> Rs -> T"))
			#"H -> (yRes o Gs x (Rs /\ T) K <-> yRes o Gs x Rs K)"
			'(oreqd (aneq2d @ exeqd @ aneq1d @ Lsyl bian2a h)
				(aneq1d @ noteqd @ aneq2d @ exeqd @ Lsyl bian2a h)))
		(theorem F bkS_dresEq ((bound x set) (o a set) (K wff)) #"yRes o T. x (x =s a) K <-> K"
			'(ibii (eor (Lsyl (!! eex x anr) anr) (sylc absurd anl (La1i @ iani tru ax_6)))
				(orld @ iand (La1i tru) @ mpi ax_6 @ !! eximd x @ Lcom12 ian)))
		# One node of the value machine, from the code phase at node `t` with environment `g` to the code phase at the
		# continuation; the outcomes of the two states are the same
		(define (bks-an k) (if (= k 0) 'Lid (if (= k 1) 'anl (list 'Lsyl 'anl (bks-an (- k 1))))))
		(define (bks-ar k) (if (= k 0) 'Lid (if (= k 1) 'anr (list 'Lsyl 'anr (bks-ar (- k 1))))))
		(theorem F bkS_sstFun ((p b g w q s s2 set))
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
		(theorem F bkS_soutCong ((V P class) (s s2 o set)) #"s =s s2 -> (ir_out V P s o <-> ir_out V P s2 o)"
			(fresh '(exeqd @ aneq1d reachCongL)))
		(theorem F bkS_soutSt ((V P class) (p b g w q s p2 b2 g2 w2 q2 s2 o set))
			#"p =s p2 -> b =s b2 -> g =s g2 -> w =s w2 -> q =s q2 -> ir_state p b g w q s -> ir_state p2 b2 g2 w2 q2 s2 -> (ir_out V P s o <-> ir_out V P s2 o)"
			(fresh
				`(exp @ exp @ exp @ exp @ exp @ exp @ Lsyl bkS_soutCong @ sylc bkS_sstFun (Lsyl anr anl) @
					mpbird
					(bitrd (Lsyl sem_stCp ,(bks-an 6)) @ bitrd (Lsyl sem_stCb (Lsyl anr ,(bks-an 5))) @ bitrd
						(Lsyl sem_stCg (Lsyl anr ,(bks-an 4))) @ bitrd (Lsyl sem_stCw (Lsyl anr ,(bks-an 3)))
						(Lsyl sem_stCq (Lsyl anr ,(bks-an 2)))) anr)))
		(theorem F bkS_sbelowCong ((M class) (a b set)) #"a =s b -> (word_below M a <-> word_below M b)"
			'(aneqd bFin (Lsyl word_ltCongL (bi2i mSetEq))))
		(theorem F bkS_score0
			((bound f m x set) (V P F class) (G wff) (l k t g w s z n g2 s2 o set) (hF #"ir_isSet F")
				(hs
					#"G -> f = F -> m = ir_l1 w -> ir_opG V f m /\ (ir_opR V f m x /\ ir_gate V P f x <-> x =s l)"))
			#"G /\ ((zEmpty z /\ zEmpty n) /\ (zOp l g g2 /\ ir_state z k g2 w n s2)) -> zEmpty z -> t = ir_op F cz k -> ir_state z t g w n s -> (ir_out V P s o <-> ir_out V P s2 o)"
			(fresh
				(begin
					(define SEM
						'(Lmpd (sylc bkS_dl1 (Lsyl anr (Lsyl anl anl)) (Lsyl anr anl))
							(Lmpd anr (Lsyl hs (Lsyl anl (Lsyl anl (Lsyl anl anl))))))) (define A (bks-an 4))
					(define GP (list 'Lsyl 'anl (list 'Lsyl 'anl A)))
					(define H (list 'Lsyl 'anl (list 'Lsyl 'anl GP))) (define R (list 'Lsyl 'anr H))
					(define ZOPH
						(list 'mpbid (list 'Lsyl 'opCongA (list 'Lsyl 'anr (list 'Lsyl 'anl A)))
							(list 'Lsyl 'anr A))) (define HH (list 'sylc 'opUnique ZOPH (list 'Lsyl 'anrl R)))
					(define HN
						(list 'exp
							(list 'exp
								(list 'exp (list 'exp (list 'Lmpd (list 'Lsyl 'anrr R) (list 'Lmpd 'anr (list 'Lmpd (list 'sylc 'bkS_demptyEq '(Lsyl anr (Lsyl anl anl)) (list 'Lsyl 'anlr R)) (list 'Lmpd '(La1i eqid) (list 'Lmpd HH (list 'Lmpd '(Lsyl (bi1i mSetEq) (Lsyl anr anl)) (list 'Lsyl 'bkS_soutSt (list 'sylc 'bkS_demptyEq (list 'Lsyl 'anr (bks-an 3)) (list 'Lsyl 'anll R))))))))))))))
					(list 'bkS_dtr4
						(list '!! 'bkS_drCode 'y1 'c1 'm 'n1 'd1 'hF 'ir_czIsSet 'ir_setIsSet
							(list '!! 'bkS_drKop 'x 'z2 'h2 'n2 'd2 'f 'bb 'hF 'ir_setIsSet
								(list 'exp (list 'bithd (list 'Lsyl 'anl SEM) '(La1i tru)))
								(list 'exp (list 'Lsyl 'anr SEM)) 'Lid HN)) '(La1i bkS_dresEq)))))
		(theorem F bkS_slkEq ((g i xi x a set)) #"ir_look g xi a -> i = xi -> (ir_look g i x <-> x =s a)"
			'(exp @ bitrd (Lsyl sem_lookCi (Lsyl (bi1i mSetEq) anr))
				(ibid (exp @ Lsyl eqcom (sylc ir_lookFun (Lsyl anl anl) anr))
					(exp @ mpbird (Lsyl (ax_mp eqid (ax_mp eqid ir_lookCong)) anr) (Lsyl anl anl)))))
		(theorem F bkS_score2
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
								(list 'Lmpd (list 'Lsyl 'anr (bks-an 3)) (list 'Lsyl 'bkS_dl3 (list 'Lsyl 'anr (bks-an 4)))))))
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
								(list 'exp (list 'exp (list 'Lmpd (list 'Lsyl 'anrr R) (list 'Lmpd 'anr (list 'Lmpd (list 'sylc 'bkS_demptyEq '(Lsyl anr (Lsyl anl anl)) (list 'Lsyl 'anlr R)) (list 'Lmpd '(La1i eqid) (list 'Lmpd HH (list 'Lmpd '(Lsyl (bi1i mSetEq) (Lsyl anr anl)) (list 'Lsyl 'bkS_soutSt (list 'sylc 'bkS_demptyEq (list 'Lsyl 'anr (bks-an 3)) (list 'Lsyl 'anll R))))))))))))))
					(define HL1 (list 'Lsyl 'bkS_slkEq (list 'Lsyl 'anll (list 'Lsyl 'anr (bks-an 2)))))
					(define HL2 (list 'Lsyl 'bkS_slkEq (list 'Lsyl 'anlr (list 'Lsyl 'anr (bks-an 3)))))
					(define hK1 '(ir_pairIsSet ir_czIsSet (ir_pairIsSet hF ir_setIsSet)))
					(list 'bkS_dtr4
						(list '!! 'bkS_drCode 'y1 'c1 'm0 'n1 'd1 'hF
							'(ir_pairIsSet ir_setIsSet (ir_pairIsSet ir_setIsSet ir_czIsSet)) 'ir_setIsSet
							(list '!! 'bkS_drArg 'xa 'ca 'm2 'da 'ia 'ir_setIsSet
								'(ir_pairIsSet ir_setIsSet ir_czIsSet) hK1 HL1
								(list '!! 'bkS_drArg 'xb 'cb 'm 'db 'ib 'ir_setIsSet 'ir_czIsSet hK1 HL2 (list '!! 'bkS_drKop 'x 'z2 'h2 'n2 'd2 'f 'bb 'hF 'ir_setIsSet (list 'exp (list 'bithd (list 'Lsyl 'anl SEM) '(La1i tru))) (list 'exp (list 'Lsyl 'anr SEM)) 'Lid HN))))
						'(La1i bkS_dresEq)))))
		(theorem F bkS_snode2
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
								(exp (exp (exp (exp (Lmpd (Lsyl hc (iand ,(X 3) ,(X 2))) (!! eximd c (exp (mpi orderedPairExists (!! eximd g2 (exp (mpi ir_stateExists (!! eximd s2 (exp (iand (iand ,(X 2) (Lsyl anr anl)) (iand anr (!! iald o (Lmpd ,(X 3) (Lmpd ,(X 4) (Lmpd ,(bks-an 10) (Lsyl (bkS_score2 hF hs) (iand (iand (iand ,(X 6) ,(X 5)) ,(X 2)) (iand (iand ,(X 8) ,(X 7)) (iand (iand ,(bks-an 10) ,(X 9)) (iand (Lsyl anr anl) anr))))))))))))))))))))))))))))))
		(theorem F bkS_snode0
			((bound f m x g2 s2 o set) (V P F class) (G wff) (l k t g w s z n set) (hF #"ir_isSet F")
				(hs
					#"G -> f = F -> m = ir_l1 w -> ir_opG V f m /\ (ir_opR V f m x /\ ir_gate V P f x <-> x =s l)"))
			#"zEmpty z -> zEmpty n -> G -> t = ir_op F cz k -> ir_state z t g w n s -> E. g2 E. s2 ((zOp l g g2 /\ ir_state z k g2 w n s2) /\ A. o (ir_out V P s o <-> ir_out V P s2 o))"
			(fresh
				`(exp @ exp @ exp @ exp @ mpi orderedPairExists @ !! eximd g2 @ exp @ mpi ir_stateExists @ !!
					eximd s2 @ exp @ iand (iand anlr anr) @ !! iald o @ Lmpd (Lsyl anr ,(bks-an 2)) @ Lmpd
					(Lsyl anr ,(bks-an 3)) @ Lmpd ,(bks-an 6) @ Lsyl (bkS_score0 hF hs)
					(iand (Lsyl anr ,(bks-an 4))
						(iand (iand ,(bks-an 6) (Lsyl anr ,(bks-an 5))) (iand anlr anr))))))
		(theorem F bkS_shs64 ((bound f m x set) (P class) (l w set))
			#"word_below word_mod64 l -> f = ir_fConst64 l -> m = ir_l1 w -> ir_opG word_V f m /\ (ir_opR word_V f m x /\ ir_gate word_V P f x <-> x =s l)"
			(fresh
				(begin (define SEM '(Lmpd anr (Lmpd anlr (La1i (ax_mp ir_setIsSet ir_semConst64)))))
					(define B '(mpbird (Lsyl bkS_sbelowCong anr) (Lsyl anll anl)))
					`(exp
						(exp
							(iand (Lsyl anl ,SEM)
								(bitrd (aneqd (bitrd (Lsyl anr ,SEM) (La1i word_Num64)) (bitrd (Lsyl (ax_mp ir_setIsSet ir_gateConst64) anlr) (La1i word_W64))) (ibid (exp (Lsyl (bi1i mSetEq) (Lsyl anr (Lsyl anl anr)))) (exp (iand (iand ,B (Lsyl (bi2i mSetEq) anr)) ,B))))))))))
		(theorem F bkS_shs1 ((bound f m x set) (P class) (l w set))
			#"word_below word_mod1 l -> f = ir_fConst1 l -> m = ir_l1 w -> ir_opG word_V f m /\ (ir_opR word_V f m x /\ ir_gate word_V P f x <-> x =s l)"
			(fresh
				(begin (define SEM '(Lmpd anr (Lmpd anlr (La1i (ax_mp ir_setIsSet ir_semConst1)))))
					(define B '(mpbird (Lsyl bkS_sbelowCong anr) (Lsyl anll anl)))
					`(exp
						(exp
							(iand (Lsyl anl ,SEM)
								(bitrd (aneqd (bitrd (Lsyl anr ,SEM) (La1i word_Num1)) (bitrd (Lsyl (ax_mp ir_setIsSet ir_gateConst1) anlr) (La1i word_W1))) (ibid (exp (Lsyl (bi1i mSetEq) (Lsyl anr (Lsyl anl anr)))) (exp (iand (iand ,B (Lsyl (bi2i mSetEq) anr)) ,B))))))))))
		(theorem F bkS_sblkCong ((P S class) (x v set) (bound b set))
			#"x =s v -> (E. b ir_block x S b e. P <-> E. b ir_block v S b e. P)"
			'(exeqd @ Lsyl ir_elCong @ sylc ir_pairEq (bi2i mSetEq) (La1i mEqId)))
		(theorem F bkS_shsA ((bound f m x b set) (P class) (v S w set))
			#"E. b ir_block v S b e. P -> f = ir_fAddr v S -> m = ir_l1 w -> ir_opG word_V f m /\ (ir_opR word_V f m x /\ ir_gate word_V P f x <-> x =s v)"
			(fresh
				(begin (define SEM '(Lmpd anr (Lmpd anlr (La1i (ax_mp ir_setIsSet ir_semAddr)))))
					`(exp
						(exp
							(iand (Lsyl anl ,SEM)
								(bitrd (aneqd (Lsyl anr ,SEM) (Lsyl (ax_mp ir_setIsSet ir_gateAddr) anlr)) (ibid (exp (Lsyl anl anr)) (exp (iand anr (a1d (mpbird (Lsyl bkS_sblkCong anr) (Lsyl anll anl)))))))))))))
		(theorem F bkS_srcConst64 ((P class) (l k t g w s z n set) (bound g2 s2 o set))
			#"zEmpty z -> zEmpty n -> word_below word_mod64 l -> t = ir_op (ir_fConst64 l) cz k -> ir_state z t g w n s -> E. g2 E. s2 ((zOp l g g2 /\ ir_state z k g2 w n s2) /\ A. o (ir_out word_V P s o <-> ir_out word_V P s2 o))"
			(fresh '(bkS_snode0 (ir_pairIsSet ir_n1IsSet ir_setIsSet) bkS_shs64)))
		(theorem F bkS_srcConst1 ((P class) (l k t g w s z n set) (bound g2 s2 o set))
			#"zEmpty z -> zEmpty n -> word_below word_mod1 l -> t = ir_op (ir_fConst1 l) cz k -> ir_state z t g w n s -> E. g2 E. s2 ((zOp l g g2 /\ ir_state z k g2 w n s2) /\ A. o (ir_out word_V P s o <-> ir_out word_V P s2 o))"
			(fresh '(bkS_snode0 (ir_pairIsSet ir_czIsSet ir_setIsSet) bkS_shs1)))
		(theorem F bkS_srcAddr ((P class) (v S k t g w s z n set) (bound b g2 s2 o set))
			#"zEmpty z -> zEmpty n -> E. b (ir_block v S b e. P) -> t = ir_op (ir_fAddr v S) cz k -> ir_state z t g w n s -> E. g2 E. s2 ((zOp v g g2 /\ ir_state z k g2 w n s2) /\ A. o (ir_out word_V P s o <-> ir_out word_V P s2 o))"
			(fresh '(bkS_snode0 (ir_pairIsSet ir_n8IsSet (ir_pairIsSet ir_setIsSet ir_setIsSet)) bkS_shsA)))
		(theorem F bkS_saddCong ((M class) (a b c d set))
			#"c =s d -> (word_addAt M a b c <-> word_addAt M a b d)"
			'(aneqd (aneq2d bkS_sbelowCong) (Lsyl word_remCongR (bi2i mSetEq))))
		(theorem F bkS_ssubCong ((M class) (a b c d set))
			#"c =s d -> (word_subAt M a b c <-> word_subAt M a b d)"
			'(aneqd (aneq1d (aneq2d bkS_sbelowCong))
				(Lsyl word_remCongT (sylc pAddEq (La1i mEqId) (bi2i mSetEq)))))
		(theorem F bkS_saddFun ((M class) (a b x c set))
			#"pNat M -> word_addAt M a b x -> word_addAt M a b c -> x = c"
			'(exp @ exp @ Lmpd (Lsyl anr anr) @ Lmpd (Lsyl anr anlr) @ Lmpd
				(Lsyl indNatCv (Lsyl anl (Lsyl anr (Lsyl anl anr)))) @ Lmpd
				(Lsyl indNatCv (Lsyl anl (Lsyl anr (Lsyl anl anlr)))) @ Lsyl word_remUnique anll))
		(theorem F bkS_smodCancel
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
		(theorem F bkS_ssubFun ((a b x c set))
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
							(list 'bkS_smodCancel NM NB NX NC
								(list 'word_modTr NM (list 'sylc 'pAddNat NB NX) NA (list 'sylc 'pAddNat NB NC) (list 'word_modSym M1) M2)))))))
		(theorem F bkS_sc1Below ((x set)) #"x = c1 -> word_below word_mod1 x"
			(fresh
				'(ax_mp (ax_mp word_lawNum1U anl) @ !! eex x0 @ Lsyl
					(exp @ mpbird
						(Lsyl bkS_sbelowCong @ Lsyl (bi1i mSetEq) @ mEqTrd anr (Lsyl ir_eqcom (Lsyl anr anl)))
						(Lsyl anl anl)) (bi1i word_Num1))))
		(theorem F bkS_sczBelow ((x set)) #"x = cz -> word_below word_mod1 x"
			(fresh
				'(ax_mp (ax_mp word_lawNum1Z anl) @ !! eex x0 @ Lsyl
					(exp @ mpbird
						(Lsyl bkS_sbelowCong @ Lsyl (bi1i mSetEq) @ mEqTrd anr (Lsyl ir_eqcom (Lsyl anr anl)))
						(Lsyl anl anl)) (bi1i word_Num1))))
		(theorem F bkS_shcAdd ((bound c set) (a b set))
			#"word_below word_mod64 a /\ word_below word_mod64 b -> E. c word_addAt word_mod64 a b c"
			'(imp (ax_mp word_m64Positive (ax_mp word_mod64Nat word_addTotal))))
		(theorem F bkS_shcSub ((bound c set) (a b set))
			#"word_below word_mod64 a /\ word_below word_mod64 b -> E. c word_subAt word_mod64 a b c"
			'(imp (ax_mp word_mod64Nat word_subTotal)))
		(theorem F bkS_shcEq ((bound c set) (P G wff)) #"G -> E. c (P /\ c = c1 \/ ~ P /\ c = cz)"
			'(Lmpd (La1i Lid)
				(eord (exp @ mpi word_tag1Set @ !! eximd c @ exp @ orld @ iand (Lsyl anr anl) anr)
					(exp @ mpi word_tag0Set @ !! eximd c @ exp @ orrd @ iand (Lsyl anr anl) anr))))
		(define bks-W2 '(iand (Lsyl (bi2i word_W64) (Lsyl anll anll)) (Lsyl (bi2i word_W64) (Lsyl anlr anll))))
		(theorem F bkS_shsAdd ((bound f m x set) (P class) (a b c w set))
			#"(word_below word_mod64 a /\ word_below word_mod64 b) /\ word_addAt word_mod64 a b c -> f = ir_fAdd64 -> m = ir_l3 b a w -> ir_opG word_V f m /\ (ir_opR word_V f m x /\ ir_gate word_V P f x <-> x =s c)"
			(fresh
				(begin (define SEM '(sylc ir_semAdd64 anlr anr)) (define Q '(Lsyl anr (Lsyl anll anl)))
					`(exp
						(exp
							(iand (mpbird (Lsyl anl ,SEM) ,bks-W2)
								(bitrd (aneqd (bitrd (Lsyl anr ,SEM) (La1i word_Add64)) (bitrd (Lsyl ir_gateAdd64 anlr) (La1i word_W64))) (ibid (exp (Lsyl (bi1i mSetEq) (Lmpd ,Q (Lmpd (Lsyl anl anr) (La1i (ax_mp word_mod64Nat bkS_saddFun)))))) (exp (iand (mpbird (Lsyl bkS_saddCong anr) ,Q) (mpbird (Lsyl bkS_sbelowCong anr) (Lsyl anr (Lsyl anl ,Q)))))))))))))
		(theorem F bkS_shsSub ((bound f m x set) (P class) (a b c w set))
			#"(word_below word_mod64 a /\ word_below word_mod64 b) /\ word_subAt word_mod64 a b c -> f = ir_fSub64 -> m = ir_l3 b a w -> ir_opG word_V f m /\ (ir_opR word_V f m x /\ ir_gate word_V P f x <-> x =s c)"
			(fresh
				(begin (define SEM '(sylc ir_semSub64 anlr anr)) (define Q '(Lsyl anr (Lsyl anll anl)))
					`(exp
						(exp
							(iand (mpbird (Lsyl anl ,SEM) ,bks-W2)
								(bitrd (aneqd (bitrd (Lsyl anr ,SEM) (La1i word_Sub64)) (bitrd (Lsyl ir_gateSub64 anlr) (La1i word_W64))) (ibid (exp (Lsyl (bi1i mSetEq) (sylc bkS_ssubFun (Lsyl anl anr) ,Q))) (exp (iand (mpbird (Lsyl bkS_ssubCong anr) ,Q) (mpbird (Lsyl bkS_sbelowCong anr) (Lsyl anr (Lsyl anl (Lsyl anl ,Q))))))))))))))
		(theorem F bkS_shsEq ((bound f m x set) (P class) (a b c w set))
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
								(list 'sem_anTl AB)) 'bkS_sc1Below))
					(define K2
						(K (list 'bitrd (list 'sem_orFl (list 'sem_nanl NAB)) (list 'sem_anTl NAB))
							'bkS_sczBelow))
					`(exp
						(exp
							(iand (mpbird (Lsyl anl ,SEM) ,bks-W2)
								(bitrd (aneqd (bitrd (Lsyl anr ,SEM) (La1i (oreqi (aneq2i word_Num1) (aneq2i word_Num1)))) (bitrd (Lsyl ir_gateEq64 anlr) (La1i word_W1))) (Lmpd (Lsyl anr anll) (eord ,K1 ,K2)))))))))
		(theorem F bkU_shsLt ((bound f m x set) (P class) (a b c w set))
			#"(word_below word_mod64 a /\ word_below word_mod64 b) /\ (paLT a b /\ c = c1 \/ ~ paLT a b /\ c = cz) -> f = ir_fLtU64 -> m = ir_l3 b a w -> ir_opG word_V f m /\ (ir_opR word_V f m x /\ ir_gate word_V P f x <-> x =s c)"
			(fresh
				(begin (define sem '(sylc ir_semLtU64 anlr anr))
					(define lt '(bitrd (La1i word_Lt64) (Lsyl bian1 (Lsyl anl anll))))
					(define (arm yes)
						(let*
							((sel (if (mm1-truthy yes) 'anl 'anr))
								(bel (if (mm1-truthy yes) 'bkS_sc1Below 'bkS_sczBelow)))
							(define cond% (if (mm1-truthy yes) '(Lsyl anl anr) '(Lsyl anl anr)))
							(define cases
								(if (mm1-truthy yes) (list 'bitrd (list 'sem_orF (list 'sem_nanl (list 'Lsyl 'notnot1 cond%))) (list 'sem_anTl cond%)) (list 'bitrd (list 'sem_orFl (list 'sem_nanl cond%)) (list 'sem_anTl cond%))))
							(list 'exp
								(list 'bitrd (list 'aneq1d cases) (list 'ibid '(exp (Lsyl (bi1i mSetEq) (mEqTrd (Lsyl anr anrl) (opsSym (Lsyl anr anlr))))) (list 'exp (list 'iand (list 'iand (list 'Lsyl bel '(mEqTrd (Lsyl (bi2i mSetEq) anr) (Lsyl anr anlr))) '(mEqTrd (Lsyl (bi2i mSetEq) anr) (Lsyl anr anlr))) (list 'Lsyl bel '(mEqTrd (Lsyl (bi2i mSetEq) anr) (Lsyl anr anlr))))))))))
					`(exp
						(exp
							(iand (mpbird (Lsyl anl ,sem) ,bks-W2)
								(bitrd (aneqd (bitrd (Lsyl anr ,sem) (oreqd (aneqd ,lt (La1i word_Num1)) (aneqd (noteqd ,lt) (La1i word_Num1)))) (bitrd (Lsyl ir_gateLtU64 anlr) (La1i word_W1))) (Lmpd (Lsyl anr anll) (eord ,(arm #true) ,(arm #false))))))))))
		(theorem F bkU_srcLt ((P class) (x y a b k t g w s z n set) (bound c g2 s2 o set))
			#"zEmpty z -> zEmpty n -> ir_look g x a -> ir_look g y b -> word_below word_mod64 a -> word_below word_mod64 b -> t = ir_op ir_fLtU64 (ir_l2 x y) k -> ir_state z t g w n s -> E. c E. g2 E. s2 (((paLT a b /\ c = c1 \/ ~ paLT a b /\ c = cz) /\ zOp c g g2) /\ (ir_state z k g2 w n s2 /\ A. o (ir_out word_V P s o <-> ir_out word_V P s2 o)))"
			(fresh '(bkS_snode2 (ir_pairIsSet ir_n11IsSet ir_czIsSet) bkS_shcEq bkU_shsLt)))
		(theorem F bkS_srcAdd ((P class) (x y a b k t g w s z n set) (bound c g2 s2 o set))
			#"zEmpty z -> zEmpty n -> ir_look g x a -> ir_look g y b -> word_below word_mod64 a -> word_below word_mod64 b -> t = ir_op ir_fAdd64 (ir_l2 x y) k -> ir_state z t g w n s -> E. c E. g2 E. s2 ((word_addAt word_mod64 a b c /\ zOp c g g2) /\ (ir_state z k g2 w n s2 /\ A. o (ir_out word_V P s o <-> ir_out word_V P s2 o)))"
			(fresh '(bkS_snode2 (ir_pairIsSet ir_n3IsSet ir_czIsSet) bkS_shcAdd bkS_shsAdd)))
		(theorem F bkS_srcSub ((P class) (x y a b k t g w s z n set) (bound c g2 s2 o set))
			#"zEmpty z -> zEmpty n -> ir_look g x a -> ir_look g y b -> word_below word_mod64 a -> word_below word_mod64 b -> t = ir_op ir_fSub64 (ir_l2 x y) k -> ir_state z t g w n s -> E. c E. g2 E. s2 ((word_subAt word_mod64 a b c /\ zOp c g g2) /\ (ir_state z k g2 w n s2 /\ A. o (ir_out word_V P s o <-> ir_out word_V P s2 o)))"
			(fresh '(bkS_snode2 (ir_pairIsSet ir_n4IsSet ir_czIsSet) bkS_shcSub bkS_shsSub)))
		(theorem F bkS_srcEq ((P class) (x y a b k t g w s z n set) (bound c g2 s2 o set))
			#"zEmpty z -> zEmpty n -> ir_look g x a -> ir_look g y b -> word_below word_mod64 a -> word_below word_mod64 b -> t = ir_op ir_fEq64 (ir_l2 x y) k -> ir_state z t g w n s -> E. c E. g2 E. s2 (((a = b /\ c = c1 \/ ~ a = b /\ c = cz) /\ zOp c g g2) /\ (ir_state z k g2 w n s2 /\ A. o (ir_out word_V P s o <-> ir_out word_V P s2 o)))"
			(fresh '(bkS_snode2 (ir_pairIsSet ir_n2IsSet ir_czIsSet) bkS_shcEq bkS_shsEq)))
		(theorem F bkS_sbrCore ((V P class) (x c B C t g w s z n s2 s3 o set))
			#"ir_look g x c /\ (ir_state z B g w n s2 /\ ir_state z C g w n s3) -> zEmpty z -> t = ir_br x B C -> ir_state z t g w n s -> (ir_out V P s o <-> yBr V o c (ir_out V P s2 o) (ir_out V P s3 o))"
			(fresh
				(begin
					(define (HB S)
						(list 'exp
							(list 'exp
								(list 'exp (list 'Lmpd (list 'Lsyl S (bks-an 3)) (list 'Lmpd 'anr (list 'Lmpd '(La1i eqid) (list 'Lmpd '(La1i eqid) (list 'Lmpd '(La1i eqid) (list 'Lmpd '(Lsyl (bi1i mSetEq) (Lsyl anr anl)) '(La1i (ax_mp eqid bkS_soutSt))))))))))))
					(list 'bkS_drBr 'ir_setIsSet 'ir_setIsSet 'ir_setIsSet '(Lsyl bkS_slkEq anl) (HB 'anrl)
						(HB 'anrr)))))
		(theorem F bkS_sbrSel1 ((o c set) (R1 R2 wff)) #"c = c1 -> (yBr word_V o c R1 R2 <-> R1)"
			(fresh
				(begin (define N1 '(mpbird (La1i word_Num1) (iand bkS_sc1Below Lid)))
					(define NN0
						'(Lsyl (con3 (bi1i word_Num1))
							(sem_nanr (mtd (La1i word_width0Ne1) (exp (mEqTrd (Lsyl ir_eqcom anr) anl))))))
					`(bitrd (sem_orF (sem_nanl (sem_nanl (Lsyl notnot1 ,N1))))
						(bitrd (sem_orF (sem_nanl ,NN0)) (sem_anTl ,N1))))))
		(theorem F bkS_sbrSel0 ((o c set) (R1 R2 wff)) #"c = cz -> (yBr word_V o c R1 R2 <-> R2)"
			(fresh
				(begin (define N0 '(mpbird (La1i word_Num1) (iand bkS_sczBelow Lid)))
					(define NN1
						'(Lsyl (con3 (bi1i word_Num1))
							(sem_nanr (mtd (La1i word_width0Ne1) (exp (mEqTrd (Lsyl ir_eqcom anl) anr))))))
					`(bitrd (sem_orF (sem_nanl (sem_nanr (Lsyl notnot1 ,N0))))
						(bitrd (sem_orFl (sem_nanl ,NN1)) (sem_anTl ,N0))))))
		(theorem F bkS_srcBr ((P class) (x c B C t g w s z n set) (bound s2 o set))
			#"zEmpty z -> zEmpty n -> ir_look g x c -> word_below word_mod1 c -> t = ir_br x B C -> ir_state z t g w n s -> (c = c1 -> E. s2 (ir_state z B g w n s2 /\ A. o (ir_out word_V P s o <-> ir_out word_V P s2 o))) /\ (c = cz -> E. s2 (ir_state z C g w n s2 /\ A. o (ir_out word_V P s o <-> ir_out word_V P s2 o)))"
			(fresh
				(begin
					(define (CORE SB SC)
						(list 'Lmpd '(Lsyl anr (Lsyl anl (Lsyl anl anl)))
							(list 'Lmpd (list 'Lsyl 'anr (bks-an 4))
								(list 'Lmpd (bks-an 8) (list 'Lsyl 'bkS_sbrCore (list 'iand (list 'Lsyl 'anr (bks-an 6)) (list 'iand SB SC)))))))
					`(exp
						(exp
							(exp
								(exp (exp (iand (exp (!! opsUse s3 (La1i ir_stateExists) (mpi ir_stateExists (!! eximd s2 (exp (iand anr (!! iald o (bitrd ,(CORE 'anr '(Lsyl anr anl)) (Lsyl bkS_sbrSel1 (Lsyl anr (Lsyl anl anl))))))))))) (exp (!! opsUse s3 (La1i ir_stateExists) (mpi ir_stateExists (!! eximd s2 (exp (iand anr (!! iald o (bitrd ,(CORE '(Lsyl anr anl) 'anr) (Lsyl bkS_sbrSel0 (Lsyl anr (Lsyl anl anl))))))))))))))))))))
		(theorem F bkS_srcExit ((P class) (x c t g w s z n o set))
			#"zEmpty z -> zEmpty n -> ir_look g x c -> t = ir_exit x -> ir_state z t g w n s -> (ir_out word_V P s o <-> yExit word_V o c)"
			(fresh '(a1d (Lcom12 (bkS_drExit ir_setIsSet bkS_slkEq)))))
		(theorem F bkS_slastCongE ((e e2 w set)) #"e =s e2 -> (ir_last e w <-> ir_last e2 w)"
			(fresh '(exeqd @ exeqd @ aneq2d reachCongL)))
		(theorem F bkS_sdlStep ((q l m u set) (bound x set))
			#"(~ zEmpty m -> ir_last m u -> ir_last q u) -> E. x zOp x l m -> ~ zEmpty l -> ir_last l u -> ir_last q u"
			'(Lcom12 @ !! eex x @ Lcom12 @ exp @ exp @ exp @ Lmpd
				(mpbird (sylc ir_lastCons (Lsyl anr (Lsyl anl anl)) (Lsyl anr anl)) anr) @ Lmpd
				(Lsyl opNonEmpty (Lsyl anr (Lsyl anl anl))) (Lsyl anl (Lsyl anl anl))))
		(def F local bkS_sdlP ((q u set) (N class) (dummy l set)) wff
			#"A. l (bk_drop q N l -> ~ zEmpty l -> ir_last l u -> ir_last q u)")
		(theorem F bkS_sdlPCong ((q u set) (N K class)) #"N = K -> (bkS_sdlP q u N <-> bkS_sdlP q u K)"
			(fresh '(!! aleqd l @ imeq1d bkS_LdropCongJ)))
		(theorem F bkS_sdlGet ((q u set) (N class) (a set))
			#"bkS_sdlP q u N -> bk_drop q N a -> ~ zEmpty a -> ir_last a u -> ir_last q u"
			(fresh
				'(get @ exp @ mpbid
					(Lsyl (imeqd bkS_LdropCong (imeqd (noteqd emptyCong) (imeq1d bkS_slastCongE))) anl) anr)))
		(theorem F bkS_sdlInd ((q u set) (N class)) #"pNat N -> bkS_sdlP q u N"
			(fresh
				'(Lmpd Lid @ !! interpIndD k y bkS_sdlPCong bkS_sdlPCong bkS_sdlPCong bkS_sdlPCong
					(!! iald l @ exp @ a1d @ bi1d @ Lsyl bkS_slastCongE @ Lsyl (bi1i mSetEq) @ Lsyl
						(bi1i bkS_dropZero) anr)
					(exp @ !! iald l2 @ exp @ Lmpd (mpbid (Lsyl bkS_dropSucc (Lsyl anr (Lsyl anl anl))) anr) @
						Lcom12 @ !! eex m @ Lcom12 @ exp @ sylc bkS_sdlStep
						(Lmpd (Lsyl anl anr) (Lsyl bkS_sdlGet (Lsyl anr (Lsyl anl anl)))) (Lsyl anr anr)))))
		(theorem F bkS_argvLast ((g A w q set)) #"bk_argv g A w q -> ir_last q w"
			(fresh
				'(Lsyl
					(!! eex l @ !! eex n @ Lmpd
						(mpbird (sylc ir_lastOne (Lsyl anr anr) (Lsyl anl anr)) (La1i eqid)) @ Lmpd
						(Lsyl opNonEmpty (Lsyl anl anr)) @ Lmpd anl
						(La1i (ax_mp (ax_mp pTheNat bkS_sdlInd) bkS_sdlGet))) anr)))
		# Blocks: typed entries, starts, runs, reachability
		(theorem F bkS_styStepE ((bound x l set) (V P class) (c w e q set))
			#"ir_tyStep V P c w -> zOp e q c -> E. x E. l zOp x l e"
			(fresh
				'(!! eex a1 @ !! eex b1 @ !! eex x1 @ !! eex l1 @ !! eex t1 @ !! eex m1 @ exp @ Lsyl
					ir_consRen @ mpbid
					(Lsyl opCongP
						(Lsyl anl (sylc opInject (Lsyl anl (Lsyl anl (Lsyl anl (Lsyl anl anl)))) anr)))
					(Lsyl anr (Lsyl anl (Lsyl anl (Lsyl anl anl)))))))
		(theorem F bkS_stypedPair ((bound x l set) (V P class) (e q set))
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
								(!! eex n (!! eex y (!! eex z (exp (Lmpd (Lsyl ir_reachCases ,R) (eord (exp (sylc absurd (Lsyl anr anl) (mpbird (Lsyl emptyCong ,QZ) ,(B EZ)))) (Lcom12 (!! eex w1 (Lcom12 (exp (sylc bkS_styStepE (Lsyl (bi1i ir_tyStepE) (Lsyl anl anr)) ,(B ZEQ))))))))))))))))))
		(theorem F bkS_snth0E ((S t set) (bound r set)) #"bk_nth S mz t -> E. r zOp t r S"
			(fresh
				'(!! eex l @ !! eex r2 @ !! eex y @ !! put r @ exp @ mpbid
					(Lsyl opCongP (Lsyl (bi1i mSetEq) (Lsyl (bi1i bkS_dropZero) (Lsyl anll anr)))) @ mpbid
					(Lsyl opCongB (Lsyl eqcom anl)) @ mpbid
					(Lsyl opCongA (Lsyl (bi1i mSetEq) (Lsyl anlr anr))) (Lsyl anr anr))))
		(theorem F bkS_snthNat ((L J X class)) #"bk_nth L J X -> pNat J"
			(fresh
				'(!! eex l @ !! eex r @ !! eex x @ Lsyl
					(!! eex z @ !! eex j @ !! put n @ exp @ iand
						(mpbird (Lsyl bFin anl) (Lsyl bkS_LfoldFin (Lsyl anr anr)))
						(mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl anlr anr))) anll)))
		(def F local bkS_stnP ((P class) (t set) (I class) (dummy S e x set)) wff
			#"A. e A. S (ir_typed word_V P e S -> bk_nth S I t -> E. x (bk_nth e I x /\ ir_val word_V P t x))")
		(theorem F bkS_stnPCong ((P class) (t set) (I K class))
			#"I = K -> (bkS_stnP P t I <-> bkS_stnP P t K)"
			(fresh
				'(!! aleqd e @ !! aleqd S @ imeq2d @ imeqd bkS_LnthCongJ (!! exeqd x @ aneq1d bkS_LnthCongJ))))
		(theorem F bkS_stnGet ((P class) (t set) (I class) (e S set) (bound x set))
			#"bkS_stnP P t I -> ir_typed word_V P e S -> bk_nth S I t -> E. x (bk_nth e I x /\ ir_val word_V P t x)"
			(fresh
				'(Lsyl
					(get @ exp @ mpbid
						(Lsyl (imeqd (ax_mp eqid ir_typedCong) (imeq1d (Lsyl bkS_LnthCongL (bi2i mSetEq))))
							anl) anr)
					(get @ exp @ mpbid
						(Lsyl
							(!! aleqd S0 @ imeqd (Lmpd (La1i eqid) ir_typedCong)
								(imeq2d @ !! exeqd x @ aneq1d @ Lsyl bkS_LnthCongL (bi2i mSetEq))) anl) anr))))
		(theorem F bkS_stn0 ((P class) (e S t set) (bound x set))
			#"ir_typed word_V P e S -> bk_nth S mz t -> E. x (bk_nth e mz x /\ ir_val word_V P t x)"
			(fresh
				(begin (define ZXE '(Lsyl anr anr)) (define ZTS '(Lsyl anr (Lsyl anl anr)))
					(define TY (list 'Lsyl (bks-an 3) 'anr))
					`(exp
						(Lmpd (Lsyl bkS_snth0E anr)
							(Lcom12
								(!! eex r (Lcom12 (exp (Lmpd (sylc bkS_stypedPair (Lsyl anl anl) (Lsyl opNonEmpty anr)) (Lcom12 (!! eex x1 (!! eex l1 (Lcom12 (exp (!! put x (exp (iand (Lsyl bkS_nthZero (mpbird (Lsyl opCongA anl) ,ZXE)) (mpbird (sylc ir_valCong (La1i eqid) anl) (Lsyl anl (mpbid (sylc ir_typedCons ,ZXE ,ZTS) ,TY)))))))))))))))))))))
		(theorem F bkS_stnS ((P y class) (t e S set) (bound x set))
			#"pNat y -> bkS_stnP P t y -> ir_typed word_V P e S -> bk_nth S (ms y) t -> E. x (bk_nth e (ms y) x /\ ir_val word_V P t x)"
			(fresh
				(begin (define (C0 k) (list 'Lsyl 'anr (bks-an k)))
					(define TYL (list 'Lsyl 'anr (list 'mpbid '(sylc ir_typedCons anr (Lsyl anr anl)) (C0 3))))
					(define NR (list 'mpbid (list 'sylc 'bkS_nthSucc (bks-an 5) '(Lsyl anr anl)) (C0 2)))
					(define EX (list 'Lmpd NR (list 'Lmpd TYL (list 'Lsyl 'bkS_stnGet (C0 4)))))
					`(exp
						(exp
							(exp
								(Lmpd (sylc bkS_NnthPair ,(bks-an 3) anr) (Lcom12 (!! eex u1 (!! eex r1 (Lcom12 (exp (Lmpd (sylc bkS_stypedPair ,(C0 2) (Lsyl opNonEmpty anr)) (Lcom12 (!! eex x1 (!! eex l1 (Lcom12 (exp (Lmpd ,EX (!! eximd x (anim1d (bi2d (sylc bkS_nthSucc ,(bks-an 5) anr)))))))))))))))))))))))
		(theorem F bkS_stnInd ((P class) (t set) (I class)) #"pNat I -> bkS_stnP P t I"
			(fresh
				'(Lmpd Lid @ !! interpIndD k y bkS_stnPCong bkS_stnPCong bkS_stnPCong bkS_stnPCong
					(!! iald e @ !! iald S @ La1i bkS_stn0)
					(exp @ !! iald e @ !! iald S @ sylc bkS_stnS (Lsyl anr anl) anr))))
		(theorem F bkS_typedNth ((bound x set) (P class) (e S t set) (I class))
			#"ir_typed word_V P e S -> bk_nth S I t -> E. x (bk_nth e I x /\ ir_val word_V P t x)"
			'(exp @ Lmpd anr @ Lmpd anl @ Lsyl bkS_stnGet @ Lsyl bkS_stnInd (Lsyl bkS_snthNat anr)))
		(theorem F bkS_slastCong ((e a b set)) #"a =s b -> (ir_last e a <-> ir_last e b)"
			(fresh '(exeqd @ exeqd @ aneq1d @ aneq1d opCongA)))
		(def F local bkS_stlI ((e set) (dummy a b t set)) class
			#"{t | E. a E. b (zOp a b t /\ (~ zEmpty a -> yReach ir_tailW e a))}")
		(theorem F bkS_stlIMem ((e c set) (bound a b set))
			#"c ec. bkS_stlI e <-> E. a E. b (zOp a b c /\ (~ zEmpty a -> yReach ir_tailW e a))"
			(fresh '(clabE @ exeqd @ exeqd @ aneq1d opCongP)))
		(theorem F bkS_stlIStep ((V P class) (e a2 b2 set))
			#"a2 ec. bkS_stlI e -> yStep (ir_tyW V P) a2 b2 -> b2 ec. bkS_stlI e"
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
					`(sylbi bkS_stlIMem
						(!! eex a0
							(!! eex b0
								(exp (Lsyl (bi2i bkS_stlIMem) (Lmpd (Lsyl (bi1i ir_tyStepE) anr) (Lcom12 (!! eex a1 (!! eex b1 (!! eex x1 (!! eex l1 (!! eex t1 (!! eex m1 (Lcom12 (exp (!! put a (exp (!! put b (exp (iand (mpbird (Lsyl opCongA (Lsyl anl anr)) (mpbird (Lsyl opCongB anl) ,ZL)) (exp ,IMP))))))))))))))))))))))))
		(theorem F bkS_slastI ((e s n y set)) #"zOp s n y -> zEmpty n -> yReach ir_tailW e y -> ir_last e s"
			(fresh
				(begin (define C '(Lsyl anr anr))
					`(exp
						(exp
							(!! put d
								(exp (!! put n2 (exp (iand (iand (mpbird (Lsyl opCongB anl) (mpbird (Lsyl opCongP (Lsyl anl anr)) (Lsyl anll ,C))) (mpbird (Lsyl emptyCong anl) (Lsyl anlr ,C))) (mpbird (Lsyl reachCongR (Lsyl anl anr)) (Lsyl anr ,C))))))))))))
		(theorem F bkS_typedLast ((P class) (e S set) (bound w set))
			#"ir_typed word_V P e S -> E. w ir_last e w"
			(fresh
				(begin (define (QR k) (list 'Lsyl 'anr (bks-an k)))
					(define BASE
						(list 'sylibr 'bkS_stlIMem
							(list '!! 'put 'a
								(list 'exp (list '!! 'put 'b (list 'exp (list 'iand (list 'mpbird '(Lsyl opCongA (Lsyl anl anr)) (list 'mpbird '(Lsyl opCongB anl) (list 'Lsyl (bks-an 5) '(Lsyl anr anr)))) '(a1d (mpbiri reachRefl (Lsyl reachCongR (Lsyl anl anr)))))))))))
					(define MEM (list 'sylc '(reachInd bkS_stlIStep) BASE (QR 0)))
					(define (B X) (list 'Lsyl X 'anl))
					(define A3Y (list 'Lsyl 'anl (list 'sylc 'opInject '(Lsyl anl anr) (B (QR 1)))))
					(define NE3
						(list 'mpbird (list 'noteqd (list 'Lsyl 'emptyCong A3Y))
							(list 'Lsyl 'opNonEmpty (B (QR 4)))))
					(define RY (list 'mpbid (list 'Lsyl 'reachCongR A3Y) (list 'Lmpd NE3 '(Lsyl anr anr))))
					(define LAST0 (list 'Lmpd RY (list 'Lmpd (B (QR 3)) (list 'Lsyl 'bkS_slastI (B (QR 4))))))
					(list '!! 'eex 'c0
						(list '!! 'eex 'd0
							(list '!! 'eex 's0
								(list '!! 'eex 'n0 (list '!! 'eex 'y0 (list '!! 'eex 'z0 (list 'Lmpd MEM (list 'Lcom12 (list 'sylbi 'bkS_stlIMem (list '!! 'eex 'a3 (list '!! 'eex 'b3 (list 'Lcom12 (list 'exp (list '!! 'put 'w (list 'exp (list 'mpbird '(Lsyl bkS_slastCong anl) (list 'Lsyl LAST0 'anr))))))))))))))))))))
		(theorem F bkS_stlDet ((c w w2 set)) #"ir_tailStep c w -> ir_tailStep c w2 -> w =s w2"
			(fresh
				'(exp @ Lmpd (Lsyl anl anr) @ Lmpd (Lsyl anl anl) @ La1i @ !! eex x @ Lcom12 @ !! eex x2 @
					Lcom12 @ exp @ Lsyl anr @ sylc opInject anl anr)))
		(theorem F bkS_stlDetMem ((bound x u set) (e c set))
			#"c ec. {x | A. u ~ yStep ir_tailW e u -> yReach ir_tailW x e} <-> (A. u ~ yStep ir_tailW e u -> yReach ir_tailW c e)"
			'(clabE @ imeq2d reachCongL))
		(theorem F bkS_stlClosed ((bound x u set) (e a b set))
			#"a ec. {x | A. u ~ yStep ir_tailW e u -> yReach ir_tailW x e} -> yStep ir_tailW a b -> b ec. {x | A. u ~ yStep ir_tailW e u -> yReach ir_tailW x e}"
			(fresh
				'(sylbi bkS_stlDetMem @ syl6 (bi2i bkS_stlDetMem) @ exp @ exp @ Lmpd
					(Lsyl ir_reachCases (Lmpd anr anll)) @ eord
					(exp @ sylc absurd (Lsyl (!! get u @ bi1d @ noteqd stepCongR) (Lsyl anr anl))
						(mpbid (Lsyl stepCongL anr) (Lsyl anlr anl)))
					(Lcom12 @ !! eex w @ Lcom12 @ exp @ mpbid
						(Lsyl reachCongL @ sylc bkS_stlDet (Lsyl (bi1i ir_tailStepE) anrl)
							(Lsyl (bi1i ir_tailStepE) (Lsyl anlr anl))) anrr))))
		(theorem F bkS_stlEnd ((w n d e set)) #"zEmpty n -> zOp w n d -> yReach ir_tailW d e -> d =s e"
			(fresh
				'(exp @ syl5 ir_reachCases @ eord idd
					(Lsyl absurd @ nexd @ Lsyl (con3 anl) @ sylc ir_tailStop anl anr))))
		(theorem F bkS_slastFun ((e w w2 set)) #"ir_last e w -> ir_last e w2 -> w =s w2"
			(fresh
				(begin (define Z1 '(Lsyl anll anl)) (define E1 '(Lsyl anlr anl)) (define R1 '(Lsyl anr anl))
					(define Z2 '(Lsyl anll anr)) (define E2 '(Lsyl anlr anr)) (define R2 '(Lsyl anr anr))
					(define STK (list '!! 'iald 'u (list 'sylc 'ir_tailStop E1 Z1)))
					(define MEM
						(list 'sylc '(reachInd bkS_stlClosed) (list 'sylibr 'bkS_stlDetMem (list 'a1d R1)) R2))
					(define R21 (list 'Lmpd STK (list 'Lsyl '(bi1i bkS_stlDetMem) MEM)))
					(define D21 (list 'Lmpd R21 (list 'sylc 'bkS_stlEnd E2 Z2)))
					`(!! eex d1
						(!! eex n1
							(Lcom12
								(!! eex d2 (!! eex n2 (Lcom12 (exp (Lsyl eqcom (Lsyl anl (sylc opInject ,Z2 (mpbird (Lsyl opCongP ,D21) ,Z1))))))))))))))
		(theorem F bkS_startExists ((bound s set) (b e w set)) #"ir_last e w -> E. s ir_start b e s"
			(fresh
				(begin (define C '(Lsyl anr (Lsyl anr anr)))
					`(!! opsUse z0 (La1i emptySet)
						(!! opsUse n0 (La1i emptySet)
							(Lmpd (La1i ir_stateExists)
								(!! eximd s (exp (!! put z (exp (!! put w2 (exp (!! put n (exp (iand (iand (iand (mpbird (Lsyl emptyCong (Lsyl anl (Lsyl anr anr))) (Lsyl anr (Lsyl anl (Lsyl anl ,C)))) (mpbird (Lsyl emptyCong anl) (Lsyl anr (Lsyl anl ,C)))) (mpbird (Lsyl bkS_slastCong (Lsyl anl anr)) (Lsyl anl (Lsyl anl (Lsyl anl ,C))))) (mpbird (bitrd (Lsyl sem_stCp (Lsyl anl (Lsyl anr anr))) (bitrd (Lsyl sem_stCw (Lsyl anl anr)) (Lsyl sem_stCq anl))) (Lsyl anr ,C)))))))))))))))))
		(theorem F bkS_startState ((bound z n set) (b e w s set))
			#"ir_start b e s -> ir_last e w -> E. z E. n (zEmpty z /\ (zEmpty n /\ ir_state z b e w n s))"
			(fresh
				(begin (define C '(Lsyl anr anr)) (define Q (list 'Lsyl 'anl C))
					(define W0W
						(list 'sylc 'bkS_slastFun (list 'Lsyl 'anr (list 'Lsyl 'anl Q)) (list 'Lsyl 'anr C)))
					(list '!! 'eex 'z0
						(list '!! 'eex 'w0
							(list '!! 'eex 'n0
								(list 'exp (list '!! 'put 'z (list 'exp (list '!! 'put 'n (list 'exp (list 'iand (list 'mpbird '(Lsyl emptyCong (Lsyl anl anr)) (list 'Lsyl 'anl (list 'Lsyl 'anl (list 'Lsyl 'anl Q)))) (list 'iand (list 'mpbird '(Lsyl emptyCong anl) (list 'Lsyl 'anr (list 'Lsyl 'anl (list 'Lsyl 'anl Q)))) (list 'mpbird (list 'bitrd '(Lsyl sem_stCp (Lsyl anl anr)) (list 'bitrd (list 'Lsyl 'sem_stCw (list 'Lsyl 'eqcom W0W)) '(Lsyl sem_stCq anl))) (list 'Lsyl 'anr Q)))))))))))))))
		(theorem F bkS_sstartCong ((b e b2 e2 s set))
			#"b =s b2 -> e =s e2 -> (ir_start b e s <-> ir_start b2 e2 s)"
			(fresh
				'(exp @ exeqd @ exeqd @ exeqd @ aneqd (aneq2d (Lsyl bkS_slastCongE anr))
					(bitrd (Lsyl sem_stCb anl) (Lsyl sem_stCg anr)))))
		(theorem F bkS_sstartCongS ((b e s s2 set)) #"s =s s2 -> (ir_start b e s <-> ir_start b e s2)"
			(fresh '(exeqd @ exeqd @ exeqd @ aneq2d sem_stCs)))
		(theorem F bkS_sstartFun ((b e s s2 set)) #"ir_start b e s -> ir_start b e s2 -> s =s s2"
			(fresh
				(begin (define (ST X) (list 'Lsyl 'anr X))
					(define (LA X) (list 'Lsyl 'anr (list 'Lsyl 'anl X)))
					(define (EN X) (list 'Lsyl 'anr (list 'Lsyl 'anl (list 'Lsyl 'anl X))))
					(define (EZ X) (list 'Lsyl 'anl (list 'Lsyl 'anl (list 'Lsyl 'anl X))))
					(list '!! 'eex 'z1
						(list '!! 'eex 'w1
							(list '!! 'eex 'n1
								(list 'Lcom12 (list '!! 'eex 'z2 (list '!! 'eex 'w2 (list '!! 'eex 'n2 (list 'Lcom12 (list 'exp (list 'sylc 'bkS_sstFun (ST 'anl) (list 'mpbird (list 'bitrd (list 'Lsyl 'sem_stCp (list 'sylc 'bkS_demptyEq (EZ 'anl) (EZ 'anr))) (list 'bitrd (list 'Lsyl 'sem_stCw (list 'sylc 'bkS_slastFun (LA 'anl) (LA 'anr))) (list 'Lsyl 'sem_stCq (list 'sylc 'bkS_demptyEq (EN 'anl) (EN 'anr))))) (ST 'anr)))))))))))))))
		(theorem F bkS_sexel
			((bound q b s set) (G Z R wff) (X (wff q b)) (Y (wff q b s)) (h #"((G /\ Z) /\ X) /\ Y -> R"))
			#"G -> Z /\ E. q E. b (X /\ E. s Y) -> R"
			'(impd @ exp @ Lcom12 @ !! eex q @ !! eex b @ Lcom12 @ impd @ exp @ Lcom12 @ !! eex s @ Lcom12 @
				exp h))
		(theorem F bkS_suniqGet ((bound S2 b2 set) (P class) (v S b q1 b1 set))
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
		(theorem F bkS_runIff ((bound S2 b2 set) (P class) (v e c S b s o set))
			#"ir_valid P -> ir_block v S b e. P -> A. S2 A. b2 (ir_block v S2 b2 e. P -> S2 = S /\ b2 = b) -> zOp v e c -> ir_typed word_V P e S -> ir_start b e s -> (yRun (ir_machine word_V P) c o <-> ir_out word_V P s o)"
			(mm1-proof
				(tac-bind
					(let ((rr bks-ar))
						(letrec
							((GA (lambda (c0 k) (list 'Lsyl 'anr (list 'Lsyl (bks-an k) (list 'Lsyl 'anl c0))))))
							(let ((F3 '(Lsyl anl anl)))
								(let ((OI (list 'sylc 'opInject '(Lsyl anr (Lsyl anl anl)) (GA F3 2)))) (let ((BLKV (list 'mpbid (list 'Lsyl 'ir_elCong (list 'sylc 'ir_pairEq (list 'Lsyl '(bi2i mSetEq) (list 'Lsyl 'anl OI)) '(La1i mEqId))) '(Lsyl anl (Lsyl anr anl))))) (let ((Q1S (list 'sylc 'bkS_suniqGet (GA F3 3) BLKV))) (let ((START1 (list 'mpbid (list 'sylc 'bkS_sstartCong (list 'Lsyl '(bi1i mSetEq) (list 'Lsyl 'anr Q1S)) (list 'Lsyl 'anr OI)) '(Lsyl anl anr)))) (let ((S1S (list 'sylc 'bkS_sstartFun START1 (GA F3 0)))) (let ((FWD (list 'Lcom12 (list '!! 'eex 'v1 (list '!! 'eex 'e1 (list 'Lcom12 (list '!! 'bkS_sexel 'q1 'b1 's1 (list 'mpbid (list 'Lsyl 'bkS_soutCong S1S) '(Lsyl anr anr))))))))) (tac-bind (mm1-call rr 2) (lambda (C2) (tac-bind (mm1-call rr 4) (lambda (C4) (tac-bind (mm1-call rr 5) (lambda (C5) (letrec ((V1 (lambda (d) (mm1-lazy (tac-bind (mm1-call rr d) (lambda (%v2) (tac-return (list 'Lsyl 'anl %v2)))))))) (tac-bind (tac-bind (tac-bind (V1 1) (lambda (%v3) (tac-return (list 'Lsyl 'opCongA %v3)))) (lambda (%v4) (tac-return (list 'mpbird %v4 (list 'mpbird '(Lsyl opCongB anl) (GA C2 2)))))) (lambda (ZOP) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (V1 3) (lambda (%v5) (tac-return (list 'Lsyl '(bi2i mSetEq) %v5)))) (lambda (%v8) (tac-bind (tac-bind (tac-bind (V1 1) (lambda (%v6) (tac-return (list 'Lsyl '(bi2i mSetEq) %v6)))) (lambda (%v7) (tac-return (list 'sylc 'ir_pairEq %v7 '(Lsyl (bi2i mSetEq) anl))))) (lambda (%v9) (tac-return (list 'sylc 'ir_pairEq %v8 %v9)))))) (lambda (%v10) (tac-return (list 'Lsyl 'ir_elCong %v10)))) (lambda (%v11) (tac-return (list 'mpbird %v11 (GA C4 4))))) (lambda (BLK) (tac-bind (tac-bind (tac-bind (V1 2) (lambda (%v12) (tac-bind (V1 1) (lambda (%v13) (tac-return (list 'sylc 'ir_typedCong %v12 %v13)))))) (lambda (%v14) (tac-return (list 'mpbird %v14 (GA C4 1))))) (lambda (TY) (tac-bind (tac-bind (tac-bind (tac-bind (V1 1) (lambda (%v15) (tac-bind (V1 3) (lambda (%v16) (tac-return (list 'sylc 'bkS_sstartCong %v15 %v16)))))) (lambda (%v17) (tac-return (list 'bitrd %v17 '(Lsyl bkS_sstartCongS anl))))) (lambda (%v18) (tac-return (list 'mpbird %v18 (GA C5 0))))) (lambda (START) (let ((OUT (list 'mpbird '(Lsyl bkS_soutCong anl) (list 'Lsyl 'anr C5)))) (let ((BWD (list 'exp (list '!! 'put 'v1 (list 'exp (list '!! 'put 'e1 (list 'exp (list 'iand ZOP (list '!! 'put 'q1 (list 'exp (list '!! 'put 'b1 (list 'exp (list 'iand (list 'iand BLK TY) (list '!! 'put 's1 (list 'exp (list 'iand START OUT)))))))))))))))) (tac-return (list 'exp (list 'exp (list 'exp (list 'exp (list 'exp (list 'bitrd '(La1i ir_machineRun) (list 'bitrd (list 'Lsyl 'bian1 (bks-an 5)) (list 'bitrd '(La1i ir_denRun) (list 'ibid FWD BWD))))))))))))))))))))))))))))))))))))
					(lambda (%v19) (fresh %v19)))))
		(theorem F bkS_sjmpJc ((o v q c2 set)) #"yJmp o v q -> zOp v q c2 -> yJc o c2"
			(fresh '(!! eex c3 @ exp @ mpbid (Lsyl yJcCong (sylc opUnique anll anr)) anlr)))
		(theorem F bkS_reachRefl ((Pc class) (c set)) #"yReach Pc c c"
			'reachRefl)
		(theorem F bkS_reachJump ((Pc class) (c0 c o v q c2 set))
			#"yReach Pc c0 c -> yRun Pc c o -> yJmp o v q -> zOp v q c2 -> yReach Pc c0 c2"
			(fresh
				(begin (define JC '(sylc bkS_sjmpJc (Lsyl anr anl) anr))
					`(exp
						(exp
							(exp
								(sylc ir_reachSnoc (Lsyl anll anl) (!! put o2 (exp (iand (mpbird (Lsyl runCongO anl) (Lsyl anlr (Lsyl anl anr))) (mpbird (Lsyl yJcCongO anl) (Lsyl ,JC anr))))))))))))
		(theorem F bkS_styStepS ((bound t L set) (V P class) (c w e q set))
			#"ir_tyStep V P c w -> zOp e q c -> E. t E. L zOp t L q"
			(fresh
				'(!! eex a1 @ !! eex b1 @ !! eex x1 @ !! eex l1 @ !! eex t1 @ !! eex m1 @ exp @ Lsyl
					ir_consRen @ mpbid
					(Lsyl opCongP
						(Lsyl anr (sylc opInject (Lsyl anl (Lsyl anl (Lsyl anl (Lsyl anl anl)))) anr)))
					(Lsyl anr (Lsyl anl (Lsyl anl anl))))))
		(theorem F bkS_stypedPairS ((bound t L set) (V P class) (e q set))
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
								(!! eex n (!! eex y (!! eex z (exp (Lmpd (Lsyl ir_reachCases ,R) (eord (exp (sylc absurd (Lsyl anr anl) (mpbird (Lsyl emptyCong ,QZ) ,(B EZ)))) (Lcom12 (!! eex w1 (Lcom12 (exp (sylc bkS_styStepS (Lsyl (bi1i ir_tyStepE) (Lsyl anl anr)) ,(B ZEQ))))))))))))))))))
		(theorem F bkS_stypedNE ((V P class) (e S set)) #"ir_typed V P e S -> ~ zEmpty e"
			(fresh
				(begin (define ZEQ (bks-an 5)) (define ZS (list 'Lsyl 'anr (bks-an 4)))
					(define ZY '(Lsyl anr anl)) (define (B X) (list 'Lsyl X 'anl))
					(define EY
						(list 'Lsyl 'anl
							(list 'sylc 'opInject (B ZEQ) (list 'mpbird '(Lsyl opCongP anr) (B ZY)))))
					`(!! eex c
						(!! eex d
							(!! eex s
								(!! eex n (!! eex y (!! eex z (Lmpd (Lsyl ir_reachCases anr) (eord (exp (mpbird (noteqd (Lsyl emptyCong ,EY)) (Lsyl opNonEmpty ,(B ZS)))) (Lcom12 (!! eex w1 (Lcom12 (exp (Lsyl (!! eex x (!! eex l (opNonEmpty))) (sylc bkS_styStepE (Lsyl (bi1i ir_tyStepE) (Lsyl anl anr)) ,(B ZEQ))))))))))))))))))
		# A typed entry `a` with a non-empty tail has a non-empty signature
		(theorem F bkS_stsNE ((V P class) (x l a m set))
			#"zOp x l a -> ~ zEmpty l -> ir_typed V P a m -> ~ zEmpty m"
			(fresh
				`(exp @ exp @ mtd (Lsyl anr anl) @ exp @ Lmpd (mpbid (Lsyl ir_typedEnd anr) (Lsyl anr anl)) @
					Lcom12 @ !! eex s @ !! eex n @ Lcom12 @ exp @ mpbird
					(Lsyl emptyCong @ Lsyl anr @ sylc opInject ,(bks-an 4) (Lsyl anr anr)) (Lsyl anl anr))))
		# A singleton entry has an empty signature
		(theorem F bkS_stsEnd ((V P class) (w n l m set))
			#"zOp w n l -> zEmpty n -> ir_typed V P l m -> zEmpty m"
			(fresh
				`(exp @ exp @ Lsyl dne @ mtd (Lsyl notnot1 (Lsyl anr anl)) @ exp @ Lmpd
					(sylc bkS_stypedPairS (Lsyl anr anl) anr) @ Lcom12 @ !! eex t @ !! eex L @ Lcom12 @ exp @
					Lsyl bkS_stypedNE @ Lsyl anr @ mpbid (sylc ir_typedCons ,(bks-an 4) anr)
					(Lsyl anr (Lsyl anl anl)))))
		# Dropping `N` cells of a typed entry and `N` types of its signature keeps it typed
		(def F local bkS_stsP ((P class) (e S set) (N class) (dummy l m set)) wff
			#"A. l (bk_drop e N l -> ~ zEmpty l -> E. m (bk_drop S N m /\ ir_typed word_V P l m))")
		(theorem F bkS_stsPCong ((P class) (e S set) (N K class))
			#"N = K -> (bkS_stsP P e S N <-> bkS_stsP P e S K)"
			(fresh '(!! aleqd l @ imeqd bkS_LdropCongJ @ imeq2d @ !! exeqd m @ aneq1d bkS_LdropCongJ)))
		(theorem F bkS_stsGet ((bound m set) (P class) (e S set) (N class) (a set))
			#"bkS_stsP P e S N -> bk_drop e N a -> ~ zEmpty a -> E. m (bk_drop S N m /\ ir_typed word_V P a m)"
			(fresh
				'(get @ exp @ mpbid
					(Lsyl
						(imeqd bkS_LdropCong
							(imeqd (noteqd emptyCong) (!! exeqd m @ aneq2d @ Lmpd (La1i eqid) ir_typedCong)))
						anl) anr)))
		(theorem F bkS_stsInd ((P class) (e S set) (N class))
			#"ir_typed word_V P e S -> pNat N -> bkS_stsP P e S N"
			(fresh
				(begin (define (C k) (bks-an k)) (define NY (list 'Lsyl 'anr (C 3)))
					(define PY (list 'Lsyl 'anr (C 2))) (define (X2 p) (list 'Lsyl p '(Lsyl anl anl)))
					(define BASE
						'(!! iald l
							(exp
								(a1d (!! put m (exp (iand (mpbird (La1i bkS_dropZero) (Lsyl (bi2i mSetEq) anl)) (mpbird (sylc ir_typedCong (Lsyl (bi1i mSetEq) (Lsyl (bi1i bkS_dropZero) (Lsyl anr anr))) anl) (Lsyl anl anr)))))))))
					(define IH
						(list 'Lmpd '(Lsyl opNonEmpty anr) (list 'sylc 'bkS_stsGet (X2 PY) '(Lsyl anr anl))))
					(define NEM2
						(list 'Lmpd '(Lsyl anr anr)
							(list 'sylc 'bkS_stsNE '(Lsyl anr anl) (list 'Lsyl 'anr (C 3)))))
					(define TL
						'(Lsyl anr
							(mpbid (sylc ir_typedCons (Lsyl anr (Lsyl anl anl)) anr) (Lsyl anr (Lsyl anr anl)))))
					(define DS
						(list 'mpbird (list 'Lsyl 'bkS_dropSucc (list 'Lsyl NY (C 4)))
							'(Lsyl (!! iex m2) (iand (Lsyl anl (Lsyl anr anl)) (Lsyl (!! iex t1) anr)))))
					`(!! interpIndD k y bkS_stsPCong bkS_stsPCong bkS_stsPCong bkS_stsPCong ,BASE
						(exp
							(!! iald l
								(exp (exp (Lmpd (mpbid (Lsyl bkS_dropSucc ,NY) (Lsyl anr anl)) (Lcom12 (!! eex m1 (Lcom12 (impd (exp (Lcom12 (!! eex x1 (Lcom12 (exp (Lmpd ,IH (Lcom12 (!! eex m2 (Lcom12 (exp (Lmpd (sylc bkS_stypedPairS (Lsyl anr anr) ,NEM2) (Lcom12 (!! eex t1 (!! eex L1 (Lcom12 (exp (!! put m3 (exp (iand (mpbird (Lsyl bkS_LdropCong anl) (Lsyl ,DS anr)) (mpbird (sylc ir_typedCong (La1i eqid) anl) (Lsyl ,TL anr))))))))))))))))))))))))))))))))))
		(theorem F bkS_argvLen ((P class) (g A w q S set))
			#"bk_list A (bk_len A) -> bk_argv g A w q -> ir_typed word_V P q S -> bk_len S = bk_len A"
			(fresh
				(begin (define PN (bks-an 3)) (define ZW '(Lsyl anl (Lsyl anr anr)))
					(define ZN '(Lsyl anr (Lsyl anr anr)))
					(define GET
						(list 'Lmpd (list 'Lsyl 'opNonEmpty ZW)
							(list 'sylc 'bkS_stsGet (list 'Lsyl (list 'sylc 'bkS_stsInd 'anr PN) 'anl)
								'(Lsyl anl anr))))
					(define ZM
						(list 'Lmpd '(Lsyl anr anr)
							(list 'sylc 'bkS_stsEnd (list 'Lsyl ZW 'anl) (list 'Lsyl ZN 'anl))))
					`(exp
						(exp
							(Lmpd (Lsyl anr (Lsyl anr anl))
								(Lcom12 (!! eex l (!! eex n (Lcom12 (exp (Lmpd ,GET (Lcom12 (!! eex m (Lcom12 (exp (Lsyl bkS_listLen (iand (Lsyl ,PN (Lsyl anl anl)) (Lsyl (!! iex m) (iand (Lsyl anl anr) ,ZM))))))))))))))))))))
		# Jumps: the argument phase pushes the looked-up arguments one by one, then jumps
		(theorem F bkS_snatFin ((y set)) #"pNat y -> finiteNat y"
			(fresh '(!! eex n @ mpbid (Lsyl bFin (Lsyl (bi1i mSetEq) anr)) anl)))
		(theorem F bkS_su1Nat () #"pNat u1"
			'(mpbi (bNatCong wrW_s0) (ax_mp pZeroNat pSuccNat)))
		(theorem F bkS_sarS ((I Y K class))
			#"pNat I -> pNat Y -> pAdd (pAdd I Y) u1 = K -> pAdd (pAdd I (ms Y)) u1 = ms K"
			'(exp @ exp @ mEqTrd (Lsyl Taddeq1 (DaddS2 (Lsyl anl anl) (Lsyl anr anl))) @ mEqTrd
				(DaddS1 (Lsyl (sylc pAddNat anl anr) anl) (La1i bkS_su1Nat)) (Lsyl Tsuceq anr)))
		(theorem F bkS_sar0 ((K class)) #"pNat K -> pAdd (pAdd K mz) u1 = ms K"
			'(mEqTrd (Lsyl Taddeq1 (Dadd02 Lid)) @ mEqTrd (La1i (ax_mp (ax_mp wrW_s0 Teqcom) Taddeq2))
				(Dadd12 Lid)))
		# Argument `T` of the list `r` is looked up in `g` and sits at entry cell `K - 1 - T` of `e`
		(def F local bkS_savE ((g r e set) (K T class) (dummy i u y set)) wff
			#"E. y E. u ((bk_nth r T y /\ ir_look g y u) /\ E. i (pAdd (pAdd i T) u1 = K /\ bk_nth e i u))")
		# `e` is `q` with the `K` arguments of `r` pushed in order
		(def F local bkS_savR ((g r q e set) (K class) (dummy t set)) wff
			#"A. t (word_below K t -> bkS_savE g r e K t) /\ bk_drop e K q")
		(theorem F bkS_savECong ((g r e set) (K T T2 class))
			#"T = T2 -> (bkS_savE g r e K T <-> bkS_savE g r e K T2)"
			(fresh
				'(!! exeqd y @ !! exeqd u @ aneqd (aneq1d bkS_LnthCongJ)
					(!! exeqd i @ aneq1d @ Lsyl Teqeq1 (Lsyl Taddeq1 Taddeq2)))))
		(theorem F bkS_savE0 ((bound y0 u0 set) (g r1 r q q1 e k set))
			#"pNat k -> zOp y0 r1 r -> ir_look g y0 u0 -> zOp u0 q q1 -> bk_drop e k q1 -> bkS_savE g r e (ms k) mz"
			(fresh
				`(exp @ exp @ exp @ exp @ Lsyl (!! iex y0) @ Lsyl (!! iex u0) @ iand
					(iand (Lsyl bkS_nthZero ,(list 'Lsyl 'anr (bks-an 3))) (Lsyl anr (Lsyl anl anl)))
					(!! put i @ exp @ iand
						(mpbird (Lsyl Teqeq1 @ Lsyl Taddeq1 @ Lsyl Taddeq1 @ Lsyl (bi2i mSetEq) anl)
							(Lsyl (Lsyl bkS_sar0 ,(bks-an 4)) anr))
						(mpbird (Lsyl bkS_LnthCongJ @ Lsyl (bi2i mSetEq) anl)
							(Lsyl (Lmpd (Lsyl anr anl) @ Lmpd (La1i mEqId) @ Lsyl bkS_LnthI anr) anr))))))
		(theorem F bkS_savES ((g r1 r e y0 set) (K Y class))
			#"pNat Y -> zOp y0 r1 r -> bkS_savE g r1 e K Y -> bkS_savE g r e (ms K) (ms Y)"
			(fresh
				(begin
					(define EI
						'(!! eximd i
							(exp
								(iand (Lmpd (Lsyl anl anr) (sylc bkS_sarS (Lsyl bkS_snthNat (Lsyl anr anr)) (Lsyl anl anl))) (Lsyl anr anr)))))
					(define NTH
						'(mpbird (sylc bkS_nthSucc (Lsyl anl anl) (Lsyl anr anl)) (Lsyl anl (Lsyl anl anr))))
					`(exp
						(!! eximd y
							(!! eximd u
								(exp (iand (iand ,NTH (Lsyl anr (Lsyl anl anr))) (Lmpd (Lsyl anr anr) (Lsyl ,EI anl))))))))))
		(def F local bkS_sixP ((g r e set) (K T class)) wff #"paLT T (ms K) -> bkS_savE g r e (ms K) T")
		(theorem F bkS_sixPCong ((g r e set) (K T T2 class))
			#"T = T2 -> (bkS_sixP g r e K T <-> bkS_sixP g r e K T2)"
			'(imeqd word_ltCongL bkS_savECong))
		(theorem F bkS_sixInd ((bound y0 u0 k set) (g r1 r q q1 e set) (T class))
			#"pNat k /\ zOp y0 r1 r /\ ir_look g y0 u0 /\ zOp u0 q q1 /\ bkS_savR g r1 q1 e k -> pNat T -> bkS_sixP g r e k T"
			(fresh
				(begin (define NK (bks-an 4)) (define Z1 (list 'Lsyl 'anr (bks-an 3)))
					(define LK (list 'Lsyl 'anr (bks-an 2)))
					(define BASE
						(list 'a1d
							(list 'Lmpd '(Lsyl anr anr)
								(list 'Lmpd '(Lsyl anr anl) (list 'Lmpd LK (list 'sylc 'bkS_savE0 NK Z1))))))
					(define (G X) (list 'Lsyl X '(Lsyl anl anl)))
					(define GETAV
						'(get
							(exp
								(mpbid (Lsyl (imeqd bkS_sbelowCong (Lsyl bkS_savECong (bi2i mSetEq))) anl) anr))))
					(define WB
						(list 'iand '(Lsyl bkS_snatFin (Lsyl anr anl))
							(list 'mpbid (list 'sylc 'ordSucc '(Lsyl anr anl) (G NK)) 'anr)))
					(define AVE (list 'Lmpd WB (list 'Lsyl GETAV (G '(Lsyl anl anr)))))
					(list '!! 'interpIndD 'x 'y 'bkS_sixPCong 'bkS_sixPCong 'bkS_sixPCong 'bkS_sixPCong BASE
						(list 'a1d (list 'exp (list 'Lmpd AVE (list 'sylc 'bkS_savES '(Lsyl anr anl) (G Z1)))))))))
		(theorem F bkS_savS ((bound y0 u0 k q1 set) (g r1 r q e set))
			#"pNat k -> zOp y0 r1 r -> ir_look g y0 u0 -> zOp u0 q q1 -> bkS_savR g r1 q1 e k -> bkS_savR g r q e (ms k)"
			(fresh
				`(exp @ exp @ exp @ exp @ iand
					(!! iald t @ exp @ Lmpd (Lsyl anr anr)
						(sylc bkS_sixInd anl (Lsyl indNatCv (Lsyl anl anr))))
					(mpbird (Lsyl bkS_dropSucc ,(bks-an 4))
						(Lsyl (!! iex q1) (iand (Lsyl anr anr) (Lsyl (!! iex u0) (Lsyl anr anl))))))))
		# Every argument index below `K` of `r` names a list element with a value in `g`
		(def F local bkS_slk ((g r set) (K class) (dummy i u y set)) wff
			#"A. i (word_below K i -> E. y E. u (bk_nth r i y /\ ir_look g y u))")
		(theorem F bkS_slkGet ((bound y u set) (g r set) (K class) (a set))
			#"bkS_slk g r K -> word_below K a -> E. y E. u (bk_nth r a y /\ ir_look g y u)"
			(fresh
				'(get @ exp @ mpbid
					(Lsyl (imeqd bkS_sbelowCong (exeqd @ exeqd @ aneq1d @ Lsyl bkS_LnthCongJ (bi2i mSetEq)))
						anl) anr)))
		(theorem F bkS_slk0 ((bound y u set) (g r set) (Y class))
			#"bkS_slk g r (ms Y) -> pNat Y -> E. y E. u (bk_nth r mz y /\ ir_look g y u)"
			(fresh
				(begin
					(define WB
						'(iand (Lsyl anl anr)
							(mpbird (Lsyl word_ltCongL (Lsyl anr anr))
								(word_ltI (Lsyl anr anl) (Dadd11 (Lsyl anr anl))))))
					`(exp
						(Lmpd (La1i pZeroNat)
							(Lcom12
								(!! eex n (Lcom12 (exp (Lmpd (Lmpd ,WB (Lsyl bkS_slkGet (Lsyl anl anl))) (!! eximd y (!! eximd u (anim1d (bi1d (Lsyl bkS_LnthCongJ (Lsyl anr anr))))))))))))))))
		(theorem F bkS_slkS ((g r r1 y0 set) (Y class))
			#"bkS_slk g r (ms Y) -> pNat Y -> zOp y0 r1 r -> bkS_slk g r1 Y"
			(fresh
				(begin (define NI '(Lsyl indNatCv (Lsyl anl (Lsyl anr anl))))
					(define WB
						(list 'iand '(Lsyl anl anr)
							(list 'mpbird '(Lsyl word_ltCongL (Lsyl anr anr))
								(list 'mpbird (list 'sylc 'ordSucc NI (list 'Lsyl 'anr (bks-an 3))) '(Lsyl anr (Lsyl anr anl))))))
					`(exp
						(exp
							(!! iald i
								(exp (Lmpd (Lsyl pSuccNat (Lsyl indNatCv (Lsyl anl anr))) (Lcom12 (!! eex j (Lcom12 (exp (Lmpd (Lmpd ,WB (Lsyl bkS_slkGet ,(bks-an 4))) (eximd (eximd (anim1d (bi1d (bitrd (Lsyl bkS_LnthCongJ (Lsyl anr anr)) (sylc bkS_nthSucc ,NI ,(list 'Lsyl 'anr (bks-an 2)))))))))))))))))))))
		(theorem F bkS_slkCong ((g r r2 set) (K class)) #"r =s r2 -> (bkS_slk g r K <-> bkS_slk g r2 K)"
			(fresh '(aleqd @ imeq2d @ exeqd @ exeqd @ aneq1d @ Lsyl bkS_LnthCongL (bi2i mSetEq))))
		(theorem F bkS_slistCong ((r r2 set) (K class)) #"r =s r2 -> (bk_list r K <-> bk_list r2 K)"
			(fresh '(aneq2d @ exeqd @ aneq1d @ Lsyl bkS_LdropCongL (bi2i mSetEq))))
		(theorem F bkS_slist0 ((r set)) #"bk_list r mz -> r = cz"
			(fresh
				'(Lsyl
					(!! eex l @ Lsyl (bi1i ir_emptyCz) @ mpbid
						(Lsyl emptyCong (Lsyl (bi1i mSetEq) (Lsyl (bi1i bkS_dropZero) anl))) anr) anr)))
		(theorem F bkS_slistS ((y0 r1 r set) (Y class))
			#"pNat Y -> zOp y0 r1 r -> bk_list r (ms Y) -> bk_list r1 Y"
			(fresh
				'(exp @ exp @ iand (Lsyl anl anl) @ Lmpd (Lsyl anr anr) @ !! eximd l @ anim1d @ bi1d @ Lsyl
					bkS_LshGet (sylc bkS_LshInd (Lsyl anr anl) (Lsyl anl anl)))))
		(theorem F bkS_savRCong ((g r q e r2 q2 e2 set) (K class))
			#"r =s r2 -> q =s q2 -> e =s e2 -> (bkS_savR g r q e K <-> bkS_savR g r2 q2 e2 K)"
			(fresh
				'(exp @ exp @ aneqd
					(aleqd @ imeq2d @ exeqd @ exeqd @ aneqd
						(aneq1d @ Lsyl bkS_LnthCongL @ Lsyl (bi2i mSetEq) (Lsyl anl anl))
						(exeqd @ aneq2d @ Lsyl bkS_LnthCongL @ Lsyl (bi2i mSetEq) anr))
					(bitrd (Lsyl bkS_LdropCongL @ Lsyl (bi2i mSetEq) anr) (Lsyl bkS_LdropCong (Lsyl anr anl))))))
		# From the argument phase at the arguments `r`, every state of the machine ends in the jump to `v` with entry `e`
		(def F local bkS_sjA ((P class) (g x v w r q e set) (dummy b o p s set)) wff
			#"A. p A. b A. s (yT1 p -> b = ir_pair r (ir_kJmp x) -> ir_state p b g w q s -> A. o (ir_out word_V P s o <-> yJmp o v e))")
		(theorem F bkS_sjACong ((P class) (g x v w r q e r2 q2 e2 set))
			#"r =s r2 -> q =s q2 -> e =s e2 -> (bkS_sjA P g x v w r q e <-> bkS_sjA P g x v w r2 q2 e2)"
			(fresh
				'(exp @ exp @ aleqd @ aleqd @ aleqd @ imeq2d @ imeqd
					(Lsyl ir_catEqR @ sylc ir_pairEq (Lsyl (bi2i mSetEq) (Lsyl anl anl)) (La1i mEqId)) @ imeqd
					(Lsyl sem_stCq (Lsyl anr anl)) @ aleqd @ bieqd biidd (Lsyl sem_jmpCe anr))))
		(theorem F bkS_sjAGet ((bound o set) (P class) (g x v w r q e p b s set))
			#"bkS_sjA P g x v w r q e -> yT1 p -> b = ir_pair r (ir_kJmp x) -> ir_state p b g w q s -> A. o (ir_out word_V P s o <-> yJmp o v e)"
			(fresh
				'(Lsyl
					(get @ exp @ mpbid
						(Lsyl (imeq2d @ imeq2d @ imeqd sem_stCs (aleqd @ bieq1d bkS_soutCong)) anl) anr) @
					Lsyl
					(get @ exp @ mpbid
						(Lsyl (aleqd @ imeq2d @ imeqd (Lsyl Teqeq1 (bi2i mSetEq)) (imeq1d sem_stCb)) anl) anr)
					@ get @ exp @ mpbid (Lsyl (aleqd @ aleqd @ imeqd sem_t1C @ imeq2d @ imeq1d sem_stCp) anl)
					anr)))
		(def F local bkS_sjQ ((P class) (g x v w set) (K class) (dummy e q r set)) wff
			#"A. r A. q (bk_list r K -> bkS_slk g r K -> E. e (bkS_savR g r q e K /\ bkS_sjA P g x v w r q e))")
		(theorem F bkS_sjQCong ((P class) (g x v w set) (K K2 class))
			#"K = K2 -> (bkS_sjQ P g x v w K <-> bkS_sjQ P g x v w K2)"
			(fresh
				'(aleqd @ aleqd @ imeqd (aneqd bNatCong (exeqd @ aneq1d bkS_LdropCongJ)) @ imeqd
					(aleqd @ imeq1d @ aneq2d ordLtCongR) @ exeqd @ aneq1d @ aneqd
					(aleqd @ imeqd (aneq2d ordLtCongR) (exeqd @ exeqd @ aneq2d @ exeqd @ aneq1d Teqeq2))
					bkS_LdropCongJ)))
		(theorem F bkS_sjQGet ((bound e set) (P class) (g x v w r q set) (K class))
			#"bkS_sjQ P g x v w K -> bk_list r K -> bkS_slk g r K -> E. e (bkS_savR g r q e K /\ bkS_sjA P g x v w r q e)"
			(fresh
				'(Lsyl
					(get @ exp @ mpbid
						(Lsyl
							(imeq2d @ imeq2d @ exeqd @ aneqd
								(Lmpd (La1i eqid) @ sylc bkS_savRCong (La1i eqid) Lid)
								(Lmpd (La1i eqid) @ sylc bkS_sjACong (La1i eqid) Lid)) anl) anr)
					(get @ exp @ mpbid
						(Lsyl
							(aleqd @ imeqd bkS_slistCong @ imeqd bkS_slkCong @ exeqd @ aneqd
								(Lmpd (La1i eqid) @ Lmpd (La1i eqid) bkS_savRCong)
								(Lmpd (La1i eqid) @ Lmpd (La1i eqid) bkS_sjACong)) anl) anr))))
		(theorem F bkS_sjInd ((P class) (g x v w set) (K class))
			#"ir_look g x v -> pNat K -> bkS_sjQ P g x v w K"
			(fresh
				(begin
					(define AV0
						'(iand
							(iald
								(exp (sylc absurd (Lsyl ordZeroLeast (Lsyl indNatCv (Lsyl anl anr))) (Lsyl anr anr))))
							(La1i (mpbir bkS_dropZero mEqId))))
					(define RK0
						(list 'bkS_drKJmp 'ir_setIsSet (list 'Lsyl 'bkS_slkEq (list 'Lsyl (bks-an 2) 'anr))))
					(define BEQ0
						(list 'mEqTrd '(Lsyl anr anl)
							(list 'sylc 'ir_pairEq
								(list 'Lsyl 'bkS_slist0 (list 'Lsyl 'anr (list 'Lsyl 'anl (list 'Lsyl 'anr (bks-an 3)))))
								'(La1i mEqId))))
					(define JA0
						`(!! iald p
							(!! iald b
								(!! iald s (exp (exp (exp (!! iald o (Lmpd anr (Lmpd ,BEQ0 (Lmpd (Lsyl anr ,(bks-an 2)) (Lsyl ,RK0 ,(bks-an 3)))))))))))))
					(define BASE
						`(!! iald r
							(!! iald q
								(exp (exp (!! put e (exp (iand (mpbird (Lmpd anl (Lmpd (La1i eqid) (Lmpd (La1i eqid) (La1i bkS_savRCong)))) ,AV0) (mpbird (Lmpd anl (Lmpd (La1i eqid) (Lmpd (La1i eqid) (La1i bkS_sjACong)))) ,JA0)))))))))
					(define NY (list 'Lsyl 'anr (bks-an 3))) (define (C3 X) (list 'Lsyl X (bks-an 3)))
					(define (C4 X) (list 'Lsyl X (bks-an 4))) (define Z3 '(Lsyl anr anl))
					(define IHR
						(list 'Lmpd (list 'Lmpd Z3 (list 'sylc 'bkS_slkS (C3 'anr) (C3 NY)))
							(list 'sylc 'bkS_sjQGet (C3 (list 'Lsyl 'anr (bks-an 2)))
								(list 'Lmpd (C3 '(Lsyl anr anl)) (list 'sylc 'bkS_slistS (C3 NY) Z3)))))
					(define Z4 (list 'Lsyl 'anr (bks-an 2)))
					(define LOOK4 (list 'Lsyl 'anr (list 'Lsyl 'anr (bks-an 3))))
					(define AVR
						(list 'Lmpd '(Lsyl anl anr)
							(list 'Lmpd '(Lsyl anr anl) (list 'Lmpd LOOK4 (list 'sylc 'bkS_savS (C4 NY) Z4)))))
					(define MQ
						(list 'sylc 'opUnique (list 'Lsyl 'anr (bks-an 3))
							(list 'Lsyl '(Lsyl anr anl) (bks-an 4))))
					(define H1
						(list 'exp
							(list 'exp
								(list 'exp (list 'Lsyl 'eal (list 'Lmpd (list 'mpbid (list 'Lsyl 'sem_stCq MQ) 'anr) (list 'Lmpd '(Lsyl anr anl) (list 'Lmpd (list 'Lsyl 'anr (bks-an 2)) (list 'Lsyl 'bkS_sjAGet (list 'Lsyl '(Lsyl anr anr) (bks-an 4)))))))))))
					(define RARG
						(list 'bkS_drArg 'ir_setIsSet 'ir_setIsSet '(ir_pairIsSet ir_n2IsSet ir_setIsSet)
							(list 'Lsyl 'bkS_slkEq LOOK4) H1))
					(define BEQ1
						(list 'mEqTrd '(Lsyl anr anl)
							(list 'sylc 'ir_pairEq (list 'Lsyl '(bi1i ir_pairOp) (list 'Lsyl Z4 (bks-an 3)))
								'(La1i mEqId))))
					(define JA
						`(!! iald p
							(!! iald b
								(!! iald s (exp (exp (exp (!! iald o (Lmpd anr (Lmpd ,BEQ1 (Lmpd (Lsyl anr ,(bks-an 2)) (Lsyl ,RARG ,(bks-an 3)))))))))))))
					`(!! interpIndD k y bkS_sjQCong bkS_sjQCong bkS_sjQCong bkS_sjQCong ,BASE
						(exp
							(!! iald r
								(!! iald q (exp (exp (Lmpd (sylc bkS_slk0 anr ,NY) (Lcom12 (!! eex y1 (!! eex u1 (Lcom12 (exp (Lmpd (Lsyl bkS_snth0E (Lsyl anl anr)) (Lcom12 (!! eex r1 (Lcom12 (exp (Lmpd (La1i orderedPairExists) (Lcom12 (!! eex q1 (Lcom12 (exp (Lmpd ,IHR (!! eximd e (exp (iand ,AVR ,JA)))))))))))))))))))))))))))))
		(theorem F bkS_srcJmp ((P class) (x v A t g w s z n set) (bound i y u q o set))
			#"zEmpty z -> zEmpty n -> ir_look g x v -> bk_list A (bk_len A) -> A. i (word_below (bk_len A) i -> E. y E. u (bk_nth A i y /\ ir_look g y u)) -> t = ir_jmp x A -> ir_state z t g w n s -> E. q (bk_argv g A w q /\ A. o (ir_out word_V P s o <-> yJmp o v q))"
			(fresh
				(begin (define (HP X) (list 'Lsyl X 'anl)) (define (H2P X) (list 'Lsyl X '(Lsyl anl anl)))
					(define N (list 'Lsyl 'anr (bks-an 5))) (define LI (list 'Lsyl 'anr (bks-an 3)))
					(define GET
						(list 'Lmpd (HP (list 'Lsyl 'anr (bks-an 2)))
							(list 'sylc 'bkS_sjQGet
								(list 'sylc 'bkS_sjInd (HP (list 'Lsyl 'anr (bks-an 4))) (list 'Lsyl 'anl (HP LI)))
								(HP LI)))) (define ZM0 '(Lsyl anr anl))
					(define ARGV
						(list 'iand '(Lsyl anl (Lsyl anl anr))
							(list '!! 'put 'l
								(list 'exp (list '!! 'put 'n9 (list 'exp (list 'iand '(mpbird (Lsyl bkS_LdropCong (Lsyl anl anr)) (Lsyl (Lsyl anr (Lsyl anl anr)) (Lsyl anr anr))) (list 'iand (list 'mpbird '(bitrd (Lsyl opCongB anl) (Lsyl opCongP (Lsyl anl anr))) (list 'Lsyl ZM0 '(Lsyl anr anr))) (list 'mpbird '(Lsyl emptyCong anl) (list 'Lsyl (H2P N) '(Lsyl anr anr)))))))))))
					(define NN
						(list 'sylc 'bkS_demptyEq (list 'Lsyl 'anr (bks-an 4)) (list 'Lsyl (H2P N) (bks-an 5))))
					(define MM0
						(list 'sylc 'opUnique
							(list 'mpbid (list 'Lsyl 'opCongB NN) (list 'Lsyl 'anr (bks-an 3)))
							(list 'Lsyl ZM0 (bks-an 5))))
					(define HJ
						(list 'exp
							(list 'exp
								(list 'exp (list 'Lsyl 'eal (list 'Lmpd (list 'mpbid (list 'Lsyl 'sem_stCq MM0) 'anr) (list 'Lmpd '(Lsyl anr anl) (list 'Lmpd (list 'Lsyl 'anr (bks-an 2)) (list 'Lsyl 'bkS_sjAGet (list 'Lsyl '(Lsyl anr anr) (bks-an 5)))))))))))
					(define MAIN
						(list 'Lmpd (H2P 'anr)
							(list 'Lmpd (H2P '(Lsyl anr anl))
								(list 'Lmpd (H2P (bks-an 6)) (list 'bkS_drJmp 'ir_setIsSet 'ir_setIsSet HJ)))))
					`(exp
						(exp
							(exp
								(exp (exp (exp (Lmpd (La1i orderedPairExists) (Lcom12 (!! eex m0 (Lcom12 (exp (Lmpd ,GET (!! eximd q (exp (iand ,ARGV (!! iald o ,MAIN)))))))))))))))))))))
