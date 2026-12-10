# Transpiled from R0.2c/ops/ops.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (base R0.2c ops ops)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (base R0.2c ops terms) F) R0.2c/ops/terms:))
	(export F)
	(begin
		(define F (unit "R0.2c/ops/ops.mm1"))
		(import-unit F R0.2c/ops/terms:F)
		(theorem F opsUse ((bound x set) (G Q wff) (P (wff x)) (n #"G -> E. x P") (h #"(G /\ P) -> Q"))
			#"G -> Q"
			'(Lmpd n @ !! opsElim x @ exp h))
		(theorem F opsUseNat
			((bound x set) (G Q wff) (A class) (n #"G -> pNat A") (h #"(G /\ (finiteNat x /\ x = A)) -> Q"))
			#"G -> Q"
			'(!! opsUse x n h))
		(theorem F opsUseSucc ((x set) (bound y set) (G Q wff) (h #"(G /\ zSucc x y) -> Q")) #"G -> Q"
			'(!! opsUse y (La1i successorExists) h))
		(theorem F opsUseZero ((bound e set) (G Q wff) (h #"(G /\ zEmpty e) -> Q")) #"G -> Q"
			'(!! opsUse e (La1i emptySet) h))
		(theorem F opsUsePlus
			((x set) (bound y c set) (G Q (wff y)) (fy #"G -> finiteNat y") (h #"(G /\ zPlus x y c) -> Q"))
			#"G -> Q"
			'(!! opsUse c (Lsyl plusTotal fy) h))
		(theorem F opsUseTimes
			((bound x y c set) (G Q (wff x y)) (fx #"G -> finiteNat x") (fy #"G -> finiteNat y")
				(h #"(G /\ zTimes x y c) -> Q"))
			#"G -> Q"
			'(!! opsUse c (sylc timesTotal fx fy) h))
		(theorem F opsNatI ((bound c set) (A class) (G (wff c)) (f #"G -> finiteNat c") (h #"G -> c = A"))
			#"G -> pNat A"
			'(Lsyl (!! iex c) (iand f h)))
		(theorem F pub pZeroNat () #"pNat mz"
			(fresh '(!! eximi e (iand finiteZero mZeroBridge) emptySet)))
		(theorem F pub pSuccNat ((A class)) #"pNat A -> pNat (ms A)"
			(fresh
				'(!! eex x @ !! opsUseSucc y @ !! opsNatI y (sylc finiteStep anll anr)
					(mEqTrd (Lsyl mSuccBridge anr) (mSuccEqd anlr)))))
		(theorem F pub pAddNat ((A B class)) #"pNat A -> pNat B -> pNat (pAdd A B)"
			(fresh
				'(exp @ !! opsUseNat x anl @ !! opsUseNat y anlr @ !! opsUsePlus y c anrl @ !! opsNatI c
					(sylc pPlusFinite (anwll anrl) anr)
					(!! opsAddPick x y c (anwll anrr) (anwl anrr) (anwl anrl) anr))))
		(theorem F pub pMulNat ((A B class)) #"pNat A -> pNat B -> pNat (pMul A B)"
			(fresh
				'(exp @ !! opsUseNat x anl @ !! opsUseNat y anlr @ !! opsUseTimes x y c (anwl anrl) anrl @ !!
					opsNatI c (sylc pTimesFinite (anwll anrl) anr)
					(!! opsMulPick x y c (anwll anrr) (anwl anrr) (anwll anrl) (anwl anrl) anr))))
		(theorem F opsSame
			((x y set) (A B class) (G wff) (lx #"G -> x = A") (ly #"G -> y = B") (e #"G -> A = B"))
			#"G -> x =s y"
			'(Lsyl (bi1i mSetEq) (mEqTrd lx (mEqTrd e (opsSym ly)))))
		(theorem F opsLabels
			((x y set) (A B class) (G wff) (lx #"G -> x = A") (ly #"G -> y = B") (e #"G -> x =s y"))
			#"G -> A = B"
			'(mEqTrd (opsSym lx) (mEqTrd (Lsyl (bi2i mSetEq) e) ly)))
		(theorem F opsSucTag ((x y set) (A class) (G wff) (sx #"G -> zSucc x y") (lx #"G -> x = A"))
			#"G -> y = ms A"
			'(mEqTrd (Lsyl mSuccBridge sx) (mSuccEqd lx)))
		(theorem F opsNonzero
			((x y z set) (A class) (G wff) (lx #"G -> x = A") (sy #"G -> zSucc x y") (ez #"G -> zEmpty z"))
			#"G -> ~ ms A = mz"
			'(mtd (Lsyl succNonzero sy) @ exp @ mpbird
				(Lsyl emptyArg (opsSame (opsSucTag (anwl sy) (anwl lx)) (Lsyl mZeroBridge (anwl ez)) anr))
				(anwl ez)))
		(theorem F pub pPeano1 ((A class)) #"pNat A -> ~ ms A = mz"
			(fresh '(!! eex x @ !! opsUseSucc y @ !! opsUseZero z @ opsNonzero anllr anlr anr)))
		(theorem F opsInj
			((x y u v set) (A B class) (G wff) (lx #"G -> x = A") (ly #"G -> y = B") (su #"G -> zSucc x u")
				(sv #"G -> zSucc y v"))
			#"G -> (ms A = ms B <-> A = B)"
			'(ibid
				(exp @ opsLabels (anwl lx) (anwl ly) @ sylc succInjective (anwl su) @ mpbird
					(Lsyl suR (opsSame (opsSucTag (anwl su) (anwl lx)) (opsSucTag (anwl sv) (anwl ly)) anr))
					(anwl sv)) (La1i (mSuccEqd Lid))))
		(theorem F pub pPeano2 ((A B class)) #"pNat A -> pNat B -> (ms A = ms B <-> A = B)"
			(fresh
				'(exp @ !! opsUseNat x anl @ !! opsUseNat y anlr @ !! opsUseSucc u @ !! opsUseSucc v @ opsInj
					(anw3l anrr) (anwll anrr) anlr anr)))
		(theorem F opsAddBase
			((bound x z c set) (G (wff x z c)) (A class) (lx #"G -> x = A") (ez #"G -> zEmpty z")
				(t #"G -> zPlus x z c"))
			#"G -> pAdd A mz = A"
			'(mEqTrd (opsSym (!! opsAddPick x z c lx (Lsyl mZeroBridge ez) (Lsyl finiteZero ez) t))
				(mEqTrd (Lsyl (bi2i mSetEq) (mpbid (Lsyl plusZero ez) t)) lx)))
		(theorem F opsMulBase
			((bound x z c set) (G (wff x z c)) (A class) (lx #"G -> x = A") (fx #"G -> finiteNat x")
				(ez #"G -> zEmpty z") (t #"G -> zTimes x z c"))
			#"G -> pMul A mz = mz"
			'(mEqTrd (opsSym (!! opsMulPick x z c lx (Lsyl mZeroBridge ez) fx (Lsyl finiteZero ez) t))
				(Lsyl mZeroBridge (mpbid (Lsyl timesZero ez) t))))
		(theorem F pub pAdd0 ((A class)) #"pNat A -> pAdd A mz = A"
			(fresh
				'(!! eex x @ !! opsUseZero z @ !! opsUsePlus z c (Lsyl finiteZero anr) @ !! opsAddBase x z c
					anllr anlr anr)))
		(theorem F pub pMul0 ((A class)) #"pNat A -> pMul A mz = mz"
			(fresh
				'(!! eex x @ !! opsUseZero z @ !! opsUseTimes x z c anll (Lsyl finiteZero anr) @ !! opsMulBase
					x z c anllr an3l anlr anr)))
		(theorem F opsAddStep
			((bound x y d u v set) (G (wff x y d u v)) (A B class) (lx #"G -> x = A") (ly #"G -> y = B")
				(fy #"G -> finiteNat y") (sd #"G -> zSucc y d") (old #"G -> zPlus x y u")
				(sv #"G -> zSucc u v"))
			#"G -> pAdd A (ms B) = ms (pAdd A B)"
			'(mEqTrd
				(opsSym
					(!! opsAddPick x d v lx (opsSucTag sd ly) (sylc finiteStep fy sd)
						(sylc (!! plusNext y u d v) sd (iand old sv))))
				(opsSucTag sv (!! opsAddPick x y u lx ly fy old))))
		(theorem F pub pAddS ((A B class)) #"pNat A -> pNat B -> pAdd A (ms B) = ms (pAdd A B)"
			(fresh
				'(exp @ !! opsUseNat x anl @ !! opsUseNat y anlr @ !! opsUseSucc d @ !! opsUsePlus y u
					(anwl anrl) @ !! opsUseSucc v @ !! opsAddStep x y d u v (anw4l anrr) (anw3l anrr)
					(anw3l anrl) anllr anlr anr)))
		(theorem F opsTimesNext ((bound x y d u v set))
			#"zSucc y d -> (zTimes x y u /\ zPlus u x v) -> zTimes x d v"
			'(exp @ sylc (bi2d @ !! timesSucc x y d v u) anl (Lsyl (!! iex u) anr)))
		(theorem F opsMulStep
			((bound x y d u v set) (G (wff x y d u v)) (A B class) (lx #"G -> x = A") (ly #"G -> y = B")
				(fx #"G -> finiteNat x") (fy #"G -> finiteNat y") (sd #"G -> zSucc y d")
				(old #"G -> zTimes x y u") (sv #"G -> zPlus u x v"))
			#"G -> pMul A (ms B) = pAdd (pMul A B) A"
			'(mEqTrd
				(opsSym
					(!! opsMulPick x d v lx (opsSucTag sd ly) fx (sylc finiteStep fy sd)
						(sylc (!! opsTimesNext x y d u v) sd (iand old sv))))
				(!! opsAddPick u x v (!! opsMulPick x y u lx ly fx fy old) lx fx sv)))
		(theorem F pub pMulS ((A B class)) #"pNat A -> pNat B -> pMul A (ms B) = pAdd (pMul A B) A"
			(fresh
				'(exp @ !! opsUseNat x anl @ !! opsUseNat y anlr @ !! opsUseSucc d @ !! opsUseTimes x y u
					(anwll anrl) (anwl anrl) @ !! opsUsePlus x v (anw3l anrl) @ !! opsMulStep x y d u v
					(anw4l anrr) (anw3l anrr) (anw4l anrl) (anw3l anrl) anllr anlr anr)))))
