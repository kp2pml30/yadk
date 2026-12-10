# Transpiled from R0.2c/binders/binders.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (base R0.2c binders binders)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (base R0.2c binders base) F) R0.2c/binders/base:))
	(export F)
	(begin
		(define F (unit "R0.2c/binders/binders.mm1"))
		(import-unit F R0.2c/binders/base:F)
		(theorem F bEx ((bound x set) (P (wff x))) #"pEx x P <-> E. x (finiteNat x /\ P)"
			'(noteqi @ aleqi @ bicom notan2))
		(theorem F pub pAx6 ((A class) (bound x set)) #"pNat A -> pEx x (x = A)"
			'(bi2i bEx))
		(theorem F bSym ((A B class)) #"A = B -> B = A"
			'(!! alimi i bicom))
		(theorem F bTr ((A B C class)) #"A = B -> B = C -> A = C"
			'(exp @ mEqTrd anl anr))
		(theorem F pub pAx7 ((A B C class)) #"A = B -> A = C -> B = C"
			'(Lsyl bTr bSym))
		(theorem F bEq2 ((A B C class)) #"A = B -> (C = A <-> C = B)"
			'(ibid (Lcom12 bTr) (Lsyl (Lcom12 bTr) bSym)))
		(theorem F bEl1 ((A B C class)) #"A = B -> (pEl A C <-> pEl B C)"
			'(!! exeqd i @ aneq1d bEq2))
		(theorem F pub pAx8 ((A B C class)) #"A = B -> pEl A C -> pEl B C"
			'(bi1d bEl1))
		(theorem F bFin ((x y set)) #"x =s y -> (finiteNat x <-> finiteNat y)"
			(fresh '(!! exeqd C @ aneqd elemEq (!! aleqd I @ imeq2d elemEq))))
		(theorem F bElCv ((x set) (C class)) #"pEl x C <-> x ec. C"
			(fresh
				'(ibii (!! eex y @ sylc ax_8b (Lsyl (bi1i mSetEq) anl) anr)
					(!! put y @ exp @ iand (Lsyl (bi2i mSetEq) anl) (sylc (Lsyl ax_8b eqcom) anl anr)))))
		(theorem F bEqAt ((y set) (A class) (x set)) #"y = A -> (x = A <-> x =s y)"
			'(syl6bb mSetEq @ bicomd bEq2))
		(theorem F bBound ((y set) (A class) (bound x set) (P (wff x)))
			#"y = A -> A. x (x =s y -> P) -> pAll x (x = A -> P)"
			'(!! alimd x @ syl6 ax_1 @ imim1d @ bi1d bEqAt))
		(theorem F bAx12At ((y set) (A class) (bound x set) (P (wff x)))
			#"y = A -> x = A -> P -> pAll x (x = A -> P)"
			'(exp @ syld (Lsyl ax_12 (imp @ bi1d bEqAt)) (anwl bBound)))
		(theorem F pub pAx12 ((A class) (bound x set) (P (wff x)))
			#"pNat A -> x = A -> P -> pAll x (x = A -> P)"
			'(!! eex y @ Lsyl bAx12At anr))
		(theorem F bAbsAt ((y set) (bound x set) (P (wff x))) #"y ec. {x | P} <-> A. x (x =s y -> P)"
			'(bitr ax_clab (!! mEval z @ !! aleqd x @ imeq1d eqeq2)))
		(theorem F bInnerF ((x y set) (P wff))
			#"finiteNat y -> (x =s y -> finiteNat x /\ P) -> finiteNat x -> x = y -> P"
			'(La1i @ Lsyl ax_1 @ syl5 (bi1i mSetEq) (imim2i anr)))
		(theorem F bInnerR ((x y set) (P wff))
			#"finiteNat y -> (finiteNat x -> x = y -> P) -> x =s y -> finiteNat x /\ P"
			'(exp @ exp @ iand (sylc (bi2d bFin) anr anll)
				(Lmpd (Lsyl (bi2i mSetEq) anr) (Lmpd (sylc (bi2d bFin) anr anll) anlr))))
		(theorem F bInner ((y set) (bound x set) (P (wff x)))
			#"finiteNat y -> (y ec. pAb x P <-> pAll x (x = y -> P))"
			'(syl5bb bAbsAt @ !! aleqd x @ ibid bInnerF bInnerR))
		(theorem F bElRep ((y set) (A C class)) #"y = A -> (pEl A C <-> y ec. C)"
			'(syl6bb bElCv @ bicomd bEl1))
		(theorem F bForMem ((A C class) (bound y set)) #"pEl A C -> pAll y (y = A -> y ec. C)"
			'(!! iald y @ a1d @ Lcom12 @ bi1d bElRep))
		(theorem F bFromMem ((A C class) (bound y set)) #"pNat A -> pAll y (y = A -> y ec. C) -> pEl A C"
			'(Lcom12 @ syl6 (bi1i exbi) @ Lsyl exim @ !! alimi y @ exp @ Lmpd (Lmpd anrr (Lmpd anrl anl))
				(Lsyl (bi2d bElRep) anrr)))
		(theorem F pub pElab ((A class) (bound x set) (P (wff x)))
			#"pNat A -> (pEl A (pAb x P) <-> pSb A x P)"
			'(bitrd (ibid (La1i (!! bForMem y)) (!! bFromMem y)) (La1i @ !! aleqi y @ imeq2a @ imeq2d bInner)))
		(def F bSingle ((A class) (dummy x set)) class #"pAb x (x = A)")
		(def F bRep ((C class) (y set)) wff #"finiteNat y /\ pEqs C (bSingle y)")
		(def F pThe ((C class) (dummy i y set)) class #"{i | E. y (bRep C y /\ i es. y)}")
		(theorem F bEqSet1 ((x y set) (A class)) #"x =s y -> (x = A <-> y = A)"
			'(Lsyl (ibid pAx7 (Lsyl pAx7 bSym)) (bi2i mSetEq)))
		(theorem F bSingleAt ((y set) (A class)) #"finiteNat y -> (pEl y (bSingle A) <-> y = A)"
			'(syl5bb (bitr bElCv (!! mBeta x @ aneqd bFin bEqSet1)) bian1))
		(theorem F bPEval ((C D class) (y set)) #"pEqs C D -> finiteNat y -> (pEl y C <-> pEl y D)"
			'(!! get x @ bi1d @ imeqd bFin (bieqd (Lsyl bEl1 (bi2i mSetEq)) (Lsyl bEl1 (bi2i mSetEq)))))
		(theorem F bCEval ((A B class) (i set)) #"A = B -> (i ec. A <-> i ec. B)"
			'(!! get j @ bi1d @ bieqd (ibid ax_8b (Lsyl ax_8b eqcom)) (ibid ax_8b (Lsyl ax_8b eqcom))))
		(theorem F bEvalSingle ((C A class) (y set))
			#"pEqs C (bSingle A) -> finiteNat y -> (pEl y C <-> y = A)"
			'(exp @ bitrd (Lmpd anr (Lsyl bPEval anl)) (Lsyl bSingleAt anr)))
		(theorem F bRepEq ((C A class) (y set)) #"pEqs C (bSingle A) -> bRep C y -> y = A"
			'(exp @ Lmpd (mpbiri mEqId (sylc bEvalSingle anrr anrl)) (bi1d @ sylc bEvalSingle anl anrl)))
		(theorem F bSingleCong ((A B class) (i set)) #"A = B -> (pEl i (bSingle A) <-> pEl i (bSingle B))"
			'(bitr3g (bicom @ bitr bElCv (!! mBeta x @ aneqd bFin bEqSet1))
				(bicom @ bitr bElCv (!! mBeta x @ aneqd bFin bEqSet1)) (aneq2d bEq2)))
		(theorem F bHasRep ((A C class) (y set)) #"y = A -> pEqs C (bSingle A) -> pEqs C (bSingle y)"
			'(!! alimd i @ imim2d @ bi2d @ bieq2d bSingleCong))
		(theorem F bTheAt ((C class) (i set) (bound y set)) #"i ec. pThe C <-> E. y (bRep C y /\ i es. y)"
			'(!! mBeta j @ !! exeqd y @ aneq2d elemEq))
		(theorem F bBitsF ((C A class) (i set) (bound y set))
			#"pEqs C (bSingle A) -> E. y (bRep C y /\ i es. y) -> i ec. A"
			'(Lcom12 @ !! eex y @ exp @ Lmpd (Lsyl (bi2i mMember) anlr)
				(bi1d @ Lsyl bCEval @ sylc bRepEq anr anll)))
		(theorem F bBitsRAt ((C A class) (i set) (bound y set))
			#"(finiteNat y /\ y = A) -> pEqs C (bSingle A) -> i ec. A -> E. y (bRep C y /\ i es. y)"
			'(exp @ exp @ Lsyl (!! iex y) @ iand (iand (anwl anll) (sylc bHasRep (anwl anlr) anlr))
				(Lsyl (bi1i mMember) @ Lmpd anr (bi2d @ Lsyl bCEval (anwl anlr)))))
		(theorem F bBitsR ((C A class) (i set)) #"pNat A -> pEqs C (bSingle A) -> i ec. A -> i ec. pThe C"
			'(!! eex y @ syl6 (syl6ibr (!! bTheAt y) Lid) (!! bBitsRAt y)))
		(theorem F pub pTheid ((C A class) (bound x set)) #"pNat A -> pEqs C (pAb x (x = A)) -> pThe C = A"
			'(exp @ !! iald i @ ibid (Lsyl (syl5bi (!! bTheAt y) (!! bBitsF y)) anr) (imp bBitsR)))
		(theorem F bNoBits ((C class) (bound y set) (i set)) #"~E. y bRep C y -> ~i ec. pThe C"
			'(con3 @ Lsyl (!! eximi y anl) @ bi1i bTheAt))
		(theorem F pub pThe0 ((C class) (bound x y set)) #"~pEx y (pEqs C (pAb x (x = y))) -> pThe C = mz"
			'(Lsyl (!! iald i @ ibid (Lsyl absurd @ !! bNoBits y) (La1i @ absurd mNoBits)) (con3 @ bi2i bEx)))
		(theorem F bNatCv ((y set)) #"finiteNat y -> pNat y"
			'(!! put n @ exp @ iand (sylc (bi2d bFin) anl anr) (Lsyl (bi2i mSetEq) anl)))
		(theorem F bNatCong ((A B class)) #"A = B -> (pNat A <-> pNat B)"
			'(!! exeqd n @ aneq2d bEq2))
		(theorem F bNatZero () #"pNat mz"
			'(!! eximi z (iand finiteZero mZeroBridge) emptySet))
		(theorem F bThePos ((C class) (bound y set)) #"E. y (bRep C y) -> pNat (pThe C)"
			'(!! eex y @ Lmpd (Lsyl bNatCv anl)
				(Lsyl (bi2d bNatCong) @ sylc (!! pTheid x) (Lsyl bNatCv anl) anr)))
		(theorem F pub pTheNat ((C class)) #"pNat (pThe C)"
			'(cases (!! bThePos y) (mpbiri bNatZero (Lsyl bNatCong @ Lsyl (!! pThe0 x y) (con3 @ bi1i bEx)))))
		(theorem F pub pAx12Raw ((A class) (bound x set) (P (wff x))) #"x = A -> P -> pAll x (x = A -> P)"
			'(!! eex y (exp @ Lmpd anr @ Lsyl (! bAx12At y A x P) (sylc (bi2d bEqSet1) anl anr)) ax_6))))
