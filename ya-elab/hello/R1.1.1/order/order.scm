# Transpiled from R1.1.1/order/order.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (hello R1.1.1 order order)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (hello R1.1.1 arith rem) F) R1.1.1/arith/rem:))
	(export F)
	(begin
		(define F (unit "R1.1.1/order/order.mm1"))
		(import-unit F R1.1.1/arith/rem:F)
		(theorem F pub ordLtCongR ((A B C class)) #"B = C -> (paLT A B <-> paLT A C)"
			(fresh '(!! exeqd k @ aneq2d Teqeq2)))
		(theorem F pub ordLtSuccSelf ((A class)) #"pNat A -> paLT A (ms A)"
			'(word_ltI (La1i pZeroNat) (Dadd02 (Lsyl pSuccNat Lid))))
		(theorem F ordSuccUp ((G wff) (A B class) (na #"G -> pNat A") (ab #"G -> paLT A B"))
			#"G -> paLT (ms A) (ms B)"
			(fresh
				'(!! opsUse k ab @ word_ltI (Lsyl indNatCv anrl) @ mEqTrd
					(DaddS1 (Lsyl pSuccNat (anwl na)) (Lsyl indNatCv anrl)) (Tsuceqd anrr))))
		(theorem F ordSuccDown
			((G wff) (A B class) (na #"G -> pNat A") (nb #"G -> pNat B") (ab #"G -> paLT (ms A) (ms B)"))
			#"G -> paLT A B"
			(fresh
				'(!! opsUse k ab @ word_ltI (Lsyl indNatCv anrl) @ mpbid
					(sylc pPeano2 (sylc pAddNat (Lsyl pSuccNat (anwl na)) (Lsyl indNatCv anrl)) (anwl nb))
					(mEqTrd (opsSym (DaddS1 (Lsyl pSuccNat (anwl na)) (Lsyl indNatCv anrl))) anrr))))
		(theorem F pub ordSucc ((A B class)) #"pNat A -> pNat B -> (paLT (ms A) (ms B) <-> paLT A B)"
			'(exp @ ibid (exp @ ordSuccDown anll anlr anr) (exp @ ordSuccUp anll anr)))
		(theorem F pub ordZeroLeast ((A class)) #"pNat A -> ~ paLT A mz"
			(fresh
				'(!! nexd k @ Lsyl (bi2i notan2) @ exp @ mtd
					(Lsyl pPeano1 (sylc pAddNat anl (Lsyl indNatCv anr))) @ exp @ mEqTrd
					(opsSym (DaddS1 anll (Lsyl indNatCv anlr))) anr)))
		(theorem F ordIrreflCong ((A B class)) #"A = B -> (~ paLT A A <-> ~ paLT B B)"
			'(noteqd @ bitrd word_ltCongL ordLtCongR))
		(theorem F pub ordIrrefl ((A class)) #"pNat A -> ~ paLT A A"
			(fresh
				'(!! interpInd x y ordIrreflCong ordIrreflCong ordIrreflCong ordIrreflCong
					(ordZeroLeast pZeroNat) (exp @ mtbird (sylc ordSucc anl anl) anr))))
		(theorem F pub ordNonzero ((A class)) #"pNat A -> ~ A = mz -> paLT mz A"
			(fresh
				'(exp @ Lmpd (Lsyl word_splitNat anl) @ eord (Lsyl absurd anr) @ !! opsElim k @ exp @ word_ltI
					(Lsyl indNatCv anrl) (mEqTrd (Dadd11 (Lsyl indNatCv anrl)) (opsSym anrr)))))
		(theorem F pub ordLtOne ((A class)) #"pNat A -> paLT A (ms mz) -> A = mz"
			(fresh
				'(exp @ Lmpd (Lsyl word_splitNat anl) @ eord (La1i Lid) @ !! opsElim k @ exp @ sylc absurd
					(Lsyl ordZeroLeast (Lsyl indNatCv anrl)) @ ordSuccDown (Lsyl indNatCv anrl)
					(La1i pZeroNat) (mpbid (Lsyl word_ltCongL anrr) anlr))))
		(theorem F pub ordLtOneLaw ((D N class)) #"pNat D -> pNat N -> ~ N = mz -> paLT D (ms mz) -> paLT D N"
			'(exp @ exp @ exp @ mpbird (Lsyl word_ltCongL (sylc ordLtOne an3l anr))
				(sylc ordNonzero anllr anlr)))
		(theorem F ordBoundCases
			((G wff) (A M K class) (na #"G -> pNat A") (nk #"G -> pNat K") (gap #"G -> pAdd (ms A) K = M"))
			#"G -> (ms A = M \/ paLT (ms A) M)"
			(fresh
				'(Lmpd (Lsyl word_splitNat nk) @ eord
					(exp @ orld @ mEqTrd (opsSym (Dadd02 (Lsyl pSuccNat (anwl na)))) @ mEqTrd
						(Lsyl Taddeq2 (opsSym anr)) (anwl gap)) @ !! opsElim k @ exp @ orrd @ word_ltI
					(Lsyl indNatCv anrl) @ mEqTrd (DaddSass (Lsyl pSuccNat (anwl na)) (Lsyl indNatCv anrl)) @
					mEqTrd (Lsyl Taddeq2 (opsSym anrr)) (anwl gap))))
		(theorem F pub ordSuccBound ((A M class)) #"pNat A -> paLT A M -> (ms A = M \/ paLT (ms A) M)"
			(fresh '(exp @ !! opsUse k anr @ ordBoundCases anll (Lsyl indNatCv anrl) anrr)))
		(theorem F ordJoinGap
			((G wff) (A B C K L class) (na #"G -> pNat A") (nk #"G -> pNat K") (nl #"G -> pNat L")
				(e #"G -> pAdd (ms A) K = B") (f #"G -> pAdd (ms B) L = C"))
			#"G -> paLT A C"
			'(word_ltI (sylc pAddNat nk (Lsyl pSuccNat nl)) @ mEqTrd
				(opsSym (Daddass (Lsyl pSuccNat na) nk (Lsyl pSuccNat nl))) @ mEqTrd
				(opsSym (DaddSass (sylc pAddNat (Lsyl pSuccNat na) nk) nl)) @ mEqTrd
				(Lsyl Taddeq1 (Tsuceqd e)) f))
		(theorem F pub ordTrans ((A B C class)) #"pNat A -> paLT A B -> paLT B C -> paLT A C"
			(fresh
				'(exp @ exp @ !! opsUse k anlr @ !! opsUse l anlr @ ordJoinGap (anwll anll)
					(Lsyl indNatCv (anwl anrl)) (Lsyl indNatCv anrl) (anwl anrr) anrr)))))
