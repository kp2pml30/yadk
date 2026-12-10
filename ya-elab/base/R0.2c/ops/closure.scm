# Transpiled from R0.2c/ops/closure.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (base R0.2c ops closure)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (base R0.2b arithmetic transport) F) R0.2b/arithmetic/transport:)
		(prefix (only (base R0.2c binders base) F) R0.2c/binders/base:))
	(export F)
	(begin
		(define F (unit "R0.2c/ops/closure.mm1"))
		(import-unit F R0.2b/arithmetic/transport:F)
		(import-unit F R0.2c/binders/base:F)
		(def F local finRange ((dummy a b set)) class #"relationClass a b (finiteNat b)")
		(theorem F opsFiniteEq ((n m set)) #"n =s m -> (finiteNat n <-> finiteNat m)"
			(fresh '(!! exeqd C @ aneqd elemEq (!! aleqd I @ imeq2d elemEq))))
		(theorem F finRangeAt ((a b set)) #"iterEdge a b finRange <-> finiteNat b"
			(fresh '(!! relationAt x y @ La1i opsFiniteEq)))
		(theorem F finStable
			((R class) (z set) (bound v w set) (G wff) (h #"G -> finiteNat z")
				(k #"G -> finiteNat v -> iterEdge v w R -> finiteNat w"))
			#"G -> foldStable z R finRange"
			(fresh
				'(iand (!! iald e @ exp @ Lsyl (bi2i finRangeAt) @ anwl h)
					(!! iald n @ !! iald m @ !! iald v @ !! iald w @ exp @ exp @ exp @ Lsyl (bi2i finRangeAt)
						@ Lmpd anr @ Lmpd (Lsyl (bi1i finRangeAt) anllr) (Lsyl k an3l)))))
		(theorem F finRangeInd ((G wff) (z n r set) (R class) (h #"G -> foldStable z R finRange"))
			#"G -> foldVal z R n r -> finiteNat r"
			'(syl6 (bi1i finRangeAt) (Lsyl foldInduction h)))
		(theorem F pub pPlusFinite ((a b c set)) #"finiteNat a -> zPlus a b c -> finiteNat c"
			(fresh
				'(finRangeInd @ !! finStable v w Lid @ La1i @ exp @ sylc finiteStep anl
					(Lsyl (bi1i ordinalStep) anr))))
		(theorem F pTimesFinFold ((bound e set) (a b c set))
			#"(zEmpty e /\ finiteNat a) -> foldVal e (plusClass a) b c -> finiteNat c"
			(fresh
				'(finRangeInd @ !! finStable v w (Lsyl finiteZero anl) @ La1i @ exp @ sylc pPlusFinite anl
					(Lsyl (bi1i addendStep) anr))))
		(theorem F pub pTimesFinite ((a b c set)) #"finiteNat a -> zTimes a b c -> finiteNat c"
			(fresh '(Lcom12 @ !! eex e @ exp @ Lmpd anlr @ Lsyl pTimesFinFold (iand anll anr))))))
