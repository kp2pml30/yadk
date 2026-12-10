# Transpiled from R0.2c/word/graph.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (base R0.2c word graph)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (base R0.2c ops ops) F) R0.2c/ops/ops:))
	(export F)
	(begin
		(define F (unit "R0.2c/word/graph.mm1"))
		(import-unit F R0.2c/ops/ops:F)
		(def F paLT ((A B class) (dummy d set)) wff #"E. d (finiteNat d /\ pAdd (ms A) d = B)")
		(def F paQuo ((T M R class) (dummy q set)) wff #"E. q (finiteNat q /\ pAdd (pMul q M) R = T)")
		(def F paRem ((T M R class)) wff #"paLT R M /\ paQuo T M R")
		(theorem F gTr ((A B C class)) #"A = B -> B = C -> A = C"
			'(exp (mEqTrd anl anr)))
		(theorem F gSym ((A B class)) #"A = B -> B = A"
			(fresh '(!! iald i @ bicomd @ !! eal i)))
		(theorem F gLtPick ((bound d set) (A B D class) (h #"pAdd (ms A) D = B"))
			#"(finiteNat d /\ d = D) -> paLT A B"
			'(Lsyl (!! iex d) @ iand anl @ mEqTrd (sylc pAddEq (La1i mEqId) anr) (La1i h)))
		(theorem F pub gLt ((A B D class) (n #"pNat D") (h #"pAdd (ms A) D = B")) #"paLT A B"
			(fresh '(!! eex d (!! gLtPick d h) n)))
		(theorem F gRemPick ((bound q set) (T M R Q class) (h #"pAdd (pMul Q M) R = T"))
			#"(finiteNat q /\ q = Q) -> (finiteNat q /\ pAdd (pMul q M) R = T)"
			'(iand anl @ mEqTrd (sylc pAddEq (sylc pMulEq anr (La1i mEqId)) (La1i mEqId)) (La1i h)))
		(theorem F gQuoPick ((bound q set) (T M R Q class) (h #"pAdd (pMul Q M) R = T"))
			#"(finiteNat q /\ q = Q) -> paQuo T M R"
			'(Lsyl (!! iex q) (!! gRemPick q h)))
		(theorem F pub gWrap
			((A M R T Q class) (h #"A = T") (p #"pAdd (pMul Q M) R = T") (lt #"paLT R M") (n #"pNat Q"))
			#"paRem A M R"
			(fresh '(iani lt @ !! eex q (!! gQuoPick q (gTr p (gSym h))) n)))))
