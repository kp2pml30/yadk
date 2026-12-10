# Transpiled from R1.1.1/power.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (hello R1.1.1 power)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (base R0.2c word graph) F) R0.2c/word/graph:)
		(prefix (only (base R0.2c transport ring) F) R0.2c/transport/ring:))
	(export F)
	(begin
		(define F (unit "R1.1.1/power.mm1"))
		(import-unit F R0.2c/word/graph:F)
		(import-unit F R0.2c/transport/ring:F)
		(def F word_scale ((B class) (x y set)) wff #"y = pMul x B")
		(def F word_scaleCode ((B class) (p set) (dummy x y set)) wff
			#"E. x E. y (zOp x y p /\ word_scale B x y)")
		(def F word_scaleGraph ((B class) (dummy p set)) class #"{p | word_scaleCode B p}")
		(def F word_power ((B class) (i v set) (dummy u set)) wff
			#"E. u (u = ms mz /\ foldVal u (word_scaleGraph B) i v)")
		(theorem F pub word_powerZero ((B class) (bound i u set)) #"zEmpty i -> u = ms mz -> word_power B i u"
			(fresh
				'(exp @ !! put t @ exp @ iand (mEqTrd (Lsyl (bi2i mSetEq) anl) anrr)
					(mpbird (Lsyl foldZeroEq anrl) (Lsyl eqcom anl)))))))
