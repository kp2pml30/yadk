# Transpiled once from R1.1.1/power.mm1 at a6fb92bbe262; this is the source
(define-library (logic word power)
	(import (owl toplevel)
		(core file)
		(prefix (only (logic nat peano graph) F) logic/nat/peano/graph:)
		(prefix (only (logic nat peano transport ring) F) logic/nat/peano/transport/ring:))
	(export F)
	(begin
		(define F (unit "logic/word/power"))
		(import-unit F logic/nat/peano/graph:F)
		(import-unit F logic/nat/peano/transport/ring:F)
		(def F word_scale ((B class) (x y set)) wff #"y = pMul x B")
		(def F word_scaleCode ((B class) (p set) (dummy x y set)) wff
			#"E. x E. y (zOp x y p /\ word_scale B x y)")
		(def F word_scaleGraph ((B class) (dummy p set)) class #"{p | word_scaleCode B p}")
		(def F word_power ((B class) (i v set) (dummy u set)) wff
			#"E. u (u = ms mz /\ foldVal u (word_scaleGraph B) i v)")
		(theorem F pub word_powerZero ((B class) (bound i u set)) #"zEmpty i -> u = ms mz -> word_power B i u"
			'(exp @ !! put t @ exp @ iand (mEqTrd (Lsyl (bi2i mSetEq) anl) anrr)
				(mpbird (Lsyl foldZeroEq anrl) (Lsyl eqcom anl))))))
