# Transpiled from power.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (r111 power)
	(import (owl toplevel)
		(core file)
		(core mm1))
	(export F)
	(begin
		(define F (unit "power.mm1"))
		(frozen F "out/frozen/r111-graph.mmu" "../work/R0.2c/word/graph.mm0")
		(set-option F extra-args refine-extra-args)
		(frozen F "out/frozen/r111-ring.mmu" "../work/R0.2c/transport/ring.mm0")
		(set-option F extra-args refine-extra-args)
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
