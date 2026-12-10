# Transpiled from R0.2b/machine/core.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (base R0.2b machine core)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (base R0.2b library logic) F) R0.2b/library/logic:))
	(export F)
	(begin
		(define F (unit "R0.2b/machine/core.mm1"))
		(import-unit F R0.2b/library/logic:F)
		(def F mz ((dummy x set)) class #"{x | ~ x =s x}")
		(def F ms ((A class) (dummy x set)) class #"{x | x ec. A \/ x = A}")
		(theorem F mEqId ((A class)) #"A = A"
			'(!! ax_gen x Lbiid))
		(theorem F mEqTr ((A B C class) (h #"A = B") (k #"B = C")) #"A = C"
			'(!! ax_gen x @ bitr (!! eal x h) (!! eal x k)))
		(theorem F mEqShift ((A B C class) (h #"A = B")) #"C = A <-> C = B"
			'(!! aleqi x @ bieq2 (!! eal x h)))
		(theorem F mSbeq ((t set) (bound x set) (p q (wff x)) (h #"p <-> q")) #"[t / x] p <-> [t / x] q"
			'(!! raleqi y @ !! raleqi x h))
		(theorem F mAbsCong ((bound x set) (p q (wff x)) (h #"p <-> q")) #"{x | p} = {x | q}"
			'(!! ax_gen y @ bitr4 (bitr ax_clab (mSbeq h)) ax_clab))
		(theorem F mSuccEq ((A B class) (h #"A = B")) #"ms A = ms B"
			'(!! mAbsCong x @ oreqi (!! eal x h) (mEqShift h)))))
