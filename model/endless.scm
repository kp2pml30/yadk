(define-library (model endless)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (logic nat invariant) F) logic/nat/invariant:))
	(export F)
	(begin
		(define F (unit "model/endless"))
		(import-unit F logic/nat/invariant:F)
		(def F run_endless ((R class) (x set) (dummy z y w set)) wff
			#"E. z (x es. z /\ A. y (y es. z -> E. w (w es. z /\ iterEdge y w R)))")))
