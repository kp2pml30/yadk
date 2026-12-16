(define-library (t setup)
	(import (owl toplevel) (core file) (only (core simplify) make-simplify)
		(prefix (only (R0.2b library logic) F) logic:))
	(export F)
	(begin
		(define F (unit "simplify/setup"))
		(import-unit F logic:F)
		(define-values (check-simplify run-simplify)
			(make-simplify
				'((wb Lbiid bicom bitr) (weq eqid eqcomi eqtr))
				'((wb wn noteqi wb) (wb wa aneq wb wb) (wb or oreqi wb wb)
					(wb wi imeqi wb wb) (wb weq eqeq weq weq))
				'(anidm oridm (rev notnot)) 4))
		(generate F check-simplify)
		(tactic F simplify run-simplify)
		(theorem F simp_reflexive ((a wff)) #"a <-> a"
			(proof (by simplify)))))
