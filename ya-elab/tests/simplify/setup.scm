(define-library (t setup)
	(import (owl toplevel) (core file) (only (core simplify) make-simplify)
		(prefix (only (R0.2b library logic) F) logic:))
	(export F simp-relations simp-congruences simp-rules)
	(begin
		(define F (unit "simplify/setup"))
		(import-unit F logic:F)
		(define simp-relations '((wb Lbiid bicom bitr) (weq eqid eqcomi eqtr)))
		(define simp-congruences
			'((wb wn noteqi wb) (wb wa aneq wb wb) (wb or oreqi wb wb)
				(wb wi imeqi wb wb) (wb weq eqeq weq weq)))
		(def F local simp_swap ((a b wff)) wff #"b /\ a")
		(def F local simp_twice ((a wff)) wff #"simp_swap a a")
		(def F local simp_truth () wff #"T.")
		(define simp-rules
			'(anidm oridm (rev notnot) (unfold wb simp_swap) (unfold wb simp_twice)
				(unfold wb simp_truth)))
		(define-values (check-simplify run-simplify)
			(make-simplify simp-relations simp-congruences simp-rules 4))
		(generate F check-simplify)
		(tactic F simplify run-simplify)
		(theorem F simp_reflexive ((a wff)) #"a <-> a"
			(proof (by simplify)))))
