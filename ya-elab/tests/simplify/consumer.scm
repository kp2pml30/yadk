(define-library (t consumer)
	(import (owl toplevel) (core file) (prefix (only (t setup) F) setup:))
	(export F)
	(begin
		(define F (unit "simplify/consumer"))
		(import-unit F setup:F)
		(theorem F simp_under_not ((a wff)) #"~ (a /\ a) <-> ~ (a \/ a)"
			(proof (by simplify :cert ((left (1) anidm) (right (1) oridm)))))
		(theorem F simp_rev_theorem ((a wff)) #"~~a <-> a"
			(proof (by simplify :cert ((left () (rev notnot))))))
		(theorem F simp_mixed ((a b c set) (h #"a =s b")) #"~ (a =s c) <-> ~ (b =s c)"
			(proof (h2 #"a =s b" h)
				(by simplify h2 :cert ((left (1 1) h2)))))
		(theorem F simp_rev_local ((a b c set) (h #"a =s b") (k #"b =s c")) #"c =s a"
			(proof (by simplify h (rev k) :cert ((left () (rev k)) (right () h)))))
		# Two root steps; bottom-up discovery would rewrite both children first.
		(theorem F simp_direct_replay ((a wff)) #"((a /\ a) /\ (a /\ a)) <-> a"
			(proof (by simplify :cert ((left () anidm) (left () anidm)))))))
