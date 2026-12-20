(define-library (t consumer)
	(import (owl toplevel) (core file) (only (core simplify) make-simplify) (prefix (t setup) setup:))
	(export F)
	(begin
		(define F (unit "simplify/consumer"))
		(import-unit F setup:F)
		(define-values (check-simplify-more run-simplify-more)
			(make-simplify setup:simp-relations setup:simp-congruences
				(append setup:simp-rules '(df_an)) 4))
		(generate F check-simplify-more)
		(tactic F simplify-more run-simplify-more)
		(theorem F simp_extended ((a b wff)) #"(a /\ a) /\ b <-> ~(a -> ~b)"
			(proof (by simplify-more :cert ((left (1) anidm) (left () df_an)))))
		(theorem F simp_explicit ((a b c set) (p wff) (h #"a =s b"))
			#"(a =s c) /\ p <-> ~((b =s c) -> ~p)"
			(proof (h2 #"a =s b" h)
				(by simplify df_an h2 :cert ((left (1 1) h2) (left () df_an)))))
		# The statement of aneq1i (work/R0.2b/library/logic.scm), via simplify.
		(theorem F simp_aneq1i ((a b c wff) (h #"a <-> b")) #"a /\ c <-> b /\ c"
			(proof (by simplify h :cert ((left (1) h)))))
		(theorem F simp_under_not ((a wff)) #"~ (a /\ a) <-> ~ (a \/ a)"
			(proof (by simplify :cert ((left (1) anidm) (right (1) oridm)))))
		(theorem F simp_rev_theorem ((a wff)) #"~~a <-> a"
			(proof (by simplify :cert ((left () (rev notnot))))))
		(theorem F simp_mixed ((a b c set) (h #"a =s b")) #"~ (a =s c) <-> ~ (b =s c)"
			(proof (h2 #"a =s b" h)
				(by simplify h2 :cert ((left (1 1) h2)))))
		(theorem F simp_rev_local ((a b c set) (h #"a =s b") (k #"b =s c")) #"c =s a"
			(proof (by simplify h (rev k) :cert ((left () (rev k)) (right () h)))))
		# Unfold under two congruences, then use a theorem (not just definitional equality).
		(theorem F simp_unfold_mixed ((a wff)) #"~(simp_twice a /\ T.) <-> ~(a /\ simp_truth)"
			(proof (by simplify :cert ((left (1 1) (unfold wb simp_twice))
				(left (1 1) (unfold wb simp_swap)) (left (1 1) anidm) (right (1 2) (unfold wb simp_truth))))))
		(theorem F simp_unfold_right ((a b wff)) #"b /\ a <-> simp_swap a b"
			(proof (by simplify :cert ((right () (unfold wb simp_swap))))))
		# An application body can call an unselected projection without unfolding it.
		(theorem F simp_unfold_alias ((a b wff)) #"simp_alias a b <-> simp_fst a b"
			(proof (by simplify :cert ((left () (unfold wb simp_alias))))))
		# Two root steps; bottom-up discovery would rewrite both children first.
		(theorem F simp_direct_replay ((a wff)) #"((a /\ a) /\ (a /\ a)) <-> a"
			(proof (by simplify :cert ((left () anidm) (left () anidm)))))))
