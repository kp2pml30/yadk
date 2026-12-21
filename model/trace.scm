(define-library (model trace)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (logic nat invariant) F) logic/nat/invariant:)
		(prefix (only (logic nat numeral bridge) F) logic/nat/numeral/bridge:))
	(export F)
	(begin
		(define F (unit "model/trace"))
		(import-unit F logic/nat/invariant:F)
		(import-unit F logic/nat/numeral/bridge:F)
		(def F pr ((A B class) (dummy x y set)) class
			#"{x | A. y (y es. x <-> y = A) \/ A. y (y es. x <-> (y = A \/ y = B))}")
		(def F run_ub ((S class) (s set) (dummy p set)) wff #"~ s = mz /\ ~ E. p pr s p e. S")
		(def F run_step ((S class) (dummy x y s h e s2 h2 set)) class
			#"relationClass x y (E. s E. h E. e E. s2 E. h2 ((x = pr s h /\ y = pr s2 h2) /\ (pr s (pr e s2) e. S /\ (e = mz /\ h2 = h \/ ~ e = mz /\ h2 = pr e h) \/ run_ub S s /\ (s2 = s /\ h2 = pr e h))))")
		(def F traces ((I S class) (dummy h s t x y n set)) class
			#"{h | E. s E. t E. x E. y E. n ((s ec. I /\ (x = pr s mz /\ y = pr t h)) /\ foldVal x (run_step S) n y)}")
		(def F refines ((T S class) (dummy h set)) wff #"(mz e. S -> mz e. T) /\ A. h (h ec. T -> h ec. S)")
		(theorem F refines_start ((T S class)) #"refines T S -> mz e. S -> mz e. T"
			(with-dummies (i) 'anl))
		(theorem F refines_at((T S class) (h set)) #"refines T S -> h ec. T -> h ec. S"
			'(Lsyl (!! get i @ bi1d @ imeqd (ibid ax_8b (Lsyl ax_8b eqcom)) (ibid ax_8b (Lsyl ax_8b eqcom))) anr))
		(theorem F pub refines_id ((T class)) #"refines T T"
			'(iani Lid (!! ax_gen i Lid)))
		(theorem F pub refines_trans ((T S R class)) #"refines T S -> refines S R -> refines T R"
			'(exp @ iand (syld (Lsyl refines_start anr) (Lsyl refines_start anl))
				(!! iald i @ syld (Lsyl refines_at anl) (Lsyl refines_at anr))))))
