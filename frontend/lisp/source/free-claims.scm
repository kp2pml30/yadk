(define-library (frontend lisp source free-claims)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend lisp source machine) flat)
		(prefix (only (frontend lisp source free) F) frontend/lisp/source/free:)
		(prefix (only (frontend lisp source clear) F) frontend/lisp/source/clear:)
		(prefix (only (model endless) F) model/endless:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/source/free-claims"))
		(import-unit F frontend/lisp/source/free:F)
		(import-unit F frontend/lisp/source/clear:F)
		(import-unit F model/endless:F)
		(def F lf_wellStep ((P O class) (dummy s y e t set)) class
			#"relationClass s y (E. e E. t (y = pr e t /\ (lm_go P O s e t /\ ~ lm_primStep P s e mz)))")
		(def F lf_endsWell ((P O E H class) (dummy x y set)) wff
			#"E. x E. y ((x = pr (lm_ev E mz (pr lm_kRun mz)) mz /\ y = pr mz H) /\ io_chain x (run_step (lf_wellStep P O)) y)")
		(def F lf_follows ((h j set) (dummy k a b set)) wff
			(flat #"(io_chain j io_adds h \/ E. k (j = pr lm_gaveUp k /\ io_chain k io_adds h)) \/
				E. k E. a E. b ((lm_did k a h /\ lm_did k b j) /\ (lm_alike a b /\ ~ a = b))"))
		(def F lf_along ((P O class) (h set) (dummy x y s k set)) class
			#"relationClass x y (iterEdge x y (run_step (lf_step P O)) /\ E. s E. k (y = pr s k /\ io_chain k io_adds h))")
		(def F lf_eagerIsAll ((dummy i p h j set)) wff
			(flat #"A. i A. p A. h (lm_text i p /\ lf_endsWell lp_table lp_operations p h ->
				A. j (j ec. lf_limited lp_table lp_operations p -> lf_follows h j))"))
		(def F lf_eagerEndsAll ((dummy i p h x set)) wff
			(flat #"A. i A. p A. h (lm_text i p /\ lf_endsWell lp_table lp_operations p h ->
				A. x (x = pr (lm_ev p mz (pr lm_kRun mz)) mz -> ~ run_endless (lf_along lp_table lp_operations h) x))"))
		(def F lf_eagerLeads ((dummy i p h j x y s e k set)) wff
			(flat #"A. i A. p A. h A. x A. y A. s (
				((lm_text i p /\ x = pr (lm_ev p mz (pr lm_kRun mz)) mz) /\ (y = pr s h /\ io_chain x (run_step (lf_wellStep lp_table lp_operations)) y)) /\
				~ run_ub (lf_wellStep lp_table lp_operations) s ->
				A. j (j ec. lf_limited lp_table lp_operations p -> lf_follows h j \/ io_chain h io_adds j) /\
				A. e A. k (h = pr e k -> ~ run_endless (lf_along lp_table lp_operations k) x))"))
		(def F lf_from ((P O E G K class) (dummy s set)) class #"traces {s | s = lm_ev E G K} (lf_step P O)")
		(def F lf_mayBecome ((P O E F class) (dummy g k h set)) wff #"A. g A. k A. h (h ec. lf_from P O F g k -> h ec. lf_from P O E g k)")
		(def F lf_let ((X A B class)) class #"lm_call (lm_arg (lm_lam (lm_qArg X lm_qEnd) B) (lm_arg A lm_end))")
		(def F lf_let2 ((X Y A C B class)) class #"lm_call (lm_arg (lm_lam (lm_qArg X (lm_qArg Y lm_qEnd)) B) (lm_arg A (lm_arg C lm_end)))")
		(def F lf_withoutRule ((X class) (dummy i y a b c q r z set)) class
			(flat #"relationClass i y (E. a E. b E. c (
				E. z (y = lm_var z /\ ~ z = X) \/ (y = lm_const a \/ y = lm_end) \/ E. q (b es. i /\ y = lm_lam q b) \/
				E. r ((A. z A. q A. c (pr z (pr q c) e. r -> c es. i) /\ b es. i) /\ y = lm_rec r b) \/ (a es. i /\ y = lm_call a) \/
				((a es. i /\ b es. i) /\ ((y = lm_arg a b \/ y = lm_seq a b) \/ (c es. i /\ y = lm_if a b c)))))"))
		(def F lf_without ((X E class)) wff #"sx_ind (lf_withoutRule X) E")
		(def F lf_dropsUnused ((P O class) (dummy x a b set)) wff #"A. x A. a A. b (lf_without x b -> lf_mayBecome P O (lf_let x a b) b)")
		(def F lf_movesIntoArm ((P O class) (dummy x a t b c set)) wff
			(flat #"A. x A. a A. t A. b A. c (lf_without x t /\ lf_without x c ->
				lf_mayBecome P O (lf_let x a (lm_if t b c)) (lm_if t (lf_let x a b) c))"))
		(def F lf_exchanges ((P O class) (dummy x y a c b set)) wff
			(flat #"A. x A. y A. a A. c A. b (~ x = y ->
				lf_mayBecome P O (lf_let2 x y a c b) (lf_let2 y x c a b))"))
		(def F lf_mayFail((P O S class) (dummy x y t set)) wff
			#"E. x E. y E. t (((x = pr S mz /\ y = pr t mz) /\ io_chain x (run_step (lf_step P O)) y) /\ lf_fails P O t)")
		(def F lf_errorsReplace ((P O class) (dummy e g k h m n x y set)) wff
			(flat #"A. e A. g (A. k lf_mayFail P O (lm_ev e g k) ->
				A. k A. h A. m A. n A. x A. y (((x = pr (lm_ev e g k) h /\ y = pr mz (pr (lm_err m) h)) /\ bytes_seq m n) ->
					io_chain x (run_step (lf_step P O)) y))"))))
