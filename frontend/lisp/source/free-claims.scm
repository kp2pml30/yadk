(define-library (frontend lisp source free-claims)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend lisp source machine) flat)
		(prefix (only (frontend lisp source free) F) frontend/lisp/source/free:)
		(prefix (only (frontend lisp source clear) F) frontend/lisp/source/clear:)
		(prefix (only (frontend lisp source linux) F) frontend/lisp/source/linux:)
		(prefix (only (frontend lisp source wasip1) F) frontend/lisp/source/wasip1:)
		(prefix (only (model endless) F) model/endless:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/source/free-claims"))
		(import-unit F frontend/lisp/source/free:F)
		(import-unit F frontend/lisp/source/clear:F)
		(import-unit F frontend/lisp/source/linux:F)
		(import-unit F frontend/lisp/source/wasip1:F)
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
		(def F lf_eagerIsAllowed ((dummy i p set)) wff
			#"A. i A. p (lm_text i p -> refines (lm_limited lp_table lp_operations p) (lf_limited lp_table lp_operations p))")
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
		(def F lf_mayFail((P O S class) (dummy x y t set)) wff
			#"E. x E. y E. t (((x = pr S mz /\ y = pr t mz) /\ io_chain x (run_step (lf_step P O)) y) /\ lf_fails P O t)")
		(def F lf_errorsReplace ((P O class) (dummy e g k h m n x y set)) wff
			(flat #"A. e A. g (A. k lf_mayFail P O (lm_ev e g k) ->
				A. k A. h A. m A. n A. x A. y (((x = pr (lm_ev e g k) h /\ y = pr mz (pr (lm_err m) h)) /\ bytes_seq m n) ->
					io_chain x (run_step (lf_step P O)) y))"))
		(def F lf_correct ((K class) (dummy i o p set)) wff
			#"A. i A. o (pr i o e. K -> E. p (lm_text i p /\ refines (elf_regTraces o) (lm_linux (lf_limited lp_table lp_operations p))))")
		(def F lf_wasmCorrect ((K class) (dummy i o p set)) wff
			#"A. i A. o (pr i o e. K -> E. p (lm_text i p /\ refines (wasm_traces o) (lm_wasip1 (lf_limited lp_table lp_operations p))))")
		(def F lf_compilersStay ((K class)) wff #"(lm_correct K -> lf_correct K) /\ (lm_wasmCorrect K -> lf_wasmCorrect K)")))
