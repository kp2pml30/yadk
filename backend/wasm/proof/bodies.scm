# What the parts of the simulation say of bodies and steps
(define-library (backend wasm proof bodies)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend wasm proof ahead) F) backend/wasm/proof/ahead:)
		(prefix (only (backend wasm proof rel) F) backend/wasm/proof/rel:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/bodies"))
		(import-unit F backend/wasm/proof/ahead:F)
		(import-unit F backend/wasm/proof/rel:F)

		(def F bwd_calls ((O class)) wff #"(sx_head O = sym_bFdRead \/ sx_head O = sym_bFdWrite) \/ sx_head O = sym_bMmap")
		(def F bwd_bodiesOk ((M P F class) (dummy j set)) wff "A. j (sx_isBTerm j -> bwd_bodyOk M P F j)")
		(def F bwd_stepOk ((M P F class) (a b set) (dummy c e d set)) wff
			(string-append #"(run_ub (bwd_steps M F) a -> run_ub (bwd_bottom P) b) /\ A. e A. c (pr a (pr e c) e. bwd_steps M F -> "
				#"(e = mz /\ pr c b e. bwd_rel P F \/ E. d (pr b (pr e d) e. bwd_bottom P /\ "
				#"abp_simAhead (bwd_steps M F) (bwd_bottom P) (bwd_rel P F) c d)) \/ run_ub (bwd_bottom P) b)"))
	))
