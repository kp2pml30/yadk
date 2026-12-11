# Transpiled once from R3.1.1/fe/sim.mm1 at 2b1af38; this is the source
(define-library (R3.1.1 fe sim)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.1 fe defs) F) R3.1.1/fe/defs:))
	(export F)
	(begin
		(define F (unit "R3.1.1/fe/sim"))
		(import-unit F R3.1.1/fe/defs:F)
		# Configuration: code value `v` and the entry `sp fp cp u` followed by the world `w`
		(def F fe_cfg ((v sp fp cp u w class)) class
			#"ir_pair v (ir_pair sp (ir_pair fp (ir_pair cp (ir_pair u (ir_pair w cz)))))")
		# Table `H` of world `w` holds a cell of type `E` at every 64-bit index
		(def F fe_cells ((V P H E class) (w set) (dummy h i t x set)) wff
			#"E. h E. t (h = H /\ t = E /\ A. i (wW V c64 i -> E. x (table_cell w h i x /\ ir_val V P t x)))")
		(def F fe_full ((V P class) (w set)) wff
			#"fe_cells V P fe_hOS (ir_tWord ir_w64) w /\ fe_cells V P fe_hK (ir_tWord ir_w64) w /\ fe_cells V P fe_hN (ir_tWord ir_w64) w /\ fe_cells V P fe_hB (ir_tWord ir_w64) w /\ fe_cells V P fe_hF (ir_tWord ir_w64) w /\ fe_cells V P fe_hU (ir_tWord ir_w64) w /\ fe_cells V P fe_hC1 (ir_tCode fe_S0) w /\ fe_cells V P fe_hC2 (ir_tCode fe_S0) w /\ fe_cells V P fe_hBT (ir_tWord ir_w1) w")
		# Budget `B` as bits: the cell at index `i` is 1 exactly when `i < B`
		(def F fe_bits ((V B class) (w set) (dummy h i x set)) wff
			#"E. h (h = fe_hBT /\ A. i A. x (wW V c64 i -> table_cell w h i x -> (paLT i B -> wNum V c1 c1 x) /\ (~ paLT i B -> wNum V c1 cz x)))")
		# Instance precondition of a run under budget `B`
		(def F fe_world ((V P B class) (w set)) wff #"fe_full V P w /\ fe_bits V B w")
		# Value of WASM type `T`: an i32 `K` is `K * 2^32`, an i64 is itself
		(def F fe_rep ((T K X class)) wff #"(T = mz /\ X = pMul K u100000000) \/ (T = ms mz /\ X = K)")
		# Operand stack `K` (top first) of types `T`, at most one value as in slice 1, at the bottom of the stack table
		(def F fe_stack ((T K class) (sp w set) (dummy h x z set)) wff
			#"(T = bytes_empty /\ K = bytes_empty /\ sp = mz) \/ E. h E. z E. x (h = fe_hOS /\ z = mz /\ T = seq_cons (ws_at T mz) bytes_empty /\ K = seq_cons (ws_at K mz) bytes_empty /\ sp = ms mz /\ table_cell w h z x /\ fe_rep (ws_at T mz) (ws_at K mz) x)")
		# Host entry: arguments `Args` of function 0 in the stack table, no frame, nothing used, at the entry block
		(def F fe_entry ((M Args class) (c w set) (dummy sp set)) wff
			#"E. sp (c = fe_cfg fe_aEntry sp mz mz mz w /\ fe_stack (ws_params (fe_fn M mz)) Args sp w)")
		# Block outcome `o` is an exit with bit `X`
		(def F fe_exit ((V X class) (o set) (dummy r set)) wff #"E. r (wNum V c1 X r /\ yX o r)")
		# Configuration `d` holds results `K` of function 0
		(def F fe_res ((M K class) (d set) (dummy cp fp sp u v w set)) wff
			#"E. v E. sp E. fp E. cp E. u E. w (d = fe_cfg v sp fp cp u w /\ fe_stack (ws_results (fe_fn M mz)) K sp w)")
		# WASM runs from boot under budget `B`: a trap, or a return with results `K`
		(def F fe_wTrap ((M B Args class) (dummy m n set)) wff
			#"E. n E. m (ws_steps M B n (ws_boot M Args) (ws_budget m) \/ ws_steps M B n (ws_boot M Args) (ws_bounds m))")
		(def F fe_wRet ((M B Args K class) (dummy m n set)) wff
			#"E. n E. m ws_steps M B n (ws_boot M Args) (ws_ok K m)")
		# Simulation from `c`: no UB or stuck configuration is reachable, some run exits, and every exit is a WASM
		# outcome of the same input: bit 1 a trap, bit 0 a return whose results are in the stack table
		(def F fe_sim ((V M P B Args class) (c set) (dummy d k o set)) wff
			#"ySafeAt (ir_machine V P) (ir_dom P) c /\ E. d E. o (yReach (ir_machine V P) c d /\ yRun (ir_machine V P) d o /\ (fe_exit V c1 o \/ fe_exit V cz o)) /\ A. d A. o (yReach (ir_machine V P) c d -> yRun (ir_machine V P) d o -> (fe_exit V c1 o -> fe_wTrap M B Args) /\ (fe_exit V cz o -> E. k (fe_res M k d /\ fe_wRet M B Args k)))")))
