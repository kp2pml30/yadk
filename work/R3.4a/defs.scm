# Transpiled once from R3.4a/defs.mm1 at d09142bf0df9; this is the source
(define-library (R3.4a defs)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.2 fe defs) F) R3.1.2/fe/defs:)
		(prefix (only (R3.2.3 bk defs) F) R3.2.3/bk/defs:))
	(export F)
	(begin
		(define F (unit "R3.4a/defs"))
		(import-unit F R3.1.2/fe/defs:F)
		(import-unit F R3.2.3/bk/defs:F)
		# The successors of code `C` (`fe_succ`): rest, body, the `br` of a `br_if`, the `br d` of a `br (d + 1)`
		# Successor slots of code `C`; a successor that does not apply repeats the rest
		(def F r34_s1 ((C class)) class #"fe_set (fe_rest C)")
		(def F r34_s2 ((C class)) class
			#"ws_if (fe_op C = ws_tBlock \/ fe_op C = ws_tLoop) (fe_set (ws_snd (fe_imm C))) (r34_s1 C)")
		(def F r34_s3 ((C class)) class
			#"ws_if (fe_op C = ws_tBrIf) (fe_set (fe_brCode (fe_imm C) (fe_rest C))) (r34_s1 C)")
		(def F r34_s4 ((C class)) class
			#"ws_if (fe_op C = ws_tBr /\ ~ fe_imm C = mz) (fe_set (fe_brCode (ws_pred (fe_imm C)) mz)) (r34_s1 C)")
		# Worklist `W` with the successors of `C` pushed on top
		(def F r34_push ((C W class)) class
			#"ir_pair (r34_s1 C) (ir_pair (r34_s2 C) (ir_pair (r34_s3 C) (ir_pair (r34_s4 C) W)))")
		# The block of code `C` in `fe_prog M`
		(def F r34_blk ((M C class)) class #"ir_block C fe_S0 (fe_tmpl M C)")
		# Some block of the list `B` has code value `C`
		(def F r34_seen ((B C class) (dummy j s t set)) wff #"E. j E. s E. t bk_nth B j (ir_block C s t)")
		# Traversal state: emitted blocks `B` (newest first), worklist `W` (top first), next function index `I`
		(def F r34_st ((B W I class)) class #"ir_pair B (ir_pair W I)")
		(def F r34_B ((U class)) class #"bk_fst U")
		(def F r34_W ((U class)) class #"bk_fst (bk_snd U)")
		(def F r34_I ((U class)) class #"bk_snd (bk_snd U)")
		# An empty worklist takes the body of function `I`, or stays when there is none; otherwise the top code is dropped
		# if it has a block, else its block is emitted and its successors are pushed
		# One step of the traversal
		(def F r34_next ((M U class)) class
			#"ws_if (r34_W U = cz) (ws_if (paLT (r34_I U) (ws_len (ws_funcs M))) (r34_st (r34_B U) (ir_pair (fe_set (ws_body (fe_fn M (r34_I U)))) cz) (ms (r34_I U))) U) (ws_if (r34_seen (r34_B U) (bk_fst (r34_W U))) (r34_st (r34_B U) (bk_snd (r34_W U)) (r34_I U)) (r34_st (ir_pair (r34_blk M (bk_fst (r34_W U))) (r34_B U)) (r34_push (bk_fst (r34_W U)) (bk_snd (r34_W U))) (r34_I U)))")
		(def F r34_R ((M class) (dummy u v set)) class #"relationClass u v (v = r34_next M u)")
		# Start: the 3 other helpers emitted, the roots `return`, empty code and the invocation on the worklist
		(def F r34_z0 () class
			#"r34_st (ir_pair (ir_block fe_aZf fe_sZf fe_tZf) (ir_pair (ir_block fe_aCp fe_sCp fe_tCp) (ir_pair (ir_block fe_aRet fe_S0 fe_tHRet) cz))) (ir_pair fe_cInvoke (ir_pair mz (ir_pair fe_cRet cz))) mz")
		(def F r34_done ((M U class)) wff #"r34_W U = cz /\ ~ paLT (r34_I U) (ws_len (ws_funcs M))")
		# The traversal of `M` reaches a stopped state
		(def F r34_halts ((M class) (dummy n s z set)) wff
			#"E. z E. n E. s ((z = r34_z0 /\ foldVal z (r34_R M) n s) /\ r34_done M s)")
		# Shape of a reached state: finite lists `B`, `W` of sets, `I` at most the function count, reachable codes in `W`
		(def F r34_ok ((M U class) (dummy j x set)) wff
			#"(U = r34_st (r34_B U) (r34_W U) (r34_I U) /\ (ir_isSet (r34_B U) /\ ir_isSet (r34_W U))) /\ ((bk_list (r34_B U) (bk_len (r34_B U)) /\ bk_list (r34_W U) (bk_len (r34_W U))) /\ ((pNat (r34_I U) /\ ~ paLT (ws_len (ws_funcs M)) (r34_I U)) /\ A. j A. x (bk_nth (r34_W U) j x -> x ec. fe_sub M)))")
		# The state where the traversal stops; empty if it never stops
		(def F r34_fin ((M class) (dummy n s x z set)) class
			#"{x | E. z E. n E. s ((z = r34_z0 /\ foldVal z (r34_R M) n s) /\ (r34_done M s /\ x es. s))}")
		(def F r34_entry ((M class)) class
			#"ir_block fe_aEntry fe_S0 (ws_if (ws_fits M) fe_tInvoke fe_tTrap)")
		# The block list of `M`: the entry, the reachable code blocks in reverse visiting order, the other helpers
		(def F r34_blocks ((M class)) class #"ir_pair (r34_entry M) (r34_B (r34_fin M))")))
