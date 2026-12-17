(define-library (R3.1.3 top dataDefs)
	(import (owl toplevel)
		(core file)
		(prefix (only (R3.1.3 top defs) F) R3.1.3/top/defs:)
		(prefix (only (R3.1.3 fg defs) F) R3.1.3/fg/defs:)
		(prefix (only (R3.1.3 fe mem) F) R3.1.3/fe/mem:))
	(export F)
	(begin
		(define F (unit "R3.1.3/top/dataDefs"))
		(import-unit F R3.1.3/top/defs:F)
		(import-unit F R3.1.3/fg/defs:F)
		(import-unit F R3.1.3/fe/mem:F)
		# Cell `I` of a threshold table holds `K` below `T` and `L` from `T` on
		(def F r34_sel ((T K L I X class)) wff #"(paLT I T /\ X = K) \/ (~ paLT I T /\ X = L)")
		# `t` lists `N` cells of the threshold table
		(def F r34_tabP ((T K L N class) (t set) (dummy i x set)) wff
			#"bk_list t N /\ A. i A. x (bk_nth t i x -> r34_sel T K L i x)")
		# The threshold table of `N` cells: the only list `t` with `r34_tabP`
		(def F r34_tab ((T K L N class) (dummy t z set)) class #"{z | E. t (r34_tabP T K L N t /\ z es. t)}")
		# The sole host argument as the stack table holds it (`fg_word`: an i32 shifted by 32 bits)
		(def F r34_arg ((M Args class)) class
			#"fe_set (fg_word (ws_at (ws_params (fe_fn M mz)) mz) (ws_at Args mz))")
		# Table declaration: handle `H`, element type `E`, the threshold table of `2^K` cells
		(def F r34_row ((H E T X Y K class)) class #"ir_pair H (ir_pair E (r34_tab T X Y (a64_pow2 K)))")
		# Tables of invocation `(M, Args, B, K)`: entry `sp 0 0 0`, `sp` the argument count; the stack table holds the argument at cell 0; zero tables; code tables of the end block `mz`; the budget `B` at cell 0 of its table
		(def F r34_tabs ((M Args B K class)) class
			#"ir_pair K (ir_pair (ir_pair (ws_len Args) (ir_pair mz (ir_pair mz (ir_pair mz cz)))) (ir_pair (r34_row fe_hOS (ir_tWord ir_w64) (ws_len Args) (r34_arg M Args) mz K) (ir_pair (r34_row fe_hK (ir_tWord ir_w64) mz mz mz K) (ir_pair (r34_row fe_hN (ir_tWord ir_w64) mz mz mz K) (ir_pair (r34_row fe_hB (ir_tWord ir_w64) mz mz mz K) (ir_pair (r34_row fe_hF (ir_tWord ir_w64) mz mz mz K) (ir_pair (r34_row fe_hU (ir_tWord ir_w64) mz mz mz K) (ir_pair (r34_row fe_hC1 (ir_tCode fe_S0) mz mz mz K) (ir_pair (r34_row fe_hC2 (ir_tCode fe_S0) mz mz mz K) (ir_pair (r34_row fe_hBT (ir_tWord ir_w64) (ms mz) (fe_set B) mz K) cz))))))))))")
		# Initial octets of the linear memory: the data image if the data fits, else zeros
		(def F r34_mem ((M class) (dummy b i set)) class #"relationClass i b (word_below (fe_hz M) i /\ b = fe_hval M i)")
		# Data of invocation `(M, Args, B, K)`: its tables, then the heap `fe_hM` of the memory's length with its initial octets
		(def F r34_data ((M Args B K class)) class
			#"ir_pair (r34_tabs M Args B K) (ir_pair (ir_pair fe_hM (ir_pair (fe_hz M) (r34_mem M))) cz)")
		# Row `R` of the data `D` declares handle `H`, element type `E` and the cells `r34_tab T X Y (2^K)`
		(def F r34_rowIs ((D R H E T X Y K class)) wff
			#"(bk_th D R = H /\ bk_te D R = E) /\ bk_tc D R = r34_tab T X Y (a64_pow2 K)")))
