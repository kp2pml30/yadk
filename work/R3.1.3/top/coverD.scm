(define-library (R3.1.3 top coverD)
	(import (owl toplevel)
		(core file)
		(prefix (only (R3.1.3 top defs) F) R3.1.3/top/defs:)
		(prefix (only (frontend wasm module ty) F) frontend/wasm/module/ty:)
		(prefix (only (backend amd64 block sNode) F) backend/amd64/block/sNode:)
		(prefix (only (frontend wasm module bnd) F) frontend/wasm/module/bnd:))
	(export F)
	(begin
		(define F (unit "R3.1.3/top/coverD"))
		(import-unit F R3.1.3/top/defs:F)
		(import-unit F frontend/wasm/module/ty:F)
		(import-unit F backend/amd64/block/sNode:F)
		(import-unit F frontend/wasm/module/bnd:F)
		# `T` is a certificate of function `Fn` over functions `F` of label depth at most `D` with a row for its body
		(def F r34c_good ((F D Fn T class) (dummy j r set)) wff
			#"ws_cert F (fg_lt Fn) (ws_results Fn) T /\ fg_capped D T /\ E. j E. r (bytes_at T j r /\ ws_fst r = ws_jdg (seq_cons (ws_results Fn) bytes_empty) (ws_body Fn) bytes_empty (ws_results Fn) (ws_peak Fn))")
		# `T` picks a certificate per function of `M`: `ws_at T i` for function index `i`
		(def F r34_fam ((M D T class) (dummy f i set)) wff
			#"A. i A. f (bytes_at (ws_funcs M) i f -> r34c_good (ws_funcs M) D f (ws_at T i))")
		# Row `R` of certificate `I` in `T`; the code of a row; the `br` that a `br_if` code leaves behind
		(def F r34c_row ((T I R class)) class #"ws_at (ws_at T I) R")
		(def F r34c_code ((Y class)) class #"ws_fst (ws_snd (ws_fst Y))")
		(def F r34c_bc ((C class)) class #"fe_brCode (fe_imm C) (fe_rest C)")
		# The constant roots, `br k` for `k <= D + 1`, the code of every certificate row and its `br_if` remainder
		# Codes counted for `M D T`
		(def F r34c_pos ((M D T X class) (dummy i k r set)) wff
			#"((X = fe_cInvoke \/ X = mz) \/ X = fe_cRet) \/ E. k (word_below (ms (ms D)) k /\ X = fe_brCode k mz) \/ E. i E. r ((word_below (ws_len (ws_funcs M)) i /\ word_below (ws_len (ws_at T i)) r) /\ (X = r34c_code (r34c_row T i r) \/ X = r34c_bc (r34c_code (r34c_row T i r))))")
		# Codes closed under `fe_succ`: as `r34c_pos`, rows with a label context sequence, remainders of `br_if` rows only
		(def F r34c_cov ((M D T X class) (dummy i k r set)) wff
			#"((X = fe_cInvoke \/ X = mz) \/ X = fe_cRet) \/ E. k (word_below (ms (ms D)) k /\ X = fe_brCode k mz) \/ E. i E. r (((word_below (ws_len (ws_funcs M)) i /\ word_below (ws_len (ws_at T i)) r) /\ fg_isSeq (ws_fst (ws_fst (r34c_row T i r)))) /\ (X = r34c_code (r34c_row T i r) \/ (fe_op (r34c_code (r34c_row T i r)) = ws_tBrIf /\ X = r34c_bc (r34c_code (r34c_row T i r)))))")
		# Number of counted positions whose code is in `Q`
		(def F r34c_ix ((Q X class)) class #"ws_if (X e. Q) u1 mz")
		(def F r34c_rv ((Q Y class)) class
			#"pAdd (r34c_ix Q (r34c_code Y)) (r34c_ix Q (r34c_bc (r34c_code Y)))")
		(def F r34c_rG ((Q T class) (dummy r v set)) class #"relationClass r v (v = r34c_rv Q (ws_at T r))")
		(def F r34c_fG ((Q T class) (dummy i v set)) class
			#"relationClass i v (v = bk_sum (r34c_rG Q (ws_at T i)) (ws_len (ws_at T i)))")
		(def F r34c_kG ((Q class) (dummy k v set)) class
			#"relationClass k v (v = r34c_ix Q (fe_brCode k mz))")
		(def F r34c_cq ((M D T Q class)) class
			#"pAdd (pAdd (pAdd (r34c_ix Q fe_cInvoke) (r34c_ix Q mz)) (r34c_ix Q fe_cRet)) (pAdd (bk_sum (r34c_kG Q) (ms (ms D))) (bk_sum (r34c_fG Q T) (ws_len (ws_funcs M))))")
		(def F r34c_sq ((B class) (dummy x set)) class #"{x | r34_seen B x}")
		# Counted positions whose code has a block in `B`, and all counted positions
		(def F r34_cnt ((M D T B class)) class #"r34c_cq M D T (r34c_sq B)")
		(def F r34_cmax ((M D T class)) class #"r34c_cq M D T seq_univ")))
