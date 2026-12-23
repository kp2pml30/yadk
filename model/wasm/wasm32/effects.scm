(define-library (model wasm wasm32 effects)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model wasm wasm32 machine) F) model/wasm/wasm32/machine:))
	(export F)
	(begin
		(define F (unit "model/wasm/wasm32/effects"))
		(import-unit F model/wasm/wasm32/machine:F)

		# A finite sequence with no syntax length bound.
		(def F w32_vec ((V class)) wff #"seq_of V (w32_len V) seq_univ")
		# A syntax list has a u32 length.
		(def F w32_list ((V class)) wff #"w32_vec V /\ yb_bits u20 (w32_len V)")
		# A bounded vector of concrete integer widths.
		(def F w32_widths ((W class) (dummy t set)) wff
			#"seq_of W (w32_len W) {t | w32_width t} /\ yb_bits u20 (w32_len W)")
		# A structural signature with bounded concrete parameter and result vectors.
		(def F w32_sigOk ((Y class) (dummy p r set)) wff
			#"E. p E. r (Y = w32_sig p r /\ w32_widths p /\ w32_widths r)")
		# One bounded instruction-type side, with mz reserved for bottom.
		(def F w32_stack ((A class) (dummy t set)) wff
			#"seq_of A (w32_len A) {t | t = mz \/ w32_width t} /\ yb_bits u20 (w32_len A)")
		# Pointwise stack subtyping: bottom matches any typing slot, but arity is exact.
		(def F w32_sub ((A B class) (dummy i a b set)) wff
			#"w32_stack A /\ w32_stack B /\ w32_len A = w32_len B /\ A. i A. a A. b (bytes_at A i a /\ bytes_at B i b -> a = mz \/ a = b)")
		# Numeric instruction immediates and top-first input and output widths.
		(def F w32_numEffect ((I N U class) (dummy t x o set)) wff
			#"(I = w32_wrap /\ N = bytes_one u40 /\ U = bytes_one u20) \/ ((I = w32_extendI32 mz \/ I = w32_extendI32 u1) /\ N = bytes_one u20 /\ U = bytes_one u40) \/ E. t (w32_width t /\ ( (E. x (I = w32_const t x /\ yb_bits t x) /\ N = mz /\ U = bytes_one t) \/ (E. x (I = w32_extendLow t x /\ w32_extendLowWidth t x) /\ N = bytes_one t /\ U = N) \/ E. o (pNat o /\ ( (I = w32_unop o t /\ N = bytes_one t /\ (o = w32_op_eqz /\ U = bytes_one u20 \/ o = w32_op_clz /\ U = N \/ o = w32_op_ctz /\ U = N \/ o = w32_op_popcnt /\ U = N)) \/ (N = seq_rep t u2 /\ ( (I = w32_binop o t /\ ~ paLT w32_op_rotr o /\ U = bytes_one t) \/ (I = w32_relop o t /\ ~ paLT w32_op_ge_u o /\ U = bytes_one u20)))))))")
		# Memory effects require memory zero and validate alignment against the access width.
		(def F w32_memEffect ((M I N U class) (dummy l h t k s o a set)) wff
			#"E. l E. h (w32_memLimits M l h /\ w32_limitsOk l h) /\ ( (I = w32_memorySize /\ N = mz /\ U = bytes_one u20) \/ (I = w32_memoryGrow /\ N = bytes_one u20 /\ U = N) \/ ((I = w32_memoryCopy \/ I = w32_memoryFill) /\ N = seq_rep u20 (ms u2) /\ U = mz) \/ E. t E. k E. o E. a (yb_bits u20 o /\ yb_bits u20 a /\ ~ paLT k (pow2 a) /\ ( (E. s (I = w32_load t k s o a /\ w32_loadWidth t k s) /\ N = bytes_one u20 /\ U = bytes_one t) \/ (I = w32_storeInt t k o a /\ w32_accessWidth t k /\ N = seq_cons t (bytes_one u20) /\ U = mz))))")
		# Variable and parametric effects; only unannotated select can choose bottom.
		(def F w32_varEffect ((M L I N U class) (dummy t j m v x y f b h g e d s q set)) wff
			#"(I = w32_nop /\ N = mz /\ U = mz) \/ E. t ((t = mz \/ w32_width t) /\ ( (I = w32_drop /\ N = bytes_one t /\ U = mz) \/ ((I = w32_select mz \/ w32_width t /\ I = w32_select (w32_some t)) /\ N = seq_cons u20 (seq_rep t u2) /\ U = bytes_one t))) \/ E. j E. t (yb_bits u20 j /\ w32_width t /\ ( (w32_hasAt L j t /\ ( (I = w32_localGet j /\ N = mz /\ U = bytes_one t) \/ (I = w32_localSet j /\ N = bytes_one t /\ U = mz) \/ (I = w32_localTee j /\ N = bytes_one t /\ U = N))) \/ E. y E. f E. b E. h E. g E. e E. d E. x E. s E. m E. v E. q ( M = w32_module y f b h g e d x s /\ (m = mz \/ m = u1) /\ w32_hasAt g j (w32_global m v) /\ w32_valRel v t q /\ ( (I = w32_globalGet j /\ N = mz /\ U = bytes_one t) \/ (I = w32_globalSet j /\ m = u1 /\ N = bytes_one t /\ U = mz)))))")
		# Resolve ordinary (H = u1) or tail (H = mz) call stack types.
		(def F w32_callEffect ((M I H N U class) (dummy j p r f n set)) wff
			#"E. j E. p E. r (yb_bits u20 j /\ w32_sigOk (w32_sig p r) /\ U = w32_rev r /\ ( (((I = w32_call j /\ H = u1) \/ (I = w32_returnCall j /\ H = mz)) /\ E. f w32_funcAt M j f (w32_sig p r) /\ N = w32_rev p) \/ (((I = w32_callIndirect j /\ H = u1) \/ (I = w32_returnCallIndirect j /\ H = mz)) /\ E. n (w32_tableSize M n /\ yb_bits u20 n) /\ w32_typeAt M j (w32_sig p r) /\ N = seq_cons u20 (w32_rev p))))")
	))
