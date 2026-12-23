(define-library (model wasm wasm32 control)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model wasm wasm32 base) F) model/wasm/wasm32/base:))
	(export F)
	(begin
		(define F (unit "model/wasm/wasm32/control"))
		(import-unit F model/wasm/wasm32/base:F)

		# Trap unconditionally.
		(def F w32_unreachable () class #"pr u2 (pr mz mz)")
		# Do nothing.
		(def F w32_nop () class #"pr u2 (pr u1 mz)")
		# Block with resolved signature Y and body C.
		(def F w32_block ((Y C class)) class #"pr u2 (pr u2 (pr Y C))")
		# Loop with resolved signature Y and body C.
		(def F w32_loop ((Y C class)) class #"pr u2 (pr (ms u2) (pr Y C))")
		# If with resolved signature Y and true and false bodies A and B.
		(def F w32_if ((Y A B class)) class #"pr u2 (pr u4 (pr Y (pr A B)))")
		# Branch to depth D, zero being the innermost label.
		(def F w32_br ((D class)) class #"pr u2 (pr (ms u4) D)")
		# Branch to depth D if the i32 operand is nonzero.
		(def F w32_brIf ((D class)) class #"pr u2 (pr (Tb0 (ms u2)) D)")
		# Branch to a depth indexed in J, or to default depth D.
		(def F w32_brTable ((J D class)) class #"pr u2 (pr (Tb1 (ms u2)) (pr J D))")
		# Return to the current function's continuation.
		(def F w32_return () class #"pr u2 (pr u8 mz)")
		# Block label with signature Y, optional loop body Q, saved code K and outer stack V.
		(def F w32_label ((Y Q K V class)) class #"pr mz (pr Y (pr Q (pr K V)))")
		# Implicit outermost function label with declaration-order result widths R.
		(def F w32_funcLabel ((R class)) class #"pr u1 R")
		# Match an i32 operand at index I in a top-first stack.
		(def F w32_i32At ((V I X class)) wff #"w32_hasAt V I (w32_val u20 X) /\ yb_bits u20 X")
		# Take the top values matching widths W and produce them in declaration order.
		(def F w32_takeTyped ((V W A class)) wff
			#"w32_fits V mz (w32_len W) /\ A = w32_rev (seq_take V (w32_len W)) /\ w32_typed A W")
		# Enter a block, loop or selected if arm, saving operands below its parameters.
		(def F w32_enter ((Y Q C K V M L B R T class) (dummy p r a set)) wff
			#"E. p E. r E. a (Y = w32_sig p r /\ w32_takeTyped V p a /\ T = w32_run M C (w32_rev a) L (seq_cons (w32_label Y Q K (seq_drop V (w32_len p))) B) R)")
		# Finish a block or loop normally with exactly its declared results.
		(def F w32_leave ((M V L B R T class) (dummy p r q k w set)) wff
			#"E. p E. r E. q E. k E. w ( w32_hasAt B mz (w32_label (w32_sig p r) q k w) /\ seq_of V (w32_len r) seq_univ /\ w32_typed (w32_rev V) r /\ T = w32_run M k (w32_cat V w) L (seq_drop B u1) R)")
		# Branch trims the active stack; loops keep their label and take parameters.
		(def F w32_branch ((D M V L B R T class) (dummy p r q k w a c set)) wff
			#"pNat D /\ ( E. p E. r E. q E. k E. w E. a ( w32_hasAt B D (w32_label (w32_sig p r) q k w) /\ ( (q = mz /\ w32_takeTyped V r a /\ T = w32_run M k (w32_cat (w32_rev a) w) L (seq_drop B (ms D)) R) \/ E. c (q = w32_some c /\ w32_takeTyped V p a /\ T = w32_run M c (w32_rev a) L (seq_drop B D) R))) \/ E. r E. a (w32_hasAt B D (w32_funcLabel r) /\ ms D = w32_len B /\ w32_takeTyped V r a /\ T = w32_run M mz (w32_rev a) L (seq_drop B D) R))")
		# Choose an indexed depth or the default using an unsigned i32 selector.
		(def F w32_tableDepth ((J D I X class)) wff
			#"(paLT I (w32_len J) /\ w32_hasAt J I X) \/ (~ paLT I (w32_len J) /\ X = D)")
		# Raw local control step, including block fallthrough but excluding function return.
		(def F w32_controlStep ((M S E T class) (dummy i g k v l b r y c d x j set)) wff
			#"E. g E. v E. l E. b E. r ( (S = w32_run g mz v l b r /\ E = mz /\ w32_leave g v l b r T) \/ E. i E. k (w32_fetch S i g k v l b r /\ ( (i = w32_unreachable /\ w32_trap E T) \/ (E = mz /\ ( (i = w32_nop /\ T = w32_run g k v l b r) \/ E. y E. c ( (i = w32_block y c /\ w32_enter y mz c k v g l b r T) \/ (i = w32_loop y c /\ w32_enter y (w32_some c) c k v g l b r T) \/ E. d E. x (i = w32_if y c d /\ w32_i32At v mz x /\ ( (x = mz /\ w32_enter y mz d k (seq_drop v u1) g l b r T) \/ (~ x = mz /\ w32_enter y mz c k (seq_drop v u1) g l b r T)))) \/ E. d ( (i = w32_br d /\ w32_branch d g v l b r T) \/ E. x (w32_i32At v mz x /\ ( (i = w32_brIf d /\ ( (x = mz /\ T = w32_run g k (seq_drop v u1) l b r) \/ (~ x = mz /\ w32_branch d g (seq_drop v u1) l b r T))) \/ E. j E. y (i = w32_brTable j d /\ w32_tableDepth j d x y /\ w32_branch y g (seq_drop v u1) l b r T)))))))))")
		# Match declaration-order results from function fallthrough or explicit return.
		(def F w32_frameDone ((S A M R class) (dummy v l b w k i set)) wff
			#"E. v E. l E. b E. w ( (S = w32_run M mz v l (bytes_one (w32_funcLabel w)) R /\ seq_of v (w32_len w) seq_univ /\ A = w32_rev v /\ w32_typed A w) \/ E. i E. k (w32_fetch S w32_return M k v l b R /\ finiteNat i /\ ms i = w32_len b /\ w32_hasAt b i (w32_funcLabel w) /\ w32_takeTyped v w A))")
	))
