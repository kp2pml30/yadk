(define-library (model wasm wasm32 numeric)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model wasm wasm32 base) F) model/wasm/wasm32/base:))
	(export F)
	(begin
		(define F (unit "model/wasm/wasm32/numeric"))
		(import-unit F model/wasm/wasm32/base:F)

		# Push the unsigned bit pattern X at width N.
		(def F w32_const ((N X class)) class #"pr mz (pr mz (pr N X))")
		# Unary integer instruction, including the i32-valued eqz test.
		(def F w32_unop ((O N class)) class #"pr mz (pr u1 (pr O N))")
		# Binary integer instruction with two operands and a result of width N.
		(def F w32_binop ((O N class)) class #"pr mz (pr u2 (pr O N))")
		# Compare two N-bit integers, returning i32.
		(def F w32_relop ((O N class)) class #"pr mz (pr (ms u2) (pr O N))")
		# i32.wrap_i64.
		(def F w32_wrap () class #"pr mz (pr u4 mz)")
		# i64.extend_i32_u for S = mz, or i64.extend_i32_s for S = u1.
		(def F w32_extendI32 ((S class)) class #"pr mz (pr (ms u4) S)")
		# Sign-extend the low M bits of an N-bit operand back to width N.
		(def F w32_extendLow ((N M class)) class #"pr mz (pr (Tb0 (ms u2)) (pr N M))")
		# Operator tag for eqz within its instruction group.
		(def F w32_op_eqz () class #"mz")
		# Operator tag for clz within its instruction group.
		(def F w32_op_clz () class #"u1")
		# Operator tag for ctz within its instruction group.
		(def F w32_op_ctz () class #"u2")
		# Operator tag for popcnt within its instruction group.
		(def F w32_op_popcnt () class #"ms u2")
		# Operator tag for add within its instruction group.
		(def F w32_op_add () class #"mz")
		# Operator tag for sub within its instruction group.
		(def F w32_op_sub () class #"u1")
		# Operator tag for mul within its instruction group.
		(def F w32_op_mul () class #"u2")
		# Operator tag for div_s within its instruction group.
		(def F w32_op_div_s () class #"ms u2")
		# Operator tag for div_u within its instruction group.
		(def F w32_op_div_u () class #"u4")
		# Operator tag for rem_s within its instruction group.
		(def F w32_op_rem_s () class #"ms u4")
		# Operator tag for rem_u within its instruction group.
		(def F w32_op_rem_u () class #"Tb0 (ms u2)")
		# Operator tag for and within its instruction group.
		(def F w32_op_and () class #"Tb1 (ms u2)")
		# Operator tag for or within its instruction group.
		(def F w32_op_or () class #"u8")
		# Operator tag for xor within its instruction group.
		(def F w32_op_xor () class #"ms u8")
		# Operator tag for shl within its instruction group.
		(def F w32_op_shl () class #"Tb0 (ms u4)")
		# Operator tag for shr_s within its instruction group.
		(def F w32_op_shr_s () class #"Tb1 (ms u4)")
		# Operator tag for shr_u within its instruction group.
		(def F w32_op_shr_u () class #"Tb0 (Tb0 (ms u2))")
		# Operator tag for rotl within its instruction group.
		(def F w32_op_rotl () class #"Tb1 (Tb0 (ms u2))")
		# Operator tag for rotr within its instruction group.
		(def F w32_op_rotr () class #"Tb0 (Tb1 (ms u2))")
		# Operator tag for eq within its instruction group.
		(def F w32_op_eq () class #"mz")
		# Operator tag for ne within its instruction group.
		(def F w32_op_ne () class #"u1")
		# Operator tag for lt_s within its instruction group.
		(def F w32_op_lt_s () class #"u2")
		# Operator tag for lt_u within its instruction group.
		(def F w32_op_lt_u () class #"ms u2")
		# Operator tag for gt_s within its instruction group.
		(def F w32_op_gt_s () class #"u4")
		# Operator tag for gt_u within its instruction group.
		(def F w32_op_gt_u () class #"ms u4")
		# Operator tag for le_s within its instruction group.
		(def F w32_op_le_s () class #"Tb0 (ms u2)")
		# Operator tag for le_u within its instruction group.
		(def F w32_op_le_u () class #"Tb1 (ms u2)")
		# Operator tag for ge_s within its instruction group.
		(def F w32_op_ge_s () class #"u8")
		# Operator tag for ge_u within its instruction group.
		(def F w32_op_ge_u () class #"ms u8")
		# Test the sign bit of a legal N-bit pattern X.
		(def F w32_negative ((N X class)) wff #"~ paLT (pAdd X X) (pow2 N)")
		# Sign-extend a legal M-bit pattern X to N bits, for 1 <= M <= N <= 64.
		(def F w32_signExtend ((M N X Z class)) wff
			#"(yb_bits M X /\ yb_bits N Z /\ ~ paLT N M) /\ (w32_negative M X /\ pAdd Z (pow2 M) = pAdd X (pow2 N) \/ ~ w32_negative M X /\ Z = X)")
		# Sign-extend the low M bits of X to N bits.
		(def F w32_signExtendLow ((M N X Z class) (dummy v set)) wff
			#"E. v (paRem X (pow2 M) v /\ w32_signExtend M N v Z)")
		# For a legal width N, extend 8 or 16 to either width, or 32 only to 64.
		(def F w32_extendLowWidth ((N M class)) wff #"M = u8 \/ M = u10 \/ N = u40 /\ M = u20")
		# Return the i32 bit pattern corresponding to a proposition.
		(def F w32_numBool ((P wff) (Z class)) wff #"P /\ Z = u1 \/ ~ P /\ Z = mz")
		# The bit at index I, counted from the least significant end, is set.
		(def F w32_bitSet ((X I class) (dummy q set)) wff #"E. q (pNat q /\ word_div X (pow2 I) q /\ paRem q u2 u1)")
		# Count prefix bits via a witness C whose entry at index I counts bits with index less than I.
		(def F w32_popcnt ((N X Z class) (dummy c i a b set)) wff
			#"E. c ( (seq_of c (ms N) seq_univ /\ w32_hasAt c mz mz /\ w32_hasAt c N Z) /\ A. i A. a A. b (paLT i N /\ bytes_at c i a /\ w32_hasAt c (ms i) b -> (pNat a /\ pNat b /\ (w32_bitSet X i /\ b = ms a \/ ~ w32_bitSet X i /\ b = a))))")
		# For nonzero X the top set bit has index N - 1 - Z; for zero count all N bits.
		(def F w32_clz ((N X Z class) (dummy i set)) wff
			#"X = mz /\ Z = N \/ (~ X = mz /\ E. i (pNat i /\ pAdd (ms i) Z = N /\ ~ paLT X (pow2 i) /\ paLT X (pow2 (ms i))))")
		# For nonzero X the lowest set bit is at Z; for zero count all N bits.
		(def F w32_ctz ((N X Z class)) wff #"X = mz /\ Z = N \/ (~ X = mz /\ paRem X (pow2 (ms Z)) (pow2 Z))")
		# Evaluate unary operator O on an N-bit X, with result bits Z at width R.
		(def F w32_evalUnary ((O N X R Z class)) wff
			#"O = w32_op_eqz /\ (R = u20 /\ w32_numBool (X = mz) Z) \/ (R = N /\ (O = w32_op_clz /\ w32_clz N X Z \/ O = w32_op_ctz /\ w32_ctz N X Z \/ O = w32_op_popcnt /\ w32_popcnt N X Z))")
		# Apply the corresponding Boolean operation independently at every bit index.
		(def F w32_evalBitwise ((O N X Y Z class) (dummy i set)) wff
			#"(O = w32_op_and \/ O = w32_op_or \/ O = w32_op_xor) /\ A. i (word_below N i -> (w32_bitSet Z i <-> (O = w32_op_and /\ (w32_bitSet X i /\ w32_bitSet Y i) \/ O = w32_op_or /\ (w32_bitSet X i \/ w32_bitSet Y i) \/ O = w32_op_xor /\ ~ (w32_bitSet X i <-> w32_bitSet Y i))))")
		# Mask the count by N; split at H = N - K for arithmetic shifts and rotations.
		(def F w32_evalShift ((O N X Y Z class) (dummy k h q r set)) wff
			#"E. k E. h (pNat k /\ paRem Y N k /\ pNat h /\ pAdd k h = N /\ ( O = w32_op_shl /\ paRem (pMul X (pow2 k)) (pow2 N) Z \/ O = w32_op_shr_u /\ word_div X (pow2 k) Z \/ O = w32_op_shr_s /\ E. q (word_div X (pow2 k) q /\ w32_signExtend h N q Z) \/ O = w32_op_rotl /\ E. q E. r (pNat q /\ pNat r /\ word_div X (pow2 h) q /\ paRem X (pow2 h) r /\ Z = pAdd (pMul r (pow2 k)) q) \/ O = w32_op_rotr /\ E. q E. r (pNat q /\ pNat r /\ word_div X (pow2 k) q /\ paRem X (pow2 k) r /\ Z = pAdd (pMul r (pow2 h)) q)))")
		# Absolute magnitude of an N-bit pattern interpreted in two's complement.
		(def F w32_magnitude ((N X A class)) wff
			#"pNat A /\ (w32_negative N X /\ pAdd X A = pow2 N \/ ~ w32_negative N X /\ A = X)")
		# Trap exactly for zero divisors or MIN / -1 signed division, never for MIN % -1.
		(def F w32_intTrap ((O N X Y class)) wff
			#"((O = w32_op_div_s \/ O = w32_op_div_u \/ O = w32_op_rem_s \/ O = w32_op_rem_u) /\ Y = mz) \/ (O = w32_op_div_s /\ pAdd X X = pow2 N /\ ms Y = pow2 N)")
		# Signed quotient truncates toward zero; nonzero remainder has the dividend's sign.
		(def F w32_evalSignedDiv ((O N X Y Z class) (dummy a b v set)) wff
			#"E. a E. b E. v (w32_magnitude N X a /\ w32_magnitude N Y b /\ pNat v /\ ( O = w32_op_div_s /\ word_div a b v /\ ((w32_negative N X <-> w32_negative N Y) /\ Z = v \/ ~ (w32_negative N X <-> w32_negative N Y) /\ paRem (pAdd v Z) (pow2 N) mz) \/ O = w32_op_rem_s /\ paRem a b v /\ (w32_negative N X /\ paRem (pAdd v Z) (pow2 N) mz \/ ~ w32_negative N X /\ Z = v)))")
		# Successful evaluation of a binary operator on legal N-bit patterns, left operand first.
		(def F w32_evalBinary ((O N X Y Z class)) wff
			#"~ w32_intTrap O N X Y /\ ( O = w32_op_add /\ paRem (pAdd X Y) (pow2 N) Z \/ O = w32_op_sub /\ paRem (pAdd Z Y) (pow2 N) X \/ O = w32_op_mul /\ paRem (pMul X Y) (pow2 N) Z \/ O = w32_op_div_u /\ word_div X Y Z \/ O = w32_op_rem_u /\ paRem X Y Z \/ w32_evalSignedDiv O N X Y Z \/ w32_evalBitwise O N X Y Z \/ w32_evalShift O N X Y Z)")
		# Two's complement less-than: sign first, then unsigned order within a sign.
		(def F w32_signedLT ((N X Y class)) wff
			#"w32_negative N X /\ ~ w32_negative N Y \/ (w32_negative N X <-> w32_negative N Y) /\ paLT X Y")
		# Evaluate an integer comparison, yielding zero or one.
		(def F w32_evalRel ((O N X Y Z class)) wff
			#"O = w32_op_eq /\ w32_numBool (X = Y) Z \/ O = w32_op_ne /\ w32_numBool (~ X = Y) Z \/ O = w32_op_lt_u /\ w32_numBool (paLT X Y) Z \/ O = w32_op_lt_s /\ w32_numBool (w32_signedLT N X Y) Z \/ O = w32_op_gt_u /\ w32_numBool (paLT Y X) Z \/ O = w32_op_gt_s /\ w32_numBool (w32_signedLT N Y X) Z \/ O = w32_op_le_u /\ w32_numBool (~ paLT Y X) Z \/ O = w32_op_le_s /\ w32_numBool (~ w32_signedLT N Y X) Z \/ O = w32_op_ge_u /\ w32_numBool (~ paLT X Y) Z \/ O = w32_op_ge_s /\ w32_numBool (~ w32_signedLT N X Y) Z")
		# Evaluate wrap or an integer extension with explicit input and output widths.
		(def F w32_evalConvert ((I N X R Z class) (dummy m set)) wff
			#"I = w32_wrap /\ (N = u40 /\ R = u20 /\ paRem X (pow2 u20) Z) \/ (N = u20 /\ R = u40) /\ (I = w32_extendI32 mz /\ Z = X \/ I = w32_extendI32 u1 /\ w32_signExtend u20 u40 X Z) \/ (R = N /\ E. m (I = w32_extendLow N m /\ w32_extendLowWidth N m /\ w32_signExtendLow m N X Z))")
		# Read a present integer operand at stack index I, including a zero bit pattern.
		(def F w32_numAt ((V I N X class)) wff #"w32_width N /\ yb_bits N X /\ w32_hasAt V I (w32_val N X)")
		# Successful numeric execution consumes C entries and produces one typed result.
		(def F w32_numResult ((I V C R Z class) (dummy o n x y set)) wff
			#"(w32_width R /\ yb_bits R Z) /\ ( I = w32_const R Z /\ C = mz \/ (C = u1 /\ E. n E. x (w32_numAt V mz n x /\ ((E. o (I = w32_unop o n /\ w32_evalUnary o n x R Z)) \/ w32_evalConvert I n x R Z))) \/ (C = u2 /\ E. n E. x E. y E. o (w32_numAt V mz n y /\ w32_numAt V u1 n x /\ ( I = w32_binop o n /\ (R = n /\ w32_evalBinary o n x y Z) \/ I = w32_relop o n /\ (R = u20 /\ w32_evalRel o n x y Z)))))")
		# Raw numeric step, independent of module M; binary operands are right at top, left beneath.
		(def F w32_numericStep ((M S E T class) (dummy i g k v l b r c n z o x y set)) wff
			#"E. i E. g E. k E. v E. l E. b E. r (w32_fetch S i g k v l b r /\ ( (E. c E. n E. z (w32_numResult i v c n z /\ E = mz /\ T = w32_run g k (seq_cons (w32_val n z) (seq_drop v c)) l b r)) \/ (E. o E. n E. x E. y (i = w32_binop o n /\ w32_numAt v mz n y /\ w32_numAt v u1 n x /\ w32_intTrap o n x y /\ w32_trap E T))))")
	))
