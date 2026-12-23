(define-library (model wasm wasm32 memory)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model wasm wasm32 numeric) F) model/wasm/wasm32/numeric:))
	(export F)
	(begin
		(define F (unit "model/wasm/wasm32/memory"))
		(import-unit F model/wasm/wasm32/numeric:F)

		# Integer load: N result bits, K octets, sign flag S, offset O, alignment exponent A.
		(def F w32_load ((N K S O A class)) class #"pr u1 (pr mz (pr N (pr K (pr S (pr O A)))))")
		# Integer store: N operand bits, K octets, offset O, alignment exponent A.
		(def F w32_storeInt ((N K O A class)) class #"pr u1 (pr u1 (pr N (pr K (pr O A))))")
		# Push the current size of memory zero in pages.
		(def F w32_memorySize () class #"pr u1 (pr u2 mz)")
		# Grow memory zero by a page count.
		(def F w32_memoryGrow () class #"pr u1 (pr (ms u2) mz)")
		# Copy a range within memory zero.
		(def F w32_memoryCopy () class #"pr u1 (pr u4 mz)")
		# Fill a range of memory zero with an octet.
		(def F w32_memoryFill () class #"pr u1 (pr (ms u4) mz)")
		# Legal access widths: K octets of an N-bit integer.
		(def F w32_accessWidth ((N K class)) wff #"w32_width N /\ (K = u1 \/ K = u2 \/ K = u4 \/ N = u40 /\ K = u8)")
		# Load flag: zero for full or unsigned accesses, one only for signed packed loads.
		(def F w32_loadWidth ((N K S class)) wff #"w32_accessWidth N K /\ (S = mz \/ S = u1 /\ paLT (pMul u8 K) N)")
		# Decode K little-endian octets and extend to N bits according to S.
		(def F w32_loadBits ((B A K N S Z class) (dummy x set)) wff
			#"E. x (yb_bits (pMul u8 K) x /\ bytes_slice B A K = mem_raw_le K x /\ (S = mz /\ Z = x \/ S = u1 /\ w32_signExtend (pMul u8 K) N x Z))")
		# Full/packed load at the nonwrapping sum of address and offset, ignoring alignment.
		(def F w32_loadRun ((I B V E W class) (dummy n k s o a x d z set)) wff
			#"E. n E. k E. s E. o E. a E. x E. d ( I = w32_load n k s o a /\ w32_loadWidth n k s /\ yb_bits u20 o /\ w32_numAt V mz u20 x /\ d = pAdd x o /\ ( (w32_fits B d k /\ E. z (w32_loadBits B d k n s z /\ E = mz /\ W = seq_cons (w32_val n z) (seq_drop V u1))) \/ (~ w32_fits B d k /\ E = w32_trapEvent)))")
		# Full/packed store of the low K octets, with value above address.
		(def F w32_storeRun ((I B V E C W class) (dummy n k o a x y d set)) wff
			#"E. n E. k E. o E. a E. x E. y E. d ( I = w32_storeInt n k o a /\ w32_accessWidth n k /\ yb_bits u20 o /\ w32_numAt V mz n y /\ w32_numAt V u1 u20 x /\ d = pAdd x o /\ ( (w32_fits B d k /\ E = mz /\ C = seq_write B d (mem_raw_le k y) k /\ W = seq_drop V u2) \/ (~ w32_fits B d k /\ E = w32_trapEvent)))")
		# Copy from the old memory snapshot, checking both ranges even for zero length.
		(def F w32_copyRun ((B V E C W class) (dummy n s d set)) wff
			#"E. n E. s E. d (w32_numAt V mz u20 n /\ w32_numAt V u1 u20 s /\ w32_numAt V u2 u20 d /\ ( (w32_fits B d n /\ w32_fits B s n /\ E = mz /\ C = seq_write B d (bytes_slice B s n) n /\ W = seq_drop V (ms u2)) \/ (~ (w32_fits B d n /\ w32_fits B s n) /\ E = w32_trapEvent)))")
		# Fill with the low octet of the i32 value, checking even a zero-length range.
		(def F w32_fillRun ((B V E C W class) (dummy n x d o set)) wff
			#"E. n E. x E. d (w32_numAt V mz u20 n /\ w32_numAt V u1 u20 x /\ w32_numAt V u2 u20 d /\ ( (w32_fits B d n /\ E. o (yb_bits u8 o /\ paRem x u100 o /\ E = mz /\ C = seq_write B d (seq_rep o n) n /\ W = seq_drop V (ms u2))) \/ (~ w32_fits B d n /\ E = w32_trapEvent)))")
		# Current page count P for an octet vector with exactly P pages.
		(def F w32_memPages ((B P class)) wff #"yb_bits u20 P /\ w32_len B = pMul P u10000")
		# Grow: always allow -1; success returns the old size and appends zero octets.
		(def F w32_growRun ((B H V C W class) (dummy p n f set)) wff
			#"E. p E. n (w32_memPages B p /\ w32_numAt V mz u20 n /\ ( (E. f (yb_bits u20 f /\ ms f = u100000000 /\ C = B /\ W = seq_cons (w32_val u20 f) (seq_drop V u1))) \/ (~ paLT H (pAdd p n) /\ C = w32_cat B (seq_rep mz (pMul n u10000)) /\ W = seq_cons (w32_val u20 p) (seq_drop V u1))))")
		# Raw memory step; memory must be declared even if its byte vector is empty.
		(def F w32_memoryStep ((M S E T class) (dummy i g k v l b r m a h j q c w p set)) wff
			#"E. i E. g E. k E. v E. l E. b E. r E. m E. a E. h E. j E. q E. c E. w ( w32_fetch S i g k v l b r /\ g = w32_store m j q /\ w32_memLimits M a h /\ w32_limitsOk a h /\ bytes_seq m (w32_len m) /\ ( (c = m /\ w32_loadRun i m v E w) \/ w32_storeRun i m v E c w \/ (i = w32_memoryCopy /\ w32_copyRun m v E c w) \/ (i = w32_memoryFill /\ w32_fillRun m v E c w) \/ (i = w32_memorySize /\ E. p (w32_memPages m p /\ E = mz /\ c = m /\ w = seq_cons (w32_val u20 p) v)) \/ (i = w32_memoryGrow /\ E = mz /\ w32_growRun m h v c w)) /\ ( (E = mz /\ T = w32_run (w32_store c j q) k w l b r) \/ w32_trap E T))")
	))
