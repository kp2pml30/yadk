(define-library (model wasm wasm32 wasi_iovec)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model wasm wasm32 base) F) model/wasm/wasm32/base:))
	(export F)
	(begin
		(define F (unit "model/wasm/wasm32/wasi_iovec"))
		(import-unit F model/wasm/wasm32/base:F)

		# Read one little-endian u32 without wrapping the effective address.
		(def F wp1_word ((B P X class)) wff
			#"w32_fits B P u4 /\ yb_bits u20 X /\ bytes_slice B P u4 = mem_raw_le u4 X")
		# Descriptor J starts at P + 8*J; a host may cache descriptors or read them lazily.
		(def F wp1_iovec ((B C P J A L class) (dummy m q set)) wff
			#"E. m E. q ((m = B \/ m = C) /\ q = pAdd P (pMul u8 J) /\ wp1_word m q A /\ wp1_word m (pAdd q u4) L)")
		# A zero-length buffer need not be dereferenced, even if its pointer is out of range.
		(def F wp1_buffer ((B A L class)) wff #"L = mz \/ w32_fits B A L")
		# Descriptor index, position in the joined octets, and current guest memory.
		(def F wp1_cursor ((J U C class)) class #"pr J (pr U C)")
		# D is zero for read, one for write. Scatter in list order or gather from the original bytes.
		(def F wp1_chunk ((D C A L V T class)) wff
			#"wp1_buffer C A L /\ bytes_seq V L /\ ( (D = mz /\ T = seq_write C A V L) \/ (D = u1 /\ V = bytes_slice C A L /\ T = C))")
		# One internal cursor step, not a guest step or a host event.
		(def F wp1_chunks ((D B P W class) (dummy s t j u c a l m set)) class
			#"relationClass s t (E. j E. u E. c E. a E. l E. m ( s = wp1_cursor j u c /\ pNat j /\ pNat u /\ wp1_iovec B c P j a l /\ wp1_chunk D c a l (bytes_slice W u l) m /\ t = wp1_cursor (ms j) (pAdd u l) m))")
		# Process exactly K descriptors, joining exactly N octets in W. K may be zero.
		(def F wp1_join ((D B P K W N C class) (dummy s t k set)) wff
			#"bytes_seq W N /\ bytes_seq C (w32_len B) /\ E. s E. t E. k ( s = wp1_cursor mz mz B /\ t = wp1_cursor K N C /\ k = K /\ finiteNat k /\ foldVal s (wp1_chunks D B P W) k t)")
		# The next descriptor is inaccessible or names an inaccessible nonempty buffer.
		(def F wp1_badNext ((B C P J class) (dummy a l set)) wff
			#"~ w32_fits B (pAdd P (pMul u8 J)) u8 \/ E. a E. l (wp1_iovec B C P J a l /\ ~ wp1_buffer C a l)")
		# After earlier entries, a host may consume input before discovering that the copy cannot fit.
		(def F wp1_failedCopy ((B P K W N R C class) (dummy j u a l h v set)) wff
			#"E. j E. u E. a E. l E. h E. v ( paLT j K /\ wp1_join mz B P j (bytes_slice W mz u) u h /\ wp1_iovec B h P j a l /\ ~ wp1_buffer h a l /\ N = pAdd u l /\ paLT u R /\ pNat v /\ ~ paLT R (pAdd u v) /\ wp1_buffer h a v /\ C = seq_write h a (bytes_slice W u v) v)")
		# A positive transfer before a witnessed fault, not ordinary short I/O on a valid list.
		(def F wp1_faultJoin ((D B P K W N R C class) (dummy j set)) wff
			#"bytes_seq W N /\ bytes_seq C (w32_len B) /\ paLT mz R /\ linux_amd64_count N R /\ ( E. j (paLT j K /\ wp1_join D B P j W N C /\ wp1_badNext B C P j) \/ (D = mz /\ wp1_failedCopy B P K W N R C))")
		# A lazy read may copy only the actual short count into an otherwise OOB final buffer.
		(def F wp1_shortCopy ((B P K W N R C class) (dummy j u a l h v set)) wff
			#"E. j E. u E. a E. l E. h E. v ( paLT j K /\ wp1_join mz B P j (bytes_slice W mz u) u h /\ wp1_iovec B h P j a l /\ ~ wp1_buffer h a l /\ N = pAdd u l /\ pNat v /\ R = pAdd u v /\ wp1_buffer h a v /\ C = seq_write h a (bytes_slice W u v) v)")
		# A lazy transfer can also see a Linux error before examining an inaccessible suffix.
		(def F wp1_ioJoin ((D B P K W N R C class) (dummy j set)) wff
			#"wp1_join D B P K W N C \/ ( bytes_seq W N /\ bytes_seq C (w32_len B) /\ ( E. j (paLT j K /\ paLT mz N /\ wp1_join D B P j W N C /\ wp1_badNext B C P j) \/ (D = mz /\ linux_amd64_count N R /\ wp1_shortCopy B P K W N R C) \/ (D = mz /\ linux_amd64_error R /\ wp1_shortCopy B P K W N mz C)))")
	))
