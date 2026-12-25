(define-library (model wasm wasm32 wasi_io)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model wasm wasm32 wasi_iovec) F) model/wasm/wasm32/wasi_iovec:)
		(prefix (only (model wasm wasm32 host) F) model/wasm/wasm32/host:))
	(export F)
	(begin
		(define F (unit "model/wasm/wasm32/wasi_io"))
		(import-unit F model/wasm/wasm32/wasi_iovec:F)
		(import-unit F model/wasm/wasm32/host:F)

		# A WASI errno is one of the nonzero Preview 1 cases 1 through 76, not a Linux error word.
		(def F wp1_errno ((X class)) wff #"yb_bits u20 X /\ paLT mz X /\ ~ paLT (pAdd u40 (pAdd u8 u4)) X")
		# Return a single i32 to the caller, in declaration order.
		(def F wp1_return ((X class)) class #"w32_hostReturn (bytes_one (w32_val u20 X))")
		# Read/write at most N bytes, R of them. Even the greatest count is below every encoded Linux error.
		(def F wp1_result ((N R class)) wff
			#"yb_bits u40 N /\ ~ paLT word_mod64 (pAdd N u1000) /\ linux_amd64_count N R")
		# Reads expose the prefix that was read only; writes expose the whole joined request. A host whose own call fails refuses, or
		# fails after a transfer of zero bytes: no event has a Linux error.
		(def F wp1_event ((D F W N R E class)) wff
			#"wp1_result N R /\ ( (D = mz /\ E = linux_amd64_readEvent F N R (bytes_slice W mz R)) \/ (D = u1 /\ E = linux_amd64_writeEvent F W R))")
		# A successful ABI return stores the count last, after any changes to read buffers.
		(def F wp1_success ((C Q N R T X class)) wff
			#"linux_amd64_count N R /\ yb_bits u20 R /\ w32_fits C Q u4 /\ T = seq_write C Q (mem_raw_le u4 R) u4 /\ X = wp1_return mz")
		# Check the whole call in its original memory, independent of which entries the host uses.
		(def F wp1_fault ((B P K Q class) (dummy j set)) wff
			#"~ paRem P u4 mz \/ ~ paRem Q u4 mz \/ ~ w32_fits B Q u4 \/ ~ w32_fits B P (pMul u8 K) \/ E. j (word_below K j /\ wp1_badNext B B P j)")
		# After the transfer L, keep effects C but skip the count store. An errno shows in the event. Only a fault in B can issue the
		# visible-trap token.
		(def F wp1_failed ((B P K Q L C T E X class) (dummy e set)) wff
			#"T = C /\ ( E. e (wp1_errno e /\ E = w32_failedEvent L e /\ X = wp1_return e) \/ E = L /\ (wp1_fault B P K Q /\ X = w32_hostContinue u1 \/ X = w32_hostContinue u2))")
		# One logical transfer. Even one that moved all octets can precede a WASI failure.
		(def F wp1_transfer ((D F B P K Q T E X class) (dummy w n r c l set)) wff
			#"E. w E. n E. r E. c E. l (wp1_event D F w n r l /\ ( (wp1_ioJoin D B P K w n r c /\ (wp1_success c Q n r T X /\ E = l \/ wp1_failed B P K Q l c T E X)) \/ (D = mz /\ wp1_failedCopy B P K w n r c /\ wp1_failed B P K Q l c T E X)))")
		# Trap with no further I/O and no memory change.
		(def F wp1_trap ((B T E X class)) wff #"T = B /\ E = w32_trapEvent /\ X = w32_hostTrap")
		# A host abort ends the run silently, preserving any earlier transfer event.
		(def F wp1_abort ((B T E X class)) wff #"T = B /\ E = mz /\ X = w32_hostAbort")
		# Only fresh calls inspect memory. Continuations deliver the selected outcome without repeating I/O.
		(def F wp1_io ((D F B P K Q O T E X class) (dummy e set)) wff
			#"(O = mz /\ ( (E. e (wp1_errno e /\ T = B /\ E = w32_refusedEvent D F e /\ X = wp1_return e)) \/ (wp1_fault B P K Q /\ wp1_trap B T E X) \/ wp1_abort B T E X \/ wp1_transfer D F B P K Q T E X)) \/ (O = u1 /\ wp1_trap B T E X) \/ (O = u2 /\ wp1_abort B T E X)")
	))
