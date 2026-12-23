(define-library (model wasm wasm32 wasip1)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model wasm wasm32 wasi_abi) F) model/wasm/wasm32/wasi_abi:)
		(prefix (only (model wasm wasm32 wasi_io) F) model/wasm/wasm32/wasi_io:))
	(export F)
	(begin
		(define F (unit "model/wasm/wasm32/wasip1"))
		(import-unit F model/wasm/wasm32/wasi_abi:F)
		(import-unit F model/wasm/wasm32/wasi_io:F)

		# Map the offered field name to the direction of the transfer.
		(def F wp1_direction ((N D class)) wff #"(N = wp1_read /\ D = mz) \/ (N = wp1_write /\ D = u1)")
		# Descriptor, list pointer, entry count and result pointer, in declaration order.
		(def F wp1_args ((A F P K Q class)) wff
			#"yb_bits u20 F /\ yb_bits u20 P /\ yb_bits u20 K /\ yb_bits u20 Q /\ A = seq_cons (w32_val u20 F) (seq_cons (w32_val u20 P) (seq_cons (w32_val u20 K) (bytes_one (w32_val u20 Q))))")
		# Keep all status bits. Some hosts reject codes at least 126; none return to the guest.
		(def F wp1_terminate ((A B T E X class) (dummy c set)) wff
			#"E. c (A = bytes_one (w32_val u20 c) /\ yb_bits u20 c /\ ( (T = B /\ E = linux_amd64_exitEvent c /\ X = w32_hostExit c) \/ (~ paLT c (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1)))))) /\ wp1_trap B T E X)))")
		# Dispatch any matching import index using the module's own octets and the per-call token.
		(def F wp1_reply ((I T E X class) (dummy j a b n d o f p k q set)) wff
			#"E. j E. a E. b (pNat j /\ bytes_seq b (w32_len b) /\ bytes_seq T (w32_len b) /\ ( (I = w32_hostInput (w32_importId j wp1_module wp1_exit) wp1_exitSig a b mz /\ wp1_terminate a b T E X) \/ E. n E. d E. o E. f E. p E. k E. q ( I = w32_hostInput (w32_importId j wp1_module n) wp1_ioSig a b o /\ wp1_direction n d /\ wp1_args a f p k q /\ wp1_io d f b p k q o T E X)))")
		# Fixed host relation H for these three offers; no totality assumption on other inputs.
		(def F wp1_host ((dummy i r t e x set)) class
			#"relationClass i r (E. t E. e E. x (r = pr t (pr e x) /\ wp1_reply i t e x))")
		# Observable histories of admitted commands. Returning from _start still emits w32_doneEvent mz.
		(def F wasip1_traces ((M class)) class #"traces (wasip1_starts M) (w32_steps M wp1_host)")
	))
