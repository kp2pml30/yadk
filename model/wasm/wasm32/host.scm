(define-library (model wasm wasm32 host)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model wasm wasm32 invoke) F) model/wasm/wasm32/invoke:))
	(export F)
	(begin
		(define F (unit "model/wasm/wasm32/host"))
		(import-unit F model/wasm/wasm32/invoke:F)

		# Host input is the import identity, signature, declaration-order arguments, octets and opaque token.
		(def F w32_hostInput ((I Y A B O class)) class #"pr I (pr Y (pr A (pr B O)))")
		# Yield with a new per-invocation token O.
		(def F w32_hostContinue ((O class)) class #"pr mz O")
		# Return declaration-order results A.
		(def F w32_hostReturn ((A class)) class #"pr u1 A")
		# End the run with Linux exit status C.
		(def F w32_hostExit ((C class)) class #"pr u2 C")
		# End the run with a visible semantic trap.
		(def F w32_hostTrap () class #"pr (ms u2) mz")
		# End the run without emitting an event.
		(def F w32_hostAbort () class #"pr u4 mz")
		# H is fixed for the run; edge I yields octets B, event E and action X.
		(def F w32_hostReply ((H I B E X class)) wff #"pr I (pr B (pr E X)) e. H")
		# The host refuses a call with the errno X and moves nothing: D is zero for a read of the descriptor F, one for a write.
		(def F w32_refusedEvent ((D F X class)) class #"pr (Tb1 u1) (pr D (pr F X))")
		# The transfer with the event E moved what E says, but its caller gets the errno X.
		(def F w32_failedEvent ((E X class)) class #"pr (Tb1 u2) (pr E X)")
		# One Linux-shaped read/write event with a count.
		(def F w32_hostTransfer ((E class) (dummy f n b r set)) wff
			#"E. f E. n E. b E. r ( yb_bits u40 f /\ yb_bits u40 n /\ linux_amd64_count n r /\ ( (E = linux_amd64_readEvent f n r b /\ bytes_seq b r) \/ (E = linux_amd64_writeEvent f b r /\ bytes_seq b n)))")
		# Continuing or returning emits silence, a transfer, or a failure with a nonzero errno.
		(def F w32_hostIO ((E class) (dummy d f l x set)) wff
			#"E = mz \/ w32_hostTransfer E \/ E. x (yb_bits u20 x /\ paLT mz x /\ ( E. d E. f ((d = mz \/ d = u1) /\ yb_bits u20 f /\ E = w32_refusedEvent d f x) \/ E. l (w32_hostTransfer l /\ E = w32_failedEvent l x)))")
		# Hosts must supply an accepted reply at every reachable pending state to avoid run_ub.
		(def F w32_hostStep ((M H S E T class) (dummy i p w a o b d g r c x z set)) wff
			#"E. i E. p E. w E. a E. o E. b E. d E. g E. r E. c E. x ( S = w32_pending i (w32_sig p w) a o (w32_store b d g) r /\ bytes_seq b (w32_len b) /\ bytes_seq c (w32_len b) /\ w32_hostReply H (w32_hostInput i (w32_sig p w) a b o) c E x /\ ( (w32_hostIO E /\ ( E. z (x = w32_hostContinue z /\ T = w32_pending i (w32_sig p w) a z (w32_store c d g) r) \/ E. z (x = w32_hostReturn z /\ w32_typed z w /\ w32_resume M (w32_store c d g) r z T))) \/ E. z (x = w32_hostExit z /\ yb_bits u40 z /\ E = linux_amd64_exitEvent z /\ T = mz) \/ (x = w32_hostTrap /\ w32_trap E T) \/ (x = w32_hostAbort /\ E = mz /\ T = mz)))")
	))
