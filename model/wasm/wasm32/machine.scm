(define-library (model wasm wasm32 machine)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model wasm wasm32 host) F) model/wasm/wasm32/host:)
		(prefix (only (model wasm wasm32 init) F) model/wasm/wasm32/init:)
		(prefix (only (model wasm wasm32 memory) F) model/wasm/wasm32/memory:)
		(prefix (only (model wasm wasm32 variable) F) model/wasm/wasm32/variable:))
	(export F)
	(begin
		(define F (unit "model/wasm/wasm32/machine"))
		(import-unit F model/wasm/wasm32/host:F)
		(import-unit F model/wasm/wasm32/init:F)
		(import-unit F model/wasm/wasm32/memory:F)
		(import-unit F model/wasm/wasm32/variable:F)

		# Visible normal completion, disjoint from Linux events and the semantic trap.
		(def F w32_doneEvent ((A class)) class #"pr u4 A")
		# Emit the completed command's results and terminate.
		(def F w32_doneStep ((S E T class) (dummy a set)) wff
			#"E. a (S = w32_done a /\ E = w32_doneEvent a /\ T = mz)")
		# Raw steps on live states; missing rules give run_ub, never a fallback trap.
		(def F w32_step ((M H S E T class)) wff
			#"~ S = mz /\ ( w32_numericStep M S E T \/ w32_memoryStep M S E T \/ w32_variableStep M S E T \/ w32_controlStep M S E T \/ w32_callStep M S E T \/ w32_returnStep M S E T \/ w32_hostStep M H S E T \/ w32_bootStep M S E T \/ w32_doneStep S E T)")
		# Raw steps as the trace machine's state-to-(event, state) relation.
		(def F w32_steps ((M H class) (dummy s p e t set)) class
			#"relationClass s p (E. e E. t (p = pr e t /\ w32_step M H s e t))")
		# Raw boot singleton for request Q, not yet restricted by validation or linking.
		(def F w32_starts ((Q class) (dummy s set)) class #"{s | s = w32_boot Q mz}")
		# Raw trace histories of module M with fixed host relation H and optional export request Q.
		(def F w32_traces ((M H Q class)) class #"traces (w32_starts Q) (w32_steps M H)")
	))
