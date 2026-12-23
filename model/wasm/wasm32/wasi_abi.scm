(define-library (model wasm wasm32 wasi_abi)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model wasm wasm32 validation) F) model/wasm/wasm32/validation:))
	(export F)
	(begin
		(define F (unit "model/wasm/wasm32/wasi_abi"))
		(import-unit F model/wasm/wasm32/validation:F)

		# UTF-8 octets of `wasi_snapshot_preview1`.
		(def F wp1_module () class
			#"seq_cons (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 u1)))))) (seq_cons (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) (seq_cons (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 u1)))))) (seq_cons (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 u1)))))) (seq_cons (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u2))))) (seq_cons (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 u1)))))) (seq_cons (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 u1)))))) (seq_cons (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) (seq_cons (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u1)))))) (seq_cons (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 u1)))))) (seq_cons (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 u1)))))) (seq_cons (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 u1)))))) (seq_cons (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 u1)))))) (seq_cons (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u2))))) (seq_cons (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u1)))))) (seq_cons (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 u1)))))) (seq_cons (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 u1)))))) (seq_cons (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 u1)))))) (seq_cons (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 u1)))))) (seq_cons (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 u1)))))) (seq_cons (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 u1)))))) (seq_cons (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 u1))))) mz)))))))))))))))))))))")
		# UTF-8 octets of `fd_read`.
		(def F wp1_read () class
			#"seq_cons (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 u1)))))) (seq_cons (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 u1)))))) (seq_cons (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u2))))) (seq_cons (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 u1)))))) (seq_cons (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 u1)))))) (seq_cons (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) (seq_cons (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 u1)))))) mz))))))")
		# UTF-8 octets of `fd_write`.
		(def F wp1_write () class
			#"seq_cons (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 u1)))))) (seq_cons (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 u1)))))) (seq_cons (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u2))))) (seq_cons (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 u1)))))) (seq_cons (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 u1)))))) (seq_cons (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 u1)))))) (seq_cons (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 u1)))))) (seq_cons (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 u1)))))) mz)))))))")
		# UTF-8 octets of `proc_exit`.
		(def F wp1_exit () class
			#"seq_cons (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u1)))))) (seq_cons (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 u1)))))) (seq_cons (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 u1)))))) (seq_cons (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) (seq_cons (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u2))))) (seq_cons (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 u1)))))) (seq_cons (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 u1)))))) (seq_cons (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 u1)))))) (seq_cons (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 u1)))))) mz))))))))")
		# UTF-8 octets of `memory`.
		(def F wp1_memory () class
			#"seq_cons (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 u1)))))) (seq_cons (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 u1)))))) (seq_cons (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 u1)))))) (seq_cons (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 u1)))))) (seq_cons (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 u1)))))) (seq_cons (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 u1)))))) mz)))))")
		# UTF-8 octets of `_start`.
		(def F wp1_start () class
			#"seq_cons (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u2))))) (seq_cons (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 u1)))))) (seq_cons (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 u1)))))) (seq_cons (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) (seq_cons (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 u1)))))) (seq_cons (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 u1)))))) mz)))))")
		# Both fd I/O imports take four i32 arguments and return an i32 errno.
		(def F wp1_ioSig () class #"w32_sig (seq_rep u20 u4) (bytes_one u20)")
		# proc_exit takes an i32 status and has no results.
		(def F wp1_exitSig () class #"w32_sig (bytes_one u20) mz")
		# The only WASIp1 function offers in this fragment.
		(def F wp1_offers ((dummy o set)) class
			#"{o | o = w32_offer wp1_module wp1_read wp1_ioSig \/ o = w32_offer wp1_module wp1_write wp1_ioSig \/ o = w32_offer wp1_module wp1_exit wp1_exitSig}")
		# Invoke the command's _start export without arguments after instantiation.
		(def F wp1_request () class #"w32_exportRequest wp1_start mz")
		# Admit a core-valid linked command exporting its own memory and a [] -> [] _start.
		(def F wasip1_command ((M class) (dummy y f t m g e d x s k j i v set)) wff
			#"wasm32_valid M /\ w32_linked M wp1_offers /\ w32_requestOk M wp1_request /\ E. y E. f E. t E. m E. g E. e E. d E. x E. s E. k E. j E. i E. v ( M = w32_module y f t m g e d x s /\ ~ m = mz /\ w32_hasAt x k (w32_export wp1_memory u2 mz) /\ w32_hasAt x j (w32_export wp1_start mz i) /\ w32_funcAt M i v (w32_sig mz mz))")
		# Keep exactly the admitted Wasm32 boots of these WASIp1 commands.
		(def F wasip1_starts ((M class) (dummy s set)) class
			#"{s | s e. wasm32_starts M wp1_offers wp1_request /\ wasip1_command M}")
	))
