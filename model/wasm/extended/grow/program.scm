# Transpiled once from R2.2-zf.2a/grow/program.mm1 at b4bcc39179ce; this is the source
(define-library (model wasm extended grow program)
	(import (owl toplevel)
		(core file)
		(prefix (only (model wasm extended run host) F) model/wasm/extended/run/host:))
	(export F)
	(begin
		(define F (unit "model/wasm/extended/grow/program"))
		(import-unit F model/wasm/extended/run/host:F)
		# R2.2-slice2 `growcase/example.wat`: grow by 1 to the maximum, grow by 1 again (fails), load the new page
		(def F ws_gcRs () class #"seq_cons mz (seq_cons mz (seq_cons mz bytes_empty))")
		(def F ws_gcLoad () class #"ws_cons (ws_inst ws_tLoad (ws_pr mz mz)) mz")
		(def F ws_gcRead () class #"ws_cons (ws_inst ws_tC32 u10000) ws_gcLoad")
		(def F ws_gcSecond () class #"ws_cons (ws_inst ws_tGrow mz) ws_gcRead")
		(def F ws_gcMore () class #"ws_cons (ws_inst ws_tC32 (ms mz)) ws_gcSecond")
		(def F ws_gcFirst () class #"ws_cons (ws_inst ws_tGrow mz) ws_gcMore")
		(def F ws_gcThen () class #"ws_cons (ws_inst ws_tC32 (ms mz)) ws_gcFirst")
		(def F ws_gcElse () class
			#"ws_cons (ws_inst ws_tC32 mz) (ws_cons (ws_inst ws_tC32 mz) (ws_cons (ws_inst ws_tC32 mz) mz))")
		# `if (result i32 i32 i32)`: no parameters, three results
		(def F ws_gcCond () class
			#"ws_cons (ws_inst ws_tIf (ws_pr (ws_pr bytes_empty ws_gcRs) (ws_pr ws_gcThen ws_gcElse))) mz")
		(def F ws_gcBody () class #"ws_cons (ws_inst ws_tC32 (ms mz)) ws_gcCond")
		# `(result i32 i32 i32)`, no parameters or locals, annotated peak 3 (the three arm operands; the condition is popped first)
		(def F ws_gcFunc () class #"ws_func bytes_empty ws_gcRs bytes_empty ws_gcBody (ms (ms (ms mz)))")
		# One function (export 0), memory of 1 page and maximum 2, no data
		(def F ws_gcMod () class
			#"ws_module (seq_cons ws_gcFunc bytes_empty) (ms mz) (ms (ms mz)) bytes_empty")))
