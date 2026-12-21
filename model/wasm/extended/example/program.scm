# Transpiled once from R2.2-zf.2a/example/program.mm1 at b4bcc39179ce; this is the source
(define-library (model wasm extended example program)
	(import (owl toplevel)
		(core file)
		(prefix (only (model wasm extended run host) F) model/wasm/extended/run/host:))
	(export F)
	(begin
		(define F (unit "model/wasm/extended/example/program"))
		(import-unit F model/wasm/extended/run/host:F)
		# Small numerals (unary)
		(def F ws_n4 () class #"ms (ms (ms (ms mz)))")
		(def F ws_n7 () class #"ms (ms (ms ws_n4))")
		(def F ws_n8 () class #"ms ws_n7")
		(def F ws_n15 () class #"ms (ms (ms (ms (ms (ms (ms ws_n8))))))")
		# R2.2-slice `example/recursive.wat`: `f(1)` calls `f(0)`, which returns 7 from inside a block
		(def F ws_xRet () class #"ws_cons (ws_inst ws_tRet mz) mz")
		(def F ws_xSeven () class #"ws_cons (ws_inst ws_tC32 ws_n7) ws_xRet")
		(def F ws_xCond () class #"ws_cons (ws_inst ws_tBrIf mz) ws_xSeven")
		(def F ws_xArm () class #"ws_cons (ws_inst ws_tGet mz) ws_xCond")
		(def F ws_xCall () class #"ws_cons (ws_inst ws_tCall mz) ws_xRet")
		(def F ws_xTail () class #"ws_cons (ws_inst ws_tC32 mz) ws_xCall")
		(def F ws_xBody () class
			#"ws_cons (ws_inst ws_tBlock (ws_pr (ws_pr bytes_empty bytes_empty) ws_xArm)) ws_xTail")
		# `(param i32) (result i32)`, no declared locals, annotated peak 1
		(def F ws_xI32 () class #"seq_cons mz bytes_empty")
		(def F ws_xFunc () class #"ws_func ws_xI32 ws_xI32 bytes_empty ws_xBody (ms mz)")
		# One function (export 0), one page, no data
		(def F ws_xMod () class #"ws_module (seq_cons ws_xFunc bytes_empty) (ms mz) (ms mz) bytes_empty")))
