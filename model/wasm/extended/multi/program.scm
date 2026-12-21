# Transpiled once from R2.2-zf.2a/multi/program.mm1 at b4bcc39179ce; this is the source
(define-library (model wasm extended multi program)
	(import (owl toplevel)
		(core file)
		(prefix (only (model wasm extended multi unit) F) model/wasm/extended/multi/unit:))
	(export F)
	(begin
		(define F (unit "model/wasm/extended/multi/program"))
		(import-unit F model/wasm/extended/multi/unit:F)
		# R2.2-slice2 `cycle/multi.wat`, `call_indirect` replaced by `call 1` (no table design yet, WFD6 open)
		(def F ws_mvGet0 () class #"ws_inst ws_tGet mz")
		(def F ws_mvGet1 () class #"ws_inst ws_tGet (ms mz)")
		# f (export 0): `local.get 0; local.get 1; call 1`; static peak 2
		(def F ws_mvFBody () class
			#"ws_cons ws_mvGet0 (ws_cons ws_mvGet1 (ws_cons (ws_inst ws_tCall (ms mz)) mz))")
		# g (function 1): `local.get 0; if (result i32 i64) [local.get 0; local.get 1] else [i32.const 0; i64.const 0] end`
		(def F ws_mvYes () class #"ws_cons ws_mvGet0 (ws_cons ws_mvGet1 mz)")
		(def F ws_mvNo () class #"ws_cons (ws_inst ws_tC32 mz) (ws_cons (ws_inst ws_tC64 mz) mz)")
		(def F ws_mvIf () class
			#"ws_inst ws_tIf (ws_pr (ws_pr bytes_empty ws_mPair) (ws_pr ws_mvYes ws_mvNo))")
		(def F ws_mvGBody () class #"ws_cons ws_mvGet0 (ws_cons ws_mvIf mz)")
		# Both `(param i32 i64) (result i32 i64)`, no declared locals; g's static peak is 2 (the results of either arm)
		(def F ws_mvF () class #"ws_func ws_mPair ws_mPair bytes_empty ws_mvFBody (ms (ms mz))")
		(def F ws_mvG () class #"ws_func ws_mPair ws_mPair bytes_empty ws_mvGBody (ms (ms mz))")
		# `(memory 1 1)`, no data
		(def F ws_mvMod () class
			#"ws_module (seq_cons ws_mvF (seq_cons ws_mvG bytes_empty)) (ms mz) (ms mz) bytes_empty")
		# Numerals; the budget is `cost f + cost g`
		(def F ws_mvFive () class #"ms (ms (ms (ms (ms mz))))")
		(def F ws_mvSix () class #"ms ws_mvFive")
		(def F ws_mvNine () class #"ms (ms (ms (ms ws_mvFive)))")
		(def F ws_mvEleven () class #"ms (ms (ms (ms (ms ws_mvSix))))")
		(def F ws_mvTwelve () class #"ms ws_mvEleven")
		(def F ws_mvBudget () class #"ws_mvTwelve")
		# The boot memory instance of `ws_invoke`
		(def F ws_mvMem () class
			#"ws_memory (ws_pages ws_mvMod) (ws_image (ws_data ws_mvMod) (ws_memSize ws_mvMod))")
		# States of f(X, Y): host stack `[Y, X]` (top first), locals `[X, Y]` in declaration order in both frames
		(def F ws_mvArgs ((X Y class)) class #"seq_cons Y (seq_cons X bytes_empty)")
		(def F ws_mvLocals ((X Y class)) class #"seq_cons X (seq_cons Y bytes_empty)")
		(def F ws_mvFr0 () class #"ws_cons (ws_frame (ms (ms mz)) mz bytes_empty bytes_empty mz mz) mz")
		(def F ws_mvFr1 ((X Y class)) class
			#"ws_cons (ws_frame (ms (ms mz)) mz bytes_empty (ws_mvLocals X Y) mz ws_mvSix) ws_mvFr0")
		(def F ws_mv0 ((X Y class)) class
			#"ws_run (ws_cons (ws_inst ws_tCall mz) mz) (ws_mvArgs X Y) bytes_empty mz mz mz ws_mvMem")
		(def F ws_mv1 ((X Y class)) class
			#"ws_run ws_mvFBody bytes_empty (ws_mvLocals X Y) mz ws_mvFr0 ws_mvSix ws_mvMem")
		(def F ws_mv2 ((X Y class)) class
			#"ws_run (ws_cons ws_mvGet1 (ws_cons (ws_inst ws_tCall (ms mz)) mz)) (seq_cons X bytes_empty) (ws_mvLocals X Y) mz ws_mvFr0 ws_mvSix ws_mvMem")
		(def F ws_mv3 ((X Y class)) class
			#"ws_run (ws_cons (ws_inst ws_tCall (ms mz)) mz) (ws_mvArgs X Y) (ws_mvLocals X Y) mz ws_mvFr0 ws_mvSix ws_mvMem")
		(def F ws_mv4 ((X Y class)) class
			#"ws_run ws_mvGBody bytes_empty (ws_mvLocals X Y) mz (ws_mvFr1 X Y) ws_mvTwelve ws_mvMem")
		(def F ws_mv5 ((X Y class)) class
			#"ws_run (ws_cons ws_mvIf mz) (seq_cons X bytes_empty) (ws_mvLocals X Y) mz (ws_mvFr1 X Y) ws_mvTwelve ws_mvMem")
		# Inside the chosen arm `A` of g: code `C`, operands `K`
		(def F ws_mvArm ((X Y C K A class)) class
			#"ws_run C K (ws_mvLocals X Y) (ws_cons (ws_label mz (ms (ms mz)) A bytes_empty mz) mz) (ws_mvFr1 X Y) ws_mvTwelve ws_mvMem")
		# After the `if`, after g, after f, with results `K`
		(def F ws_mv9 ((X Y K class)) class
			#"ws_run mz K (ws_mvLocals X Y) mz (ws_mvFr1 X Y) ws_mvTwelve ws_mvMem")
		(def F ws_mv10 ((X Y K class)) class #"ws_run mz K (ws_mvLocals X Y) mz ws_mvFr0 ws_mvSix ws_mvMem")
		(def F ws_mv11 ((K class)) class #"ws_run mz K bytes_empty mz mz mz ws_mvMem")))
