# Transpiled once from R3.1.3/fg/top.mm1 at 53d8059; this is the source
(define-library (frontend wasm module top)
	(import (owl toplevel)
		(core file)
		(prefix (only (frontend wasm module topC) F) frontend/wasm/module/topC:))
	(export F)
	(begin
		(define F (unit "frontend/wasm/module/top"))
		(import-unit F frontend/wasm/module/topC:F)
		# Headline: for every module validating at label depth `D` with 64-bit room under budget `B`, and typed arguments,
		# every run of the compiled program from the host entry is safe and ends as some WASM run of the same input does
		(theorem F pub fe_simGen ((M B D Args class) (c w set))
			#"ws_valid M -> fg_deep M D -> fg_room M B D -> fg_bnd M -> fg_stk (ws_params (fe_fn M mz)) Args -> fe_world word_V (fe_prog M) B w -> fe_mentry M Args c w -> fe_simAll word_V M (fe_prog M) B Args c"
			'fgo_sim)))
