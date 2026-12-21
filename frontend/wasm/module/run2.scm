# Transpiled once from R3.1.3/stage/R3.1.2/fg/run2.mm1 at 53d8059; this is the source
(define-library (frontend wasm module run2)
	(import (owl toplevel)
		(core file)
		(prefix (only (frontend wasm module defs) F) frontend/wasm/module/defs:)
		(prefix (only (frontend wasm module run2a) F) frontend/wasm/module/run2a:)
		(prefix (only (frontend wasm module run2d) F) frontend/wasm/module/run2d:))
	(export F)
	(begin
		(define F (unit "frontend/wasm/module/run2"))
		(import-unit F frontend/wasm/module/defs:F)
		# blocks of `fe_prog M`, templates per first instruction and block runs; the stub's `fg_blkSub` and
		# `fg_blk{Entry,Zf,Cp,Ret}` are false without a code-shape hypothesis: proved as `fgr_blkSub`, `fgr_blk{Entry,Zf,Cp,Ret}`
		(import-unit F frontend/wasm/module/run2a:F)
		(import-unit F frontend/wasm/module/run2d:F)))
