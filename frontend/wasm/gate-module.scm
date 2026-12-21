# Transpiled once from R3.1.3/p3.mm1 at 53d8059; this is the source
(define-library (frontend wasm gate-module)
	(import (owl toplevel)
		(core file)
		(prefix (only (frontend wasm module top) F) frontend/wasm/module/top:)
		(prefix (only (frontend wasm module bnd) F) frontend/wasm/module/bnd:)
		(prefix (only (frontend wasm module xre) F) frontend/wasm/module/xre:)
		(prefix (only (frontend wasm module term) F) frontend/wasm/module/term:)
		(prefix (only (frontend wasm module xexit) F) frontend/wasm/module/xexit:)
		(prefix (only (frontend wasm module xmem2) F) frontend/wasm/module/xmem2:))
	(export F)
	(begin
		(define F (unit "frontend/wasm/gate-module"))
		# R3.1.3-P3: R3.1.2's general simulation `fe_simGen` / `fe_simGen2` and source progress `fe_termGen` for modules with
		# `i32.load8_u` / `i32.store8`, the WASM memory held in the heap of the YAIR world
		(import-unit F frontend/wasm/module/top:F)
		(import-unit F frontend/wasm/module/bnd:F)
		(import-unit F frontend/wasm/module/xre:F)
		(import-unit F frontend/wasm/module/term:F)
		(import-unit F frontend/wasm/module/xexit:F)
		(import-unit F frontend/wasm/module/xmem2:F)))
