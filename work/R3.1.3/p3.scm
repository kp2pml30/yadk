# Transpiled once from R3.1.3/p3.mm1 at 53d8059; this is the source
(define-library (R3.1.3 p3)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 fg top) F) R3.1.3/fg/top:)
		(prefix (only (R3.1.3 fg bnd) F) R3.1.3/fg/bnd:)
		(prefix (only (R3.1.3 fg xre) F) R3.1.3/fg/xre:)
		(prefix (only (R3.1.3 fg term) F) R3.1.3/fg/term:)
		(prefix (only (R3.1.3 fg xexit) F) R3.1.3/fg/xexit:)
		(prefix (only (R3.1.3 fg xmem2) F) R3.1.3/fg/xmem2:))
	(export F)
	(begin
		(define F (unit "R3.1.3/p3"))
		# R3.1.3-P3: R3.1.2's general simulation `fe_simGen` / `fe_simGen2` and source progress `fe_termGen` for modules with
		# `i32.load8_u` / `i32.store8`, the WASM memory held in the heap of the YAIR world
		(import-unit F R3.1.3/fg/top:F)
		(import-unit F R3.1.3/fg/bnd:F)
		(import-unit F R3.1.3/fg/xre:F)
		(import-unit F R3.1.3/fg/term:F)
		(import-unit F R3.1.3/fg/xexit:F)
		(import-unit F R3.1.3/fg/xmem2:F)))
