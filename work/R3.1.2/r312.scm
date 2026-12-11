# Transpiled once from R3.1.2/r312.mm1 at 2b1af38; this is the source
(define-library (R3.1.2 r312)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.2 fg top) F) R3.1.2/fg/top:)
		(prefix (only (R3.1.2 fg bnd) F) R3.1.2/fg/bnd:)
		(prefix (only (R3.1.2 fg xre) F) R3.1.2/fg/xre:)
		(prefix (only (R3.1.2 fg term) F) R3.1.2/fg/term:))
	(export F)
	(begin
		(define F (unit "R3.1.2/r312"))
		# R3.1.2: the general simulation of WASM slice 1 (no memory access) by its YAIR compilation, `fe_simGen`, and
		# R3.1.1's `f(1)` outcomes re-derived from it, `fe_xOut8Gen` / `fe_xOut7Gen`; `fe_simGen2` drops `fg_bnd`;
		# source progress `fe_termGen`: a terminating WASM run reaches a YAIR exit with the matching bit
		(import-unit F R3.1.2/fg/top:F)
		(import-unit F R3.1.2/fg/bnd:F)
		(import-unit F R3.1.2/fg/xre:F)
		(import-unit F R3.1.2/fg/term:F)))
