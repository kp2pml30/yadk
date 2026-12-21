# What the proof of `sxb_mod M = sxp_mod` by (bootstrap sx eval eval) needs besides the decoders of (bootstrap sx-compiler bridge wasm)
(define-library (SX cmd dec)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (bootstrap sx-compiler bridge wasm) F) bootstrap/sx-compiler/bridge/wasm:))
	(export F)
	(begin
		(define F (unit "SX/cmd/dec"))
		(import-unit F bootstrap/sx-compiler/bridge/wasm:F)
		(theorem F pub sxd_seqConsEq ((A B C D class)) #"A = B -> C = D -> seq_cons A C = seq_cons B D"
			'(exp @ mEqTrd (Lsyl seq_consCongX anl) (Lsyl seq_consCong anr)))
		(theorem F pub sxd_msEq ((A B class)) #"A = B -> ms A = ms B" '(mSuccEqd Lid))))
