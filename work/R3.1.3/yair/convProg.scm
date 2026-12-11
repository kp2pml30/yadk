# Transpiled once from R3.1.3/yair/convProg.mm1 at 2e9842bb916d; this is the source
(define-library (R3.1.3 yair convProg)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 yair irDefs) F) R3.1.3/yair/irDefs:))
	(export F)
	(begin
		(define F (unit "R3.1.3/yair/convProg"))
		(import-unit F R3.1.3/yair/irDefs:F)
		# `x = 513 * 2^32; y = shr32 x; t = trunc8 y; z = zext8 t; s = shl32 z; k = 2^32; c = eq64 s k; exit c`: decoding
		# the stack i32 `0x201`, keeping its low octet `1` (its next octet is `2`) and re-encoding it gives exactly `2^32`,
		# so the exit code is 1; a wrong shift amount, byte lane or missing decode exits 0
		(def F conv_lit () class #"pMul (Tb1 u100) u100000000")
		(def F conv_body () class
			#"ir_op (ir_fConst64 conv_lit) cz (ir_op ir_fShr32 (ir_l1 cz) (ir_op ir_fTrunc8 (ir_l1 cz) (ir_op ir_fZext8 (ir_l1 cz) (ir_op ir_fShl32 (ir_l1 cz) (ir_op (ir_fConst64 u100000000) cz (ir_op ir_fEq64 (ir_l2 ir_n1 cz) (ir_exit cz)))))))")
		(def F conv_prog ((a set) (dummy b set)) class #"{b | b = ir_block a cz conv_body}")))
