# Transpiled once from R2.3.4/yair/cmpProg.mm1 at 2e9842bb916d; this is the source
(define-library (R2.3.4 yair cmpProg)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.3.4 yair irDefs) F) R2.3.4/yair/irDefs:)
		(prefix (only (R1.1.1 widths) F) R1.1.1/widths:))
	(export F)
	(begin
		(define F (unit "R2.3.4/yair/cmpProg"))
		(import-unit F R2.3.4/yair/irDefs:F)
		(import-unit F R1.1.1/widths:F)
		# `x = 257; t = trunc8 x; y = zext8 t; c = ltu64 y x; exit c`: truncation drops bit 8, so the exit code is 1
		(def F cmp_lit () class #"Tb1 u80")
		(def F cmp_body () class
			#"ir_op (ir_fConst64 cmp_lit) cz (ir_op ir_fTrunc8 (ir_l1 cz) (ir_op ir_fZext8 (ir_l1 cz) (ir_op ir_fLtu64 (ir_l2 cz ir_n2) (ir_exit cz))))")
		(def F cmp_prog ((a set) (dummy b set)) class #"{b | b = ir_block a cz cmp_body}")))
