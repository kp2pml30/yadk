# Transpiled once from R3.1.3/yair/irCmp.mm1 at 2e9842bb916d; this is the source
(define-library (model yair irCmp)
	(import (owl toplevel)
		(core file)
		(prefix (only (model yair irCat) F) model/yair/irCat:))
	(export F)
	(begin
		(define F (unit "model/yair/irCmp"))
		(import-unit F model/yair/irCat:F)
		# The `trunc8` result is an octet when octets of 64-bit words are
		(theorem F pub ir_truncWord ((bound a x set) (V class) (f q w set) (h #"word_byteTyped V c64"))
			#"f = ir_fTrunc8 -> q = ir_l2 a w -> ir_opR V f q x -> wW V c8 x"
			'(exp @ syl6 (!! eex aux1 @ Lsyl (eal @ eal @ eal h) anr) (bi1d @ Lsyl anr @ imp ir_semTrunc8)))))
