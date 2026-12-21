# Transpiled once from R2.3.4/yair/irCmp.mm1 at 2e9842bb916d; this is the source
(define-library (model yair any irCmp)
	(import (owl toplevel)
		(core file)
		(prefix (only (model yair any irCat) F) model/yair/any/irCat:))
	(export F)
	(begin
		(define F (unit "model/yair/any/irCmp"))
		(import-unit F model/yair/any/irCat:F)
		(theorem F ir_cmpLtuR ((V class) (f q b a w x set))
			#"f = ir_fLtu64 /\ q = ir_l3 b a w -> (ir_opR V f q x <-> wLt V c64 a b /\ wNum V c1 c1 x \/ ~ wLt V c64 a b /\ wNum V c1 cz x)"
			'(Lsyl anr @ imp ir_semLtu64))
		# The `ltu64` result is a 1-bit word
		(theorem F pub ir_ltuWord
			((bound x set) (V class) (f q b a w set) (h1 #"wLawNum V c1 c1") (h0 #"wLawNum V c1 cz"))
			#"f = ir_fLtu64 -> q = ir_l3 b a w -> ir_opR V f q x -> wW V c1 x"
			'(exp @ syl6 (eori (Lsyl (eal @ anr h1) anr) (Lsyl (eal @ anr h0) anr)) (bi1d ir_cmpLtuR)))
		# `ltu64` has a result on any two 64-bit words
		(theorem F pub ir_ltuTotal
			((bound x set) (V class) (f q b a w set) (h1 #"wLawNum V c1 c1") (h0 #"wLawNum V c1 cz"))
			#"f = ir_fLtu64 -> q = ir_l3 b a w -> E. x ir_opR V f q x"
			'(exp @ mpbird (exeqd ir_cmpLtuR) @ La1i @ cases (mpi (anl h1) @ eximd @ exp @ orld Lid)
				(mpi (anl h0) @ eximd @ exp @ orrd Lid)))
		# The `ltu64` result is the 1-bit word 1 exactly when `a < b` unsigned
		(theorem F pub ir_ltuOne ((bound x set) (V class) (f q b a w set) (hb #"wLawBool V"))
			#"f = ir_fLtu64 -> q = ir_l3 b a w -> ir_opR V f q x -> (wNum V c1 c1 x <-> wLt V c64 a b)"
			'(exp @ syl6
				(eori (ibida (Lsyl anl anl) (Lsyl anr anl))
					(ibida (sylc absurd (La1i @ eal hb) (iand anr (Lsyl anr anl)))
						(sylc absurd (Lsyl anl anl) anr))) (bi1d ir_cmpLtuR)))
		# The `ltu64` result is the 1-bit word 0 exactly when `a < b` fails
		(theorem F pub ir_ltuZero ((bound x set) (V class) (f q b a w set) (hb #"wLawBool V"))
			#"f = ir_fLtu64 -> q = ir_l3 b a w -> ir_opR V f q x -> (wNum V c1 cz x <-> ~ wLt V c64 a b)"
			'(exp @ syl6
				(eori
					(ibida (sylc absurd (La1i @ eal hb) (iand (Lsyl anr anl) anr))
						(sylc absurd anr (Lsyl anl anl))) (ibida (Lsyl anl anl) (Lsyl anr anl)))
				(bi1d ir_cmpLtuR)))
		# The `trunc8` result is an octet when octets of 64-bit words are
		(theorem F pub ir_truncWord ((bound a x set) (V class) (f q w set) (h #"word_byteTyped V c64"))
			#"f = ir_fTrunc8 -> q = ir_l2 a w -> ir_opR V f q x -> wW V c8 x"
			'(exp @ syl6 (!! eex aux1 @ Lsyl (eal @ eal @ eal h) anr) (bi1d @ Lsyl anr @ imp ir_semTrunc8)))))
