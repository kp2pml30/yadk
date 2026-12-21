# Transpiled once from R2.3.4/yair/irReject.mm1 at 2e9842bb916d; this is the source
(define-library (model yair any irReject)
	(import (owl toplevel)
		(core file)
		(prefix (only (model yair any irTyping) F) model/yair/any/irTyping:))
	(export F)
	(begin
		(define F (unit "model/yair/any/irReject"))
		(import-unit F model/yair/any/irTyping:F)
		# A rejected program has no execution, so each of its admitted entries is stuck, hence unsafe
		(theorem F pub ir_rejectUnsafe ((V P D C class) (c set))
			#"~ ir_valid P -> c ec. C -> ~ ySafe (ir_machine V P) D C"
			'(exp @ mt2d (orrd @ !! nexd o @ Lsyl ir_rejectNoRun anl)
				(exp @ Lsyl safeNotBad @ sylc safeE anr (Lsyl anr anl))))))
