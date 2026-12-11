# Transpiled once from R3.1.3/stage/R2.3.2b/yair/irReject.mm1 at 2e9842bb916d; this is the source
(define-library (R3.1.3 stage R2.3.2b yair irReject)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 stage R2.3.2b yair irTyping) F) R3.1.3/stage/R2.3.2b/yair/irTyping:))
	(export F)
	(begin
		(define F (unit "R3.1.3/stage/R2.3.2b/yair/irReject"))
		(import-unit F R3.1.3/stage/R2.3.2b/yair/irTyping:F)
		# A rejected program has no execution, so each of its admitted entries is stuck, hence unsafe
		(theorem F pub ir_rejectUnsafe ((V P D C class) (c set))
			#"~ ir_valid P -> c ec. C -> ~ ySafe (ir_machine V P) D C"
			(fresh
				'(exp @ mt2d (orrd @ !! nexd o @ Lsyl ir_rejectNoRun anl)
					(exp @ Lsyl safeNotBad @ sylc safeE anr (Lsyl anr anl)))))))
