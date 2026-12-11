# Transpiled once from R3.2.2/stage/R2.1.1/machine.mm1 at eb542aff0297; this is the source
(define-library (R3.2.2 stage R2.1.1 machine)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.2 stage R2.1.1 cpu host) F) R3.2.2/stage/R2.1.1/cpu/host:)
		(prefix (only (R3.2.2 stage R2.1.1 event) F) R3.2.2/stage/R2.1.1/event:))
	(export F)
	(begin
		(define F (unit "R3.2.2/stage/R2.1.1/machine"))
		(import-unit F R3.2.2/stage/R2.1.1/cpu/host:F)
		(import-unit F R3.2.2/stage/R2.1.1/event:F)
		(def F x_emitStep ((M P R N S B Z D class) (e set)) wff
			#"x_writeStep M P R N S B Z D /\ sys_writeEvent c1 B Z D e")
		(theorem F pub x_writeLabel ((M P R N S B Z D class) (bound e set))
			#"x_writeStep M P R N S B Z D -> E. e x_emitStep M P R N S B Z D e"
			'(Lmpd (Lsyl (!! x_responseEvent e) x_writeProjection) (!! eximd e ian)))
		(theorem F pub x_labelFields ((M P R N S B Z D F C U T class) (e set))
			#"x_emitStep M P R N S B Z D e -> sys_writeEvent F C U T e -> (c1 = F /\ B = C /\ Z = U /\ D = T)"
			'(Lsyl sys_eventInject anr))
		(theorem F pub x_writeFd ((M P R N S B Z D class))
			#"x_writeStep M P R N S B Z D -> x_reg R x_rdi = c1"
			(fresh '(mEqTrd (Lsyl anlr x_writeArgs) (La1i Tb10))))))
