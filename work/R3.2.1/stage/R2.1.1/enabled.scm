# Transpiled once from R3.2.1/stage/R2.1.1/enabled.mm1 at 970aedb02225; this is the source
(define-library (R3.2.1 stage R2.1.1 enabled)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.1 stage R2.1.1 cpu bank) F) R3.2.1/stage/R2.1.1/cpu/bank:)
		(prefix (only (R3.2.1 stage R2.1.1 machine) F) R3.2.1/stage/R2.1.1/machine:))
	(export F)
	(begin
		(define F (unit "R3.2.1/stage/R2.1.1/enabled"))
		(import-unit F R3.2.1/stage/R2.1.1/cpu/bank:F)
		(import-unit F R3.2.1/stage/R2.1.1/machine:F)
		(theorem F x_respWord ((B C Z D class)) #"sys_response B C Z D -> x_word Z"
			'(Lsyl (eor (anwl anl) (anwl anl)) anr))
		(theorem F pub x_enableWrite ((M P R N B Z D class) (bound e set))
			#"x_trap M P N -> x_request M R B -> sys_response B (x_reg R x_rdx) Z D -> E. e x_emitStep M P R N (x_callBank R Z) B Z D e"
			'(exp @ exp @ Lsyl (!! x_writeLabel e) @ iand Lid (Lsyl x_callBankEffect (Lsyl x_respWord anr))))
		(theorem F pub x_enableMove ((M P R I J class))
			#"x_movPrefix M P I -> x_moveDest I J -> pNat J -> pNat (x_imm M P) -> x_movStep M P R I J (x_imm M P) x_lenMov (pAdd P x_lenMov) (x_put R J (x_imm M P))"
			'(exp @ exp @ exp @ iand (iand (Lsyl x_decodeMov an3l) anllr) (sylc x_putMove anlr anr)))))
