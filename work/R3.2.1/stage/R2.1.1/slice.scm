# Transpiled once from R3.2.1/stage/R2.1.1/slice.mm1 at 970aedb02225; this is the source
(define-library (R3.2.1 stage R2.1.1 slice)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.1 stage R2.1.1 enabled) F) R3.2.1/stage/R2.1.1/enabled:)
		(prefix (only (R3.2.1 stage R2.1.1 entry) F) R3.2.1/stage/R2.1.1/entry:)
		(prefix (only (R3.2.1 stage R2.1.1 request) F) R3.2.1/stage/R2.1.1/request:)
		(prefix (only (R3.2.1 stage R2.1.1 cpu immword) F) R3.2.1/stage/R2.1.1/cpu/immword:)
		(prefix (only (R3.2.1 stage R2.1.1 cpu rip) F) R3.2.1/stage/R2.1.1/cpu/rip:)
		(prefix (only (R3.2.1 stage R2.1.1 fixture run) F) R3.2.1/stage/R2.1.1/fixture/run:))
	(export F xStepMov xStepWrite)
	(begin
		(define F (unit "R3.2.1/stage/R2.1.1/slice"))
		(import-unit F R3.2.1/stage/R2.1.1/enabled:F)
		(import-unit F R3.2.1/stage/R2.1.1/entry:F)
		(import-unit F R3.2.1/stage/R2.1.1/request:F)
		(import-unit F R3.2.1/stage/R2.1.1/cpu/immword:F)
		(import-unit F R3.2.1/stage/R2.1.1/cpu/rip:F)
		(import-unit F R3.2.1/stage/R2.1.1/fixture/run:F)
		(theorem F x_destCase ((I J T K class) (nk #"pNat K")) #"(I = T /\ J = K) -> pNat J"
			'(mpbiri nk (Lsyl bNatCong anr)))
		(theorem F x_destNat ((I J class)) #"x_moveDest I J -> pNat J"
			'(eor (eor (x_destCase pZeroNat) (x_destCase (gd1 (gd1 tu1))))
				(eor (x_destCase (gd0 (gd1 tu1))) (x_destCase tu2))))
		(define xStepMov '(x_enableMove ins dest (x_destNat dest) (anli (x_movImmWord ins))))
		(define xStepWrite
			'(iani
				(iani (iani (x_decodeSys ins) (x_registerRequest elf off (anrl (anli host)) end call ptr))
					host) (x_callBankEffect (x_respWord host))))
		(theorem F pub x_loadedMov
			((M P R I J class) (elf #"x_elf M") (live #"x_state M P R") (ins #"x_movPrefix M P I")
				(dest #"x_moveDest I J"))
			#"x_movStep M P R I J (x_imm M P) x_lenMov (pAdd P x_lenMov) (x_put R J (x_imm M P)) /\ x_state M (pAdd P x_lenMov) (x_put R J (x_imm M P))"
			(fresh
				`(iani ,xStepMov
					(x_movPreserves live (x_decodeNextWord elf (x_decodeMov ins)) (x_movImmWord ins) ,xStepMov))))
		(theorem F pub x_loadedWrite
			((M P R A Z D class) (bound e set) (elf #"x_elf M") (live #"x_state M P R")
				(ins #"x_sysPrefix M P") (off #"pNat A") (call #"x_reg R x_rax = u1 /\ x_reg R x_rdi = u1")
				(ptr #"x_reg R x_rsi = x_addr A")
				(end #"pAdd A (x_reg R x_rdx) = x_len M \/ paLT (pAdd A (x_reg R x_rdx)) (x_len M)")
				(host #"sys_response (bytes_slice M A (x_reg R x_rdx)) (x_reg R x_rdx) Z D"))
			#"x_state M (pAdd P u2) (x_callBank R Z) /\ E. e x_emitStep M P R (pAdd P u2) (x_callBank R Z) (bytes_slice M A (x_reg R x_rdx)) Z D e"
			(fresh
				`(iani (x_writePreserves live (x_decodeNextWord elf (x_decodeSys ins)) ,xStepWrite)
					(!! x_writeLabel e ,xStepWrite))))))
