# Transpiled once from R3.2.2/stage/R2.1.1/request.mm1 at eb542aff0297; this is the source
(define-library (R3.2.2 stage R2.1.1 request)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.2 stage R2.1.1 loader span) F) R3.2.2/stage/R2.1.1/loader/span:))
	(export F)
	(begin
		(define F (unit "R3.2.2/stage/R2.1.1/request"))
		(import-unit F R3.2.2/stage/R2.1.1/loader/span:F)
		(theorem F x_peCong ((A B class) (i set)) #"A = B -> (pEl i A <-> pEl i B)"
			'(bitr3g (bicom bElCv) (bicom bElCv) bCEval))
		(theorem F x_offsetCong ((A B class)) #"A = B -> x_offset A = x_offset B"
			(fresh
				'(!! mAbsCond k @ !! exeqd y @ aneq1d @ aneq2d @ !! aleqd i @ imeq2d @ bieq1d @ Lsyl x_peCong
					spanPreimage)))
		(theorem F pub x_byteCong ((M A B class)) #"A = B -> x_byte M A = x_byte M B"
			'(Lsyl x_atCong x_offsetCong))
		(theorem F pub x_rxCong ((M A B class)) #"A = B -> (x_rx M A <-> x_rx M B)"
			'(aneqd (Teqeqd (Lsyl Taddeq2 x_offsetCong) Lid) (Lsyl word_ltCongL x_offsetCong)))
		(theorem F x_accessCong ((M V A B class))
			#"A = B -> (((paLT A word_mod64 /\ x_rx M A) /\ V = x_byte M A) <-> ((paLT B word_mod64 /\ x_rx M B) /\ V = x_byte M B))"
			'(aneqd (aneqd word_ltCongL x_rxCong) (Lsyl Teqeq2 x_byteCong)))
		(theorem F x_spanCong ((M A Q C B class)) #"A = Q -> (x_span M A C B <-> x_span M Q C B)"
			(fresh '(aneq2d @ !! aleqd i @ imeq2d @ Lsyl x_accessCong Taddeq1)))
		(theorem F pub x_registerRequest ((M R A class))
			#"x_elf M -> pNat A -> pNat (x_reg R x_rdx) -> (pAdd A (x_reg R x_rdx) = x_len M \/ paLT (pAdd A (x_reg R x_rdx)) (x_len M)) -> (x_reg R x_rax = u1 /\ x_reg R x_rdi = u1) -> x_reg R x_rsi = x_addr A -> x_request M R (bytes_slice M A (x_reg R x_rdx))"
			'(exp @ exp @ exp @ exp @ exp @ iand anlr
				(mpbird (Lsyl x_spanCong anr) (Lmpd anllr (Lmpd an3lr (sylc x_loadedSlice an5l an4lr))))))))
