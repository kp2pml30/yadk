# Transpiled once from M-hello.1/compose/cong.mm1 at f3f4c4f670f9; this is the source
(define-library (M-hello.1 compose cong)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (M-hello.1 compose result) F) M-hello.1/compose/result:))
	(export F)
	(begin
		(define F (unit "M-hello.1/compose/cong"))
		(import-unit F M-hello.1/compose/result:F)
		# Congruence of the R2.1.1 machine and R3.2.1 run predicates in the image argument
		(theorem F cpC_len ((M N class)) #"M = N -> x_len M = x_len N"
			(fresh '(Lsyl wrCode_theCong @ mAbsCond @ aneq2d wrW_seqCongM)))
		(theorem F cpC_seq ((M N class)) #"M = N -> (x_seq M <-> x_seq N)"
			'(bitrd wrW_seqCongM @ Lsyl xSqCong cpC_len))
		(theorem F cpC_byte ((M N A class)) #"M = N -> x_byte M A = x_byte N A"
			'lwI_atCongM)
		(theorem F cpC_rx ((M N A class)) #"M = N -> (x_rx M A <-> x_rx N A)"
			'(aneq2d @ Lsyl ordLtCongR cpC_len))
		(theorem F cpC_fetch ((M N P class)) #"M = N -> (x_fetch M P <-> x_fetch N P)"
			'(aneqd (aneqd cpC_rx (Lsyl bNatCong cpC_byte)) (Lsyl word_ltCongL cpC_byte)))
		(theorem F cpC_fetchTwo ((M N P class)) #"M = N -> (x_fetchTwo M P <-> x_fetchTwo N P)"
			'(aneqd cpC_fetch cpC_fetch))
		(theorem F cpC_fetchImm ((M N P class)) #"M = N -> (x_fetchImm M P <-> x_fetchImm N P)"
			'(aneqd (aneqd (aneqd (aneqd cpC_fetch cpC_fetch) cpC_fetch) cpC_fetch)
				(aneqd (aneqd (aneqd cpC_fetch cpC_fetch) cpC_fetch) cpC_fetch)))
		(theorem F cpC_imm ((M N P class)) #"M = N -> x_imm M P = x_imm N P"
			'(Taddeqd cpC_byte @ Tmuleq2d @ Taddeqd cpC_byte @ Tmuleq2d @ Taddeqd cpC_byte @ Tmuleq2d @
				Taddeqd cpC_byte @ Tmuleq2d @ Taddeqd cpC_byte @ Tmuleq2d @ Taddeqd cpC_byte @ Tmuleq2d @
				Taddeqd cpC_byte @ Tmuleq2d cpC_byte))
		(theorem F cpC_movPre ((M N P I class)) #"M = N -> (x_movPrefix M P I <-> x_movPrefix N P I)"
			'(aneqd (aneq1d @ aneqd cpC_fetchTwo cpC_fetchImm)
				(aneqd (Lsyl Teqeq1 cpC_byte) (Lsyl Teqeq2 cpC_byte))))
		(theorem F cpC_sysPre ((M N P class)) #"M = N -> (x_sysPrefix M P <-> x_sysPrefix N P)"
			'(aneqd cpC_fetchTwo @ aneqd (Lsyl Teqeq1 cpC_byte) (Lsyl Teqeq2 cpC_byte)))
		(theorem F cpC_decode ((M N P I V L K class))
			#"M = N -> (x_decode M P I V L K <-> x_decode N P I V L K)"
			'(oreqd (aneqd cpC_movPre @ aneq1d @ aneqd (Lsyl Teqeq2 cpC_byte) (Lsyl Teqeq2 cpC_imm))
				(aneq1d cpC_sysPre)))
		(theorem F cpC_span ((M N A C B class)) #"M = N -> (x_span M A C B <-> x_span N A C B)"
			(fresh '(aneq2d @ !! aleqd i @ imeq2d @ aneqd (aneq2d cpC_rx) (Lsyl Teqeq2 cpC_byte))))
		(theorem F cpC_write ((M N P R K S B Z D class))
			#"M = N -> (x_writeStep M P R K S B Z D <-> x_writeStep N P R K S B Z D)"
			'(aneq1d @ aneq1d @ aneqd cpC_decode @ aneq2d cpC_span))
		(theorem F cpC_emit ((M N P R K S B Z D class) (e set))
			#"M = N -> (x_emitStep M P R K S B Z D e <-> x_emitStep N P R K S B Z D e)"
			'(aneq1d cpC_write))
		(theorem F cpC_mov ((M N P R I J V L K S class))
			#"M = N -> (x_movStep M P R I J V L K S <-> x_movStep N P R I J V L K S)"
			'(aneq1d @ aneq1d cpC_decode))
		(theorem F cpC_fault ((M N P class)) #"M = N -> (x_faultStep M P <-> x_faultStep N P)"
			(fresh '(noteqd @ oreqd cpC_sysPre @ !! exeqd i cpC_movPre)))
		(theorem F cpC_exit ((M N P R B class)) #"M = N -> (x_exitStep M P R B <-> x_exitStep N P R B)"
			'(aneq1d @ aneq1d cpC_sysPre))
		(theorem F cpC_half ((M N I class)) #"M = N -> x_elfHalf M I = x_elfHalf N I"
			'(Taddeqd lwI_atCongM @ Tmuleq2d lwI_atCongM))
		(theorem F cpC_word ((M N I class)) #"M = N -> x_elfWord M I = x_elfWord N I"
			'(Taddeqd cpC_half @ Tmuleq2d cpC_half))
		(theorem F cpC_quad ((M N I class)) #"M = N -> x_elfQuad M I = x_elfQuad N I"
			'(Taddeqd cpC_word @ Tmuleq2d cpC_word))
		(theorem F cpC_atEq ((M N I C class)) #"M = N -> (x_at M I = C <-> x_at N I = C)"
			'(Lsyl Teqeq1 lwI_atCongM))
		(theorem F cpC_halfEq ((M N I C class)) #"M = N -> (x_elfHalf M I = C <-> x_elfHalf N I = C)"
			'(Lsyl Teqeq1 cpC_half))
		(theorem F cpC_wordEq ((M N I C class)) #"M = N -> (x_elfWord M I = C <-> x_elfWord N I = C)"
			'(Lsyl Teqeq1 cpC_word))
		(theorem F cpC_quadEq ((M N I C class)) #"M = N -> (x_elfQuad M I = C <-> x_elfQuad N I = C)"
			'(Lsyl Teqeq1 cpC_quad))
		(theorem F cpC_ident ((M N class)) #"M = N -> (x_elfIdent M <-> x_elfIdent N)"
			'(aneqd (aneqd (aneqd cpC_atEq cpC_atEq) (aneqd cpC_atEq cpC_atEq))
				(aneqd (aneqd (aneqd cpC_atEq cpC_atEq) (aneqd cpC_atEq cpC_atEq)) cpC_quadEq)))
		(theorem F cpC_main ((M N class)) #"M = N -> (x_elfMain M <-> x_elfMain N)"
			'(aneqd (aneqd (aneqd cpC_ident cpC_halfEq) (aneqd cpC_halfEq cpC_wordEq))
				(aneqd (aneqd cpC_quadEq cpC_quadEq) (aneqd cpC_quadEq cpC_wordEq))))
		(theorem F cpC_table ((M N class)) #"M = N -> (x_elfTable M <-> x_elfTable N)"
			'(aneqd (aneqd (aneqd cpC_halfEq cpC_halfEq) cpC_halfEq)
				(aneqd cpC_halfEq @ aneqd cpC_halfEq cpC_halfEq)))
		(theorem F cpC_segment ((M N class)) #"M = N -> (x_elfSegment M <-> x_elfSegment N)"
			'(aneqd (aneqd (aneqd cpC_wordEq cpC_wordEq) (aneqd cpC_quadEq cpC_quadEq))
				(aneqd cpC_quadEq cpC_quadEq)))
		(theorem F cpC_extent ((M N class)) #"M = N -> (x_elfExtent M <-> x_elfExtent N)"
			'(aneqd (Teqeqd cpC_quad cpC_len) (Teqeqd cpC_quad cpC_len)))
		(theorem F cpC_range ((M N class)) #"M = N -> (x_elfRange M <-> x_elfRange N)"
			'(aneqd (Lsyl ordLtCongR cpC_len) @ oreqd (Lsyl word_ltCongL @ Lsyl Taddeq2 cpC_len)
				(Lsyl Teqeq1 @ Lsyl Taddeq2 cpC_len)))
		(theorem F cpC_elf ((M N class)) #"M = N -> (x_elf M <-> x_elf N)"
			'(aneqd (aneqd (aneqd cpC_seq cpC_range) (aneqd cpC_main cpC_table))
				(aneqd cpC_segment cpC_extent)))
		(theorem F cpC_start ((M N P class)) #"M = N -> (x_start M P <-> x_start N P)"
			'(aneq1d cpC_elf))
		(theorem F cpC_state ((M N P R class)) #"M = N -> (x_state M P R <-> x_state N P R)"
			(fresh '(aneq1d @ aneq1d cpC_seq)))
		(theorem F cpC_step ((M N class)) #"M = N -> lw_step M = lw_step N"
			(fresh
				'(!! out_relCong u w @ !! exeqd p @ !! exeqd r @ !! exeqd t @ !! exeqd p2 @ !! exeqd r2 @ !!
					exeqd t2 @ aneq2d @ oreqd
					(aneq2d @ !! exeqd i @ !! exeqd j @ !! exeqd v @ !! exeqd l cpC_mov)
					(!! exeqd b @ !! exeqd z @ !! exeqd d @ !! exeqd e @ aneq1d cpC_emit))))
		(theorem F cpC_fold ((R S class) (z n v set)) #"R = S -> (foldVal z R n v <-> foldVal z S n v)"
			(fresh
				'(!! exeqd c @ aneq2d @ !! aleqd i @ imeq1d @ aneq2d @ !! aleqd n2 @ !! aleqd m @ !! aleqd v2
					@ !! aleqd w @ imeq2d @ imeq2d @ imeq1d @ !! exeqd p @ aneq2d bCEval)))
		(theorem F cpC_movable ((M N class) (P R set)) #"M = N -> (lw_movable M P R <-> lw_movable N P R)"
			(fresh '(!! exeqd i @ !! exeqd j @ !! exeqd v @ !! exeqd l @ !! exeqd q2 @ !! exeqd s2 cpC_mov)))
		(theorem F cpC_writable ((M N class) (P R set)) #"M = N -> (lw_writable M P R <-> lw_writable N P R)"
			(fresh
				'(!! exeqd b @ aneqd (aneqd cpC_decode @ aneq1d @ aneq2d cpC_span)
					(!! aleqd z @ !! aleqd d @ imeq2d @ !! exeqd e @ !! exeqd s2 cpC_emit))))
		(theorem F cpC_reach ((M N class) (p r tr n w set))
			#"M = N -> (lw_reach M p r tr n w <-> lw_reach N p r tr n w)"
			(fresh '(!! exeqd c @ aneq2d @ Lsyl cpC_fold cpC_step)))
		(theorem F cpC_trun ((M N class) (p r tr bit set))
			#"M = N -> (lw_trun M p r tr bit <-> lw_trun N p r tr bit)"
			(fresh
				'(!! exeqd n @ !! exeqd w @ !! exeqd q @ !! exeqd s @ !! exeqd t @ aneqd (aneq1d cpC_reach)
					cpC_exit)))))
