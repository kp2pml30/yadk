# Transpiled once from R3.2.2/bk/main.mm1 at eb542aff0297; this is the source
(define-library (R3.2.2 bk main)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.2 bk run) F) R3.2.2/bk/run:))
	(export F)
	(begin
		(define F (unit "R3.2.2/bk/main"))
		(import-unit F R3.2.2/bk/run:F)
		(theorem F bkM_errEl ((z set)) #"z ec. bk_error <-> z = ir_pair mz mz"
			(fresh '(!! mBeta x @ Lsyl Teqeq1 (bi2i mSetEq))))
		(theorem F bkM_okEl ((z set) (Y class) (bound y set))
			#"z ec. bk_okv Y <-> E. y (y ec. Y /\ z = ir_pair u1 y)"
			(fresh '(!! mBeta x @ !! exeqd y @ aneq2d @ Lsyl Teqeq1 (bi2i mSetEq))))
		(theorem F bkM_zSet () #"ir_isSet mz"
			(fresh '(ax_mp ir_czIsSet @ !! eximi a @ mpi (Teqcom bk_mzcz) Teqtr)))
		(theorem F bkM_oSet () #"ir_isSet u1"
			(fresh '(ax_mp ir_c1IsSet @ !! eximi a @ mpi (Teqcom bk_u1c1) Teqtr)))
		(theorem F bkM_ne01 () #"~ mz = u1"
			'(mt (mEqTrd (La1i (Teqcom bk_mzcz)) (mEqTrd Lid (La1i bk_u1c1))) word_width0Ne1))
		(theorem F bkM_pairSet ((y set) (bound z set)) #"E. z z = ir_pair u1 y"
			'(ax_mp ir_setIsSet @ ax_mp bkM_oSet ir_pairIsSet))
		(theorem F bkM_injO ((y v set)) #"ir_pair u1 y = ir_pair u1 v -> u1 = u1 /\ y = v"
			'(ax_mp ir_setIsSet @ ax_mp bkM_oSet @ ax_mp ir_setIsSet @ ax_mp bkM_oSet ir_pairInjC))
		(theorem F bkM_injZ ((y set)) #"ir_pair mz mz = ir_pair u1 y -> mz = u1 /\ mz = y"
			'(ax_mp ir_setIsSet @ ax_mp bkM_oSet @ ax_mp bkM_zSet @ ax_mp bkM_zSet ir_pairInjC))
		(theorem F bkM_okNe ((Y class)) #"~ bk_okv Y = bk_error"
			(fresh
				'(mt
					(!! opsUse z (La1i @ ax_mp bkM_zSet @ ax_mp bkM_zSet ir_pairIsSet) @ !! opsUse y
						(Lsyl (bi1i bkM_okEl) @ mpbird (Lsyl tagElt anl) (Lsyl (bi2i bkM_errEl) anr)) @ Lsyl
						anl @ Lsyl bkM_injZ @ sylc Teqtr3 (Lsyl anr anl) anrr) bkM_ne01)))
		(theorem F bkM_okSub ((Y W class) (bound y set)) #"bk_okv Y = bk_okv W -> y ec. Y -> y ec. W"
			(fresh
				'(exp @ !! opsUse z (La1i bkM_pairSet) @ !! opsUse v
					(Lsyl (bi1i bkM_okEl) @ mpbid (Lsyl tagElt anll) @ Lsyl (bi2i bkM_okEl) @ Lsyl (!! iex y)
						@ iand anlr anr) @ mpbird
					(Lsyl wrOff_ecEq @ Lsyl (bi1i mSetEq) @ Lsyl anr @ Lsyl bkM_injO @ sylc Teqtr3
						(Lsyl anr anl) anrr) anrl)))
		(theorem F bkM_okInj ((Y W class)) #"bk_okv Y = bk_okv W -> Y = W"
			(fresh '(Lsyl (bi2i df_cleq) @ !! iald y @ ibid (!! bkM_okSub y) (Lsyl (!! bkM_okSub y) Teqcom))))
		(theorem F bkM_okCong ((A B class)) #"A = B -> bk_okv A = bk_okv B"
			(fresh '(mAbsCond @ !! exeqd y @ aneq1d tagElt)))
		(theorem F bkM_compT ((L class)) #"bk_ok L -> bk_compile L = bk_okv (bk_image L)"
			'wr_iteT)
		(theorem F bkM_compF ((L class)) #"~ bk_ok L -> bk_compile L = bk_error"
			'wr_iteF)
		# Congruence of the R2.1.1 and a64 predicates in the image argument
		(theorem F bkM_len ((M N class)) #"M = N -> x_len M = x_len N"
			(fresh '(Lsyl wrCode_theCong @ mAbsCond @ aneq2d wrW_seqCongM)))
		(theorem F bkM_seq ((M N class)) #"M = N -> (x_seq M <-> x_seq N)"
			'(bitrd wrW_seqCongM @ Lsyl xSqCong bkM_len))
		(theorem F bkM_byte ((M N A class)) #"M = N -> x_byte M A = x_byte N A"
			'bkR_atCongM)
		(theorem F bkM_rx ((M N A class)) #"M = N -> (x_rx M A <-> x_rx N A)"
			'(aneq2d @ Lsyl ordLtCongR bkM_len))
		(theorem F bkM_fetch ((M N P class)) #"M = N -> (x_fetch M P <-> x_fetch N P)"
			'(aneqd (aneqd bkM_rx (Lsyl bNatCong bkM_byte)) (Lsyl word_ltCongL bkM_byte)))
		(theorem F bkM_fetchTwo ((M N P class)) #"M = N -> (x_fetchTwo M P <-> x_fetchTwo N P)"
			'(aneqd bkM_fetch bkM_fetch))
		(theorem F bkM_fetchImm ((M N P class)) #"M = N -> (x_fetchImm M P <-> x_fetchImm N P)"
			'(aneqd (aneqd (aneqd (aneqd bkM_fetch bkM_fetch) bkM_fetch) bkM_fetch)
				(aneqd (aneqd (aneqd bkM_fetch bkM_fetch) bkM_fetch) bkM_fetch)))
		(theorem F bkM_imm ((M N P class)) #"M = N -> x_imm M P = x_imm N P"
			'(Taddeqd bkM_byte @ Tmuleq2d @ Taddeqd bkM_byte @ Tmuleq2d @ Taddeqd bkM_byte @ Tmuleq2d @
				Taddeqd bkM_byte @ Tmuleq2d @ Taddeqd bkM_byte @ Tmuleq2d @ Taddeqd bkM_byte @ Tmuleq2d @
				Taddeqd bkM_byte @ Tmuleq2d bkM_byte))
		(theorem F bkM_movPre ((M N P I class)) #"M = N -> (x_movPrefix M P I <-> x_movPrefix N P I)"
			'(aneqd (aneq1d @ aneqd bkM_fetchTwo bkM_fetchImm)
				(aneqd (Lsyl Teqeq1 bkM_byte) (Lsyl Teqeq2 bkM_byte))))
		(theorem F bkM_sysPre ((M N P class)) #"M = N -> (x_sysPrefix M P <-> x_sysPrefix N P)"
			'(aneqd bkM_fetchTwo @ aneqd (Lsyl Teqeq1 bkM_byte) (Lsyl Teqeq2 bkM_byte)))
		(theorem F bkM_decode ((M N P I V L K class))
			#"M = N -> (x_decode M P I V L K <-> x_decode N P I V L K)"
			'(oreqd (aneqd bkM_movPre @ aneq1d @ aneqd (Lsyl Teqeq2 bkM_byte) (Lsyl Teqeq2 bkM_imm))
				(aneq1d bkM_sysPre)))
		(theorem F bkM_span ((M N A C B class)) #"M = N -> (x_span M A C B <-> x_span N A C B)"
			(fresh '(aneq2d @ !! aleqd i @ imeq2d @ aneqd (aneq2d bkM_rx) (Lsyl Teqeq2 bkM_byte))))
		(theorem F bkM_emit ((M N P R K S B Z D class) (e set))
			#"M = N -> (x_emitStep M P R K S B Z D e <-> x_emitStep N P R K S B Z D e)"
			'(aneq1d @ aneq1d @ aneq1d @ aneqd bkM_decode (aneq2d bkM_span)))
		(theorem F bkM_exit ((M N P R B class)) #"M = N -> (x_exitStep M P R B <-> x_exitStep N P R B)"
			'(aneq1d @ aneq1d bkM_sysPre))
		(theorem F bkM_half ((M N I class)) #"M = N -> x_elfHalf M I = x_elfHalf N I"
			'(Taddeqd bkR_atCongM @ Tmuleq2d bkR_atCongM))
		(theorem F bkM_word ((M N I class)) #"M = N -> x_elfWord M I = x_elfWord N I"
			'(Taddeqd bkM_half @ Tmuleq2d bkM_half))
		(theorem F bkM_quad ((M N I class)) #"M = N -> x_elfQuad M I = x_elfQuad N I"
			'(Taddeqd bkM_word @ Tmuleq2d bkM_word))
		(theorem F bkM_atEq ((M N I C class)) #"M = N -> (x_at M I = C <-> x_at N I = C)"
			'(Lsyl Teqeq1 bkR_atCongM))
		(theorem F bkM_halfEq ((M N I C class)) #"M = N -> (x_elfHalf M I = C <-> x_elfHalf N I = C)"
			'(Lsyl Teqeq1 bkM_half))
		(theorem F bkM_wordEq ((M N I C class)) #"M = N -> (x_elfWord M I = C <-> x_elfWord N I = C)"
			'(Lsyl Teqeq1 bkM_word))
		(theorem F bkM_quadEq ((M N I C class)) #"M = N -> (x_elfQuad M I = C <-> x_elfQuad N I = C)"
			'(Lsyl Teqeq1 bkM_quad))
		(theorem F bkM_ident ((M N class)) #"M = N -> (x_elfIdent M <-> x_elfIdent N)"
			'(aneqd (aneqd (aneqd bkM_atEq bkM_atEq) (aneqd bkM_atEq bkM_atEq))
				(aneqd (aneqd (aneqd bkM_atEq bkM_atEq) (aneqd bkM_atEq bkM_atEq)) bkM_quadEq)))
		(theorem F bkM_main ((M N class)) #"M = N -> (x_elfMain M <-> x_elfMain N)"
			'(aneqd (aneqd (aneqd bkM_ident bkM_halfEq) (aneqd bkM_halfEq bkM_wordEq))
				(aneqd (aneqd bkM_quadEq bkM_quadEq) (aneqd bkM_quadEq bkM_wordEq))))
		(theorem F bkM_table ((M N class)) #"M = N -> (x_elfTable M <-> x_elfTable N)"
			'(aneqd (aneqd (aneqd bkM_halfEq bkM_halfEq) bkM_halfEq)
				(aneqd bkM_halfEq @ aneqd bkM_halfEq bkM_halfEq)))
		(theorem F bkM_segment ((M N class)) #"M = N -> (x_elfSegment M <-> x_elfSegment N)"
			'(aneqd (aneqd (aneqd bkM_wordEq bkM_wordEq) (aneqd bkM_quadEq bkM_quadEq))
				(aneqd bkM_quadEq bkM_quadEq)))
		(theorem F bkM_extent ((M N class)) #"M = N -> (x_elfExtent M <-> x_elfExtent N)"
			'(aneqd (Teqeqd bkM_quad bkM_len) (Teqeqd bkM_quad bkM_len)))
		(theorem F bkM_range ((M N class)) #"M = N -> (x_elfRange M <-> x_elfRange N)"
			'(aneqd (Lsyl ordLtCongR bkM_len) @ oreqd (Lsyl word_ltCongL @ Lsyl Taddeq2 bkM_len)
				(Lsyl Teqeq1 @ Lsyl Taddeq2 bkM_len)))
		(theorem F bkM_elf ((M N class)) #"M = N -> (x_elf M <-> x_elf N)"
			'(aneqd (aneqd (aneqd bkM_seq bkM_range) (aneqd bkM_main bkM_table))
				(aneqd bkM_segment bkM_extent)))
		(theorem F bkM_start ((M N P class)) #"M = N -> (x_start M P <-> x_start N P)"
			'(aneq1d bkM_elf))
		(theorem F bkM_state ((M N P R class)) #"M = N -> (x_state M P R <-> x_state N P R)"
			(fresh '(aneq1d @ aneq1d bkM_seq)))
		(theorem F bkM_wrap ((A B class)) #"A = B -> a64_wrap A = a64_wrap B"
			(fresh '(Lsyl wrCode_theCong @ !! mAbsCond r @ aneq2d word_remCongT)))
		(theorem F bkM_at ((M N P K B class)) #"M = N -> (a64_at M P K B <-> a64_at N P K B)"
			'(aneqd bkM_fetch (Lsyl Teqeq1 bkM_byte)))
		(theorem F bkM_movI ((M N P R K S class)) #"M = N -> (a64_movI M P R K S <-> a64_movI N P R K S)"
			(fresh
				'(!! exeqd h @ !! exeqd l @ aneq2d @ aneqd (aneqd bkM_at bkM_at)
					(aneqd bkM_fetchImm @ aneq2d @ aneq1d @ Lsyl Teqeq2 bkM_imm))))
		(theorem F bkM_movR ((M N P R K S class)) #"M = N -> (a64_movR M P R K S <-> a64_movR N P R K S)"
			(fresh
				'(!! exeqd a @ !! exeqd b @ !! exeqd c @ !! exeqd d @ aneq2d @ aneqd (aneqd bkM_at bkM_at)
					(aneq1d bkM_at))))
		(theorem F bkM_add ((M N P R K S class)) #"M = N -> (a64_add M P R K S <-> a64_add N P R K S)"
			(fresh
				'(!! exeqd a @ !! exeqd b @ !! exeqd c @ !! exeqd d @ aneq2d @ aneqd (aneqd bkM_at bkM_at)
					(aneq1d bkM_at))))
		(theorem F bkM_sub ((M N P R K S class)) #"M = N -> (a64_sub M P R K S <-> a64_sub N P R K S)"
			(fresh
				'(!! exeqd a @ !! exeqd b @ !! exeqd c @ !! exeqd d @ aneq2d @ aneqd (aneqd bkM_at bkM_at)
					(aneq1d bkM_at))))
		(theorem F bkM_rel8 ((P B C K class)) #"B = C -> (a64_rel8 P B K <-> a64_rel8 P C K)"
			'(aneq2d @ oreqd (aneqd (Lsyl word_ltCongL Lid) (Lsyl Teqeq2 @ Lsyl bkM_wrap @ Lsyl Taddeq2 Lid))
				(aneqd (noteqd @ Lsyl word_ltCongL Lid) (Lsyl Teqeq2 @ Lsyl bkM_wrap @ Lsyl Taddeq2 Lid))))
		(theorem F bkM_jrcxz ((M N P R K S class)) #"M = N -> (a64_jrcxz M P R K S <-> a64_jrcxz N P R K S)"
			'(aneqd (aneqd bkM_at bkM_fetch) @ aneq2d @ oreqd (aneq2d @ Lsyl bkM_rel8 bkM_byte) biidd))
		(theorem F bkM_jmp ((M N P R K S class)) #"M = N -> (a64_jmpRcx M P R K S <-> a64_jmpRcx N P R K S)"
			'(aneq1d @ aneqd bkM_at bkM_at))
		(theorem F bkM_nop ((M N P R K S class)) #"M = N -> (a64_nop M P R K S <-> a64_nop N P R K S)"
			'(aneq1d bkM_at))
		(theorem F bkM_ins ((M N P R K S class)) #"M = N -> (a64_ins M P R K S <-> a64_ins N P R K S)"
			'(oreqd (oreqd bkM_movI bkM_movR)
				(oreqd (oreqd bkM_add bkM_sub) (oreqd bkM_jrcxz (oreqd bkM_jmp bkM_nop)))))
		(theorem F bkM_step ((M N class)) #"M = N -> a64_step M = a64_step N"
			(fresh
				'(wrCode_relCong @ !! exeqd p @ !! exeqd r @ !! exeqd t @ !! exeqd p2 @ !! exeqd r2 @ !! exeqd
					t2 @ aneq2d @ oreqd (aneq2d bkM_ins)
					(!! exeqd b @ !! exeqd z @ !! exeqd d @ !! exeqd e @ aneq1d bkM_emit))))
		(theorem F bkM_edge ((R S class) (a b set)) #"R = S -> (iterEdge a b R <-> iterEdge a b S)"
			(fresh '(!! exeqd p @ aneq2d tagElt)))
		(theorem F bkM_fold ((R S class) (z n v set)) #"R = S -> (foldVal z R n v <-> foldVal z S n v)"
			(fresh
				'(!! exeqd C @ aneq2d @ !! aleqd I @ imeq1d @ aneq2d @ !! aleqd n1 @ !! aleqd m1 @ !! aleqd v1
					@ !! aleqd w1 @ imeq2d @ imeq2d @ imeq1d bkM_edge)))
		(theorem F bkM_reach ((M N class) (p r tr n t set))
			#"M = N -> (a64_reach M p r tr n t <-> a64_reach N p r tr n t)"
			(fresh '(!! exeqd c @ aneq2d @ Lsyl bkM_fold bkM_step)))
		(theorem F bkM_run ((M N class) (p r tr bit set))
			#"M = N -> (a64_run M p r tr bit <-> a64_run N p r tr bit)"
			(fresh
				'(!! exeqd n @ !! exeqd w @ !! exeqd q @ !! exeqd s @ !! exeqd t @ aneqd (aneq1d bkM_reach)
					bkM_exit)))
		# The compiler is a total function: `Ok` of the image exactly on the supported fragment, `Error` otherwise
		(theorem F pub bk_okIff ((L Y class)) #"bk_compile L = bk_okv Y <-> bk_ok L /\ Y = bk_image L"
			'(ibii
				(casesd (exp @ iand anr @ Lsyl bkM_okInj @ sylc Teqtr3 anl (Lsyl bkM_compT anr))
					(exp @ Lsyl (ax_mp bkM_okNe absurd) @ sylc Teqtr3 anl (Lsyl bkM_compF anr)))
				(mEqTrd (Lsyl bkM_compT anl) (Lsyl bkM_okCong @ Lsyl Teqcom anr))))
		(theorem F pub bk_errorIff ((L class)) #"bk_compile L = bk_error <-> ~ bk_ok L"
			'(ibii (mtd (La1i bkM_okNe) @ exp @ sylc Teqtr3 (Lsyl bkM_compT anr) anl) bkM_compF))
		(theorem F pub bk_compileTotal ((L class))
			#"bk_compile L = bk_error \/ bk_compile L = bk_okv (bk_image L)"
			'(cases (Lsyl orr bkM_compT) (Lsyl orl bkM_compF)))
		(theorem F bkM_ok ((L Y class)) #"bk_compile L = bk_okv Y -> bk_ok L"
			'(Lsyl anl (bi1i bk_okIff)))
		(theorem F bkM_eq ((L Y class)) #"bk_compile L = bk_okv Y -> Y = bk_image L"
			'(Lsyl anr (bi1i bk_okIff)))
		# Specializing at a regular status: congruence in the status set
		(theorem F bkM_wNumR ((V N K class) (x y set)) #"x =s y -> (wNum V N K x <-> wNum V N K y)"
			(fresh '(!! exeqd l @ aneq2d @ !! exeqd t @ aneq1d fOpR)))
		(theorem F bkM_upair ((a b u set)) #"a =s b -> (upair a a u <-> upair b b u)"
			(fresh '(!! aleqd z @ bieq2d @ oreqd eqeq2 eqeq2)))
		(theorem F bkM_yX ((o r s set)) #"r =s s -> (yX o r <-> yX o s)"
			(fresh '(!! exeqd w @ aneq2d @ !! exeqd t @ aneq1d bkM_upair)))
		(theorem F bkM_yExit ((V class) (o r s set)) #"r =s s -> (yExit V o r <-> yExit V o s)"
			'(oreqd (oreqd (aneqd bkM_wNumR bkM_yX) (aneqd bkM_wNumR bkM_yX))
				(aneq1d @ aneqd (noteqd bkM_wNumR) (noteqd bkM_wNumR))))
		(theorem F bkM_exits ((L class) (c0 a b set)) #"a =s b -> (bk_exits L c0 a <-> bk_exits L c0 b)"
			(fresh '(!! exeqd c @ !! exeqd o @ aneq2d bkM_yExit)))
		(theorem F bkM_exitB ((M P R class) (a b set))
			#"a =s b -> (x_exitStep M P R a <-> x_exitStep M P R b)"
			'(Lsyl (aneq2d @ aneqd Teqeq2 (oreqd Teqeq1 Teqeq1)) (bi2i mSetEq)))
		(theorem F bkM_empty ((a b set)) #"a =s b -> (zEmpty a <-> zEmpty b)"
			(fresh '(!! aleqd i @ noteqd @ ibid ax_9 (Lsyl ax_9 eqcom))))
		(theorem F bkM_refCore ((L class) (c0 w p r tr bit set) (bound n1 w1 q1 s1 t1 set))
			#"bk_ok L -> bk_init L c0 w -> x_start (bk_image L) p -> x_state (bk_image L) p r -> (a64_reach (bk_image L) p r tr n1 w1 /\ (a64_cfg q1 s1 t1 w1 /\ zEmpty t1)) /\ x_exitStep (bk_image L) q1 s1 bit -> zEmpty tr /\ bk_exits L c0 bit"
			(fresh
				(let*
					((ok '(Lsyl anl (Lsyl anl (Lsyl anl anl)))) (init '(Lsyl anr (Lsyl anl (Lsyl anl anl))))
						(start '(Lsyl anr (Lsyl anl anl))) (state '(Lsyl anr anl)) (reach '(Lsyl anll anr))
						(cfg '(Lsyl anl (Lsyl anlr anr))) (ze '(Lsyl anr (Lsyl anlr anr)))
						(ex '(Lsyl anr anr))
						(inv `(Lmpd ,reach (Lmpd ,state (Lmpd ,start (Lmpd ,init (Lsyl bk_invReach ,ok)))))))
					`(exp
						(exp
							(exp
								(exp (iand (mpbid (Lsyl bkM_empty (Lsyl (bi1i mSetEq) (sylc bk_invCfg ,inv ,cfg))) ,ze) (Lmpd ,ex (Lmpd ,cfg (Lsyl (!! get b2 (bi1d (imeq2d (imeqd bkM_exitB bkM_exits)))) (Lsyl (!! eal t1) (Lsyl (!! eal s1) (Lsyl (!! eal q1) (Lsyl anr (Lmpd ,inv (Lmpd ,init (Lsyl bk_invNext ,ok))))))))))))))))))
		(theorem F bkM_ref ((L class) (c0 w p r tr bit set))
			#"bk_ok L -> bk_init L c0 w -> x_start (bk_image L) p -> x_state (bk_image L) p r -> a64_run (bk_image L) p r tr bit -> zEmpty tr /\ bk_exits L c0 bit"
			(fresh
				'(exp @ exp @ exp @ Lcom12 @ !! eex n1 @ !! eex w1 @ !! eex q1 @ !! eex s1 @ !! eex t1 @
					Lcom12 @ imp @ imp @ imp bkM_refCore)))
		(theorem F bkM_live ((L class) (p r tr n t set) (bound t2 q s bit set))
			#"bk_ok L -> x_start (bk_image L) p -> x_state (bk_image L) p r -> a64_reach (bk_image L) p r tr n t -> E. t2 iterEdge t t2 (a64_step (bk_image L)) \/ E. q E. s E. bit (a64_cfg q s tr t /\ x_exitStep (bk_image L) q s bit)"
			(fresh
				(let* ((ok '(Lsyl anl (Lsyl anl (Lsyl anl anl)))))
					`(exp
						(exp
							(exp
								(!! opsUse c0 (La1i (!! bk_initExists c0)) (Lsyl anlr (Lmpd (Lmpd (Lsyl anr anl) (Lmpd (Lsyl anr (Lsyl anl anl)) (Lmpd (Lsyl anr (Lsyl anl (Lsyl anl anl))) (Lmpd anr (Lsyl bk_invReach ,ok))))) (Lmpd anr (Lsyl bk_invNext ,ok)))))))))))
		# The output is an ELF the R2.1.1 loader accepts, with a loaded start
		(theorem F pub bk_elf ((L Y class))
			#"bk_compile L = bk_okv Y -> x_elf Y /\ (x_start Y x_entry /\ x_state Y x_entry mz)"
			'(mpbird (aneqd (Lsyl bkM_elf bkM_eq) @ aneqd (Lsyl bkM_start bkM_eq) (Lsyl bkM_state bkM_eq))
				(iand (Lsyl bk_imageElf bkM_ok) (Lsyl x_elfInitial @ Lsyl bk_imageElf bkM_ok))))
		# Refinement: every run of the output from a loaded start (any registers) that ends in the Linux `exit` emits no event
		# and has a source run from block 0 (any world `w`) that exits with the same status
		(theorem F pub bk_refines ((L Y class) (c0 w p r tr bit set) (bound c o set))
			#"bk_compile L = bk_okv Y -> bk_init L c0 w -> x_start Y p -> x_state Y p r -> a64_run Y p r tr bit -> zEmpty tr /\ E. c E. o ((yReach (ir_machine word_V (bk_prog L)) c0 c /\ yRun (ir_machine word_V (bk_prog L)) c o) /\ yExit word_V o bit)"
			'(mpbird
				(imeq2d @ imeqd (Lsyl bkM_start bkM_eq) @ imeqd (Lsyl bkM_state bkM_eq) @ imeq1d
					(Lsyl bkM_run bkM_eq)) (Lsyl bkM_ref bkM_ok)))
		# Progress: every reachable configuration steps or is the Linux `exit`; the trace is never consumed
		(theorem F pub bk_live ((L Y class) (p r tr n t set) (bound t2 q s bit set))
			#"bk_compile L = bk_okv Y -> x_start Y p -> x_state Y p r -> a64_reach Y p r tr n t -> E. t2 iterEdge t t2 (a64_step Y) \/ E. q E. s E. bit (a64_cfg q s tr t /\ x_exitStep Y q s bit)"
			'(mpbird
				(imeqd (Lsyl bkM_start bkM_eq) @ imeqd (Lsyl bkM_state bkM_eq) @ imeqd (Lsyl bkM_reach bkM_eq)
					@ oreqd (!! exeqd t2 @ Lsyl bkM_edge @ Lsyl bkM_step bkM_eq)
					(!! exeqd q @ !! exeqd s @ !! exeqd bit @ aneq2d @ Lsyl bkM_exit bkM_eq))
				(Lsyl bkM_live bkM_ok)))))
