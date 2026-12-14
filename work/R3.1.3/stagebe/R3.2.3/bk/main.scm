# Transpiled once from R3.1.3/stagebe/R3.2.3/bk/main.mm1 at 53d8059; this is the source
(define-library (R3.1.3 stagebe R3.2.3 bk main)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 stagebe R3.2.3 bk run) F) R3.1.3/stagebe/R3.2.3/bk/run:)
		(only (R3.1.3 stagebe R3.2.3 bk run) bkR-ap bkR-h))
	(export F)
	(begin
		(define F (unit "R3.1.3/stagebe/R3.2.3/bk/main"))
		(import-unit F R3.1.3/stagebe/R3.2.3/bk/run:F)
		(theorem F bkM_errEl ((z set)) #"z ec. bk_error <-> z = ir_pair mz mz"
			(fresh '(!! mBeta x @ Lsyl Teqeq1 (bi2i mSetEq))))
		(theorem F bkM_okEl ((z set) (Y class) (bound y set))
			#"z ec. bk_okv Y <-> E. y (y ec. Y /\ z = ir_pair u1 y)"
			(fresh '(!! mBeta x @ !! exeqd y @ aneq2d @ Lsyl Teqeq1 (bi2i mSetEq))))
		(theorem F bkM_mzcz () #"mz = cz"
			(fresh 'mEqId))
		(theorem F bkM_u1c1 () #"u1 = c1"
			(fresh '(Teqtr (Teqcom wrW_s0) mEqId)))
		(theorem F bkM_zSet () #"ir_isSet mz"
			(fresh '(ax_mp ir_czIsSet @ !! eximi a @ mpi (Teqcom bkM_mzcz) Teqtr)))
		(theorem F bkM_oSet () #"ir_isSet u1"
			(fresh '(ax_mp ir_c1IsSet @ !! eximi a @ mpi (Teqcom bkM_u1c1) Teqtr)))
		(theorem F bkM_ne01 () #"~ mz = u1"
			'(mt (mEqTrd (La1i (Teqcom bkM_mzcz)) (mEqTrd Lid (La1i bkM_u1c1))) word_width0Ne1))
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
		(theorem F bkM_compT ((L D class)) #"bk_ok L D -> bk_compile L D = bk_okv (bk_image L D)"
			'wr_iteT)
		(theorem F bkM_compF ((L D class)) #"~ bk_ok L D -> bk_compile L D = bk_error"
			'wr_iteF)
		# Congruence of the loader and run predicates in the image argument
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
		(theorem F bkM_segment ((M N class)) #"M = N -> (a64_segment M <-> a64_segment N)"
			'(aneqd (aneqd (aneqd bkM_wordEq bkM_wordEq) (aneqd bkM_quadEq bkM_quadEq))
				(aneqd bkM_quadEq bkM_quadEq)))
		(theorem F bkM_extent ((M N class)) #"M = N -> (x_elfExtent M <-> x_elfExtent N)"
			'(aneqd (Teqeqd bkM_quad bkR_len) (Teqeqd bkM_quad bkR_len)))
		(theorem F bkM_range ((M N class)) #"M = N -> (x_elfRange M <-> x_elfRange N)"
			'(aneqd (Lsyl ordLtCongR bkR_len) @ oreqd (Lsyl word_ltCongL @ Lsyl Taddeq2 bkR_len)
				(Lsyl Teqeq1 @ Lsyl Taddeq2 bkR_len)))
		(theorem F bkM_elf ((M N class)) #"M = N -> (a64_elf M <-> a64_elf N)"
			'(aneqd (aneqd (aneqd bkR_seq bkM_range) (aneqd bkM_main bkM_table))
				(aneqd bkM_segment bkM_extent)))
		(theorem F bkM_start ((M N P class)) #"M = N -> (a64_start M P <-> a64_start N P)"
			'(aneq1d bkM_elf))
		(theorem F bkM_reach ((M N class) (p r tr n t set))
			#"M = N -> (a64_reach M p r tr n t <-> a64_reach N p r tr n t)"
			(fresh '(!! exeqd m @ !! exeqd c @ aneq1d @ aneq1d Teqeq2)))
		(theorem F bkM_run ((M N class) (p r tr bit set))
			#"M = N -> (a64_run M p r tr bit <-> a64_run N p r tr bit)"
			(fresh
				'(!! exeqd n @ !! exeqd w @ !! exeqd q @ !! exeqd s @ !! exeqd m @ !! exeqd t @ aneq1d @
					aneq1d bkM_reach)))
		# The compiler is a total function: `Ok` of the image exactly on the supported fragment, `Error` otherwise
		(theorem F pub bk_okIff ((L D Y class)) #"bk_compile L D = bk_okv Y <-> bk_ok L D /\ Y = bk_image L D"
			'(ibii
				(casesd (exp @ iand anr @ Lsyl bkM_okInj @ sylc Teqtr3 anl (Lsyl bkM_compT anr))
					(exp @ Lsyl (ax_mp bkM_okNe absurd) @ sylc Teqtr3 anl (Lsyl bkM_compF anr)))
				(mEqTrd (Lsyl bkM_compT anl) (Lsyl bkM_okCong @ Lsyl Teqcom anr))))
		(theorem F pub bk_errorIff ((L D class)) #"bk_compile L D = bk_error <-> ~ bk_ok L D"
			'(ibii (mtd (La1i bkM_okNe) @ exp @ sylc Teqtr3 (Lsyl bkM_compT anr) anl) bkM_compF))
		(theorem F pub bk_compileTotal ((L D class))
			#"bk_compile L D = bk_error \/ bk_compile L D = bk_okv (bk_image L D)"
			'(cases (Lsyl orr bkM_compT) (Lsyl orl bkM_compF)))
		(theorem F bkM_ok ((L D Y class)) #"bk_compile L D = bk_okv Y -> bk_ok L D"
			'(Lsyl anl (bi1i bk_okIff)))
		(theorem F bkM_eq ((L D Y class)) #"bk_compile L D = bk_okv Y -> Y = bk_image L D"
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
		(theorem F bkM_reachInv ((L D class) (c0 w p r tr n t set))
			#"a64_reach (bk_image L D) p r tr n t -> bk_ok L D -> bk_init L D c0 w -> a64_start (bk_image L D) p -> x_state (bk_image L D) p r -> bk_inv L D c0 tr t"
			(fresh
				(let* ((h (lambda (i) (bkR-h 5 i))) (b (h 0)))
					`(!! eex m0
						(!! eex c
							(exp
								(exp (exp (exp ,(bkR-ap 'bk_invReach (h 1) (h 2) (h 3) (h 4) (list 'Lsyl 'anll b) (list 'Lsyl 'anlr b) (list 'Lsyl 'anr b)))))))))))
		(theorem F bkM_refCore ((L D class) (c0 w p r tr bit set) (bound n1 w1 q1 s1 m1 t1 set))
			#"bk_ok L D -> bk_init L D c0 w -> a64_start (bk_image L D) p -> x_state (bk_image L D) p r -> (a64_reach (bk_image L D) p r tr n1 w1 /\ (a64_cfg q1 s1 m1 t1 w1 /\ zEmpty t1)) /\ x_exitStep m1 q1 s1 bit -> zEmpty tr /\ bk_exits L c0 bit"
			(fresh
				(let*
					((ok '(Lsyl anl (Lsyl anl (Lsyl anl anl)))) (init '(Lsyl anr (Lsyl anl (Lsyl anl anl))))
						(start '(Lsyl anr (Lsyl anl anl))) (state '(Lsyl anr anl)) (reach '(Lsyl anll anr))
						(cfg '(Lsyl anl (Lsyl anlr anr))) (ze '(Lsyl anr (Lsyl anlr anr)))
						(ex '(Lsyl anr anr))
						(inv `(Lmpd ,state (Lmpd ,start (Lmpd ,init (Lmpd ,ok (Lsyl bkM_reachInv ,reach)))))))
					`(exp
						(exp
							(exp
								(exp (iand (mpbid (Lsyl bkM_empty (Lsyl (bi1i mSetEq) (sylc bk_invCfg ,inv ,cfg))) ,ze) (Lmpd ,ex (Lmpd ,cfg (Lsyl (!! get b2 (bi1d (imeq2d (imeqd bkM_exitB bkM_exits)))) (Lsyl (!! eal t1) (Lsyl (!! eal m1) (Lsyl (!! eal s1) (Lsyl (!! eal q1) (Lsyl anr (Lmpd ,inv (Lmpd ,init (Lsyl bk_invNext ,ok)))))))))))))))))))
		(theorem F bkM_ref ((L D class) (c0 w p r tr bit set))
			#"bk_ok L D -> bk_init L D c0 w -> a64_start (bk_image L D) p -> x_state (bk_image L D) p r -> a64_run (bk_image L D) p r tr bit -> zEmpty tr /\ bk_exits L c0 bit"
			(fresh
				'(exp @ exp @ exp @ Lcom12 @ !! eex n1 @ !! eex w1 @ !! eex q1 @ !! eex s1 @ !! eex m1 @ !!
					eex t1 @ Lcom12 @ imp @ imp @ imp bkM_refCore)))
		# The output is an ELF with one RWX segment the loader accepts, started at its entry
		(theorem F pub bk_elf ((L D Y class)) #"bk_compile L D = bk_okv Y -> a64_elf Y /\ a64_start Y x_entry"
			'(mpbird (aneqd (Lsyl bkM_elf bkM_eq) (Lsyl bkM_start bkM_eq))
				(iand (Lsyl bk_imageElf bkM_ok) (Lsyl (iand Lid (La1i mEqId)) @ Lsyl bk_imageElf bkM_ok))))
		# Refinement: every run of the output from a loaded start (any registers) that ends in the Linux `exit` emits no event
		# and has a source run from block 0, at the configuration `c0` of a world `w` holding the declared table cells, that
		# exits with the same status
		(theorem F pub bk_refines ((L D Y class) (c0 w p r tr bit set) (bound c o set))
			#"bk_compile L D = bk_okv Y -> bk_init L D c0 w -> a64_start Y p -> x_state Y p r -> a64_run Y p r tr bit -> zEmpty tr /\ E. c E. o ((yReach (ir_machine word_V (bk_prog L)) c0 c /\ yRun (ir_machine word_V (bk_prog L)) c o) /\ yExit word_V o bit)"
			'(mpbird
				(imeq2d @ imeqd (Lsyl bkM_start bkM_eq) @ imeqd (Lsyl bkR_stateM bkM_eq) @ imeq1d
					(Lsyl bkM_run bkM_eq)) (Lsyl bkM_ref bkM_ok)))))
