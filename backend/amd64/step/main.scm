(define-library (backend amd64 step main)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64 step inv) F) backend/amd64/step/inv:)
		(prefix (only (backend amd64 step run) F) backend/amd64/step/run:)
		(prefix (only (backend amd64 block main) F) backend/amd64/block/main:)
		(only (backend amd64 block run) bkR-ap bkR-h))
	(export F)
	(begin
		(define F (unit "backend/amd64/step/main"))
		(import-unit F backend/amd64/step/inv:F)
		(import-unit F backend/amd64/step/run:F)
		(import-unit F backend/amd64/block/main:F)
		(theorem F p4cM_compT ((L D class)) #"p4c_ok L D -> p4c_compile L D = bk_okv (p4c_image L D)"
			'wr_iteT)
		(theorem F p4cM_compF ((L D class)) #"~ p4c_ok L D -> p4c_compile L D = bk_error"
			'wr_iteF)
		(theorem F p4cM_reach ((M N class) (p r tr n t set))
			#"M = N -> (p4c_reach M p r tr n t <-> p4c_reach N p r tr n t)"
			'(!! exeqd m @ !! exeqd c @ aneq1d @ aneq1d Teqeq2))
		(theorem F p4cM_run ((M N class) (p r tr bit set))
			#"M = N -> (p4c_run M p r tr bit <-> p4c_run N p r tr bit)"
			'(!! exeqd n @ !! exeqd w @ !! exeqd q @ !! exeqd s @ !! exeqd m @ !! exeqd t @ aneq1d @
				aneq1d p4cM_reach))
		# The compiler is a total function: `Ok` of the image exactly on the supported fragment, `Error` otherwise
		(theorem F pub p4c_okIff ((L D Y class)) #"p4c_compile L D = bk_okv Y <-> p4c_ok L D /\ Y = p4c_image L D"
			'(ibii
				(casesd (exp @ iand anr @ Lsyl bkM_okInj @ sylc Teqtr3 anl (Lsyl p4cM_compT anr))
					(exp @ Lsyl (ax_mp bkM_okNe absurd) @ sylc Teqtr3 anl (Lsyl p4cM_compF anr)))
				(mEqTrd (Lsyl p4cM_compT anl) (Lsyl bkM_okCong @ Lsyl Teqcom anr))))
		(theorem F pub p4c_errorIff ((L D class)) #"p4c_compile L D = bk_error <-> ~ p4c_ok L D"
			'(ibii (mtd (La1i bkM_okNe) @ exp @ sylc Teqtr3 (Lsyl p4cM_compT anr) anl) p4cM_compF))
		(theorem F pub p4c_compileTotal ((L D class))
			#"p4c_compile L D = bk_error \/ p4c_compile L D = bk_okv (p4c_image L D)"
			'(cases (Lsyl orr p4cM_compT) (Lsyl orl p4cM_compF)))
		(theorem F p4cM_ok ((L D Y class)) #"p4c_compile L D = bk_okv Y -> p4c_ok L D"
			'(Lsyl anl (bi1i p4c_okIff)))
		(theorem F p4cM_eq ((L D Y class)) #"p4c_compile L D = bk_okv Y -> Y = p4c_image L D"
			'(Lsyl anr (bi1i p4c_okIff)))
		(theorem F p4cM_reachInv ((L D class) (c0 w p r tr n t set))
			#"p4c_reach (p4c_image L D) p r tr n t -> p4c_ok L D -> p4c_init L D c0 w -> a64_start (p4c_image L D) p -> x_state (p4c_image L D) p r -> p4c_inv L D c0 tr t"
			(let* ((h (lambda (i) (bkR-h 5 i))) (b (h 0)))
				`(!! eex m0
					(!! eex c
						(exp
							(exp (exp (exp ,(bkR-ap 'p4c_invReach (h 1) (h 2) (h 3) (h 4) (list 'Lsyl 'anll b) (list 'Lsyl 'anlr b) (list 'Lsyl 'anr b))))))))))
		(theorem F p4cM_refCore ((L D class) (c0 w p r tr bit set) (bound n1 w1 q1 s1 m1 t1 set))
			#"p4c_ok L D -> p4c_init L D c0 w -> a64_start (p4c_image L D) p -> x_state (p4c_image L D) p r -> (p4c_reach (p4c_image L D) p r tr n1 w1 /\ (a64_cfg q1 s1 m1 t1 w1 /\ zEmpty t1)) /\ x_exitStep m1 q1 s1 bit -> zEmpty tr /\ bk_exits L c0 bit"
			(with-dummies (aux1 aux2 aux3 aux4)
				(let*
					((ok '(Lsyl anl (Lsyl anl (Lsyl anl anl)))) (init '(Lsyl anr (Lsyl anl (Lsyl anl anl))))
						(start '(Lsyl anr (Lsyl anl anl))) (state '(Lsyl anr anl)) (reach '(Lsyl anll anr))
						(cfg '(Lsyl anl (Lsyl anlr anr))) (ze '(Lsyl anr (Lsyl anlr anr)))
						(ex '(Lsyl anr anr))
						(inv `(Lmpd ,state (Lmpd ,start (Lmpd ,init (Lmpd ,ok (Lsyl p4cM_reachInv ,reach)))))))
					`(exp
						(exp
							(exp
								(exp (iand (mpbid (Lsyl bkM_empty (Lsyl (bi1i mSetEq) (sylc p4c_invCfg ,inv ,cfg))) ,ze) (Lmpd ,ex (Lmpd ,cfg (Lsyl (!! get b2 (bi1d (imeq2d (imeqd bkM_exitB bkM_exits)))) (Lsyl (!! eal t1) (Lsyl (!! eal m1) (Lsyl (!! eal s1) (Lsyl (!! eal q1) (Lsyl anrl (Lmpd ,inv (Lmpd ,init (Lsyl p4c_invNext ,ok)))))))))))))))))))
		(theorem F p4cM_ref ((L D class) (c0 w p r tr bit set))
			#"p4c_ok L D -> p4c_init L D c0 w -> a64_start (p4c_image L D) p -> x_state (p4c_image L D) p r -> p4c_run (p4c_image L D) p r tr bit -> zEmpty tr /\ bk_exits L c0 bit"
			'(exp @ exp @ exp @ Lcom12 @ !! eex n1 @ !! eex w1 @ !! eex q1 @ !! eex s1 @ !! eex m1 @ !!
				eex t1 @ Lcom12 @ imp @ imp @ imp p4cM_refCore))
		# The output is an ELF with one RWX segment the loader accepts, started at its entry
		(theorem F pub p4c_elf ((L D Y class)) #"p4c_compile L D = bk_okv Y -> a64_elf Y /\ a64_start Y x_entry"
			'(mpbird (aneqd (Lsyl bkM_elf p4cM_eq) (Lsyl bkM_start p4cM_eq))
				(iand (Lsyl p4c_imageElf p4cM_ok) (Lsyl (iand Lid (La1i mEqId)) @ Lsyl p4c_imageElf p4cM_ok))))
		# Refinement: every run of the output from a loaded start (any registers) that ends in the Linux `exit` emits no event
		# and has a source run from block 0, at the configuration `c0` of a world `w` holding the declared table cells and heap
		# octets, that exits with the same status
		(theorem F pub p4c_refines ((L D Y class) (c0 w p r tr bit set) (bound c o set))
			#"p4c_compile L D = bk_okv Y -> p4c_init L D c0 w -> a64_start Y p -> x_state Y p r -> p4c_run Y p r tr bit -> zEmpty tr /\ E. c E. o ((yReach (ir_machine word_V (bk_prog L)) c0 c /\ yRun (ir_machine word_V (bk_prog L)) c o) /\ yExit word_V o bit)"
			'(mpbird
				(imeq2d @ imeqd (Lsyl bkM_start p4cM_eq) @ imeqd (Lsyl bkR_stateM p4cM_eq) @ imeq1d
					(Lsyl p4cM_run p4cM_eq)) (Lsyl p4cM_ref p4cM_ok)))))
