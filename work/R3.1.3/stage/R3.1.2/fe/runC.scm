# Transpiled once from R3.1.3/stage/R3.1.2/fe/runC.mm1 at 53d8059; this is the source
(define-library (R3.1.3 stage R3.1.2 fe runC)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 stage R3.1.2 fe runKit) F) R3.1.3/stage/R3.1.2/fe/runKit:)
		(only (R3.1.3 stage R3.1.2 fe runKit) fer-by fer-h))
	(export F)
	(begin
		(define F (unit "R3.1.3/stage/R3.1.2/fe/runC"))
		(import-unit F R3.1.3/stage/R3.1.2/fe/runKit:F)
		# Block runs of the helpers (zero fill, copy, return) and of the root `end`
		(theorem F pub fe_rEndRoot ((P Cv SP FP U class) (c o w set))
			#"fe_blk P Cv fe_S0 fe_tEnd -> ws_isSet Cv -> c = fe_cfg Cv SP FP mz U w -> fe_regs SP FP mz U -> fe_has P fe_aRet fe_S0 -> (yRun (ir_den word_V P) c o <-> fe_exit word_V cz o)"
			(mm1-proof
				(letrec ((h (lambda (k) (fer-h k 5))))
					(letrec ((rg (lambda (k) (list 'Lsyl k (h 3)))))
						(fer-by 5
							(list (list 'Cv 's (h 1)) (list 'SP 'w (rg 'an3l)) (list 'FP 'w (rg 'anllr))
								(list 'U 'w (rg 'anr)))
							(list '(La1i (fer_opConst64 fer_w64z))
								'(La1i (ax_mp (ir_eqcom fe_czMz) (ax_mp fer_w64z (ax_mp fer_w64z fer_opEqT))))
								'(T (La1i fer_bt1)) '(La1i fer_opC1z)))))))
		(theorem F pub fe_rCp0 ((P Cv Sr Ds SP FP CP U K class) (c o w set))
			#"fe_blk P Cv fe_sCp fe_tCp -> ws_isSet Cv -> c = fe_cfgC Cv Sr Ds mz SP FP CP U K w -> ws_w64 Sr -> ws_w64 Ds -> fe_regs SP FP CP U -> ws_isSet K -> fe_has P K fe_S0 -> (yRun (ir_den word_V P) c o <-> fe_go o (fe_cfg K SP FP CP U w))"
			(mm1-proof
				(letrec ((h (lambda (k) (fer-h k 8))))
					(letrec ((rg (lambda (k) (list 'Lsyl k (h 5)))))
						(fer-by 8
							(list (list 'Cv 's (h 1)) (list 'Sr 'w (h 3)) (list 'Ds 'w (h 4))
								(list 'SP 'w (rg 'an3l)) (list 'FP 'w (rg 'anllr)) (list 'CP 'w (rg 'anlr))
								(list 'U 'w (rg 'anr)) (list 'K 'c (h 6) (h 7)))
							(list '(La1i (fer_opConst64 fer_w64z))
								'(La1i (ax_mp (ir_eqcom fe_czMz) (ax_mp fer_w64z (ax_mp fer_w64z fer_opEqT))))
								'(T (La1i fer_bt1))))))))
		(theorem F ferc_ne ((N1 N class)) #"ws_w64 N1 -> pAdd N1 (ms mz) = N -> ~ N = mz"
			(begin (define nn '(Lsyl anl (Lsyl anl anl)))
				`(exp
					(mtd (Lsyl pPeano1 (Lsyl anl anl))
						(exp
							(mEqTrd
								(sylc Teqtr3 (mEqTrd (Lmpd (La1i pZeroNat) (Lsyl pAddS ,nn)) (Lsyl Tsuceq (Lsyl pAdd0 ,nn))) (Lsyl anr anl))
								anr))))))
		(theorem F pub fe_rZf0 ((P Cv Q SP FP CP U K class) (c o w set))
			#"fe_blk P Cv fe_sZf fe_tZf -> ws_isSet Cv -> c = fe_cfgZ Cv Q mz SP FP CP U K w -> ws_w64 Q -> fe_regs SP FP CP U -> ws_isSet K -> fe_has P K fe_S0 -> (yRun (ir_den word_V P) c o <-> fe_go o (fe_cfg K SP FP CP U w))"
			(mm1-proof
				(letrec ((h (lambda (k) (fer-h k 7))))
					(letrec ((rg (lambda (k) (list 'Lsyl k (h 4)))))
						(fer-by 7
							(list (list 'Cv 's (h 1)) (list 'Q 'w (h 3)) (list 'SP 'w (rg 'an3l))
								(list 'FP 'w (rg 'anllr)) (list 'CP 'w (rg 'anlr)) (list 'U 'w (rg 'anr))
								(list 'K 'c (h 5) (h 6)))
							(list '(La1i (fer_opConst64 fer_w64z))
								'(La1i (ax_mp (ir_eqcom fe_czMz) (ax_mp fer_w64z (ax_mp fer_w64z fer_opEqT))))
								'(T (La1i fer_bt1))))))))
		(theorem F pub fe_rCp1 ((P Cv Sr Ds N N1 SP FP CP U K X Sr1 Ds1 class) (c o w set) (bound d set))
			#"fe_blk P Cv fe_sCp fe_tCp -> ws_isSet Cv -> c = fe_cfgC Cv Sr Ds N SP FP CP U K w -> ws_w64 Sr -> ws_w64 Ds -> ws_w64 N -> fe_regs SP FP CP U -> ws_isSet K -> fe_has P K fe_S0 -> fe_full word_V P w -> pAdd N1 (ms mz) = N -> ws_w64 N1 -> fe_cl w fe_hOS Sr X -> ws_w64 X -> pAdd Sr (ms mz) = Sr1 -> ws_w64 Sr1 -> pAdd Ds (ms mz) = Ds1 -> ws_w64 Ds1 -> fe_has P fe_aCp fe_sCp -> (yRun (ir_den word_V P) c o <-> E. d (fe_up w fe_hOS Ds X d /\ fe_go o (fe_cfgC fe_aCp Sr1 Ds1 N1 SP FP CP U K d)))"
			(mm1-proof
				(letrec ((h (lambda (k) (fer-h k 19))))
					(letrec ((rg (lambda (k) (list 'Lsyl k (h 6)))))
						(fer-by 19
							(list (list 'Cv 's (h 1)) (list 'Sr 'w (h 3)) (list 'Ds 'w (h 4))
								(list 'N 'w (h 5)) (list 'SP 'w (rg 'an3l)) (list 'FP 'w (rg 'anllr))
								(list 'CP 'w (rg 'anlr)) (list 'U 'w (rg 'anr)) (list 'K 'c (h 7) (h 8))
								(list 'N1 'w (h 11)) (list 'X 'w (h 13)) (list 'Sr1 'w (h 15))
								(list 'Ds1 'w (h 17)))
							(list '(La1i (fer_opConst64 fer_w64z))
								(list 'Lmpd (list 'sylc 'ferc_ne (h 11) (h 10)) (list 'Lmpd '(La1i fer_w64z) (list 'Lsyl 'fer_opEqF (h 5))))
								'(F (La1i fer_bf0)) '(sylc fer_opTable _ _)
								(list 'Lmpd (h 12) (list 'Lmpd (h 13) (list 'Lmpd (h 3) '(Lsyl fer_opGet64 _))))
								(list 'Lmpd (h 13) (list 'Lmpd (h 4) (list 'Lsyl 'fer_okOS (h 9))))
								'(La1i (fer_opConst64 fer_w64u))
								(list 'Lmpd (h 15) (list 'Lmpd (h 14) (list 'Lmpd '(La1i fer_w64u) (list 'Lsyl 'fer_opAdd (h 3)))))
								(list 'Lmpd (h 17) (list 'Lmpd (h 16) (list 'Lmpd '(La1i fer_w64u) (list 'Lsyl 'fer_opAdd (h 4)))))
								(list 'Lmpd (h 10) (list 'Lmpd (h 11) (list 'Lmpd '(La1i fer_w64u) (list 'Lsyl 'fer_opSub (h 5)))))
								'(sylc fer_opAddr _ _)))))))))
