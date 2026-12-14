# Transpiled once from R3.1.3/stage/R3.1.2/fe/runB.mm1 at 53d8059; this is the source
(define-library (R3.1.3 stage R3.1.2 fe runB)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 stage R3.1.2 fe runKit) F) R3.1.3/stage/R3.1.2/fe/runKit:)
		(only (R3.1.3 stage R3.1.2 fe runKit) fer-by fer-h))
	(export F)
	(begin
		(define F (unit "R3.1.3/stage/R3.1.2/fe/runB"))
		(import-unit F R3.1.3/stage/R3.1.2/fe/runKit:F)
		# Block runs of `const`, `br_if`, ...: each characterizes every outcome of one block in `word_V`
		(theorem F pub fe_rConst ((P Cv SP FP CP U L R SP1 class) (c o w set) (bound d set))
			#"fe_blk P Cv fe_S0 (fe_tConst L R) -> ws_isSet Cv -> c = fe_cfg Cv SP FP CP U w -> fe_regs SP FP CP U -> fe_full word_V P w -> ws_w64 L -> pAdd SP (ms mz) = SP1 -> ws_w64 SP1 -> ws_isSet R -> fe_has P R fe_S0 -> (yRun (ir_den word_V P) c o <-> E. d (fe_up w fe_hOS SP L d /\ fe_go o (fe_cfg R SP1 FP CP U d)))"
			(mm1-proof
				(letrec ((h (lambda (k) (fer-h k 10))))
					(letrec ((rg (lambda (k) (list 'Lsyl k (h 3)))))
						(fer-by 10
							(list (list 'Cv 's (h 1)) (list 'SP 'w (rg 'an3l)) (list 'FP 'w (rg 'anllr))
								(list 'CP 'w (rg 'anlr)) (list 'U 'w (rg 'anr)) (list 'L 'w (h 5))
								(list 'SP1 'w (h 7)) (list 'R 's (h 8)))
							(list '(sylc fer_opTable _ _) (list 'Lsyl 'fer_opConst64 (h 5))
								(list 'Lmpd (h 5) (list 'Lmpd (rg 'an3l) (list 'Lsyl 'fer_okOS (h 4))))
								'(La1i (fer_opConst64 fer_w64u))
								(list 'Lmpd (h 7) (list 'Lmpd (h 6) (list 'Lmpd '(La1i fer_w64u) (list 'Lsyl 'fer_opAdd (rg 'an3l)))))
								'(sylc fer_opAddr _ _)))))))
		(theorem F pub fe_rInvoke ((P Cv SP FP CP U class) (c o w set))
			#"fe_blk P Cv fe_S0 fe_tInvoke -> ws_isSet Cv -> c = fe_cfg Cv SP FP CP U w -> fe_regs SP FP CP U -> fe_has P fe_cInvoke fe_S0 -> (yRun (ir_den word_V P) c o <-> fe_go o (fe_cfg fe_cInvoke SP FP CP U w))"
			(mm1-proof
				(fer-by 5
					(list (list 'Cv 's (fer-h 1 5)) (list 'SP 'w (list 'Lsyl 'an3l (fer-h 3 5)))
						(list 'FP 'w (list 'Lsyl 'anllr (fer-h 3 5)))
						(list 'CP 'w (list 'Lsyl 'anlr (fer-h 3 5)))
						(list 'U 'w (list 'Lsyl 'anr (fer-h 3 5)))) (list '(sylc fer_opAddr _ _)))))
		(theorem F pub fe_rGet ((P Cv SP FP CP U I R A X SP1 class) (c o w set) (bound d set))
			#"fe_blk P Cv fe_S0 (fe_tGet I R) -> ws_isSet Cv -> c = fe_cfg Cv SP FP CP U w -> fe_regs SP FP CP U -> fe_full word_V P w -> ws_w64 I -> pAdd FP I = A -> ws_w64 A -> fe_cl w fe_hOS A X -> ws_w64 X -> pAdd SP (ms mz) = SP1 -> ws_w64 SP1 -> ws_isSet R -> fe_has P R fe_S0 -> (yRun (ir_den word_V P) c o <-> E. d (fe_up w fe_hOS SP X d /\ fe_go o (fe_cfg R SP1 FP CP U d)))"
			(mm1-proof
				(letrec ((h (lambda (k) (fer-h k 14))))
					(letrec ((rg (lambda (k) (list 'Lsyl k (h 3)))))
						(fer-by 14
							(list (list 'Cv 's (h 1)) (list 'SP 'w (rg 'an3l)) (list 'FP 'w (rg 'anllr))
								(list 'CP 'w (rg 'anlr)) (list 'U 'w (rg 'anr)) (list 'I 'w (h 5))
								(list 'A 'w (h 7)) (list 'X 'w (h 9)) (list 'SP1 'w (h 11))
								(list 'R 's (h 12)))
							(list '(sylc fer_opTable _ _) (list 'Lsyl 'fer_opConst64 (h 5))
								(list 'Lmpd (h 7) (list 'Lmpd (h 6) (list 'Lmpd (h 5) (list 'Lsyl 'fer_opAdd (rg 'anllr)))))
								(list 'Lmpd (h 8) (list 'Lmpd (h 9) (list 'Lmpd (h 7) '(Lsyl fer_opGet64 _))))
								(list 'Lmpd (h 9) (list 'Lmpd (rg 'an3l) (list 'Lsyl 'fer_okOS (h 4))))
								'(La1i (fer_opConst64 fer_w64u))
								(list 'Lmpd (h 11) (list 'Lmpd (h 10) (list 'Lmpd '(La1i fer_w64u) (list 'Lsyl 'fer_opAdd (rg 'an3l)))))
								'(sylc fer_opAddr _ _)))))))
		(theorem F pub fe_rBrIfZ ((P Cv SP FP CP U R Br SP1 class) (c o w set))
			#"fe_blk P Cv fe_S0 (fe_tBrIf R Br) -> ws_isSet Cv -> c = fe_cfg Cv SP FP CP U w -> fe_regs SP FP CP U -> pAdd SP1 (ms mz) = SP -> ws_w64 SP1 -> fe_cl w fe_hOS SP1 mz -> ws_isSet R -> ws_isSet Br -> fe_has P R fe_S0 -> fe_has P Br fe_S0 -> (yRun (ir_den word_V P) c o <-> fe_go o (fe_cfg R SP1 FP CP U w))"
			(mm1-proof
				(letrec ((h (lambda (k) (fer-h k 11))))
					(letrec ((rg (lambda (k) (list 'Lsyl k (h 3)))))
						(fer-by 11
							(list (list 'Cv 's (h 1)) (list 'SP 'w (rg 'an3l)) (list 'FP 'w (rg 'anllr))
								(list 'CP 'w (rg 'anlr)) (list 'U 'w (rg 'anr)) (list 'SP1 'w (h 5))
								(list 'R 's (h 7)) (list 'Br 's (h 8)))
							(list '(sylc fer_opTable _ _) '(La1i (fer_opConst64 fer_w64u))
								(list 'Lmpd (h 4) (list 'Lmpd (h 5) (list 'Lmpd '(La1i fer_w64u) (list 'Lsyl 'fer_opSub (rg 'an3l)))))
								(list 'Lmpd (h 6) (list 'Lmpd '(La1i fer_w64z) (list 'Lmpd (h 5) '(Lsyl fer_opGet64 _))))
								'(La1i (fer_opConst64 fer_w64z))
								'(La1i (fer_opEqT fer_w64z fer_w64z (Teqcom fe_czMz))) '(T (La1i fer_bt1))
								'(sylc fer_opAddr _ _)))))))
		(theorem F pub fe_rBrIfNz ((P Cv SP FP CP U R Br SP1 X class) (c o w set))
			#"fe_blk P Cv fe_S0 (fe_tBrIf R Br) -> ws_isSet Cv -> c = fe_cfg Cv SP FP CP U w -> fe_regs SP FP CP U -> pAdd SP1 (ms mz) = SP -> ws_w64 SP1 -> fe_cl w fe_hOS SP1 X -> ws_w64 X -> ~ X = mz -> ws_isSet R -> ws_isSet Br -> fe_has P R fe_S0 -> fe_has P Br fe_S0 -> (yRun (ir_den word_V P) c o <-> fe_go o (fe_cfg Br SP1 FP CP U w))"
			(mm1-proof
				(letrec ((h (lambda (k) (fer-h k 13))))
					(letrec ((rg (lambda (k) (list 'Lsyl k (h 3)))))
						(fer-by 13
							(list (list 'Cv 's (h 1)) (list 'SP 'w (rg 'an3l)) (list 'FP 'w (rg 'anllr))
								(list 'CP 'w (rg 'anlr)) (list 'U 'w (rg 'anr)) (list 'SP1 'w (h 5))
								(list 'X 'w (h 7)) (list 'R 's (h 9)) (list 'Br 's (h 10)))
							(list '(sylc fer_opTable _ _) '(La1i (fer_opConst64 fer_w64u))
								(list 'Lmpd (h 4) (list 'Lmpd (h 5) (list 'Lmpd '(La1i fer_w64u) (list 'Lsyl 'fer_opSub (rg 'an3l)))))
								(list 'Lmpd (h 6) (list 'Lmpd (h 7) (list 'Lmpd (h 5) '(Lsyl fer_opGet64 _))))
								'(La1i (fer_opConst64 fer_w64z))
								(list 'Lmpd (h 8) (list 'Lmpd '(La1i fer_w64z) (list 'Lsyl 'fer_opEqF (h 7))))
								'(F (La1i fer_bf0)) '(sylc fer_opAddr _ _)))))))
		(theorem F pub fe_rRetLbl ((P Cv SP FP CP U Bb X class) (c o w set))
			#"fe_blk P Cv fe_S0 fe_tRet -> ws_isSet Cv -> c = fe_cfg Cv SP FP CP U w -> fe_regs SP FP CP U -> pAdd Bb (ms mz) = CP -> ws_w64 Bb -> fe_cl w fe_hK Bb X -> ws_w64 X -> ~ X = c2 -> fe_has P fe_aRet fe_S0 -> fe_has P fe_cRet fe_S0 -> (yRun (ir_den word_V P) c o <-> fe_go o (fe_cfg fe_cRet SP FP Bb U w))"
			(mm1-proof
				(letrec ((h (lambda (k) (fer-h k 11))))
					(letrec ((rg (lambda (k) (list 'Lsyl k (h 3)))))
						(fer-by 11
							(list (list 'Cv 's (h 1)) (list 'SP 'w (rg 'an3l)) (list 'FP 'w (rg 'anllr))
								(list 'CP 'w (rg 'anlr)) (list 'U 'w (rg 'anr)) (list 'Bb 'w (h 5))
								(list 'X 'w (h 7)))
							(list '(La1i (fer_opConst64 fer_w64u))
								(list 'Lmpd (h 4) (list 'Lmpd (h 5) (list 'Lmpd '(La1i fer_w64u) (list 'Lsyl 'fer_opSub (rg 'anlr)))))
								'(sylc fer_opTable _ _)
								(list 'Lmpd (h 6) (list 'Lmpd (h 7) (list 'Lmpd (h 5) '(Lsyl fer_opGet64 _))))
								'(La1i (fer_opConst64 fer_w64two))
								(list 'Lmpd (h 8) (list 'Lmpd '(La1i fer_w64two) (list 'Lsyl 'fer_opEqF (h 7))))
								'(F (La1i fer_bf0)) '(sylc fer_opAddr _ _)))))))
		(theorem F pub fe_rRetFrm ((P Cv SP FP CP U Bb class) (c o w set))
			#"fe_blk P Cv fe_S0 fe_tRet -> ws_isSet Cv -> c = fe_cfg Cv SP FP CP U w -> fe_regs SP FP CP U -> pAdd Bb (ms mz) = CP -> ws_w64 Bb -> fe_cl w fe_hK Bb c2 -> fe_has P fe_aRet fe_S0 -> fe_has P fe_cRet fe_S0 -> (yRun (ir_den word_V P) c o <-> fe_go o (fe_cfg fe_aRet SP FP CP U w))"
			(mm1-proof
				(letrec ((h (lambda (k) (fer-h k 9))))
					(letrec ((rg (lambda (k) (list 'Lsyl k (h 3)))))
						(fer-by 9
							(list (list 'Cv 's (h 1)) (list 'SP 'w (rg 'an3l)) (list 'FP 'w (rg 'anllr))
								(list 'CP 'w (rg 'anlr)) (list 'U 'w (rg 'anr)) (list 'Bb 'w (h 5)))
							(list '(La1i (fer_opConst64 fer_w64u))
								(list 'Lmpd (h 4) (list 'Lmpd (h 5) (list 'Lmpd '(La1i fer_w64u) (list 'Lsyl 'fer_opSub (rg 'anlr)))))
								'(sylc fer_opTable _ _)
								(list 'Lmpd (h 6) (list 'Lmpd '(La1i fer_w64two) (list 'Lmpd (h 5) '(Lsyl fer_opGet64 _))))
								'(La1i (fer_opConst64 fer_w64two))
								'(La1i (fer_opEqT fer_w64two fer_w64two mEqId)) '(T (La1i fer_bt1))
								'(sylc fer_opAddr _ _)))))))))
