# Transpiled once from R3.1.3/stage/R3.1.2/fe/runD.mm1 at 53d8059; this is the source
(define-library (R3.1.3 stage R3.1.2 fe runD)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 stage R3.1.2 fe runKit) F) R3.1.3/stage/R3.1.2/fe/runKit:)
		(only (R3.1.3 stage R3.1.2 fe runKit) fer-by fer-h))
	(export F)
	(begin
		(define F (unit "R3.1.3/stage/R3.1.2/fe/runD"))
		(import-unit F R3.1.3/stage/R3.1.2/fe/runKit:F)
		# Block runs of the frame-entry paths of `br 0` (block target) and of the handler return
		(theorem F ferd_clSet ((w set) (H I X class)) #"fe_cl w H I X -> ir_isSet X"
			(fresh '(!! eex h @ !! eex i @ !! eex x @ Lsyl iex anlr)))
		# these walks recurse past the default 1024 Lisp frames
		(theorem F pub fe_rBr0Blk ((P Cv SP FP CP U Bb N BS K SRC SP1 class) (c o w set))
			#"fe_blk P Cv fe_S0 fe_tBr0 -> ws_isSet Cv -> c = fe_cfg Cv SP FP CP U w -> fe_regs SP FP CP U -> pAdd Bb (ms mz) = CP -> ws_w64 Bb -> fe_cl w fe_hK Bb mz -> fe_cl w fe_hN Bb N -> ws_w64 N -> fe_cl w fe_hB Bb BS -> ws_w64 BS -> fe_cl w fe_hC2 Bb K -> fe_has P K fe_S0 -> pAdd SRC N = SP -> ws_w64 SRC -> pAdd BS N = SP1 -> ws_w64 SP1 -> fe_has P fe_aRet fe_S0 -> fe_has P fe_aCp fe_sCp -> (yRun (ir_den word_V P) c o <-> fe_go o (fe_cfgC fe_aCp SRC BS N SP1 FP Bb U K w))"
			(mm1-proof
				(letrec ((h (lambda (k) (fer-h k 19))))
					(letrec ((rg (lambda (k) (list 'Lsyl k (h 3)))))
						(fer-by 19
							(list (list 'Cv 's (h 1)) (list 'SP 'w (rg 'an3l)) (list 'FP 'w (rg 'anllr))
								(list 'CP 'w (rg 'anlr)) (list 'U 'w (rg 'anr)) (list 'Bb 'w (h 5))
								(list 'N 'w (h 8)) (list 'BS 'w (h 10)) (list 'SRC 'w (h 14))
								(list 'SP1 'w (h 16)) (list 'K 'c (list 'Lsyl 'ferd_clSet (h 11)) (h 12)))
							(list '(La1i (fer_opConst64 fer_w64u))
								(list 'Lmpd (h 4) (list 'Lmpd (h 5) (list 'Lmpd '(La1i fer_w64u) (list 'Lsyl 'fer_opSub (rg 'anlr)))))
								'(sylc fer_opTable _ _)
								(list 'Lmpd (h 6) (list 'Lmpd '(La1i fer_w64z) (list 'Lmpd (h 5) '(Lsyl fer_opGet64 _))))
								'(La1i (fer_opConst64 fer_w64two))
								'(La1i (fer_opEqF fer_w64z fer_w64two word_width0Ne2)) '(F (La1i fer_bf0))
								'(La1i (fer_opEqF fer_w64z fer_w64u word_width0Ne1)) '(F (La1i fer_bf0))
								'(sylc fer_opTable _ _)
								(list 'Lmpd (h 7) (list 'Lmpd (h 8) (list 'Lmpd (h 5) '(Lsyl fer_opGet64 _))))
								'(sylc fer_opTable _ _)
								(list 'Lmpd (h 9) (list 'Lmpd (h 10) (list 'Lmpd (h 5) '(Lsyl fer_opGet64 _))))
								'(sylc fer_opTable _ _)
								(list 'Lmpd (h 11) (list 'Lmpd (h 12) (list 'Lmpd (h 5) '(Lsyl fer_opGetC _))))
								(list 'Lmpd (h 13) (list 'Lmpd (h 14) (list 'Lmpd (h 8) (list 'Lsyl 'fer_opSub (rg 'an3l)))))
								(list 'Lmpd (h 16) (list 'Lmpd (h 15) (list 'Lmpd (h 8) (list 'Lsyl 'fer_opAdd (h 10)))))
								'(sylc fer_opAddr _ _)))))))
		(theorem F pub fe_rHRet ((P Cv SP FP CP U Bb N OB CFP CU K SRC SP1 class) (c o w set))
			#"fe_blk P Cv fe_S0 fe_tHRet -> ws_isSet Cv -> c = fe_cfg Cv SP FP CP U w -> fe_regs SP FP CP U -> pAdd Bb (ms mz) = CP -> ws_w64 Bb -> fe_cl w fe_hN Bb N -> ws_w64 N -> fe_cl w fe_hB Bb OB -> ws_w64 OB -> fe_cl w fe_hF Bb CFP -> ws_w64 CFP -> fe_cl w fe_hU Bb CU -> ws_w64 CU -> fe_cl w fe_hC1 Bb K -> fe_has P K fe_S0 -> pAdd SRC N = SP -> ws_w64 SRC -> pAdd OB N = SP1 -> ws_w64 SP1 -> fe_has P fe_aCp fe_sCp -> (yRun (ir_den word_V P) c o <-> fe_go o (fe_cfgC fe_aCp SRC OB N SP1 CFP Bb CU K w))"
			(mm1-proof
				(letrec ((h (lambda (k) (fer-h k 21))))
					(letrec ((rg (lambda (k) (list 'Lsyl k (h 3)))))
						(letrec
							((rd (lambda (c v) (list 'Lmpd (h c) (list 'Lmpd (h v) (list 'Lmpd (h 5) '(Lsyl fer_opGet64 _)))))))
							(fer-by 21
								(list (list 'Cv 's (h 1)) (list 'SP 'w (rg 'an3l)) (list 'FP 'w (rg 'anllr)) (list 'CP 'w (rg 'anlr)) (list 'U 'w (rg 'anr)) (list 'Bb 'w (h 5)) (list 'N 'w (h 7)) (list 'OB 'w (h 9)) (list 'CFP 'w (h 11)) (list 'CU 'w (h 13)) (list 'SRC 'w (h 17)) (list 'SP1 'w (h 19)) (list 'K 'c (list 'Lsyl 'ferd_clSet (h 14)) (h 15)))
								(list '(La1i (fer_opConst64 fer_w64u)) (list 'Lmpd (h 4) (list 'Lmpd (h 5) (list 'Lmpd '(La1i fer_w64u) (list 'Lsyl 'fer_opSub (rg 'anlr))))) '(sylc fer_opTable _ _) (rd 6 7) '(sylc fer_opTable _ _) (rd 8 9) '(sylc fer_opTable _ _) (rd 10 11) '(sylc fer_opTable _ _) (rd 12 13) '(sylc fer_opTable _ _) (list 'Lmpd (h 14) (list 'Lmpd (h 15) (list 'Lmpd (h 5) '(Lsyl fer_opGetC _)))) (list 'Lmpd (h 16) (list 'Lmpd (h 17) (list 'Lmpd (h 7) (list 'Lsyl 'fer_opSub (rg 'an3l))))) (list 'Lmpd (h 19) (list 'Lmpd (h 18) (list 'Lmpd (h 7) (list 'Lsyl 'fer_opAdd (h 9))))) '(sylc fer_opAddr _ _))))))))))
