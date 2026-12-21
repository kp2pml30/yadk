# Transpiled once from R3.1.3/stage/R3.1.2/fg/run2a.mm1 at 53d8059; this is the source
(define-library (frontend wasm module run2a)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (frontend wasm module defs) F) frontend/wasm/module/defs:)
		(only (frontend wasm instr runKit) fer-by fer-feq fer-g fer-h fer-q2))
	(export F append fgr-bin fgr-eqz fgr-tab fgr-pop fgr-cpNz)
	(begin
		(define F (unit "frontend/wasm/module/run2a"))
		(import-unit F frontend/wasm/module/defs:F)
		# Block runs (as R3.1.1's `fe_r*`): every outcome of one block in `word_V`
		# Modular add and sub with one wrap-around: the sum is the result, or the result plus `2^64`
		(theorem F fgr_remOr ((T R class))
			#"ws_w64 R -> (T = R \/ T = pAdd R word_mod64) -> paRem T word_mod64 R"
			'(exp @ Lmpd anr @ eord (exp @ mpbird (Lsyl word_remCongT anr) (anwl (fer_remC anl)))
				(exp @ mpbird (Lsyl word_remCongT anr) @ anwl @ iand (Lsyl anr anl) @ word_quoI
					(La1i (pSuccNat pZeroNat)) @ mEqTrd
					(Lsyl Taddeq1 @ mEqTrd (DmulS1 (La1i pZeroNat) (La1i word_mod64Nat)) @ mEqTrd
						(Lsyl Taddeq1 (Dmul01 (La1i word_mod64Nat))) (Dadd01 (La1i word_mod64Nat)))
					(Daddcom (La1i word_mod64Nat) (Lsyl anl anl)))))
		(theorem F fgr_addD
			((G wff) (A B C class) (a b x set) (ha #"G -> a = A") (hb #"G -> b = B") (wa #"G -> ws_w64 A")
				(wb #"G -> ws_w64 B") (e #"G -> paRem (pAdd A B) word_mod64 C") (wc #"G -> ws_w64 C"))
			#"G -> (word_addAt word_mod64 a b x <-> x = C)"
			(begin (define ab '(mEqTrd (Lsyl Taddeq1 ha) (Lsyl Taddeq2 hb)))
				(define ec (list 'mpbird (list 'Lsyl 'word_remCongT ab) 'e))
				(list 'ibida
					(list 'Lmpd (list 'anwl ec)
						'(Lmpd (Lsyl anr anr)
							(Lmpd (anwl (Lsyl anl wc))
								(Lmpd (word_belowNat (Lsyl anlr anr)) (Lmpd (La1i word_mod64Nat) (La1i word_remUnique))))))
					(list 'iand
						'(iand (iand (anwl (fer_below ha wa)) (anwl (fer_below hb wb)))
							(fer_below anr (anwl wc)))
						(list 'mpbird '(Lsyl word_remCongR anr) (list 'anwl ec))))))
		(theorem F fgr_subD
			((G wff) (A B C class) (a b x set) (ha #"G -> a = A") (hb #"G -> b = B") (wa #"G -> ws_w64 A")
				(wb #"G -> ws_w64 B") (wc #"G -> ws_w64 C") (e #"G -> paRem (pAdd C B) word_mod64 A"))
			#"G -> (word_subAt word_mod64 a b x <-> x = C)"
			(begin
				(define ec
					'(mpbird
						(Lsyl word_remCongT
							(mEqTrd (Lsyl Taddeq1 hb) (Daddcom (Lsyl anl wb) (Lsyl anl wc))))
						(mpbird (Lsyl word_remCongR ha) e))) (define nm '(La1i word_mod64Nat))
				(define nb '(word_belowNat (Lsyl an3l anr))) (define nx '(word_belowNat (Lsyl anllr anr)))
				(define na '(word_belowNat (Lsyl anlr anr))) (define nc '(anwl (Lsyl anl wc)))
				(define nbc (list 'sylc 'pAddNat nb nc)) (define nbx (list 'sylc 'pAddNat nb nx))
				(define meq
					(list 'word_modTr nm nbc na nbx
						(list 'word_modSym (list 'word_modRem nm nbc (list 'anwl ec)))
						(list 'word_modRem nm nbx '(Lsyl anr anr))))
				(list 'ibida
					(list '!! 'word_modElim 'k 'l meq
						(list 'opsSym
							(list 'word_canonW nm (list 'anwl nc) (list 'anwl nx) '(Lsyl indNatCv (Lsyl anll anr)) '(Lsyl indNatCv (Lsyl anlr anr)) '(anwl (anwl (Lsyl anr wc))) '(anwl (Lsyl anr (Lsyl anllr anr))) (list 'fer_cancel nm (list 'anwl nb) (list 'anwl nc) (list 'anwl nx) '(Lsyl indNatCv (Lsyl anll anr)) '(Lsyl indNatCv (Lsyl anlr anr)) 'anrr))))
					(list 'iand
						'(iand (iand (anwl (fer_below hb wb)) (fer_below anr (anwl wc)))
							(anwl (fer_below ha wa)))
						(list 'mpbird '(Lsyl word_remCongT (Lsyl Taddeq2 anr)) (list 'anwl ec))))))
		(theorem F fgr_add64 ((A B C class) (a b x set))
			#"a = A -> b = B -> ws_w64 A -> ws_w64 B -> paRem (pAdd A B) word_mod64 C -> ws_w64 C -> (wAdd word_V c64 a b x <-> x = C)"
			'(exp @ exp @ exp @ exp @ exp @ bitrd (La1i word_Add64) (fgr_addD an5l an4lr an3lr anllr anlr anr)))
		(theorem F fgr_sub64 ((A B C class) (a b x set))
			#"a = A -> b = B -> ws_w64 A -> ws_w64 B -> ws_w64 C -> paRem (pAdd C B) word_mod64 A -> (wSub word_V c64 a b x <-> x = C)"
			'(exp @ exp @ exp @ exp @ exp @ bitrd (La1i word_Sub64) (fgr_subD an5l an4lr an3lr anllr anlr anr)))
		(theorem F fgr_opAdd ((P A B C class) (w set))
			#"ws_w64 A -> ws_w64 B -> paRem (pAdd A B) word_mod64 C -> ws_w64 C -> fer_op word_V P ir_fAdd64 (ir_l3 B A w) C"
			(with-dummies (aux1 aux2 aux3 aux4)
				(begin (define sem (list 'Lmpd fer-q2 (list 'Lsyl 'ir_semAdd64 fer-feq)))
					`(exp
						(exp
							(exp
								(fer_opId (exp (exp (!! ir_use a (Lsyl fer_w64Set (Lsyl an3l anll)) (!! ir_use b (Lsyl fer_w64Set (Lsyl anllr (Lsyl anll anl))) (iand (mpbird (Lsyl anl ,sem) (iand (mpbird (Lsyl fer_w64W anlr) ,(fer-g 'an3l)) (mpbird (Lsyl fer_w64W anr) ,(fer-g 'anllr)))) (bitrd (aneqd (Lsyl anr ,sem) (Lsyl ir_gateAdd64 ,fer-feq)) (bitrd (aneq1d (Lmpd ,(fer-g 'anr) (Lmpd ,(fer-g 'anlr) (Lmpd ,(fer-g 'anllr) (Lmpd ,(fer-g 'an3l) (Lmpd anr (Lsyl fgr_add64 anlr))))))) (Lsyl bian2a (exp (mpbird (Lsyl fer_w64W anr) (Lsyl ,(fer-g 'anr) anl))))))))))))))))))
		(theorem F fgr_opSub ((P A B C class) (w set))
			#"ws_w64 A -> ws_w64 B -> ws_w64 C -> paRem (pAdd C B) word_mod64 A -> fer_op word_V P ir_fSub64 (ir_l3 B A w) C"
			(with-dummies (aux1 aux2 aux3 aux4)
				(begin (define sem (list 'Lmpd fer-q2 (list 'Lsyl 'ir_semSub64 fer-feq)))
					`(exp
						(exp
							(exp
								(fer_opId (exp (exp (!! ir_use a (Lsyl fer_w64Set (Lsyl an3l anll)) (!! ir_use b (Lsyl fer_w64Set (Lsyl anllr (Lsyl anll anl))) (iand (mpbird (Lsyl anl ,sem) (iand (mpbird (Lsyl fer_w64W anlr) ,(fer-g 'an3l)) (mpbird (Lsyl fer_w64W anr) ,(fer-g 'anllr)))) (bitrd (aneqd (Lsyl anr ,sem) (Lsyl ir_gateSub64 ,fer-feq)) (bitrd (aneq1d (Lmpd ,(fer-g 'anr) (Lmpd ,(fer-g 'anlr) (Lmpd ,(fer-g 'anllr) (Lmpd ,(fer-g 'an3l) (Lmpd anr (Lsyl fgr_sub64 anlr))))))) (Lsyl bian2a (exp (mpbird (Lsyl fer_w64W anr) (Lsyl ,(fer-g 'anlr) anl))))))))))))))))))
		(theorem F fg_rSet ((P Cv SP FP CP U I R SP1 A X class) (c o w set) (bound d set))
			#"fe_blk P Cv fe_S0 (fe_tSet I R) -> ws_isSet Cv -> c = fe_cfg Cv SP FP CP U w -> fe_regs SP FP CP U -> fe_full word_V P w -> ws_w64 I -> pAdd SP1 (ms mz) = SP -> ws_w64 SP1 -> fe_cl w fe_hOS SP1 X -> ws_w64 X -> pAdd FP I = A -> ws_w64 A -> ws_isSet R -> fe_has P R fe_S0 -> (yRun (ir_den word_V P) c o <-> E. d (fe_up w fe_hOS A X d /\ fe_go o (fe_cfg R SP1 FP CP U d)))"
			(mm1-proof
				(letrec ((h (lambda (k) (fer-h k 14))))
					(letrec ((rg (lambda (k) (list 'Lsyl k (h 3)))))
						(fer-by 14
							(list (list 'Cv 's (h 1)) (list 'SP 'w (rg 'an3l)) (list 'FP 'w (rg 'anllr))
								(list 'CP 'w (rg 'anlr)) (list 'U 'w (rg 'anr)) (list 'I 'w (h 5))
								(list 'SP1 'w (h 7)) (list 'X 'w (h 9)) (list 'A 'w (h 11))
								(list 'R 's (h 12)))
							(list '(sylc fer_opTable _ _) '(La1i (fer_opConst64 fer_w64u))
								(list 'Lmpd (h 6) (list 'Lmpd (h 7) (list 'Lmpd '(La1i fer_w64u) (list 'Lsyl 'fer_opSub (rg 'an3l)))))
								(list 'Lmpd (h 8) (list 'Lmpd (h 9) (list 'Lmpd (h 7) '(Lsyl fer_opGet64 _))))
								(list 'Lsyl 'fer_opConst64 (h 5))
								(list 'Lmpd (h 11) (list 'Lmpd (h 10) (list 'Lmpd (h 5) (list 'Lsyl 'fer_opAdd (rg 'anllr)))))
								(list 'Lmpd (h 9) (list 'Lmpd (h 11) (list 'Lsyl 'fer_okOS (h 4))))
								'(sylc fer_opAddr _ _)))))))
		(define (append a b) (if (mm1-null? a) b (cons (car a) (append (cdr a) b))))
		# Run of a binary operation (`n` antecedents, the stack ones from `5 + s` as in `fg_rAdd`): pops, then the
		# operation proofs `op`; `rest` is the extra table followed by the remaining proofs
		(define (fgr-bin n s op rest)
			(mm1-lazy
				(letrec ((h (lambda (k) (fer-h k n))))
					(letrec ((g (lambda (k) (h (+ k s)))))
						(letrec ((rg (lambda (k) (list 'Lsyl k (h 3)))))
							(fer-by n
								(append (list (list 'Cv 's (h 1)) (list 'SP 'w (rg 'an3l)) (list 'FP 'w (rg 'anllr)) (list 'CP 'w (rg 'anlr)) (list 'U 'w (rg 'anr)) (list 'SP1 'w (g 6)) (list 'SP2 'w (g 8)) (list 'A 'w (g 10)) (list 'Bv 'w (g 12))) (car rest))
								(append (list '(sylc fer_opTable _ _) '(La1i (fer_opConst64 fer_w64u)) (list 'Lmpd (g 5) (list 'Lmpd (g 6) (list 'Lmpd '(La1i fer_w64u) (list 'Lsyl 'fer_opSub (rg 'an3l))))) (list 'Lmpd (g 11) (list 'Lmpd (g 12) (list 'Lmpd (g 6) '(Lsyl fer_opGet64 _)))) (list 'Lmpd (g 7) (list 'Lmpd (g 8) (list 'Lmpd '(La1i fer_w64u) (list 'Lsyl 'fer_opSub (g 6))))) (list 'Lmpd (g 9) (list 'Lmpd (g 10) (list 'Lmpd (g 8) '(Lsyl fer_opGet64 _))))) (append op (cdr rest)))))))))
		(theorem F fg_rAdd ((P Cv SP FP CP U R SP1 SP2 A Bv X class) (c o w set) (bound d set))
			#"fe_blk P Cv fe_S0 (fe_tAdd R) -> ws_isSet Cv -> c = fe_cfg Cv SP FP CP U w -> fe_regs SP FP CP U -> fe_full word_V P w -> pAdd SP1 (ms mz) = SP -> ws_w64 SP1 -> pAdd SP2 (ms mz) = SP1 -> ws_w64 SP2 -> fe_cl w fe_hOS SP2 A -> ws_w64 A -> fe_cl w fe_hOS SP1 Bv -> ws_w64 Bv -> ws_w64 X -> (pAdd A Bv = X \/ pAdd A Bv = pAdd X word_mod64) -> ws_isSet R -> fe_has P R fe_S0 -> (yRun (ir_den word_V P) c o <-> E. d (fe_up w fe_hOS SP2 X d /\ fe_go o (fe_cfg R SP1 FP CP U d)))"
			(mm1-proof
				(letrec ((h (lambda (k) (fer-h k 17))))
					(fgr-bin 17 0
						(list
							(list 'Lmpd (h 13)
								(list 'Lmpd (list 'sylc 'fgr_remOr (h 13) (h 14)) (list 'Lmpd (h 12) (list 'Lsyl 'fgr_opAdd (h 10))))))
						(list (list (list 'X 'w (h 13)) (list 'R 's (h 15)))
							(list 'Lmpd (h 13) (list 'Lmpd (h 8) (list 'Lsyl 'fer_okOS (h 4))))
							'(sylc fer_opAddr _ _))))))
		(theorem F fg_rSub ((P Cv SP FP CP U R SP1 SP2 A Bv X class) (c o w set) (bound d set))
			#"fe_blk P Cv fe_S0 (fe_tSub R) -> ws_isSet Cv -> c = fe_cfg Cv SP FP CP U w -> fe_regs SP FP CP U -> fe_full word_V P w -> pAdd SP1 (ms mz) = SP -> ws_w64 SP1 -> pAdd SP2 (ms mz) = SP1 -> ws_w64 SP2 -> fe_cl w fe_hOS SP2 A -> ws_w64 A -> fe_cl w fe_hOS SP1 Bv -> ws_w64 Bv -> ws_w64 X -> (pAdd X Bv = A \/ pAdd X Bv = pAdd A word_mod64) -> ws_isSet R -> fe_has P R fe_S0 -> (yRun (ir_den word_V P) c o <-> E. d (fe_up w fe_hOS SP2 X d /\ fe_go o (fe_cfg R SP1 FP CP U d)))"
			(mm1-proof
				(letrec ((h (lambda (k) (fer-h k 17))))
					(fgr-bin 17 0
						(list
							(list 'Lmpd (list 'sylc 'fgr_remOr (h 10) (h 14))
								(list 'Lmpd (h 13) (list 'Lmpd (h 12) (list 'Lsyl 'fgr_opSub (h 10))))))
						(list (list (list 'X 'w (h 13)) (list 'R 's (h 15)))
							(list 'Lmpd (h 13) (list 'Lmpd (h 8) (list 'Lsyl 'fer_okOS (h 4))))
							'(sylc fer_opAddr _ _))))))
		(theorem F fg_rEqT ((P Cv SP FP CP U L R SP1 SP2 A Bv class) (c o w set) (bound d set))
			#"fe_blk P Cv fe_S0 (fe_tEq L R) -> ws_isSet Cv -> c = fe_cfg Cv SP FP CP U w -> fe_regs SP FP CP U -> fe_full word_V P w -> ws_w64 L -> pAdd SP1 (ms mz) = SP -> ws_w64 SP1 -> pAdd SP2 (ms mz) = SP1 -> ws_w64 SP2 -> fe_cl w fe_hOS SP2 A -> ws_w64 A -> fe_cl w fe_hOS SP1 Bv -> ws_w64 Bv -> A = Bv -> ws_isSet R -> fe_has P R fe_S0 -> (yRun (ir_den word_V P) c o <-> E. d (fe_up w fe_hOS SP2 L d /\ fe_go o (fe_cfg R SP1 FP CP U d)))"
			(mm1-proof
				(letrec ((h (lambda (k) (fer-h k 17))))
					(fgr-bin 17 1
						(list (list 'Lmpd (h 14) (list 'Lmpd (h 13) (list 'Lsyl 'fer_opEqT (h 11))))
							'(T (La1i fer_bt1)))
						(list (list (list 'L 'w (h 5)) (list 'R 's (h 15))) (list 'Lsyl 'fer_opConst64 (h 5))
							(list 'Lmpd (h 5) (list 'Lmpd (h 9) (list 'Lsyl 'fer_okOS (h 4))))
							'(sylc fer_opAddr _ _))))))
		(theorem F fg_rEqF ((P Cv SP FP CP U L R SP1 SP2 A Bv class) (c o w set) (bound d set))
			#"fe_blk P Cv fe_S0 (fe_tEq L R) -> ws_isSet Cv -> c = fe_cfg Cv SP FP CP U w -> fe_regs SP FP CP U -> fe_full word_V P w -> ws_w64 L -> pAdd SP1 (ms mz) = SP -> ws_w64 SP1 -> pAdd SP2 (ms mz) = SP1 -> ws_w64 SP2 -> fe_cl w fe_hOS SP2 A -> ws_w64 A -> fe_cl w fe_hOS SP1 Bv -> ws_w64 Bv -> ~ A = Bv -> ws_isSet R -> fe_has P R fe_S0 -> (yRun (ir_den word_V P) c o <-> E. d (fe_up w fe_hOS SP2 mz d /\ fe_go o (fe_cfg R SP1 FP CP U d)))"
			(mm1-proof
				(letrec ((h (lambda (k) (fer-h k 17))))
					(fgr-bin 17 1
						(list (list 'Lmpd (h 14) (list 'Lmpd (h 13) (list 'Lsyl 'fer_opEqF (h 11))))
							'(F (La1i fer_bf0)))
						(list (list (list 'L 'w (h 5)) (list 'R 's (h 15))) '(La1i (fer_opConst64 fer_w64z))
							(list 'Lmpd '(La1i fer_w64z) (list 'Lmpd (h 9) (list 'Lsyl 'fer_okOS (h 4))))
							'(sylc fer_opAddr _ _))))))
		# Run of `eqz` (`n` antecedents as in `fg_rEqzT`) with the compare proof `eq`, branch `br` and branch tail `tl`
		(define (fgr-eqz n eq br tl)
			(mm1-lazy
				(letrec ((h (lambda (k) (fer-h k n))))
					(letrec ((rg (lambda (k) (list 'Lsyl k (h 3)))))
						(fer-by n
							(list (list 'Cv 's (h 1)) (list 'SP 'w (rg 'an3l)) (list 'FP 'w (rg 'anllr))
								(list 'CP 'w (rg 'anlr)) (list 'U 'w (rg 'anr)) (list 'SP1 'w (h 7))
								(list 'A 'w (h 9)) (list 'L 'w (h 5)) (list 'R 's (h 11)))
							(append
								(list '(sylc fer_opTable _ _) '(La1i (fer_opConst64 fer_w64u)) (list 'Lmpd (h 6) (list 'Lmpd (h 7) (list 'Lmpd '(La1i fer_w64u) (list 'Lsyl 'fer_opSub (rg 'an3l))))) (list 'Lmpd (h 8) (list 'Lmpd (h 9) (list 'Lmpd (h 7) '(Lsyl fer_opGet64 _)))) '(La1i (fer_opConst64 fer_w64z)) eq br)
								tl))))))
		(theorem F fg_rEqzT ((P Cv SP FP CP U L R SP1 A class) (c o w set) (bound d set))
			#"fe_blk P Cv fe_S0 (fe_tEqz L R) -> ws_isSet Cv -> c = fe_cfg Cv SP FP CP U w -> fe_regs SP FP CP U -> fe_full word_V P w -> ws_w64 L -> pAdd SP1 (ms mz) = SP -> ws_w64 SP1 -> fe_cl w fe_hOS SP1 A -> ws_w64 A -> A = mz -> ws_isSet R -> fe_has P R fe_S0 -> (yRun (ir_den word_V P) c o <-> E. d (fe_up w fe_hOS SP1 L d /\ fe_go o (fe_cfg R SP FP CP U d)))"
			(mm1-proof
				(letrec ((h (lambda (k) (fer-h k 13))))
					(fgr-eqz 13
						(list 'Lmpd (h 10) (list 'Lmpd '(La1i fer_w64z) (list 'Lsyl 'fer_opEqT (h 9))))
						'(T (La1i fer_bt1))
						(list (list 'Lsyl 'fer_opConst64 (h 5))
							(list 'Lmpd (h 5) (list 'Lmpd (h 7) (list 'Lsyl 'fer_okOS (h 4))))
							'(sylc fer_opAddr _ _))))))
		(theorem F fg_rEqzF ((P Cv SP FP CP U L R SP1 A class) (c o w set) (bound d set))
			#"fe_blk P Cv fe_S0 (fe_tEqz L R) -> ws_isSet Cv -> c = fe_cfg Cv SP FP CP U w -> fe_regs SP FP CP U -> fe_full word_V P w -> ws_w64 L -> pAdd SP1 (ms mz) = SP -> ws_w64 SP1 -> fe_cl w fe_hOS SP1 A -> ws_w64 A -> ~ A = mz -> ws_isSet R -> fe_has P R fe_S0 -> (yRun (ir_den word_V P) c o <-> E. d (fe_up w fe_hOS SP1 mz d /\ fe_go o (fe_cfg R SP FP CP U d)))"
			(mm1-proof
				(letrec ((h (lambda (k) (fer-h k 13))))
					(fgr-eqz 13
						(list 'Lmpd (h 10) (list 'Lmpd '(La1i fer_w64z) (list 'Lsyl 'fer_opEqF (h 9))))
						'(F (La1i fer_bf0))
						(list (list 'Lmpd '(La1i fer_w64z) (list 'Lmpd (h 7) (list 'Lsyl 'fer_okOS (h 4))))
							'(sylc fer_opAddr _ _))))))
		# Table of the registers of a `fe_S0` block with `n` antecedents (the 4th `fe_regs`), then `more`
		(define (fgr-tab n more)
			(begin (define (rg k) (list 'Lsyl k (fer-h 3 n)))
				(append
					(list (list 'Cv 's (fer-h 1 n)) (list 'SP 'w (rg 'an3l)) (list 'FP 'w (rg 'anllr))
						(list 'CP 'w (rg 'anlr)) (list 'U 'w (rg 'anr))) more)))
		# `Bb = CP - 1` from the antecedents `e` (`pAdd Bb 1 = CP`) and `wb` (`ws_w64 Bb`)
		(define (fgr-pop n e wb)
			(list 'Lmpd (fer-h e n)
				(list 'Lmpd (fer-h wb n)
					(list 'Lmpd '(La1i fer_w64u) (list 'Lsyl 'fer_opSub (list 'Lsyl 'anlr (fer-h 3 n)))))))
		# `CP <> 0` from the same antecedents
		(define (fgr-cpNz n e wb)
			(list 'Lmpd (list 'sylc 'ferc_ne (fer-h wb n) (fer-h e n))
				(list 'Lmpd '(La1i fer_w64z) (list 'Lsyl 'fer_opEqF (list 'Lsyl 'anlr (fer-h 3 n))))))
		(theorem F fg_rBr0Loop ((P Cv SP FP CP U Bb BS K class) (c o w set))
			#"fe_blk P Cv fe_S0 fe_tBr0 -> ws_isSet Cv -> c = fe_cfg Cv SP FP CP U w -> fe_regs SP FP CP U -> fe_full word_V P w -> pAdd Bb (ms mz) = CP -> ws_w64 Bb -> fe_cl w fe_hK Bb c1 -> fe_cl w fe_hB Bb BS -> ws_w64 BS -> fe_cl w fe_hC1 Bb K -> fe_has P K fe_S0 -> fe_has P fe_aRet fe_S0 -> fe_has P fe_aCp fe_sCp -> (yRun (ir_den word_V P) c o <-> fe_go o (fe_cfg K BS FP CP U w))"
			(mm1-proof
				(letrec ((h (lambda (k) (fer-h k 14))))
					(fer-by 14
						(fgr-tab 14
							(list (list 'Bb 'w (h 6)) (list 'BS 'w (h 9))
								(list 'K 'c (list 'Lsyl 'ferd_clSet (h 10)) (h 11))))
						(list '(La1i (fer_opConst64 fer_w64u)) (fgr-pop 14 5 6) '(sylc fer_opTable _ _)
							(list 'Lmpd (h 7)
								(list 'Lmpd '(La1i fer_w64u) (list 'Lmpd (h 6) '(Lsyl fer_opGet64 _))))
							'(La1i (fer_opConst64 fer_w64two))
							'(La1i (fer_opEqF fer_w64u fer_w64two word_width1Ne2)) '(F (La1i fer_bf0))
							'(La1i (fer_opEqT fer_w64u fer_w64u mEqId)) '(T (La1i fer_bt1))
							'(sylc fer_opTable _ _)
							(list 'Lmpd (h 8) (list 'Lmpd (h 9) (list 'Lmpd (h 6) '(Lsyl fer_opGet64 _))))
							'(sylc fer_opTable _ _)
							(list 'Lmpd (h 10) (list 'Lmpd (h 11) (list 'Lmpd (h 6) '(Lsyl fer_opGetC _)))))))))
		(theorem F fg_rBr0Frm ((P Cv SP FP CP U Bb class) (c o w set))
			#"fe_blk P Cv fe_S0 fe_tBr0 -> ws_isSet Cv -> c = fe_cfg Cv SP FP CP U w -> fe_regs SP FP CP U -> fe_full word_V P w -> pAdd Bb (ms mz) = CP -> ws_w64 Bb -> fe_cl w fe_hK Bb c2 -> fe_has P fe_aRet fe_S0 -> fe_has P fe_aCp fe_sCp -> (yRun (ir_den word_V P) c o <-> fe_go o (fe_cfg fe_aRet SP FP CP U w))"
			(mm1-proof
				(letrec ((h (lambda (k) (fer-h k 10))))
					(fer-by 10 (fgr-tab 10 (list (list 'Bb 'w (h 6))))
						(list '(La1i (fer_opConst64 fer_w64u)) (fgr-pop 10 5 6) '(sylc fer_opTable _ _)
							(list 'Lmpd (h 7)
								(list 'Lmpd '(La1i fer_w64two) (list 'Lmpd (h 6) '(Lsyl fer_opGet64 _))))
							'(La1i (fer_opConst64 fer_w64two)) '(La1i (fer_opEqT fer_w64two fer_w64two mEqId))
							'(T (La1i fer_bt1)) '(sylc fer_opAddr _ _))))))
		(theorem F fg_rBrUp ((P Cv SP FP CP U Br Bb class) (c o w set))
			#"fe_blk P Cv fe_S0 (fe_tBrUp Br) -> ws_isSet Cv -> c = fe_cfg Cv SP FP CP U w -> fe_regs SP FP CP U -> pAdd Bb (ms mz) = CP -> ws_w64 Bb -> ws_isSet Br -> fe_has P Br fe_S0 -> (yRun (ir_den word_V P) c o <-> fe_go o (fe_cfg Br SP FP Bb U w))"
			(mm1-proof
				(fer-by 8 (fgr-tab 8 (list (list 'Bb 'w (fer-h 5 8)) (list 'Br 's (fer-h 6 8))))
					(list '(La1i (fer_opConst64 fer_w64u)) (fgr-pop 8 4 5) '(sylc fer_opAddr _ _)))))
		(theorem F fg_rEndLbl ((P Cv SP FP CP U Bb X K class) (c o w set))
			#"fe_blk P Cv fe_S0 fe_tEnd -> ws_isSet Cv -> c = fe_cfg Cv SP FP CP U w -> fe_regs SP FP CP U -> fe_full word_V P w -> pAdd Bb (ms mz) = CP -> ws_w64 Bb -> fe_cl w fe_hK Bb X -> ws_w64 X -> ~ X = c2 -> fe_cl w fe_hC2 Bb K -> fe_has P K fe_S0 -> fe_has P fe_aRet fe_S0 -> (yRun (ir_den word_V P) c o <-> fe_go o (fe_cfg K SP FP Bb U w))"
			(mm1-proof
				(letrec ((h (lambda (k) (fer-h k 13))))
					(fer-by 13
						(fgr-tab 13
							(list (list 'Bb 'w (h 6)) (list 'X 'w (h 8))
								(list 'K 'c (list 'Lsyl 'ferd_clSet (h 10)) (h 11))))
						(list '(La1i (fer_opConst64 fer_w64z)) (fgr-cpNz 13 5 6) '(F (La1i fer_bf0))
							'(La1i (fer_opConst64 fer_w64u)) (fgr-pop 13 5 6) '(sylc fer_opTable _ _)
							(list 'Lmpd (h 7) (list 'Lmpd (h 8) (list 'Lmpd (h 6) '(Lsyl fer_opGet64 _))))
							'(La1i (fer_opConst64 fer_w64two))
							(list 'Lmpd (h 9) (list 'Lmpd '(La1i fer_w64two) (list 'Lsyl 'fer_opEqF (h 8))))
							'(F (La1i fer_bf0)) '(sylc fer_opTable _ _)
							(list 'Lmpd (h 10) (list 'Lmpd (h 11) (list 'Lmpd (h 6) '(Lsyl fer_opGetC _)))))))))
		(theorem F fg_rEndFrm ((P Cv SP FP CP U Bb class) (c o w set))
			#"fe_blk P Cv fe_S0 fe_tEnd -> ws_isSet Cv -> c = fe_cfg Cv SP FP CP U w -> fe_regs SP FP CP U -> fe_full word_V P w -> pAdd Bb (ms mz) = CP -> ws_w64 Bb -> fe_cl w fe_hK Bb c2 -> fe_has P fe_aRet fe_S0 -> (yRun (ir_den word_V P) c o <-> fe_go o (fe_cfg fe_aRet SP FP CP U w))"
			(mm1-proof
				(letrec ((h (lambda (k) (fer-h k 9))))
					(fer-by 9 (fgr-tab 9 (list (list 'Bb 'w (h 6))))
						(list '(La1i (fer_opConst64 fer_w64z)) (fgr-cpNz 9 5 6) '(F (La1i fer_bf0))
							'(La1i (fer_opConst64 fer_w64u)) (fgr-pop 9 5 6) '(sylc fer_opTable _ _)
							(list 'Lmpd (h 7)
								(list 'Lmpd '(La1i fer_w64two) (list 'Lmpd (h 6) '(Lsyl fer_opGet64 _))))
							'(La1i (fer_opConst64 fer_w64two)) '(La1i (fer_opEqT fer_w64two fer_w64two mEqId))
							'(T (La1i fer_bt1)) '(sylc fer_opAddr _ _))))))
		(theorem F fg_rZf1 ((P Cv Q N N1 SP FP CP U K Q1 class) (c o w set) (bound d set))
			#"fe_blk P Cv fe_sZf fe_tZf -> ws_isSet Cv -> c = fe_cfgZ Cv Q N SP FP CP U K w -> ws_w64 Q -> ws_w64 N -> fe_regs SP FP CP U -> ws_isSet K -> fe_has P K fe_S0 -> fe_full word_V P w -> pAdd N1 (ms mz) = N -> ws_w64 N1 -> pAdd Q (ms mz) = Q1 -> ws_w64 Q1 -> fe_has P fe_aZf fe_sZf -> (yRun (ir_den word_V P) c o <-> E. d (fe_up w fe_hOS Q mz d /\ fe_go o (fe_cfgZ fe_aZf Q1 N1 SP FP CP U K d)))"
			(mm1-proof
				(letrec ((h (lambda (k) (fer-h k 14))))
					(letrec ((rg (lambda (k) (list 'Lsyl k (h 5)))))
						(fer-by 14
							(list (list 'Cv 's (h 1)) (list 'Q 'w (h 3)) (list 'N 'w (h 4))
								(list 'SP 'w (rg 'an3l)) (list 'FP 'w (rg 'anllr)) (list 'CP 'w (rg 'anlr))
								(list 'U 'w (rg 'anr)) (list 'K 'c (h 6) (h 7)) (list 'N1 'w (h 10))
								(list 'Q1 'w (h 12)))
							(list '(La1i (fer_opConst64 fer_w64z))
								(list 'Lmpd (list 'sylc 'ferc_ne (h 10) (h 9)) (list 'Lmpd '(La1i fer_w64z) (list 'Lsyl 'fer_opEqF (h 4))))
								'(F (La1i fer_bf0)) '(sylc fer_opTable _ _)
								(list 'Lmpd '(La1i fer_w64z) (list 'Lmpd (h 3) (list 'Lsyl 'fer_okOS (h 8))))
								'(La1i (fer_opConst64 fer_w64u))
								(list 'Lmpd (h 12) (list 'Lmpd (h 11) (list 'Lmpd '(La1i fer_w64u) (list 'Lsyl 'fer_opAdd (h 3)))))
								(list 'Lmpd (h 9) (list 'Lmpd (h 10) (list 'Lmpd '(La1i fer_w64u) (list 'Lsyl 'fer_opSub (h 4)))))
								'(sylc fer_opAddr _ _)))))))
		(theorem F fg_rTrap ((P Cv SP FP CP U class) (c o w set))
			#"fe_blk P Cv fe_S0 fe_tTrap -> ws_isSet Cv -> c = fe_cfg Cv SP FP CP U w -> fe_regs SP FP CP U -> (yRun (ir_den word_V P) c o <-> fe_exit word_V c1 o)"
			(mm1-proof (fer-by 4 (fgr-tab 4 '()) (list '(La1i fer_opC1u)))))))
