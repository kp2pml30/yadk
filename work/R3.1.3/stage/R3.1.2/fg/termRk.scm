# Transpiled once from R3.1.3/stage/R3.1.2/fg/termRk.mm1 at 53d8059; this is the source
(define-library (R3.1.3 stage R3.1.2 fg termRk)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 fg sCtlB) F) R3.1.3/fg/sCtlB:)
		(only (R3.1.1 stage R2.2-zf.1b core cong) ws-cw)
		(only (R3.1.3 stage R2.3.2b yair irData) ir_numNe)
		(only (R3.1.3 stage R2.3.2b yair irTyping) irt-app irt-expn irt-pj))
	(export F fgt-pc fgt-ss fgt-sss)
	(begin
		(define F (unit "R3.1.3/stage/R3.1.2/fg/termRk"))
		(import-unit F R3.1.3/fg/sCtlB:F)
		# Phase ranks of tracked configurations (`fg_rk`): intros at each kind, uniqueness
		(define fgt-pc '(La1i (ir_pairIsSet ir_setIsSet ir_czIsSet)))
		(define fgt-ss '(ax_mp ir_setIsSet (ax_mp ir_setIsSet ir_pairIsSet)))
		(define fgt-sss (list 'ax_mp fgt-ss '(ax_mp ir_setIsSet ir_pairIsSet)))
		(theorem F fgt_aRetSet () #"ws_isSet fe_aRet"
			'(ax_mp ir_n3IsSet (ax_mp ir_czIsSet ir_pairIsSet)))
		(theorem F fgt_aZfSet () #"ws_isSet fe_aZf"
			'(ax_mp ir_n1IsSet (ax_mp ir_czIsSet ir_pairIsSet)))
		(theorem F fgt_aCpSet () #"ws_isSet fe_aCp"
			'(ax_mp ir_n2IsSet (ax_mp ir_czIsSet ir_pairIsSet)))
		(theorem F fgt_neRZ () #"~ fe_aRet = fe_aZf"
			(list 'ax_mp (ir_numNe 3 1)
				'(ax_mp ir_n1IsSet (ax_mp ir_czIsSet (ax_mp ir_n3IsSet (ax_mp ir_czIsSet ir_pairNe2))))))
		(theorem F fgt_neRC () #"~ fe_aRet = fe_aCp"
			(list 'ax_mp (ir_numNe 3 2)
				'(ax_mp ir_n2IsSet (ax_mp ir_czIsSet (ax_mp ir_n3IsSet (ax_mp ir_czIsSet ir_pairNe2))))))
		(theorem F fgt_neZC () #"~ fe_aZf = fe_aCp"
			(list 'ax_mp (ir_numNe 1 2)
				'(ax_mp ir_n2IsSet (ax_mp ir_czIsSet (ax_mp ir_n1IsSet (ax_mp ir_czIsSet ir_pairNe2))))))
		(theorem F fgt_neTr ((A B C class)) #"A = B -> ~ B = C -> ~ A = C"
			'(exp @ mtd anr @ exp @ mEqTrd (Lsyl Teqcom anll) anr))
		(theorem F fgt_rkAtV ((V V2 R N class)) #"V = V2 -> (fg_rkAt V R N <-> fg_rkAt V2 R N)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (ws-cw '(fg_rkAt V R N) 'V))))
		(theorem F fgt_rkAtR ((V R R2 N class)) #"R = R2 -> (fg_rkAt V R N <-> fg_rkAt V R2 N)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (ws-cw '(fg_rkAt V R N) 'R))))
		(theorem F fgt_rkD ((D D2 N class)) #"D = D2 -> (fg_rk D N <-> fg_rk D2 N)"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (ws-cw '(fg_rk D N) 'D))))
		(theorem F fgt_rkN ((D N N2 class)) #"N = N2 -> (fg_rk D N <-> fg_rk D N2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (ws-cw '(fg_rk D N) 'N))))
		(theorem F fgt_dnCong ((E E2 D class)) #"E = E2 -> (fg_dn E D <-> fg_dn E2 D)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (ws-cw '(fg_dn E D) 'E))))
		(theorem F fgt_dnI ((E D R class)) #"ws_isSet R -> fg_rk E R -> fg_rk D (ms R) -> fg_dn E D"
			(with-dummies (aux1)
				(irt-expn 3
					(list 'fgl_fEx1 (irt-pj 3 1)
						(list 'iand (list 'mpbird '(Lsyl fgt_rkN anr) (list 'Lsyl (irt-pj 3 2) 'anl))
							(list 'mpbird '(Lsyl fgt_rkN (Lsyl Tsuceq anr)) (list 'Lsyl (irt-pj 3 3) 'anl)))))))
		# Intros: the return helper, any other non-helper code, the zero-fill and copy helpers
		(theorem F fgt_rkRet ((SP FP CP U class) (w set))
			#"fe_regs SP FP CP U -> fg_rk (fe_cfg fe_aRet SP FP CP U w) mz"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
				(list 'fgl_fEx2 '(La1i fgt_aRetSet) (list 'sylc 'fgc_regsSet 'Lid fgt-pc)
					'(iand (sylc ir_pairEq (Lsyl Teqcom anlr) (Lsyl Teqcom anr))
						(Lsyl orl (Lsyl orl (Lsyl orl (iand anlr (La1i mEqId)))))))))
		(theorem F fgt_rkCode ((C SP FP CP U class) (w set))
			#"ws_isSet C -> fe_regs SP FP CP U -> ~ C = fe_aRet -> ~ C = fe_aZf -> ~ C = fe_aCp -> fg_rk (fe_cfg C SP FP CP U w) (ms mz)"
			(mm1-proof
				(let* ((g (lambda (i) (list 'Lsyl (irt-pj 5 i) 'anll))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
						(irt-expn 5
							(list 'fgl_fEx2 (irt-pj 5 1) (list 'sylc 'fgc_regsSet (irt-pj 5 2) fgt-pc)
								(list 'iand '(sylc ir_pairEq (Lsyl Teqcom anlr) (Lsyl Teqcom anr)) (list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl 'orr (list 'iand (list 'iand (list 'iand (list 'sylc 'fgt_neTr 'anlr (g 3)) (list 'sylc 'fgt_neTr 'anlr (g 4))) (list 'sylc 'fgt_neTr 'anlr (g 5))) '(La1i mEqId))))))))))))
		(theorem F fgt_rkSub ((M B D C SP FP CP U class) (w set))
			#"fg_hyp M B D -> C e. fe_sub M -> fe_regs SP FP CP U -> fg_rk (fe_cfg C SP FP CP U w) (ms mz)"
			(mm1-proof
				(let*
					((out
							(lambda (i)
								(list 'mtd (list 'Lsyl (irt-pj 4 i) (list 'Lsyl 'fg_helperOut (irt-pj 3 1))) (list 'exp (list 'mpbid '(Lsyl fek_elEq anr) (list 'anwl (irt-pj 3 2))))))))
					(refine
						(irt-expn 3
							(irt-app 'fgt_rkCode
								(list 'Lsyl 'anl (list 'sylc 'fg_blkSub (irt-pj 3 1) (irt-pj 3 2)))
								(irt-pj 3 3) (out 4) (out 2) (out 3)))))))
		(theorem F fgt_rkZf ((P N SP FP CP U K class) (w set))
			#"ws_isSet P -> ws_isSet N -> fe_regs SP FP CP U -> ws_isSet K -> fg_rk (fe_cfgZ fe_aZf P N SP FP CP U K w) (ms (ms N))"
			(mm1-proof
				(let*
					((hQ (list 'sylc 'fgc_regsSet (irt-pj 4 3) (list 'sylc 'ir_pairIsSet (irt-pj 4 4) fgt-pc))))
					(let*
						((hR
								(list 'sylc 'ir_pairIsSet (irt-pj 4 1) (list 'sylc 'ir_pairIsSet (irt-pj 4 2) hQ)))
							(body
								'(iand (mEqTrd (Lsyl anr (Lsyl anll anl)) (sylc ir_pairEq (Lsyl Teqcom (Lsyl anlr anl)) (sylc ir_pairEq (Lsyl Teqcom (Lsyl anr anl)) (Lsyl Teqcom anr)))) (Tsuceqd (Tsuceqd (Lsyl Teqcom (Lsyl anr anl)))))))
						(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
							(irt-expn 4
								(list 'fgl_fEx2 '(La1i fgt_aZfSet) hR (list 'iand '(sylc ir_pairEq (Lsyl Teqcom anlr) (Lsyl Teqcom anr)) (list 'Lsyl 'orl (list 'Lsyl 'orr (list 'iand 'anlr (list 'fgl_fEx2 (list 'Lsyl (irt-pj 4 1) 'anll) (list 'Lsyl (irt-pj 4 2) 'anll) (list 'fgl_fEx1 (list 'Lsyl hQ '(Lsyl anll anll)) body)))))))))))))
		(theorem F fgt_rkCp ((S T N SP FP CP U K class) (w set))
			#"ws_isSet S -> ws_isSet T -> ws_isSet N -> fe_regs SP FP CP U -> ws_isSet K -> fg_rk (fe_cfgC fe_aCp S T N SP FP CP U K w) (ms (ms N))"
			(mm1-proof
				(let*
					((hQ (list 'sylc 'fgc_regsSet (irt-pj 5 4) (list 'sylc 'ir_pairIsSet (irt-pj 5 5) fgt-pc))))
					(let*
						((hR
								(list 'sylc 'ir_pairIsSet (irt-pj 5 1) (list 'sylc 'ir_pairIsSet (irt-pj 5 2) (list 'sylc 'ir_pairIsSet (irt-pj 5 3) hQ))))
							(body
								'(iand (mEqTrd (Lsyl anr (Lsyl anll anll)) (sylc ir_pairEq (Lsyl Teqcom (Lsyl anlr anll)) (sylc ir_pairEq (Lsyl Teqcom (Lsyl anr anll)) (sylc ir_pairEq (Lsyl Teqcom (Lsyl anr anl)) (Lsyl Teqcom anr))))) (Tsuceqd (Tsuceqd (Lsyl Teqcom (Lsyl anr anl)))))))
						(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
							(irt-expn 5
								(list 'fgl_fEx2 '(La1i fgt_aCpSet) hR (list 'iand '(sylc ir_pairEq (Lsyl Teqcom anlr) (Lsyl Teqcom anr)) (list 'Lsyl 'orr (list 'iand 'anlr (list 'fgl_fEx2 (list 'Lsyl (irt-pj 5 1) 'anll) (list 'Lsyl (irt-pj 5 2) 'anll) (list 'fgl_fEx2 (list 'Lsyl (irt-pj 5 3) '(Lsyl anll anll)) (list 'Lsyl hQ '(Lsyl anll anll)) body))))))))))))
		# Uniqueness: a configuration has at most one rank
		(theorem F fgt_rkPin ((x y set) (D N class)) #"D = ir_pair x y -> fg_rk D N -> fg_rkAt x y N"
			(mm1-proof
				(let* ((inj '(Lsyl ir_pairInj (mEqTrd (Lsyl Teqcom (Lsyl anl anr)) (Lsyl anl anl)))))
					(refine
						(list 'exp
							(list 'Lmpd 'anr
								(list '!! 'sem_eexd 'aux1 (list '!! 'sem_eexd 'aux2 (list 'exp (list 'mpbid (list 'bitrd (list 'Lsyl 'fgt_rkAtV (list 'Lsyl '(bi2i mSetEq) (list 'Lsyl 'anl inj))) (list 'Lsyl 'fgt_rkAtR (list 'Lsyl '(bi2i mSetEq) (list 'Lsyl 'anr inj)))) '(Lsyl anr anr)))))))))))
		(theorem F fgt_fR ((V R N N2 class)) #"V = fe_aRet -> N = mz -> fg_rkAt V R N2 -> N = N2"
			(with-dummies (aux1 aux2 aux3 aux4)
				`(exp @ exp @ Lmpd ,(irt-pj 3 3) @ eord
					(eord
						(eord (exp @ mEqTrd (Lsyl ,(irt-pj 3 2) anl) (Lsyl Teqcom (Lsyl anr anr)))
							(exp @ sylc absurd (Lsyl an3l anr) (Lsyl ,(irt-pj 3 1) anl)))
						(exp @ sylc absurd (La1i fgt_neRZ)
							(sylc Teqtr3 (Lsyl ,(irt-pj 3 1) anl) (Lsyl anl anr))))
					(exp @ sylc absurd (La1i fgt_neRC) (sylc Teqtr3 (Lsyl ,(irt-pj 3 1) anl) (Lsyl anl anr))))))
		(theorem F fgt_fC ((V R N N2 class))
			#"~ V = fe_aRet -> ~ V = fe_aZf -> ~ V = fe_aCp -> N = ms mz -> fg_rkAt V R N2 -> N = N2"
			(with-dummies (aux1 aux2 aux3 aux4)
				`(exp @ exp @ exp @ exp @ Lmpd ,(irt-pj 5 5) @ eord
					(eord
						(eord (exp @ sylc absurd (Lsyl ,(irt-pj 5 1) anl) (Lsyl anl anr))
							(exp @ mEqTrd (Lsyl ,(irt-pj 5 4) anl) (Lsyl Teqcom (Lsyl anr anr))))
						(exp @ sylc absurd (Lsyl ,(irt-pj 5 2) anl) (Lsyl anl anr)))
					(exp @ sylc absurd (Lsyl ,(irt-pj 5 3) anl) (Lsyl anl anr)))))
		(theorem F fgt_fZ ((V R N N2 class) (a n q set))
			#"V = fe_aZf -> R = ir_pair a (ir_pair n q) -> N = ms (ms n) -> fg_rkAt V R N2 -> N = N2"
			(mm1-proof
				(let*
					((nn
							(list 'Lsyl '(bi2i mSetEq)
								(list 'Lsyl 'anl (list 'Lsyl 'ir_pairInj (list 'Lsyl 'anr (list 'Lsyl (list 'ax_mp fgt-ss (list 'ax_mp 'ir_setIsSet (list 'ax_mp fgt-ss '(ax_mp ir_setIsSet ir_pairInjC)))) (list 'mEqTrd (list 'Lsyl 'Teqcom (list 'Lsyl (irt-pj 4 2) 'anl)) '(Lsyl anl anr)))))))))
					(with-dummies (aux1 aux2 aux3 aux4)
						`(exp
							(exp
								(exp (Lmpd ,(irt-pj 4 4) (eord (eord (eord (exp (sylc absurd (La1i fgt_neRZ) (sylc Teqtr3 (Lsyl anl anr) (Lsyl ,(irt-pj 4 1) anl)))) (exp (sylc absurd (Lsyl anllr anr) (Lsyl ,(irt-pj 4 1) anl)))) (exp (Lmpd (Lsyl anr anr) (Lsyl (sem_eexd (sem_eexd (sem_eexd (exp (mEqTrd (Lsyl ,(irt-pj 4 3) anl) (mEqTrd (Tsuceqd (Tsuceqd ,nn)) (Lsyl Teqcom (Lsyl anr anr)))))))) anl)))) (exp (sylc absurd (La1i fgt_neZC) (sylc Teqtr3 (Lsyl ,(irt-pj 4 1) anl) (Lsyl anl anr)))))))))))))
		(theorem F fgt_fP ((V R N N2 class) (a b n q set))
			#"V = fe_aCp -> R = ir_pair a (ir_pair b (ir_pair n q)) -> N = ms (ms n) -> fg_rkAt V R N2 -> N = N2"
			(mm1-proof
				(let*
					((ijc
							(lambda (s)
								(list 'ax_mp s (list 'ax_mp 'ir_setIsSet (list 'ax_mp s '(ax_mp ir_setIsSet ir_pairInjC)))))))
					(let*
						((nn
								(list 'Lsyl '(bi2i mSetEq) (list 'Lsyl 'anl (list 'Lsyl 'ir_pairInj (list 'Lsyl 'anr (list 'Lsyl (ijc fgt-ss) (list 'Lsyl 'anr (list 'Lsyl (ijc fgt-sss) (list 'mEqTrd (list 'Lsyl 'Teqcom (list 'Lsyl (irt-pj 4 2) 'anl)) '(Lsyl anl anr)))))))))))
						(refine
							`(exp
								(exp (exp (Lmpd ,(irt-pj 4 4) (eord (eord (eord (exp (sylc absurd (La1i fgt_neRC) (sylc Teqtr3 (Lsyl anl anr) (Lsyl ,(irt-pj 4 1) anl)))) (exp (sylc absurd (Lsyl anlr anr) (Lsyl ,(irt-pj 4 1) anl)))) (exp (sylc absurd (La1i fgt_neZC) (sylc Teqtr3 (Lsyl anl anr) (Lsyl ,(irt-pj 4 1) anl))))) (exp (Lmpd (Lsyl anr anr) (Lsyl (!! sem_eexd aux1 (!! sem_eexd aux2 (!! sem_eexd aux3 (!! sem_eexd aux4 (exp (mEqTrd (Lsyl ,(irt-pj 4 3) anl) (mEqTrd (Tsuceqd (Tsuceqd ,nn)) (Lsyl Teqcom (Lsyl anr anr))))))))) anl)))))))))))))
		(theorem F fgt_rkAtFun ((V R N N2 class)) #"fg_rkAt V R N -> fg_rkAt V R N2 -> N = N2"
			`(exp @ Lmpd anl @ eord
				(eord
					(eord (exp ,(irt-app 'fgt_fR '(Lsyl anl anr) '(Lsyl anr anr) '(Lsyl anr anl)))
						(exp
							,(irt-app 'fgt_fC '(Lsyl an3l anr) '(Lsyl anllr anr) '(Lsyl anlr anr) '(Lsyl anr anr) '(Lsyl anr anl))))
					(exp @ Lmpd (Lsyl anr anr) @ Lsyl
						(!! sem_eexd aux1 @ !! sem_eexd aux3 @ !! sem_eexd aux4 @ exp
							,(irt-app 'fgt_fZ '(Lsyl anr anl) '(Lsyl anl anr) '(Lsyl anr anr) '(Lsyl anr (Lsyl anl anl))))
						(iand anl (Lsyl anl anr))))
				(exp @ Lmpd (Lsyl anr anr) @ Lsyl
					(sem_eexd @ !! sem_eexd aux2 @ sem_eexd @ sem_eexd @ exp
						,(irt-app 'fgt_fP '(Lsyl anr anl) '(Lsyl anl anr) '(Lsyl anr anr)
							'(Lsyl anr (Lsyl anl anl)))) (iand anl (Lsyl anl anr)))))
		(theorem F fgt_rkFun ((D N N2 class)) #"fg_rk D N -> fg_rk D N2 -> N = N2"
			'(exp @ Lmpd anl @ !! sem_eexd aux1 @ !! sem_eexd aux2 @ exp @ sylc fgt_rkAtFun (Lsyl anr anr)
				(sylc fgt_rkPin (Lsyl anl anr) (Lsyl anr anl))))
		# Every tracked configuration has a natural rank: 1 at an instruction block, 0 at the return helper, `n + 2` at a
		# helper with `n` cells pending
		(theorem F fgt_rkRel ((M B D S C class)) #"fg_hyp M B D -> fg_rel M B D S C -> fg_rk C (ms mz)"
			(mm1-proof
				(let*
					((rk
							(lambda (body hyp sub)
								(list 'mpbird (list 'Lsyl 'fgt_rkD (list 'Lsyl (irt-pj 5 2) body)) (irt-app 'fgt_rkSub hyp sub (list 'Lsyl (irt-pj 5 4) body))))))
					(refine
						`(exp
							(Lmpd anr
								(!! sem_eexd aux1 (!! sem_eexd aux2 (!! sem_eexd aux3 (!! sem_eexd aux4 (!! sem_eexd aux5 (!! sem_eexd aux6 (!! sem_eexd aux7 (!! sem_eexd aux8 (!! sem_eexd aux9 (!! sem_eexd aux10 (!! sem_eexd aux18 (exp (Lmpd (Lsyl ,(irt-pj 5 5) anr) (eord (exp ,(rk '(Lsyl anr anl) '(Lsyl anl (Lsyl anl anl)) `(Lmpd (Lsyl ,(irt-pj 8 7) anr) (eord (exp (mpbird (Lsyl fek_elEq (Lsyl anl anr)) (La1i fg_subInvoke))) (exp (mpbird (Lsyl fek_elEq (Lsyl anl anr)) (La1i fg_subEnd))))))) (exp (Lmpd (Lsyl anr anr) (!! sem_eexd aux11 (!! sem_eexd aux12 (!! sem_eexd aux13 (!! sem_eexd aux14 (!! sem_eexd aux15 (!! sem_eexd aux16 (!! sem_eexd aux17 (exp ,(rk '(Lsyl anr (Lsyl anl anl)) '(Lsyl anl (Lsyl anl (Lsyl anl anl))) (list 'Lsyl (irt-pj 8 8) 'anr))))))))))))))))))))))))))))))))
		(theorem F fgt_rkAr ((M B D S C class)) #"fg_ar M B D S C -> fg_rk C mz"
			`(!! eex aux1 @ !! eex aux2 @ !! eex aux3 @ !! eex aux4 @ !! eex aux5 @ !! eex aux6 @ !! eex aux7 @ !! eex aux8 @ !! eex aux9 @ !! eex aux12 @ !! eex aux10 @ !! eex aux11 @ mpbird
				(Lsyl fgt_rkD ,(irt-pj 11 2)) (Lsyl fgt_rkRet ,(irt-pj 11 4))))
		(theorem F fgt_rkZfIn ((bound r set) (M B D S C class))
			#"fg_zf M B D S C -> E. r (pNat r /\ fg_rk C r)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
				`(Lsyl
					(eex @ eex @ eex @ eex @ eex @ eex @ eex @ eex @ fgl_fEx1
						(Lsyl ws_natSet @ Lsyl pSuccNat @ Lsyl pSuccNat @ Lsyl anl ,(irt-pj 7 5)) @ iand
						(mpbird (Lsyl bNatCong anr)
							(Lsyl pSuccNat @ Lsyl pSuccNat @ Lsyl anl @ Lsyl ,(irt-pj 7 5) anl))
						(mpbird (Lsyl fgt_rkN anr) @ mpbird (Lsyl fgt_rkD (Lsyl ,(irt-pj 7 1) anl))
							,(irt-app 'fgt_rkZf '(La1i ws_setSet) '(La1i ws_setSet)
								(list 'Lsyl (irt-pj 7 3) 'anl) '(La1i ws_setSet)))) anr)))
		(theorem F fgt_rkCpyIn ((bound r set) (M B D S C class))
			#"fg_cpy M B D S C -> E. r (pNat r /\ fg_rk C r)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
				`(Lsyl
					(eex @ eex @ eex @ eex @ eex @ eex @ eex @ eex @ eex @ fgl_fEx1
						(Lsyl ws_natSet @ Lsyl pSuccNat @ Lsyl pSuccNat @ Lsyl anl ,(irt-pj 9 6)) @ iand
						(mpbird (Lsyl bNatCong anr)
							(Lsyl pSuccNat @ Lsyl pSuccNat @ Lsyl anl @ Lsyl ,(irt-pj 9 6) anl))
						(mpbird (Lsyl fgt_rkN anr) @ mpbird (Lsyl fgt_rkD (Lsyl ,(irt-pj 9 1) anl))
							,(irt-app 'fgt_rkCp '(La1i ws_setSet) '(La1i ws_setSet) '(La1i ws_setSet)
								(list 'Lsyl (irt-pj 9 3) 'anl) '(La1i ws_setSet)))) anr)))
		(theorem F fgt_rkIn ((bound r set) (M B D S C class))
			#"fg_hyp M B D -> fg_in M B D S C -> E. r (pNat r /\ fg_rk C r)"
			'(exp @ Lmpd anr @ eord
				(eord
					(eord
						(exp @ fgl_fEx1 (La1i (ws_natSet (pSuccNat pZeroNat))) @ iand
							(mpbird (Lsyl bNatCong anr) (La1i (pSuccNat pZeroNat)))
							(mpbird (Lsyl fgt_rkN anr) (sylc fgt_rkRel (Lsyl anl (Lsyl anl anl)) (Lsyl anr anl))))
						(exp @ Lsyl fgt_rkZfIn anr)) (exp @ Lsyl fgt_rkCpyIn anr))
				(exp @ fgl_fEx1 (La1i (ws_natSet pZeroNat)) @ iand
					(mpbird (Lsyl bNatCong anr) (La1i pZeroNat))
					(mpbird (Lsyl fgt_rkN anr) (Lsyl fgt_rkAr (Lsyl anr anl))))))
		# The same-state jumps: an instruction block to the return helper, a finished helper to its continuation, a helper
		# with one cell less pending
		(theorem F fgt_dnRet ((M B D C SP FP CP U class) (w d set))
			#"fg_hyp M B D -> C e. fe_sub M -> d = fe_cfg C SP FP CP U w -> fe_regs SP FP CP U -> fg_dn (fe_cfg fe_aRet SP FP CP U w) d"
			`(exp @ exp @ exp @ Lmpd
				(mpbird (Lsyl fgt_rkD ,(irt-pj 4 3))
					,(irt-app 'fgt_rkSub (irt-pj 4 1) (irt-pj 4 2) (irt-pj 4 4))) @ Lmpd
				(Lsyl fgt_rkRet ,(irt-pj 4 4)) @ La1i (ax_mp (ws_natSet pZeroNat) fgt_dnI)))
		(theorem F fgt_dnZf0 ((M B D S C P N SP FP CP U K class) (w d set))
			#"fg_hyp M B D -> fg_rel M B D S C -> d = fe_cfgZ fe_aZf P N SP FP CP U K w -> ws_isSet P -> ws_isSet N -> N = mz -> fe_regs SP FP CP U -> ws_isSet K -> fg_dn C d"
			`(exp @ exp @ exp @ exp @ exp @ exp @ exp @ Lmpd
				(mpbird (Lsyl fgt_rkD ,(irt-pj 8 3)) @ mpbird
					(Lsyl fgt_rkN @ Tsuceqd @ Tsuceqd @ Lsyl Teqcom ,(irt-pj 8 6))
					,(irt-app 'fgt_rkZf (irt-pj 8 4) (irt-pj 8 5) (irt-pj 8 7) (irt-pj 8 8))) @ Lmpd
				(sylc fgt_rkRel ,(irt-pj 8 1) ,(irt-pj 8 2)) @ La1i
				(ax_mp (ws_natSet (pSuccNat pZeroNat)) fgt_dnI)))
		(theorem F fgt_dnCp0 ((M B D S C P T N SP FP CP U K class) (w d set))
			#"fg_hyp M B D -> fg_rel M B D S C -> d = fe_cfgC fe_aCp P T N SP FP CP U K w -> ws_isSet P -> ws_isSet T -> ws_isSet N -> N = mz -> fe_regs SP FP CP U -> ws_isSet K -> fg_dn C d"
			`(exp @ exp @ exp @ exp @ exp @ exp @ exp @ exp @ Lmpd
				(mpbird (Lsyl fgt_rkD ,(irt-pj 9 3)) @ mpbird
					(Lsyl fgt_rkN @ Tsuceqd @ Tsuceqd @ Lsyl Teqcom ,(irt-pj 9 7))
					,(irt-app 'fgt_rkCp (irt-pj 9 4) (irt-pj 9 5) (irt-pj 9 6) (irt-pj 9 8) (irt-pj 9 9)))
				@ Lmpd (sylc fgt_rkRel ,(irt-pj 9 1) ,(irt-pj 9 2)) @ La1i
				(ax_mp (ws_natSet (pSuccNat pZeroNat)) fgt_dnI)))
		(theorem F fgt_dnZf1 ((P N SP FP CP U K P1 K1 class) (w e d set))
			#"d = fe_cfgZ fe_aZf P N SP FP CP U K w -> ws_isSet P -> ws_isSet N -> fe_regs SP FP CP U -> ws_isSet K -> ws_isSet P1 -> pNat K1 -> N = ms K1 -> fg_dn (fe_cfgZ fe_aZf P1 K1 SP FP CP U K e) d"
			`(exp @ exp @ exp @ exp @ exp @ exp @ exp @ Lmpd
				(mpbird (Lsyl fgt_rkD ,(irt-pj 8 1)) @ mpbird
					(Lsyl fgt_rkN @ Tsuceqd @ Tsuceqd @ Lsyl Teqcom ,(irt-pj 8 8))
					,(irt-app 'fgt_rkZf (irt-pj 8 2) (irt-pj 8 3) (irt-pj 8 4) (irt-pj 8 5))) @ Lmpd
				,(irt-app 'fgt_rkZf (irt-pj 8 6) (list 'Lsyl 'ws_natSet (irt-pj 8 7)) (irt-pj 8 4)
					(irt-pj 8 5)) @ Lsyl fgt_dnI
				(Lsyl ws_natSet @ Lsyl pSuccNat @ Lsyl pSuccNat ,(irt-pj 8 7))))
		(theorem F fgt_dnCp1 ((S T N SP FP CP U K S1 T1 K1 class) (w e d set))
			#"d = fe_cfgC fe_aCp S T N SP FP CP U K w -> ws_isSet S -> ws_isSet T -> ws_isSet N -> fe_regs SP FP CP U -> ws_isSet K -> ws_isSet S1 -> ws_isSet T1 -> pNat K1 -> N = ms K1 -> fg_dn (fe_cfgC fe_aCp S1 T1 K1 SP FP CP U K e) d"
			`(exp @ exp @ exp @ exp @ exp @ exp @ exp @ exp @ exp @ Lmpd
				(mpbird (Lsyl fgt_rkD ,(irt-pj 10 1)) @ mpbird
					(Lsyl fgt_rkN @ Tsuceqd @ Tsuceqd @ Lsyl Teqcom ,(irt-pj 10 10))
					,(irt-app 'fgt_rkCp (irt-pj 10 2) (irt-pj 10 3) (irt-pj 10 4) (irt-pj 10 5)
						(irt-pj 10 6))) @ Lmpd
				,(irt-app 'fgt_rkCp (irt-pj 10 7) (irt-pj 10 8) (list 'Lsyl 'ws_natSet (irt-pj 10 9))
					(irt-pj 10 5) (irt-pj 10 6)) @ Lsyl fgt_dnI
				(Lsyl ws_natSet @ Lsyl pSuccNat @ Lsyl pSuccNat ,(irt-pj 10 9))))))
