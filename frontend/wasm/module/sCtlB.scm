# Transpiled once from R3.1.3/fg/sCtlB.mm1 at 53d8059; this is the source
(define-library (frontend wasm module sCtlB)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (frontend wasm module sCtlA) F) frontend/wasm/module/sCtlA:)
		(only (model wasm core cong) ws-cc ws-cw)
		(only (frontend wasm instr valid) fev-nat)
		(only (frontend wasm module sCtlA) fgc-HC fgc-aw fgc-b4 fgc-base fgc-cat fgc-in8 fgc-root fgc-wrap)
		(only (model yair irData) ir_numNe)
		(only (model yair irTyping) irt-app irt-expn irt-iands irt-iexs irt-pj irt-up)
		(only (model yair sumDen) nth))
	(export F fgc-tab fgc-cellp fgc-wld fgc-set fgc-ex5 fgc-wld8 fgc-blk-pre fgc-ne-tab fgc-u fgc-agr fgc-cellk fgc-cell fgc-sub fgc-bhs fgc-blkw fgc-ne)
	(begin
		(define F (unit "frontend/wasm/module/sCtlB"))
		(import-unit F frontend/wasm/module/sCtlA:F)
		# Typed values of the label record tables
		(theorem F fgc_wvK ((P X class)) #"ws_w64 X -> fe_wv P fe_hK X"
			'(Lsyl orl @ iand (La1i (ax_mp mEqId @ Lsyl orl @ Lsyl orl @ Lsyl orl @ Lsyl orl orr)) Lid))
		(theorem F fgc_wvN ((P X class)) #"ws_w64 X -> fe_wv P fe_hN X"
			'(Lsyl orl @ iand (La1i (ax_mp mEqId @ Lsyl orl @ Lsyl orl @ Lsyl orl orr)) Lid))
		(theorem F fgc_wvB ((P X class)) #"ws_w64 X -> fe_wv P fe_hB X"
			'(Lsyl orl @ iand (La1i (ax_mp mEqId @ Lsyl orl @ Lsyl orl orr)) Lid))
		(theorem F fgc_wvC1 ((P X class)) #"fe_has P X fe_S0 -> fe_wv P fe_hC1 X"
			'(Lsyl orr @ iand (La1i (ax_mp mEqId orl)) Lid))
		(theorem F fgc_wvC2 ((P X class)) #"fe_has P X fe_S0 -> fe_wv P fe_hC2 X"
			'(Lsyl orr @ iand (La1i (ax_mp mEqId orr)) Lid))
		# Updates of a typed cell exist (as R3.1.1 `fes_upEx`)
		(theorem F fgc_ltCongL ((A B C class)) #"A = B -> (paLT A C <-> paLT B C)"
			(mm1-proof (mm1-with-dummies (aux1) (ws-cw '(paLT A C) 'A))))
		(theorem F fgc_upI ((bound h i x set) (w d set) (H I X class))
			#"h = H /\ i = I /\ x = X /\ table_update w h i x d -> fe_up w H I X d"
			'(Lsyl iex @ Lsyl iex iex))
		(theorem F fgc_upCell ((bound d x set) (P class) (w h i a t n set))
			#"E. x (table_cell w h i x /\ ir_val word_V P t x) -> E. d table_update w h n a d"
			'(eex @ Lsyl (!! eex aux1 @ Lsyl table_updateExists anl) anl))
		(theorem F fgc_upCore ((bound d h t i x n a set) (P H E I X class) (w set))
			#"(h = H /\ t = E /\ A. i (wW word_V c64 i -> E. x (table_cell w h i x /\ ir_val word_V P t x))) /\ (finiteNat n /\ n = I) /\ paLT I word_mod64 /\ a = X -> E. d fe_up w H I X d"
			'(Lmpd
				(Lmpd
					(mpbird (La1i word_W64) @ iand (Lsyl anl anllr) @ mpbird
						(Lsyl fgc_ltCongL @ Lsyl anr anllr) @ Lsyl anr anl) @ Lsyl
					(get @ exp @ exp @ Lsyl fgc_upCell @ Lmpd (mpbird (Lsyl wWCong anll) anr)
						(Lsyl anr anl)) @ Lsyl anr an3l) @ eximd @ exp @ Lsyl fgc_upI @ iand
				(iand (iand (Lsyl anll @ Lsyl an3l anl) (Lsyl anr @ Lsyl anllr anl)) (Lsyl anr anl)) anr))
		(theorem F fgc_upEx ((bound d set) (P H E I X class) (w set))
			#"fe_cells word_V P H E w -> ws_w64 I -> ws_isSet X -> E. d fe_up w H I X d"
			'(eex @ eex @ impd @ sem_eexd @ exp @ exp @ sem_eexd @ exp (!! fgc_upCore _ aux1 aux2 aux3 aux4 aux5 aux6)))
		# The five writes of a label record: they exist and keep the instance world
		(define (fgc-tab k) (nth (- k 1) '(fgc_wvK fgc_wvN fgc_wvB fgc_wvC1 fgc_wvC2)))
		(define (fgc-cellp k) (irt-pj 9 (nth (- k 1) '(2 3 4 7 8))))
		# World `d_k` in the context `ctx_k` (`ctx_0` the 9 hypotheses, `ctx_k = ctx_(k-1) /\ up_k`)
		(define (fgc-wld k)
			(if (= k 0) (irt-pj 9 1)
				(irt-app 'fg_worldUp (list 'Lsyl (fgc-wld (- k 1)) 'anl) 'anr (irt-up k (irt-pj 9 2))
					(list 'Lsyl (fgc-tab k) (irt-up k (irt-pj 9 (+ 2 k)))))))
		(define (fgc-set k)
			(irt-up (- k 1) (if (< k 4) (list 'Lsyl 'fgc_w64Set (irt-pj 9 (+ 2 k))) (irt-pj 9 (+ 4 k)))))
		(define (fgc-ex5 k)
			(if (= k 6) (irt-iands (irt-up 4 'anr) (irt-up 3 'anr) (irt-up 2 'anr) (irt-up 1 'anr) 'anr)
				(list 'Lmpd
					(irt-app 'fgc_upEx (list 'Lsyl (fgc-cellp k) (list 'Lsyl 'anl (fgc-wld (- k 1))))
						(irt-up (- k 1) (irt-pj 9 2)) (fgc-set k)) (list 'eximd (list 'exp (fgc-ex5 (+ k 1)))))))
		(theorem F fgc_ex5 ((bound d1 d2 d3 d4 d5 set) (M B J X1 X2 X3 X4 X5 class) (w set))
			#"fe_world word_V (fe_prog M) B w -> ws_w64 J -> ws_w64 X1 -> ws_w64 X2 -> ws_w64 X3 -> fe_has (fe_prog M) X4 fe_S0 -> fe_has (fe_prog M) X5 fe_S0 -> ws_isSet X4 -> ws_isSet X5 -> E. d1 E. d2 E. d3 E. d4 E. d5 (fe_up w fe_hK J X1 d1 /\ fe_up d1 fe_hN J X2 d2 /\ fe_up d2 fe_hB J X3 d3 /\ fe_up d3 fe_hC1 J X4 d4 /\ fe_up d4 fe_hC2 J X5 d5)"
			(irt-expn 9 (fgc-ex5 1)))
		(define (fgc-wld8 k)
			(if (= k 0) (irt-pj 8 1)
				(irt-app 'fg_worldUp (fgc-wld8 (- k 1)) (list 'Lsyl (irt-pj 5 k) (irt-pj 8 8)) (irt-pj 8 2)
					(list 'Lsyl (fgc-tab k) (irt-pj 8 (+ 2 k))))))
		(theorem F fgc_wUp5 ((M B J X1 X2 X3 X4 X5 class) (w d1 d2 d3 d4 d5 set))
			#"fe_world word_V (fe_prog M) B w -> ws_w64 J -> ws_w64 X1 -> ws_w64 X2 -> ws_w64 X3 -> fe_has (fe_prog M) X4 fe_S0 -> fe_has (fe_prog M) X5 fe_S0 -> (fe_up w fe_hK J X1 d1 /\ fe_up d1 fe_hN J X2 d2 /\ fe_up d2 fe_hB J X3 d3 /\ fe_up d3 fe_hC1 J X4 d4 /\ fe_up d4 fe_hC2 J X5 d5) -> fe_world word_V (fe_prog M) B d5"
			(irt-expn 8 (fgc-wld8 5)))
		(theorem F fgc_hrUp5 ((M Mem H1 H2 H3 H4 H5 J X1 X2 X3 X4 X5 class) (w d1 d2 d3 d4 d5 set))
			#"fg_hr M Mem w -> (fe_up w H1 J X1 d1 /\ fe_up d1 H2 J X2 d2 /\ fe_up d2 H3 J X3 d3 /\ fe_up d3 H4 J X4 d4 /\ fe_up d4 H5 J X5 d5) -> fg_hr M Mem d5"
			`(exp @ sylc fg_hrUp (Lsyl ,(irt-pj 5 5) anr) @ sylc fg_hrUp (Lsyl ,(irt-pj 5 4) anr) @ sylc
				fg_hrUp (Lsyl ,(irt-pj 5 3) anr) @ sylc fg_hrUp (Lsyl ,(irt-pj 5 2) anr) @ sylc fg_hrUp
				(Lsyl ,(irt-pj 5 1) anr) anl))
		# Generic obligation of a block run that writes a label record and jumps to one configuration
		(theorem F fgc_okUp5
			((bound o d1 d2 d3 d4 d5 set) (G wff) (M B D S J X1 X2 X3 X4 X5 class) (F (class d5)) (d w set)
				(hh #"G -> yHas (ir_dom (fe_prog M)) d")
				(hr
					#"G -> (yRun (ir_den word_V (fe_prog M)) d o <-> E. d1 E. d2 E. d3 E. d4 E. d5 (fe_up w fe_hK J X1 d1 /\ fe_up d1 fe_hN J X2 d2 /\ fe_up d2 fe_hB J X3 d3 /\ fe_up d3 fe_hC1 J X4 d4 /\ fe_up d4 fe_hC2 J X5 d5 /\ fe_go o F))")
				(hw #"G -> fe_world word_V (fe_prog M) B w") (hj #"G -> ws_w64 J") (h1 #"G -> ws_w64 X1")
				(h2 #"G -> ws_w64 X2") (h3 #"G -> ws_w64 X3") (h4 #"G -> fe_has (fe_prog M) X4 fe_S0")
				(h5 #"G -> fe_has (fe_prog M) X5 fe_S0") (s4 #"G -> ws_isSet X4") (s5 #"G -> ws_isSet X5")
				(hf #"G -> ws_isSet F")
				(hS
					#"G /\ (fe_up w fe_hK J X1 d1 /\ fe_up d1 fe_hN J X2 d2 /\ fe_up d2 fe_hB J X3 d3 /\ fe_up d3 fe_hC1 J X4 d4 /\ fe_up d4 fe_hC2 J X5 d5) -> fg_in M B D (ws_next M B S) F"))
			#"G -> fg_ok M B D S d"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind (mm1-have 'hm '(iald (bitrd (La1i (ax_mp fe_validProg fe_machRun)) hr)))
							mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (mm1-have 'hex (irt-app 'fgc_ex5 'hw 'hj 'h1 'h2 'h3 'h4 'h5 's4 's5)) mm1-refine-value)
								(lambda (%_) (tac-bind (with-dummies (aux1 aux2 aux3 aux4) `(iand (sem_orN (sem_orN (Lsyl notnot1 hh) (nexd (sylibr notan2 (syld (bi1d (Lsyl eal hm)) (La1i (eex (eex (eex (eex (eex (Lsyl fek_goNotU anr))))))))))) (Lsyl notnot1 (Lmpd hex (sem_eexd (sem_eexd (sem_eexd (sem_eexd (sem_eexd (exp (Lmpd (Lsyl fgc_goEx (anwl hf)) (eximd (exp (mpbird (Lsyl eal (Lsyl hm anll)) ,(irt-iexs 5 '(iand (Lsyl anr anl) anr))))))))))))))) (iald (syld (bi1d (Lsyl eal hm)) (sem_eexd (sem_eexd (sem_eexd (sem_eexd (sem_eexd (exp (Lsyl (Lsyl orl orl) (Lmpd (Lsyl anr anr) (fgc_goJ (exp (Lsyl orr (mpbird (Lsyl fgc_inCong anr) (Lsyl hS (iand anll (Lsyl anl (Lsyl anr anl)))))))))))))))))))) mm1-refine-value))))))))
		# Congruences and small facts for the label push
		(theorem F fgc_keep ((w d set) (H I X G J Y class))
			#"fe_up w H I X d -> ~ G = H -> fe_cl w G J Y -> fe_cl d G J Y"
			'(exp @ bi2d @ sylc fe_upOtherT anl anr))
		(theorem F fgc_fokCb ((M B D class) (w set) (Fs Fn Fp Cb U class))
			#"fg_fctx M B D w Fs Fn Fp Cb U -> ~ Fs = mz -> ws_le (pAdd Cb D) (pMul (ms D) U)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
				`(exp @ Lmpd (sylc fg_fctxPop anl anr) @ La1i @ eex @ eex @ eex @ eex @ Lsyl ,(irt-pj 8 7) anr)))
		(theorem F fgc_ctG ((F L R D G G2 C A Z P class))
			#"G = G2 -> (fg_ct F L R D G C A Z P <-> fg_ct F L R D G2 C A Z P)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) (ws-cw '(fg_ct F L R D G C A Z P) 'G))))
		(theorem F fgc_ctZ ((F L R D G C A Z Z2 P class))
			#"Z = Z2 -> (fg_ct F L R D G C A Z P <-> fg_ct F L R D G C A Z2 P)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (ws-cw '(fg_ct F L R D G C A Z P) 'Z))))
		(theorem F fgc_leB ((B B2 P T class)) #"B = B2 -> (ws_le (pAdd B P) T <-> ws_le (pAdd B2 P) T)"
			(mm1-proof (ws-cw '(ws_le (pAdd B P) T) 'B)))
		(theorem F fgc_segB ((w set) (A K Bs Bs2 class)) #"Bs = Bs2 -> (fg_seg w A K Bs <-> fg_seg w A K Bs2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (ws-cw '(fg_seg w A K Bs) 'Bs))))
		(theorem F fgc_segK ((w set) (A K K2 Bs class)) #"K = K2 -> (fg_seg w A K Bs <-> fg_seg w A K2 Bs)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) (ws-cw '(fg_seg w A K Bs) 'K))))
		(theorem F fgc_addL ((A B C class)) #"A = B -> pAdd A C = pAdd B C"
			(mm1-proof (ws-cc '(pAdd A C) 'A)))
		(theorem F fgc_w64Cong ((A B class)) #"A = B -> (ws_w64 A <-> ws_w64 B)"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (ws-cw '(ws_w64 A) 'A))))
		(theorem F fgc_le0 ((G wff) (X class) (h #"G -> pNat X")) #"G -> ws_le mz X"
			'(mpbid (sylc ws_leCong (La1i mEqId) (Dadd01 h)) (fgl_leAdd (La1i pZeroNat) h)))
		# `fg_actI` with label types, end type, operand base and peak terms
		(theorem F fgc_actIX ((bound fn cb set) (M B D C K V Ls Fs U Fp Cp A Gl Z Bt P Sp class) (w set))
			#"~ Fs = mz -> fg_fctx M B D w Fs fn Fp cb U -> fg_locs w (fg_lt fn) V Fp -> fg_lctx M D fn (fg_tb fn Fp) (pAdd cb D) w cb (pAdd Fp (ws_len (fg_lt fn))) Ls Gl Z Cp Bt -> fg_ct (ws_funcs M) (fg_lt fn) (ws_results fn) D Gl C A Z P -> ws_le (pAdd Bt P) (fg_tb fn Fp) -> fg_seg w A K Bt -> Sp = pAdd Bt (ws_len K) -> C e. fe_sub M -> ws_isSet A -> ws_isSet Gl -> ws_isSet Z -> ws_isSet Bt -> ws_isSet P -> fg_act M B D w C K V Ls Fs U Sp Fp Cp"
			(mm1-proof
				(let*
					((h (lambda (i) (irt-up 4 (irt-pj 14 i)))) (eg (irt-up 3 'anr)) (ez (irt-up 2 'anr))
						(eb (irt-up 1 'anr)) (ep 'anr) (r '(La1i mEqId)))
					(with-dummies (aux1 aux2 aux3 aux4)
						(irt-expn 14
							(list 'Lmpd (irt-pj 14 11)
								(list 'sem_eexd (list 'exp (list 'Lmpd (irt-up 1 (irt-pj 14 12)) (list 'sem_eexd (list 'exp (list 'Lmpd (irt-up 2 (irt-pj 14 13)) (list 'sem_eexd (list 'exp (list 'Lmpd (irt-up 3 (irt-pj 14 14)) (list 'sem_eexd (list 'exp (irt-app 'fg_actI (h 1) (h 2) (h 3) (list 'mpbird (irt-app 'fgl_fLctxCong r r r r r r eg ez r eb) (h 4)) (list 'mpbird (list 'bitrd (list 'Lsyl 'fgc_ctG eg) (list 'bitrd (list 'Lsyl 'fgc_ctZ ez) (list 'Lsyl 'fgc_ctP ep))) (h 5)) (list 'mpbird (list 'bitrd (list 'Lsyl 'fgc_leB eb) (list 'Lsyl 'fgc_leP ep)) (h 6)) (list 'mpbird (list 'Lsyl 'fgc_segB eb) (h 7)) (list 'mEqTrd (h 8) (list 'Lsyl 'fgc_addL (list 'opsSym eb))) (h 9) (h 10)))))))))))))))))))
		(theorem F fgc_actLs ((M B D C K V Ls Ls2 Fs U Sp Fp Cp class) (w set))
			#"Ls = Ls2 -> (fg_act M B D w C K V Ls Fs U Sp Fp Cp <-> fg_act M B D w C K V Ls2 Fs U Sp Fp Cp)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10) (ws-cw '(fg_act M B D w C K V Ls Fs U Sp Fp Cp) 'Ls))))
		(theorem F fgc_runLs ((C K V L L2 F U Mm class))
			#"L = L2 -> ws_run C K V L F U Mm = ws_run C K V L2 F U Mm"
			(mm1-proof (ws-cc '(ws_run C K V L F U Mm) 'L)))
		# `fgc_relI` with a label list term
		(theorem F fgc_relIL ((bound v fs u m fp cp w set) (M B D S C K Sp Ls class))
			#"ws_isSet C -> ws_isSet K -> ws_isSet Sp -> ws_isSet Ls -> S = ws_run C K v Ls fs u m -> fe_world word_V (fe_prog M) B w /\ fg_hr M m w -> fe_regs Sp fp cp u -> fg_act M B D w C K v Ls fs u Sp fp cp -> fg_rel M B D S (fe_cfg C Sp fp cp u w)"
			(mm1-proof
				(let* ((h (lambda (i) (list 'Lsyl (irt-pj 8 i) 'anl))))
					(with-dummies (aux1)
						(irt-expn 8
							(list 'Lmpd (irt-pj 8 4)
								(list 'sem_eexd (list 'exp (irt-app 'fgc_relI (h 1) (h 2) (h 3) (list 'mEqTrd (h 5) '(Lsyl fgc_runLs (opsSym anr))) (h 6) (h 7) (list 'mpbird '(Lsyl fgc_actLs anr) (h 8)))))))))))
		(theorem F fgc_cfgCp ((C Sp Fp Cp Cp2 U class) (w set))
			#"Cp = Cp2 -> fe_cfg C Sp Fp Cp U w = fe_cfg C Sp Fp Cp2 U w"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (ws-cc '(fe_cfg C Sp Fp Cp U w) 'Cp))))
		(theorem F fgc_regsCp ((A B C C2 D class)) #"C = C2 -> (fe_regs A B C D <-> fe_regs A B C2 D)"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (ws-cw '(fe_regs A B C D) 'C))))
		(theorem F fgc_actCp ((M B D C K V Ls Fs U Sp Fp Cp Cp2 class) (w set))
			#"Cp = Cp2 -> (fg_act M B D w C K V Ls Fs U Sp Fp Cp <-> fg_act M B D w C K V Ls Fs U Sp Fp Cp2)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10) (ws-cw '(fg_act M B D w C K V Ls Fs U Sp Fp Cp) 'Cp))))
		# `fgc_relIL` with a control top term
		(theorem F fgc_relIL2 ((bound v fs u m fp w set) (M B D S C K Sp Ls Cp class))
			#"ws_isSet C -> ws_isSet K -> ws_isSet Sp -> ws_isSet Ls -> ws_isSet Cp -> S = ws_run C K v Ls fs u m -> fe_world word_V (fe_prog M) B w /\ fg_hr M m w -> fe_regs Sp fp Cp u -> fg_act M B D w C K v Ls fs u Sp fp Cp -> fg_rel M B D S (fe_cfg C Sp fp Cp u w)"
			(mm1-proof
				(let* ((h (lambda (i) (list 'Lsyl (irt-pj 9 i) 'anl))))
					(with-dummies (aux1)
						(irt-expn 9
							(list 'Lmpd (irt-pj 9 5)
								(list 'sem_eexd (list 'exp (list 'mpbid '(Lsyl fgc_relCong (Lsyl fgc_cfgCp anr)) (irt-app 'fgc_relIL (h 1) (h 2) (h 3) (h 4) (h 6) (h 7) (list 'mpbird '(Lsyl fgc_regsCp anr) (h 8)) (list 'mpbird '(Lsyl fgc_actCp anr) (h 9))))))))))))
		# `block` / `loop`: push the label record at `cp`, enter the body with no operands
		(define (fgc-blk-pre)
			(mm1-lazy
				(tac-bind (mm1-have 'hn (irt-app 'fgc_num 'hH 'hF 'hfs 'hX))
					(lambda (%_)
						(tac-bind (mm1-have 'pcp (list 'Lsyl (irt-pj 8 1) '(Lsyl anr hn)))
							(lambda (%_)
								(tac-bind (mm1-have 'pbt (list 'Lsyl (irt-pj 8 2) '(Lsyl anr hn))) (lambda (%_) (tac-bind (mm1-have 'hcbcp (list 'Lsyl (irt-pj 8 3) '(Lsyl anr hn))) (lambda (%_) (tac-bind (mm1-have 'hB0bt (list 'Lsyl (irt-pj 8 4) '(Lsyl anr hn))) (lambda (%_) (tac-bind (mm1-have 'hgs (list 'Lsyl (irt-pj 8 5) '(Lsyl anr hn))) (lambda (%_) (tac-bind (mm1-have 'hcpe (list 'Lsyl (irt-pj 8 7) '(Lsyl anr hn))) (lambda (%_) (tac-bind (mm1-have 'pfp (list 'Lsyl (irt-pj 4 2) 'hn)) (lambda (%_) (tac-bind (mm1-have 'pcb (list 'Lsyl (irt-pj 4 3) 'hn)) (lambda (%_) (tac-bind (mm1-have 'hsubc '(mpbid (Lsyl fek_elEq hc) hsub)) (lambda (%_) (tac-bind (mm1-have 'hsr '(Lsyl fg_subRest hsubc)) (lambda (%_) (tac-bind (mm1-have 'hRs (list 'Lsyl (irt-pj 4 3) 'hsr)) (lambda (%_) (tac-bind (mm1-have 'hRsub (list 'Lsyl (irt-pj 4 4) 'hsr)) (lambda (%_) (tac-bind (mm1-have 'hBdsub '(sylc fg_subInner hsubc hO)) (lambda (%_) (tac-bind (mm1-have 'hBds '(Lsyl anl (sylc fg_blkSub hH hBdsub))) (lambda (%_) (tac-bind (mm1-have 'hCs '(Lsyl anl (sylc fg_blkSub hH hsubc))) (lambda (%_) (tac-bind (mm1-have 'ph (list 'Lsyl (irt-pj 4 3) '(Lsyl fg_derPeak hb))) (lambda (%_) (tac-bind (mm1-have 'pq (list 'Lsyl (irt-pj 4 3) '(Lsyl fg_derPeak hq))) (lambda (%_) (tac-bind (mm1-have 'pp '(Lsyl anl (Lsyl fg_ctPeak hct))) (lambda (%_) (tac-bind (mm1-have 'hTs '(Lsyl fg_tysSet htys)) (lambda (%_) (tac-bind (mm1-have 'hZis '(Lsyl fg_tysSet (Lsyl fg_tysSig hsig))) (lambda (%_) (tac-bind (tac-bind (mm1-formula #"G -> pNat (ws_len g)") (lambda (%v23) (mm1-have 'nlg %v23 '(La1i fgl_nLenNat)))) (lambda (%_) (tac-bind (tac-bind (mm1-formula #"G -> pNat (ws_len a)") (lambda (%v24) (mm1-have 'nla %v24 '(La1i fgl_nLenNat)))) (lambda (%_) (tac-bind (mm1-have 'room (list 'Lsyl (irt-pj 5 4) 'hH)) (lambda (%_) (tac-bind (mm1-have 'pD '(Lsyl fgl_nRoomD room)) (lambda (%_) (tac-bind (tac-bind (mm1-formula #"G -> ws_le (ws_len g) D") (lambda (%v25) (mm1-have 'hdep %v25 '(mpbid (sylc ordSucc nlg (Lsyl pSuccNat pD)) (mpbid (Lsyl fgc_ltCongL (sylc fg_lenCons hTs hgs)) (Lsyl fg_derDepth hb)))))) (lambda (%_) (tac-bind (tac-bind (mm1-formula #"G -> pAdd cp (ms mz) = ms cp") (lambda (%v26) (mm1-have 'hcp1 %v26 '(mEqTrd (DaddS2 pcp (La1i pZeroNat)) (Tsuceqd (Dadd02 pcp)))))) (lambda (%_) (tac-bind (tac-bind (mm1-formula #"G -> ws_le (ms cp) (pAdd cb D)") (lambda (%v27) (mm1-have 'hcm %v27 '(mpbird (sylc ws_leCong (mEqTrd (opsSym hcp1) hcpe) (La1i mEqId)) (fgc_leAdd pcb nlg pD hdep))))) (lambda (%_) (tac-bind (mm1-have 'hfnum '(sylc fg_fctxNum hF (Lsyl fgl_nRoomB room))) (lambda (%_) (tac-bind (tac-bind (mm1-formula #"G -> ws_w64 (ms cp)") (lambda (%v28) (mm1-have 'hm1 %v28 (irt-app 'fg_roomCp 'room '(Lsyl pSuccNat pcp) (list 'Lsyl (irt-pj 4 3) 'hfnum) '(fgl_leTr (Lsyl pSuccNat pcp) (sylc pAddNat pcb pD) hcm (sylc fgc_fokCb hF hfs)) (list 'Lsyl (irt-pj 4 4) 'hfnum))))) (lambda (%_) (tac-bind (mm1-have 'wsp (list 'Lsyl (irt-pj 4 1) 'hrg)) (lambda (%_) (tac-bind (mm1-have 'wfp (list 'Lsyl (irt-pj 4 2) 'hrg)) (lambda (%_) (tac-bind (mm1-have 'wcp (list 'Lsyl (irt-pj 4 3) 'hrg)) (lambda (%_) (tac-bind (mm1-have 'wu (list 'Lsyl (irt-pj 4 4) 'hrg)) (lambda (%_) (tac-bind (mm1-have 'psp '(Lsyl anl wsp)) (lambda (%_) (tac-bind (tac-bind (mm1-formula #"G -> fe_regs sp fp (ms cp) u") (lambda (%v29) (mm1-have 'hrg1 %v29 '(iand (iand (iand wsp wfp) hm1) wu)))) (lambda (%_) (tac-bind (tac-bind (mm1-formula #"G -> fe_set (ws_len (ws_fst I)) = ws_len (ws_fst I)") (lambda (%v30) (mm1-have 'hNs %v30 '(La1i (ax_mp (ws_natSet fgl_nLenNat) fg_setId))))) (lambda (%_) (tac-bind (mm1-formula #"G -> ws_w64 (fe_set (ws_len (ws_fst I)))") (lambda (%v31) (mm1-have 'hNw %v31 '(mpbird (Lsyl fgc_w64Cong hNs) (iand (La1i fgl_nLenNat) (fgl_nLeLt (La1i fgl_nLenNat) (La1i (pSuccNat pZeroNat)) (Lsyl fg_sigLen hsig) (La1i (ordTrans (pSuccNat pZeroNat) wasm_oneLt32 wasm_mod32Lt64))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
		(define fgc-ne-tab '(1 2 3 6 7))
		(define (fgc-u k) (list 'Lsyl (irt-pj 5 k) 'hu))
		(define (fgc-agr k)
			(irt-app 'fg_agrUp (fgc-u k) 'pcp '(La1i pZeroNat) 'psp '(La1i pZeroNat) 'pcp
				(list 'La1i (list 'ax_mp (ir_numNe (nth (- k 1) fgc-ne-tab) 0) 'absurd))
				'(Lsyl ax_1 (Lsyl orr (fgl_leId pcp)))))
		(define (fgc-cellk k j acc)
			(if (> j 5) acc
				(fgc-cellk k (+ j 1)
					(irt-app 'fgc_keep (fgc-u j)
						(list 'La1i (ir_numNe (nth (- k 1) fgc-ne-tab) (nth (- j 1) fgc-ne-tab))) acc))))
		(define (fgc-cell k) (fgc-cellk k (+ k 1) (list 'Lsyl 'fgl_sUpGet (fgc-u k))))
		(define (fgc-sub lo hi clo chi nlo nhi nclo nchi l1 l2 l3 l4)
			(irt-app 'fg_agrSub 'hag '(La1i pZeroNat) 'psp '(La1i pZeroNat) 'pcp nlo nhi nclo nchi l1 l2 l3 l4))
		(define fgc-bhs
			'(hH hw hrg hfs hF hL hX hct hle hsg hsp hsub hc hO hkd hkw hnx htys hkp hb hbh hq hqp hsig))
		(theorem F fgc_blkS
			((bound c k v ls fs u m sp fp cp w fn cb g z bt a p h q d1 d2 d3 d4 d5 set)
				(G (wff c k v ls fs u m sp fp cp w fn cb g z bt a p h q d1 d2 d3 d4 d5))
				(M B D S O I R Kd Kw T class) (hH #"G -> fg_hyp M B D")
				(hw #"G -> fe_world word_V (fe_prog M) B w /\ fg_hr M m w") (hrg #"G -> fe_regs sp fp cp u")
				(hfs #"G -> ~ fs = mz") (hF #"G -> fg_fctx M B D w fs fn fp cb u")
				(hL #"G -> fg_locs w (fg_lt fn) v fp")
				(hX
					#"G -> fg_lctx M D fn (fg_tb fn fp) (pAdd cb D) w cb (pAdd fp (ws_len (fg_lt fn))) ls g z cp bt")
				(hct #"G -> fg_ct (ws_funcs M) (fg_lt fn) (ws_results fn) D g c a z p")
				(hle #"G -> ws_le (pAdd bt p) (fg_tb fn fp)") (hsg #"G -> fg_seg w a k bt")
				(hsp #"G -> sp = pAdd bt (ws_len k)") (hsub #"G -> c e. fe_sub M")
				(hc #"G -> c = ws_cons (ws_inst O I) R") (hO #"G -> O = ws_tBlock \/ O = ws_tLoop")
				(hkd #"G -> Kd = Kw") (hkw #"G -> ws_w64 Kd")
				(hnx
					#"G -> ws_next M B S = ws_run (ws_snd I) bytes_empty v (ws_cons (ws_label Kw (ws_len (ws_fst I)) (ws_snd I) k R) ls) fs u m")
				(htys #"G -> ws_tys T") (hkp #"G -> Kw = mz /\ T = ws_fst I \/ Kw = ms mz /\ T = bytes_empty")
				(hb
					#"G -> fg_der (ws_funcs M) (fg_lt fn) (ws_results fn) D (ws_jdg (seq_cons T g) (ws_snd I) bytes_empty (ws_fst I) h)")
				(hbh #"G -> ws_le (pAdd (ws_len a) h) p")
				(hq
					#"G -> fg_der (ws_funcs M) (fg_lt fn) (ws_results fn) D (ws_jdg g R (ws_app (ws_fst I) a) z q)")
				(hqp #"G -> ws_le q p") (hsig #"G -> ws_sig (ws_fst I)")
				(hu
					#"G -> fe_up w fe_hK cp Kd d1 /\ fe_up d1 fe_hN cp (fe_set (ws_len (ws_fst I))) d2 /\ fe_up d2 fe_hB cp sp d3 /\ fe_up d3 fe_hC1 cp (ws_snd I) d4 /\ fe_up d4 fe_hC2 cp R d5"))
			#"G -> fg_in M B D (ws_next M B S) (fe_cfg (ws_snd I) sp fp (ms cp) u d5)"
			(mm1-proof
				(mm1-focus
					(tac-bind (tac-bind (fgc-blk-pre) mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (mm1-have 'he (list 'iand (irt-app 'fgc_wUp5 '(Lsyl anl hw) 'wcp 'hkw 'hNw 'wsp '(Lsyl fg_hasSub hBdsub) '(Lsyl fg_hasSub hRsub) 'hu) '(sylc fgc_hrUp5 (Lsyl anr hw) hu))) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (mm1-have 'hag (list 'sylc 'fg_agrTrans (list 'sylc 'fg_agrTrans (list 'sylc 'fg_agrTrans (list 'sylc 'fg_agrTrans (fgc-agr 1) (fgc-agr 2)) (fgc-agr 3)) (fgc-agr 4)) (fgc-agr 5))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'pB0 '(Lsyl fgl_nAddNat pfp)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hbtsp '(mpbird (sylc ws_leCong (La1i mEqId) hsp) (fgl_leAdd pbt (La1i fgl_nLenNat)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hB0sp '(fgl_leTr pB0 pbt hB0bt hbtsp)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hfpsp '(fgl_leTr pfp pB0 (fgl_leAdd pfp (La1i fgl_nLenNat)) hB0sp)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'z0 '(fgc_le0 (La1i pZeroNat))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hF5 (list 'sylc 'fg_fctxAgr 'hF (fgc-sub 0 0 0 0 '(La1i pZeroNat) 'pfp '(La1i pZeroNat) 'pcb 'z0 'hfpsp 'z0 'hcbcp))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hLv '(Taddeq2d (Lsyl anr (Lsyl fg_locsLen hL)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hL5 (irt-app 'fg_locsAgr 'hL 'pfp (fgc-sub 0 0 0 0 'pfp '(Lsyl fgl_nAddNat pfp) '(La1i pZeroNat) '(La1i pZeroNat) '(fgc_le0 pfp) '(mpbird (sylc ws_leCong hLv (La1i mEqId)) hB0sp) 'z0 '(fgc_le0 pcp)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hX5 (irt-app 'fg_lctxAgr 'hX (fgc-sub 0 0 0 0 'pB0 'pbt 'pcb 'pcp '(fgc_le0 pB0) 'hbtsp '(fgc_le0 pcb) '(fgl_leId pcp)) 'pcb 'pB0)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hsg5 (irt-app 'fg_segAgr 'hsg 'pbt (fgc-sub 0 0 0 0 'pbt '(Lsyl fgl_nAddNat pbt) '(La1i pZeroNat) '(La1i pZeroNat) '(fgc_le0 pbt) '(mpbird (sylc ws_leCong (opsSym hsp) (La1i mEqId)) (fgl_leId psp)) 'z0 '(fgc_le0 pcp)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hrec (irt-iands (irt-app 'fgl_sClEq (fgc-cell 1) '(La1i mEqId) '(mEqTrd (La1i (ws_lKindOf mEqId)) (opsSym hkd))) (irt-app 'fgl_sClEq (fgc-cell 2) '(La1i mEqId) '(mEqTrd (La1i (ws_lNOf mEqId)) (opsSym hNs))) (irt-app 'fgl_sClEq (fgc-cell 3) '(La1i mEqId) '(mEqTrd (Taddeq2d (La1i (ws_lenEq (ws_lOuterOf mEqId)))) (opsSym hsp))) (irt-app 'fgl_sClEq (fgc-cell 4) '(La1i mEqId) '(La1i (ws_lBodyOf mEqId))) (irt-app 'fgl_sClEq (fgc-cell 5) '(La1i mEqId) '(La1i (ws_lAfterOf mEqId))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hle2 '(mpbird (sylc ws_leCong (mEqTrd (Lsyl fgc_addL (Taddeq2d (mEqTrd (La1i (ws_lenEq (ws_lOuterOf mEqId))) (Lsyl anr (Lsyl fg_segLen hsg))))) (Daddass pbt nla ph)) (La1i mEqId)) (fgl_leTr (sylc pAddNat pbt (sylc pAddNat nla ph)) (sylc pAddNat pbt pp) (fgc_leAdd pbt (sylc pAddNat nla ph) pp hbh) hle))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hkpL '(Lmpd hkp (eord (exp (Lsyl orl (iand (mEqTrd (La1i (ws_lKindOf mEqId)) (Lsyl anl anr)) (Lsyl anr anr)))) (exp (Lsyl orr (iand (iand (iand (iand (mEqTrd (La1i (ws_lKindOf mEqId)) (Lsyl anl anr)) (Lsyl anr anr)) (mpbird (Lmpd (La1i (ws_jdgEq mEqId (ws_lBodyOf mEqId) mEqId mEqId mEqId)) (Lmpd (La1i mEqId) (Lsyl fgl_fDerCong (La1i mEqId)))) (anwl hb))) (anwl hle2)) (mpbird (Lsyl fek_elEq (La1i (ws_lBodyOf mEqId))) (anwl hBdsub)))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hlok (irt-iands 'hgs 'htys '(Lsyl fg_tysSig hsig) 'hsig '(La1i (ws_lNOf mEqId)) 'hkpL '(mpbird (Lsyl fgc_segK (La1i (ws_lOuterOf mEqId))) hsg5) (list 'mpbird (irt-app 'fgl_fDerCong '(La1i mEqId) '(La1i mEqId) '(La1i (ws_jdgEq mEqId (ws_lAfterOf mEqId) mEqId mEqId mEqId))) 'hq) '(fgl_leTr (sylc pAddNat pbt pq) (sylc pAddNat pbt pp) (fgc_leAdd pbt pq pp hqp) hle) '(mpbird (Lsyl fek_elEq (La1i (ws_lAfterOf mEqId))) hRsub) 'hrec 'hcm)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hXs '(sylc ws_prSet (sylc fgl_fSetEq hkd (Lsyl fgc_w64Set hkw)) (sylc ws_prSet (La1i (ws_natSet fgl_nLenNat)) (sylc ws_prSet hBds (sylc ws_prSet (La1i ws_setSet) hRs))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hXp (irt-app 'fg_lctxPush 'hX5 'hXs 'hTs 'hZis '(La1i ws_setSet) '(La1i ws_setSet) '(La1i ws_setSet) 'hlok)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hSpE '(mEqTrd hsp (mEqTrd (Taddeq2d (La1i (ax_mp (ws_lenEq (ws_lOuterOf mEqId)) Teqcom))) (opsSym (mEqTrd (Taddeq2d (La1i ws_lenEmpty)) (Dadd02 (Lsyl fgl_nAddNat pbt))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hact (irt-app 'fgc_actIX 'hfs 'hF5 'hL5 'hXp '(Lsyl fg_ctDer hb) 'hle2 '(La1i fg_segNil) 'hSpE 'hBdsub '(La1i (fg_tysSet fg_tysEmpty)) '(Lsyl fgl_fSeqSet (sylc fgl_isSeqCons hTs hgs)) 'hZis '(La1i fgl_fAddSet) '(La1i ws_setSet))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hrel (irt-app 'fgc_relIL2 'hBds '(La1i (fg_tysSet fg_tysEmpty)) '(La1i ws_setSet) '(sylc ws_prSet hXs (La1i ws_setSet)) '(Lsyl ws_natSet (Lsyl pSuccNat pcp)) 'hnx 'he 'hrg1 'hact)) mm1-refine-value) (lambda (%_) (tac-bind (mm1-refine '(Lsyl orl (Lsyl orl (Lsyl orl hrel)))) mm1-refine-value))))))))))))))))))))))))))))))))))))))))))))))))
		(theorem F fgc_blkC
			((bound c k v ls fs u m sp fp cp w fn cb g z bt a p h q set)
				(G (wff c k v ls fs u m sp fp cp w fn cb g z bt a p h q)) (M B D S O I R Kd Kw T class)
				(d set) (hH #"G -> fg_hyp M B D") (hd #"G -> d = fe_cfg c sp fp cp u w")
				(hw #"G -> fe_world word_V (fe_prog M) B w /\ fg_hr M m w") (hrg #"G -> fe_regs sp fp cp u")
				(hfs #"G -> ~ fs = mz") (hF #"G -> fg_fctx M B D w fs fn fp cb u")
				(hL #"G -> fg_locs w (fg_lt fn) v fp")
				(hX
					#"G -> fg_lctx M D fn (fg_tb fn fp) (pAdd cb D) w cb (pAdd fp (ws_len (fg_lt fn))) ls g z cp bt")
				(hct #"G -> fg_ct (ws_funcs M) (fg_lt fn) (ws_results fn) D g c a z p")
				(hle #"G -> ws_le (pAdd bt p) (fg_tb fn fp)") (hsg #"G -> fg_seg w a k bt")
				(hsp #"G -> sp = pAdd bt (ws_len k)") (hsub #"G -> c e. fe_sub M")
				(hc #"G -> c = ws_cons (ws_inst O I) R") (hO #"G -> O = ws_tBlock \/ O = ws_tLoop")
				(hkd #"G -> Kd = Kw") (hkw #"G -> ws_w64 Kd")
				(hnx
					#"G -> ws_next M B S = ws_run (ws_snd I) bytes_empty v (ws_cons (ws_label Kw (ws_len (ws_fst I)) (ws_snd I) k R) ls) fs u m")
				(htys #"G -> ws_tys T") (hkp #"G -> Kw = mz /\ T = ws_fst I \/ Kw = ms mz /\ T = bytes_empty")
				(hb
					#"G -> fg_der (ws_funcs M) (fg_lt fn) (ws_results fn) D (ws_jdg (seq_cons T g) (ws_snd I) bytes_empty (ws_fst I) h)")
				(hbh #"G -> ws_le (pAdd (ws_len a) h) p")
				(hq
					#"G -> fg_der (ws_funcs M) (fg_lt fn) (ws_results fn) D (ws_jdg g R (ws_app (ws_fst I) a) z q)")
				(hqp #"G -> ws_le q p") (hsig #"G -> ws_sig (ws_fst I)")
				(htm
					#"G -> fe_tmpl M (ws_cons (ws_inst O I) R) = fe_tBlock Kd (fe_set (ws_len (ws_fst I))) (ws_snd I) R"))
			#"G -> fg_ok M B D S d"
			(mm1-proof
				(mm1-focus
					(tac-bind (tac-bind (fgc-blk-pre) mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (mm1-have 'hd1 '(mEqTrd hd (Lsyl fgb_cfgC hc))) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (mm1-have 'hhas (irt-app 'fgc_hasCfg '(Lsyl fg_hasSub hsubc) 'hCs 'hrg 'hd1)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hblk '(mpbid (Lsyl fgc_blkCong htm) (Lsyl anr (sylc fg_blkSub hH hsubc)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hrun (irt-app 'fe_rBlock 'hblk 'hCs 'hd1 'hrg '(Lsyl anl (Lsyl anl hw)) 'hkw 'hNw 'hBds 'hRs '(Lsyl fg_hasSub hBdsub) '(Lsyl fg_hasSub hRsub) 'hcp1 'hm1)) mm1-refine-value) (lambda (%_) (tac-bind (refine (list '!! 'fgc_okUp5 'aux1 'aux2 'aux3 'aux4 'aux5 'aux6 'hhas 'hrun '(Lsyl anl hw) 'wcp 'hkw 'hNw 'wsp '(Lsyl fg_hasSub hBdsub) '(Lsyl fg_hasSub hRsub) 'hBds 'hRs '(sylc fgc_cfgSet hBds hrg1) (fgc-cat '(fgc_blkS) (fgc-aw fgc-bhs) '(anr)))) mm1-refine-value))))))))))))))
		(theorem F fgc_ne0 ((B class)) #"pNat B -> ~ mz = ms B"
			'(mtd pPeano1 (La1i Teqcom)))
		(theorem F fgc_succNe ((A B class)) #"pNat A -> pNat B -> ~ A = B -> ~ ms A = ms B"
			'(exp @ exp @ mtd anr (bi1d @ sylc pPeano2 anll anlr)))
		# Wrappers by kind: `block` (kind 0, label type `ws_fst I`) and `loop` (kind 1, label type empty)
		# `paLT n m` for the numeral proof `nat` of `n` and `m - n` successors (`ordTrans` chain)
		(define-values (fgc-blkw fgc-ne)
			(letrec
				((fgc-blkw
						(lambda (gap nat orx kdeq kw64 dolem tys)
							(let* ((u '(Lsyl anl (Lsyl anl anl))))
								(let* ((hc (list 'Lsyl fgc-HC u)) (hs (list 'Lsyl (fgc-b4 1) u)) (bl (fgc-base u)) (sig '(Lsyl anr (Lsyl anl anl)))) (let* ((subc (list 'mpbid (list 'Lsyl 'fek_elEq hc) (list 'Lsyl (fgc-in8 8) u))) (ch (list 'La1i (list 'ax_mp '(iani mEqId mEqId) orx)))) (fgc-wrap (fgc-root (fgc-ne nat 16)) (list 'Lmpd (list 'sylc 'fg_ctBlock (list 'mpbid (list 'Lsyl 'fgc_ctC fgc-HC) (fgc-in8 4)) ch) (list 'impd (list 'impd (list 'exp (list 'sem_eexd (list 'exp (list 'sem_eexd (list 'exp (fgc-cat (list 'fgc_blkC (car bl)) (cdr (cdr bl)) (list (list 'La1i (list 'ax_mp 'mEqId orx)) (list 'La1i kdeq) (list 'La1i kw64) (list 'mEqTrd (list 'Lsyl 'fgc_nextCong (list 'mEqTrd hs (list 'Lsyl 'fgc_runC hc))) (list 'La1i (list 'mEqTr (list dolem 'ws_runLive 'ws_getCode) '(ws_runEq (ws_sndEq ws_getImmR) mEqId ws_getVars (ws_prEq (ws_labelEq mEqId (ws_lenEq (ws_fstEq ws_getImmR)) (ws_sndEq ws_getImmR) ws_getStack ws_getRestR) ws_getLabels) ws_getFrames ws_getUsed ws_getMem)))) (if (mm1-truthy tys) (list 'Lsyl 'fg_tysSig sig) '(La1i fg_tysEmpty)) ch '(Lsyl anl (Lsyl anr anl)) '(Lsyl anr (Lsyl anr anl)) '(Lsyl anl anr) '(Lsyl anr anr) sig (irt-app 'fg_tmplBlock (list 'La1i (list 'ax_mp '(iani mEqId mEqId) orx)) (list 'Lsyl (irt-pj 4 2) (list 'Lsyl 'fg_subRest subc)) (list 'Lsyl (irt-pj 4 3) (list 'Lsyl 'fg_subRest subc)))))))))))))))))))
					(fgc-ne
						(lambda (a b)
							(if (= a 0) (list 'ax_mp (fev-nat (- b 1)) 'fgc_ne0)
								(list 'ax_mp (fgc-ne (- a 1) (- b 1)) (list 'ax_mp (fev-nat (- b 1)) (list 'ax_mp (fev-nat (- a 1)) 'fgc_succNe)))))))
				(values fgc-blkw fgc-ne)))
		(theorem F fgc_sBlk1 ((M B D S I R class) (d set))
			#"fg_hyp M B D -> fg_rel M B D S d -> ws_code S = ws_cons (ws_inst ws_tBlock I) R -> fg_ok M B D S d"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20)
				(fgc-blkw 4 12 'orl 'fe_czMz '(mpbir (fgc_w64Cong fe_czMz) (iani pZeroNat wasm_zeroLt64))
					'ws_doBlock #true)))
		(theorem F fgc_sLoop1 ((M B D S I R class) (d set))
			#"fg_hyp M B D -> fg_rel M B D S d -> ws_code S = ws_cons (ws_inst ws_tLoop I) R -> fg_ok M B D S d"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20)
				(fgc-blkw 3 13 'orr 'fe_c1Ms
					'(mpbir (fgc_w64Cong fe_c1Ms)
						(iani (pSuccNat pZeroNat) (ordTrans (pSuccNat pZeroNat) wasm_oneLt32 wasm_mod32Lt64)))
					'ws_doLoop #false)))
		(theorem F pub fg_sBlock ((M B D S O I R class) (d set))
			#"fg_hyp M B D -> fg_rel M B D S d -> O = ws_tBlock \/ O = ws_tLoop -> ws_code S = ws_cons (ws_inst O I) R -> fg_ok M B D S d"
			(mm1-proof
				(let*
					((h (lambda (i) (list 'Lsyl (irt-pj 4 i) 'anl)))
						(ce
							'(mEqTrd (Lsyl anr anl)
								(sylc ws_prEq (sylc ws_prEq (Lsyl anr anl) (La1i mEqId)) (La1i mEqId)))))
					(refine
						(list 'exp
							(list 'exp
								(list 'exp (list 'Lmpd (irt-pj 4 3) (list 'eord (list 'exp (irt-app 'fgc_sBlk1 (h 1) (h 2) (list 'mEqTrd (h 4) '(sylc ws_prEq (sylc ws_prEq anr (La1i mEqId)) (La1i mEqId))))) (list 'exp (irt-app 'fgc_sLoop1 (h 1) (h 2) (list 'mEqTrd (h 4) '(sylc ws_prEq (sylc ws_prEq anr (La1i mEqId)) (La1i mEqId))))))))))))))))
