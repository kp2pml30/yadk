# Transpiled once from R3.1.3/fg/sCtlA.mm1 at 53d8059; this is the source
(define-library (frontend wasm module sCtlA)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (frontend wasm module ty) F) frontend/wasm/module/ty:)
		(prefix (only (frontend wasm module arith) F) frontend/wasm/module/arith:)
		(prefix (only (frontend wasm module run2) F) frontend/wasm/module/run2:)
		(prefix (only (frontend wasm module shape) F) frontend/wasm/module/shape:)
		(prefix (only (frontend wasm module lay) F) frontend/wasm/module/lay:)
		(prefix (only (frontend wasm module rebuild) F) frontend/wasm/module/rebuild:)
		(prefix (only (frontend wasm instr valid) F) frontend/wasm/instr/valid:)
		(only (model wasm core cong) ws-cc ws-cw)
		(only (frontend wasm instr valid) fev-nat)
		(only (model yair irTyping) irt-app irt-pj)
		(only (frontend wasm module run2a) append))
	(export F fgc-pj fgc-aw fgc-cat fgc-pset fgc-tw fgc-tws fgc-bh fgc-brif-pre fgc-c0 fgc-b4 fgc-in8 fgc-HC fgc-root fgc-base fgc-wrap)
	(begin
		(define F (unit "frontend/wasm/module/sCtlA"))
		(import-unit F frontend/wasm/module/ty:F)
		(import-unit F frontend/wasm/module/arith:F)
		(import-unit F frontend/wasm/module/run2:F)
		(import-unit F frontend/wasm/module/shape:F)
		(import-unit F frontend/wasm/module/lay:F)
		(import-unit F frontend/wasm/module/rebuild:F)
		(import-unit F frontend/wasm/instr/valid:F)
		# Projection of the `k`-th of `n` left-nested conjuncts
		(define (fgc-pj k n) (if (= k n) (if (= n 1) 'Lid 'anr) (list 'Lsyl (fgc-pj k (- n 1)) 'anl)))
		(define (fgc-aw l) (map (lambda (h) (list 'anwl h)) l))
		(define fgc-cat
			(mm1-fix-variadic
				(lambda (fgc-cat %args)
					(let* ((ls (list-tail %args 0)))
						(if (mm1-null? ls) '() (append (car ls) (mm1-apply-variadic fgc-cat (cdr ls))))))))
		# Generic obligation of a block run that jumps to one configuration tracked for the successor
		(theorem F fgc_inCong ((M B D S C E class)) #"C = E -> (fg_in M B D S C <-> fg_in M B D S E)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30 aux31 aux32 aux33 aux34 aux35 aux36 aux37 aux38 aux39 aux40 aux41 aux42 aux43 aux44 aux45) (ws-cw '(fg_in M B D S C) 'C))))
		(theorem F fgc_goEx ((bound o set) (C class)) #"ws_isSet C -> E. o fe_go o C"
			'(!! eex aux1 @ Lmpd (La1i fek_jcEx) (eximd fek_goOf)))
		(theorem F fgc_goJ ((bound b set) (G wff) (C class) (o set) (Q (wff b)) (hS #"G -> b = C -> Q"))
			#"G -> fe_go o C -> E. b (yJc o b /\ Q)"
			'(eximd @ exp @ iand (Lsyl anr anr) (Lmpd (Lsyl anl anr) (Lsyl hS anl))))
		(theorem F fgc_okGo
			((bound o set) (G wff) (M B D S C class) (d set) (hh #"G -> yHas (ir_dom (fe_prog M)) d")
				(hr #"G -> (yRun (ir_den word_V (fe_prog M)) d o <-> fe_go o C)") (hc #"G -> ws_isSet C")
				(hS #"G -> fg_in M B D (ws_next M B S) C"))
			#"G -> fg_ok M B D S d"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind
								(mm1-formula #"G -> A. o (yRun (ir_machine word_V (fe_prog M)) d o <-> fe_go o C)")
								(lambda (%v2) (mm1-have 'hm %v2 '(iald (bitrd (La1i (ax_mp fe_validProg fe_machRun)) hr)))))
							mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(with-dummies (aux1 aux2 aux3) '(iand (sem_orN (sem_orN (Lsyl notnot1 hh) (nexd (sylibr notan2 (syld (bi1d (Lsyl eal hm)) (La1i fek_goNotU))))) (Lsyl notnot1 (Lmpd (Lsyl fgc_goEx hc) (eximd (bi2d (Lsyl eal hm)))))) (iald (syld (bi1d (Lsyl eal hm)) (syl6 (Lsyl orl orl) (fgc_goJ (exp (Lsyl orr (mpbird (Lsyl fgc_inCong anr) (anwl hS))))))))))
								mm1-refine-value))))))
		# Unpacking a configuration related to a WASM state: the root or a function activation
		(theorem F fgc_relE
			((M B D S class) (d set) (X Q wff) (bound c k v ls fs u m sp fp cp w fn cb g z bt a p set)
				(hr
					#"X /\ (S = ws_run c k v ls fs u m /\ d = fe_cfg c sp fp cp u w /\ (fe_world word_V (fe_prog M) B w /\ fg_hr M m w) /\ fe_regs sp fp cp u) /\ fg_root M w c k v ls fs u sp fp cp -> Q")
				(ha
					#"X /\ (S = ws_run c k v ls fs u m /\ d = fe_cfg c sp fp cp u w /\ (fe_world word_V (fe_prog M) B w /\ fg_hr M m w) /\ fe_regs sp fp cp u) /\ ~ fs = mz /\ (fg_fctx M B D w fs fn fp cb u /\ fg_locs w (fg_lt fn) v fp /\ fg_lctx M D fn (fg_tb fn fp) (pAdd cb D) w cb (pAdd fp (ws_len (fg_lt fn))) ls g z cp bt /\ fg_ct (ws_funcs M) (fg_lt fn) (ws_results fn) D g c a z p /\ ws_le (pAdd bt p) (fg_tb fn fp) /\ fg_seg w a k bt /\ sp = pAdd bt (ws_len k) /\ c e. fe_sub M) -> Q"))
			#"X -> fg_rel M B D S d -> Q"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
				'(sem_eexd @ sem_eexd @ sem_eexd @ sem_eexd @ sem_eexd @ sem_eexd @ sem_eexd @ sem_eexd @
					sem_eexd @ sem_eexd @ sem_eexd @ exp @ Lmpd (Lsyl anr anr) @ eord
					(exp @ Lsyl hr @ iand (iand (Lsyl anl anl) (Lsyl anl @ Lsyl anr anl)) anr)
					(exp @ Lmpd (Lsyl anr anr) @ sem_eexd @ sem_eexd @ sem_eexd @ sem_eexd @ sem_eexd @
						sem_eexd @ sem_eexd @ exp @ Lsyl ha @ iand
						(iand (iand (Lsyl anl @ Lsyl anl anl) (Lsyl anl @ Lsyl anr @ Lsyl anl anl))
							(Lsyl anl @ Lsyl anr anl)) anr))))
		# An instruction other than `call` is not the code of the root
		(theorem F fgc_codeNe ((O I R C class))
			#"C = ws_cons (ws_inst O I) R -> ~ O = ws_tCall -> ~ (C = fe_cInvoke \/ C = mz)"
			'(exp @ sem_orN
				(mtd anr @ exp @ Lsyl anl @ Lsyl ws_prInj @ Lsyl anl @ Lsyl ws_prInj @ sylc Teqtr
					(Lsyl Teqcom @ Lsyl anl anl) anr)
				(mtd (La1i ws_prNe) @ exp @ sylc Teqtr (Lsyl Teqcom @ Lsyl anl anl) anr)))
		(theorem F fgc_codeOf ((S C K V Ls Fs U Mm class)) #"S = ws_run C K V Ls Fs U Mm -> ws_code S = C"
			'(mEqTrd (Lsyl ws_fstEq ws_sndEq) (La1i ws_getCode)))
		(theorem F fgc_rootNo ((M S O I R C K V Ls Fs U Mm Sp Fp Cp class) (w set))
			#"ws_code S = ws_cons (ws_inst O I) R -> ~ O = ws_tCall -> S = ws_run C K V Ls Fs U Mm -> ~ fg_root M w C K V Ls Fs U Sp Fp Cp"
			`(exp @ exp @ mtd
				(sylc fgc_codeNe (sylc Teqtr (Lsyl Teqcom @ Lsyl fgc_codeOf anr) (Lsyl anl anl))
					(Lsyl anr anl)) @ La1i @ Lsyl (eori (Lsyl orl anl) (Lsyl orr anl)) ,(fgc-pj 7 8)))
		# Small facts
		(theorem F fgc_casesd ((G p q wff) (h1 #"G /\ p -> q") (h2 #"G /\ ~ p -> q")) #"G -> q"
			'(cases (Lcom12 (exp h1)) (Lcom12 (exp h2))))
		(theorem F fgc_neSuc ((A class)) #"pNat A -> ~ A = ms A"
			'(fgl_sNe Lid ordLtSuccSelf))
		(theorem F fgc_ltCongR ((A B C class)) #"B = C -> (paLT A B <-> paLT A C)"
			(mm1-proof (mm1-with-dummies (aux1) (ws-cw '(paLT A B) 'B))))
		(theorem F fgc_blkCong ((P C S X Y class)) #"X = Y -> (fe_blk P C S X <-> fe_blk P C S Y)"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (ws-cw '(fe_blk P C S X) 'X))))
		(theorem F fgc_nextCong ((M B S T class)) #"S = T -> ws_next M B S = ws_next M B T"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24) (ws-cc '(ws_next M B S) 'S))))
		(theorem F fgc_runC ((C C2 K V L F U Mm class))
			#"C = C2 -> ws_run C K V L F U Mm = ws_run C2 K V L F U Mm"
			(mm1-proof (ws-cc '(ws_run C K V L F U Mm) 'C)))
		(theorem F fgc_ctC ((F L R D G C C2 A Z P class))
			#"C = C2 -> (fg_ct F L R D G C A Z P <-> fg_ct F L R D G C2 A Z P)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (ws-cw '(fg_ct F L R D G C A Z P) 'C))))
		(theorem F fgc_leAdd
			((G wff) (A X Y class) (na #"G -> pNat A") (nx #"G -> pNat X") (ny #"G -> pNat Y")
				(h #"G -> ws_le X Y"))
			#"G -> ws_le (pAdd A X) (pAdd A Y)"
			'(mpbid (Lsyl fgc_ltCongR (DaddS2 na ny)) (fgl_ltAdd na nx h)))
		# Configurations are sets of the program domain
		(theorem F fgc_w64Set ((A class)) #"ws_w64 A -> ws_isSet A"
			'(Lsyl (!! eximi aux1 anr) anl))
		(theorem F fgc_regsSet ((SP FP CP U T class))
			#"fe_regs SP FP CP U -> ws_isSet T -> ws_isSet (ir_pair SP (ir_pair FP (ir_pair CP (ir_pair U T))))"
			'(exp @ sylc ir_pairIsSet (Lsyl fgc_w64Set @ Lsyl an3l anl) @ sylc ir_pairIsSet
				(Lsyl fgc_w64Set @ Lsyl anllr anl) @ sylc ir_pairIsSet (Lsyl fgc_w64Set @ Lsyl anlr anl) @
				sylc ir_pairIsSet (Lsyl fgc_w64Set @ Lsyl anr anl) anr))
		(theorem F fgc_cfgSet ((Cv SP FP CP U class) (w set))
			#"ws_isSet Cv -> fe_regs SP FP CP U -> ws_isSet (fe_cfg Cv SP FP CP U w)"
			'(exp @ sylc ir_pairIsSet anl @ Lsyl
				(Lcom12 fgc_regsSet @ ir_pairIsSet ir_setIsSet ir_czIsSet) anr))
		(define (fgc-pset a b) (list 'ax_mp b (list 'ax_mp a 'ir_pairIsSet)))
		(define fgc-tw (fgc-pset 'ir_czIsSet 'ir_n2IsSet))
		(define (fgc-tws k tl) (if (= k 0) tl (fgc-pset fgc-tw (fgc-tws (- k 1) tl))))
		(theorem F fgc_s0Set () #"ws_isSet fe_S0"
			(fgc-tws 4 'ir_czIsSet))
		(theorem F fgc_hasCfg ((P Cv SP FP CP U class) (a w set))
			#"fe_has P Cv fe_S0 -> ws_isSet Cv -> fe_regs SP FP CP U -> a = fe_cfg Cv SP FP CP U w -> yHas (ir_dom P) a"
			`(exp @ exp @ exp
				,(irt-app 'fe_cfgHas '(La1i fgc_s0Set) (irt-pj 4 2)
					`(Lsyl (Lcom12 fgc_regsSet (ir_pairIsSet ir_setIsSet ir_czIsSet)) ,(irt-pj 4 3)) 'anr
					(irt-pj 4 1))))
		# Numbers of an activation
		(theorem F fgc_fnOf ((M B D class) (w set) (Fs Fn Fp Cb U class))
			#"fg_fctx M B D w Fs Fn Fp Cb U -> ~ Fs = mz -> fg_fnOf M Fn"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
				`(exp @ Lmpd (sylc fg_fctxPop anl anr) @ La1i @ eex @ eex @ eex @ eex @ Lsyl ,(irt-pj 8 1) anr)))
		(theorem F fgc_num ((M B D class) (w set) (Fs Fn Fp Cb U Tb Cm Ls Gl Z Cp Bt class))
			#"fg_hyp M B D -> fg_fctx M B D w Fs Fn Fp Cb U -> ~ Fs = mz -> fg_lctx M D Fn Tb Cm w Cb (pAdd Fp (ws_len (fg_lt Fn))) Ls Gl Z Cp Bt -> fg_fnOf M Fn /\ pNat Fp /\ pNat Cb /\ (pNat Cp /\ pNat Bt /\ ws_le Cb Cp /\ ws_le (pAdd Fp (ws_len (fg_lt Fn))) Bt /\ fg_isSeq Gl /\ ws_tys Z /\ pAdd Cp (ms mz) = pAdd Cb (ws_len Gl) /\ (~ Ls = mz -> ws_le Cp Cm))"
			(mm1-proof
				(let* ((fo (list 'sylc 'fgc_fnOf (irt-pj 4 2) (irt-pj 4 3))))
					(let*
						((fnum
								(list 'sylc 'fg_fctxNum (irt-pj 4 2) (list 'Lsyl 'fgl_nRoomB (list 'Lsyl (irt-pj 5 4) (irt-pj 4 1))))))
						(let*
							((pfp (list 'Lsyl (irt-pj 4 1) fnum)) (pcb (list 'Lsyl (irt-pj 4 2) fnum))
								(tr (list 'Lsyl 'fg_tysSig (list 'Lsyl (irt-pj 5 3) (list 'sylc 'fg_validFn (list 'Lsyl (irt-pj 5 1) (irt-pj 4 1)) fo)))))
							(refine
								(list 'exp (list 'exp (list 'exp (list 'iand (list 'iand (list 'iand fo pfp) pcb) (irt-app 'fg_lctxNum (irt-pj 4 4) pcb (list 'Lsyl 'fgl_nAddNat pfp) tr)))))))))))
		# `fg_actI` with the stack top `bt + #K` (a bound variable of `fg_actI`)
		(theorem F fgc_actI ((bound fn cb g z bt p set) (M B D C K V Ls Fs U Fp Cp A class) (w set))
			#"~ Fs = mz -> fg_fctx M B D w Fs fn Fp cb U -> fg_locs w (fg_lt fn) V Fp -> fg_lctx M D fn (fg_tb fn Fp) (pAdd cb D) w cb (pAdd Fp (ws_len (fg_lt fn))) Ls g z Cp bt -> fg_ct (ws_funcs M) (fg_lt fn) (ws_results fn) D g C A z p -> ws_le (pAdd bt p) (fg_tb fn Fp) -> fg_seg w A K bt -> C e. fe_sub M -> ws_isSet A -> fg_act M B D w C K V Ls Fs U (pAdd bt (ws_len K)) Fp Cp"
			(mm1-proof
				(let* ((h (lambda (i) (list 'Lsyl (irt-pj 9 i) 'anl))))
					(refine
						(list 'exp
							(list 'exp
								(list 'exp (list 'exp (list 'exp (list 'exp (list 'exp (list 'exp (list 'Lmpd '(La1i fgl_fAddSet) (list '!! 'sem_eexd 'aux1 (list 'exp (list 'mpbid '(Lsyl fgb_actSp anr) (irt-app 'fg_actI (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7) 'anr (h 8) (h 9))))))))))))))))))
		(theorem F fgc_ctP ((F L R D G C A Z P P2 class))
			#"P = P2 -> (fg_ct F L R D G C A Z P <-> fg_ct F L R D G C A Z P2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (ws-cw '(fg_ct F L R D G C A Z P) 'P))))
		(theorem F fgc_leP ((B P P2 T class)) #"P = P2 -> (ws_le (pAdd B P) T <-> ws_le (pAdd B P2) T)"
			(mm1-proof (ws-cw '(ws_le (pAdd B P) T) 'P)))
		# `fgc_actI` with a peak term
		(theorem F fgc_actIP ((bound fn cb g z bt set) (M B D C K V Ls Fs U Fp Cp A P class) (w set))
			#"~ Fs = mz -> fg_fctx M B D w Fs fn Fp cb U -> fg_locs w (fg_lt fn) V Fp -> fg_lctx M D fn (fg_tb fn Fp) (pAdd cb D) w cb (pAdd Fp (ws_len (fg_lt fn))) Ls g z Cp bt -> fg_ct (ws_funcs M) (fg_lt fn) (ws_results fn) D g C A z P -> ws_le (pAdd bt P) (fg_tb fn Fp) -> fg_seg w A K bt -> C e. fe_sub M -> ws_isSet A -> ws_isSet P -> fg_act M B D w C K V Ls Fs U (pAdd bt (ws_len K)) Fp Cp"
			(mm1-proof
				(let* ((h (lambda (i) (list 'Lsyl (irt-pj 10 i) 'anl))))
					(refine
						(list 'exp
							(list 'exp
								(list 'exp (list 'exp (list 'exp (list 'exp (list 'exp (list 'exp (list 'exp (list 'Lmpd (irt-pj 10 10) (list '!! 'sem_eexd 'aux1 (list 'exp (irt-app 'fgc_actI (h 1) (h 2) (h 3) (h 4) (list 'mpbird '(Lsyl fgc_ctP anr) (h 5)) (list 'mpbird '(Lsyl fgc_leP anr) (h 6)) (h 7) (h 8) (h 9))))))))))))))))))
		(theorem F fgc_relCong ((M B D S C E class)) #"C = E -> (fg_rel M B D S C <-> fg_rel M B D S E)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11) (ws-cw '(fg_rel M B D S C) 'C))))
		# `fg_relI` at a configuration term
		(theorem F fgc_relI ((bound v ls fs u m fp cp w set) (M B D S C K Sp class))
			#"ws_isSet C -> ws_isSet K -> ws_isSet Sp -> S = ws_run C K v ls fs u m -> fe_world word_V (fe_prog M) B w /\ fg_hr M m w -> fe_regs Sp fp cp u -> fg_act M B D w C K v ls fs u Sp fp cp -> fg_rel M B D S (fe_cfg C Sp fp cp u w)"
			(mm1-proof
				(let* ((h (lambda (i) (list 'Lsyl (irt-pj 7 i) 'anl))))
					(refine
						(list 'exp
							(list 'exp
								(list 'exp (list 'exp (list 'exp (list 'exp (list 'Lmpd (list 'sylc 'fgc_cfgSet (irt-pj 7 1) (irt-pj 7 6)) (list '!! 'sem_eexd 'aux1 (list 'exp (list 'mpbid '(Lsyl fgc_relCong anr) (irt-app 'fg_relI (h 1) (h 2) (h 3) (h 4) 'anr (h 5) (h 6) (h 7))))))))))))))))
		# `br_if`: the condition is popped; zero falls through, nonzero leaves `br` before the rest
		(define fgc-bh '(hH hS hd hw hrg hfs hF hL hX hct hle hsg hsp hsub hc hf ha hj hq))
		(define (fgc-brif-pre)
			(mm1-lazy
				(tac-bind (mm1-have 'hn (irt-app 'fgc_num 'hH 'hF 'hfs 'hX))
					(lambda (%_)
						(tac-bind (mm1-have 'pbt (list 'Lsyl (irt-pj 8 2) '(Lsyl anr hn)))
							(lambda (%_)
								(tac-bind (mm1-have 'hsubc '(mpbid (Lsyl fek_elEq hc) hsub)) (lambda (%_) (tac-bind (mm1-have 'hsr '(Lsyl fg_subRest hsubc)) (lambda (%_) (tac-bind (mm1-have 'hIs (list 'Lsyl (irt-pj 4 2) 'hsr)) (lambda (%_) (tac-bind (mm1-have 'hRs (list 'Lsyl (irt-pj 4 3) 'hsr)) (lambda (%_) (tac-bind (mm1-have 'hRsub (list 'Lsyl (irt-pj 4 4) 'hsr)) (lambda (%_) (tac-bind (mm1-have 'hBrs '(Lsyl fg_subBrIf hsubc)) (lambda (%_) (tac-bind (mm1-have 'hBrSet '(Lsyl anl (sylc fg_blkSub hH hBrs))) (lambda (%_) (tac-bind (mm1-have 'hblk '(mpbid (Lsyl fgc_blkCong (sylc fg_tmplBrIf hIs hRs)) (Lsyl anr (sylc fg_blkSub hH hsubc)))) (lambda (%_) (tac-bind (mm1-have 'hCs '(Lsyl anl (sylc fg_blkSub hH hsubc))) (lambda (%_) (tac-bind (mm1-have 'hd1 '(mEqTrd hd (Lsyl fgb_cfgC hc))) (lambda (%_) (tac-bind (mm1-have 'hdp '(Lsyl fg_derPeak hq)) (lambda (%_) (tac-bind (mm1-have 'hAseq (list 'Lsyl 'fg_tysIsSeq (list 'Lsyl (irt-pj 4 1) 'hdp))) (lambda (%_) (tac-bind (mm1-have 'hpop (irt-app 'fg_segPop '(mpbid (Lsyl fgb_segA ha) hsg) '(La1i (ws_natSet pZeroNat)) 'hAseq 'pbt)) (lambda (%_) (tac-bind (tac-bind (mm1-formula #"G -> pNat (ws_len (ws_pop k))") (lambda (%v21) (mm1-have 'nL %v21 '(La1i fgl_nLenNat)))) (lambda (%_) (tac-bind (tac-bind (mm1-formula #"G -> pNat (pAdd bt (ws_len (ws_pop k)))") (lambda (%v22) (mm1-have 'n1 %v22 '(sylc pAddNat pbt nL)))) (lambda (%_) (tac-bind (tac-bind (mm1-formula #"G -> ms (pAdd bt (ws_len (ws_pop k))) = sp") (lambda (%v23) (mm1-have 'hms %v23 (list 'opsSym (list 'mEqTrd 'hsp (list 'mEqTrd (list 'Taddeq2d (list 'Lsyl (irt-pj 5 3) 'hpop)) '(DaddS2 pbt nL))))))) (lambda (%_) (tac-bind (tac-bind (mm1-formula #"G -> pAdd (pAdd bt (ws_len (ws_pop k))) (ms mz) = sp") (lambda (%v24) (mm1-have 'he1 %v24 '(mEqTrd (DaddS2 n1 (La1i pZeroNat)) (mEqTrd (Tsuceqd (Dadd02 n1)) hms))))) (lambda (%_) (tac-bind (tac-bind (mm1-formula #"G -> ws_w64 (pAdd bt (ws_len (ws_pop k)))") (lambda (%v25) (mm1-have 'hw1 %v25 (list 'iand 'n1 (irt-app 'ordTrans 'n1 '(mpbid (Lsyl fgc_ltCongR hms) (Lsyl ordLtSuccSelf n1)) (list 'Lsyl 'anr (list 'Lsyl (irt-pj 4 1) 'hrg))))))) (lambda (%_) (tac-bind (tac-bind (mm1-formula #"G -> fe_regs (pAdd bt (ws_len (ws_pop k))) fp cp u") (lambda (%v26) (mm1-have 'hrg1 %v26 (list 'iand (list 'iand (list 'iand 'hw1 (list 'Lsyl (irt-pj 4 2) 'hrg)) (list 'Lsyl (irt-pj 4 3) 'hrg)) (list 'Lsyl (irt-pj 4 4) 'hrg))))) (lambda (%_) (tac-bind (mm1-have 'hvt (list 'Lsyl (irt-pj 5 2) 'hpop)) (lambda (%_) (tac-bind (mm1-have 'hx0s '(Lsyl fg_vtSet hvt)) (lambda (%_) (tac-bind (mm1-have 'hseg1 (list 'Lsyl (irt-pj 5 5) 'hpop)) (lambda (%_) (tac-bind (mm1-have 'hks '(Lsyl fg_stkSet (Lsyl anl (Lsyl fg_segLen hseg1)))) (lambda (%_) (tac-bind (mm1-have 'hAs (list 'Lsyl 'fg_tysSet (list 'Lsyl (irt-pj 4 1) 'hdp))) (lambda (%_) (tac-bind (mm1-have 'pq (list 'Lsyl (irt-pj 4 3) 'hdp)) (lambda (%_) (tac-bind (mm1-have 'pp '(Lsyl anl (Lsyl fg_ctPeak hct))) (lambda (%_) (tac-bind (mm1-have 'hlep '(Lsyl anr (Lsyl fg_ctPeak hct))) (lambda (%_) (tac-bind (mm1-have 'hhas (irt-app 'fgc_hasCfg '(Lsyl fg_hasSub hsubc) 'hCs 'hrg 'hd1)) (lambda (%_) (tac-bind (tac-bind (mm1-formula #"G -> ws_stack (ws_run (ws_cons (ws_inst ws_tBrIf I) R) k v ls fs u m) = seq_cons (ws_at k mz) (ws_pop k)") (lambda (%v27) (mm1-have 'hstk %v27 (list 'mEqTrd '(La1i ws_getStack) (list 'Lsyl (irt-pj 5 1) 'hpop))))) (lambda (%_) (tac-bind (tac-bind (mm1-formula #"G -> ~ ws_stack (ws_run (ws_cons (ws_inst ws_tBrIf I) R) k v ls fs u m) = bytes_empty") (lambda (%v28) (mm1-have 'hne %v28 '(mtd (Lsyl ws_consNe hx0s) (exp (sylc Teqtr (anwl (opsSym hstk)) anr)))))) (lambda (%_) (tac-bind (tac-bind (mm1-formula #"G -> ws_next M B S = ws_cBrIf (ws_run (ws_cons (ws_inst ws_tBrIf I) R) k v ls fs u m)") (lambda (%v29) (mm1-have 'hnx %v29 '(mEqTrd (Lsyl fgc_nextCong (mEqTrd hS (Lsyl fgc_runC hc))) (La1i (ws_doBrIf ws_runLive ws_getCode)))))) (lambda (%_) (tac-bind (mm1-formula #"G -> ws_v0 (ws_run (ws_cons (ws_inst ws_tBrIf I) R) k v ls fs u m) = ws_at k mz") (lambda (%v30) (mm1-have 'hv0 %v30 '(La1i (ws_atEq ws_getStack mEqId)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
		(theorem F fgc_brIfZ
			((bound c k v ls fs u m sp fp cp w fn cb g z bt a p f j q set)
				(G (wff c k v ls fs u m sp fp cp w fn cb g z bt a p f j q)) (M B D S I R class) (d set)
				(hH #"G -> fg_hyp M B D") (hS #"G -> S = ws_run c k v ls fs u m")
				(hd #"G -> d = fe_cfg c sp fp cp u w")
				(hw #"G -> fe_world word_V (fe_prog M) B w /\ fg_hr M m w") (hrg #"G -> fe_regs sp fp cp u")
				(hfs #"G -> ~ fs = mz") (hF #"G -> fg_fctx M B D w fs fn fp cb u")
				(hL #"G -> fg_locs w (fg_lt fn) v fp")
				(hX
					#"G -> fg_lctx M D fn (fg_tb fn fp) (pAdd cb D) w cb (pAdd fp (ws_len (fg_lt fn))) ls g z cp bt")
				(hct #"G -> fg_ct (ws_funcs M) (fg_lt fn) (ws_results fn) D g c a z p")
				(hle #"G -> ws_le (pAdd bt p) (fg_tb fn fp)") (hsg #"G -> fg_seg w a k bt")
				(hsp #"G -> sp = pAdd bt (ws_len k)") (hsub #"G -> c e. fe_sub M")
				(hc #"G -> c = ws_cons (ws_inst ws_tBrIf I) R") (ha #"G -> a = seq_cons mz (ws_app f j)")
				(hq #"G -> fg_der (ws_funcs M) (fg_lt fn) (ws_results fn) D (ws_jdg g R (ws_app f j) z q)")
				(hqp #"G -> ws_le q p") (hz #"G -> ws_at k mz = mz"))
			#"G -> fg_ok M B D S d"
			(mm1-proof
				(mm1-focus
					(tac-bind (tac-bind (fgc-brif-pre) mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (mm1-have 'hcl (irt-app 'fgl_sClEq (list 'Lsyl (irt-pj 5 4) 'hpop) '(La1i mEqId) '(opsSym (mEqTrd (Lsyl fgl_sWordX hz) (La1i fg_wordZero))))) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (mm1-have 'hrun (irt-app 'fe_rBrIfZ 'hblk 'hCs 'hd1 'hrg 'he1 'hw1 'hcl 'hRs 'hBrSet '(Lsyl fg_hasSub hRsub) '(Lsyl fg_hasSub hBrs))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_next M B S = ws_run R (ws_pop k) v ls fs u m") (lambda (%v31) (mm1-have 'hnz %v31 '(mEqTrd hnx (mEqTrd (Lsyl ws_ifF hne) (mEqTrd (Lsyl ws_ifT (mEqTrd hv0 hz)) (La1i (ws_runEq ws_getRestR (ws_popEq ws_getStack) ws_getVars ws_getLabels ws_getFrames ws_getUsed ws_getMem)))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hle1 '(fgl_leTr (sylc pAddNat pbt pq) (sylc pAddNat pbt pp) (fgc_leAdd pbt pq pp hqp) hle)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hact (irt-app 'fgc_actI 'hfs 'hF 'hL 'hX '(Lsyl fg_ctDer hq) 'hle1 'hseg1 'hRsub 'hAs)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hrel (irt-app 'fgc_relI 'hRs 'hks '(Lsyl ws_natSet n1) 'hnz 'hw 'hrg1 'hact)) mm1-refine-value) (lambda (%_) (tac-bind (refine '(!! fgc_okGo aux1 hhas hrun (sylc fgc_cfgSet hRs hrg1) (Lsyl orl (Lsyl orl (Lsyl orl hrel))))) mm1-refine-value))))))))))))))))))
		(theorem F fgc_brIfN
			((bound c k v ls fs u m sp fp cp w fn cb g z bt a p f j q set)
				(G (wff c k v ls fs u m sp fp cp w fn cb g z bt a p f j q)) (M B D S I R class) (d set)
				(hH #"G -> fg_hyp M B D") (hS #"G -> S = ws_run c k v ls fs u m")
				(hd #"G -> d = fe_cfg c sp fp cp u w")
				(hw #"G -> fe_world word_V (fe_prog M) B w /\ fg_hr M m w") (hrg #"G -> fe_regs sp fp cp u")
				(hfs #"G -> ~ fs = mz") (hF #"G -> fg_fctx M B D w fs fn fp cb u")
				(hL #"G -> fg_locs w (fg_lt fn) v fp")
				(hX
					#"G -> fg_lctx M D fn (fg_tb fn fp) (pAdd cb D) w cb (pAdd fp (ws_len (fg_lt fn))) ls g z cp bt")
				(hct #"G -> fg_ct (ws_funcs M) (fg_lt fn) (ws_results fn) D g c a z p")
				(hle #"G -> ws_le (pAdd bt p) (fg_tb fn fp)") (hsg #"G -> fg_seg w a k bt")
				(hsp #"G -> sp = pAdd bt (ws_len k)") (hsub #"G -> c e. fe_sub M")
				(hc #"G -> c = ws_cons (ws_inst ws_tBrIf I) R") (hf #"G -> ws_nth g I f")
				(ha #"G -> a = seq_cons mz (ws_app f j)") (hj #"G -> ws_tys j")
				(hq #"G -> fg_der (ws_funcs M) (fg_lt fn) (ws_results fn) D (ws_jdg g R (ws_app f j) z q)")
				(hz #"G -> ~ ws_at k mz = mz"))
			#"G -> fg_ok M B D S d"
			(mm1-proof
				(mm1-focus
					(tac-bind (tac-bind (fgc-brif-pre) mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (tac-bind (mm1-formula #"G -> ~ fg_word mz (ws_at k mz) = mz") (lambda (%v32) (mm1-have 'hXne %v32 '(mtd hz (exp (mpbid (sylc fg_wordInj (anwl hvt) (La1i (ax_mp (ax_mp mEqId orl) fg_vtZero))) (mEqTrd anr (La1i (ax_mp fg_wordZero Teqcom))))))))) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (mm1-have 'hrun (irt-app 'fe_rBrIfNz 'hblk 'hCs 'hd1 'hrg 'he1 'hw1 (list 'Lsyl (irt-pj 5 4) 'hpop) '(Lsyl fg_wordVt hvt) 'hXne 'hRs 'hBrSet '(Lsyl fg_hasSub hRsub) '(Lsyl fg_hasSub hBrs))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_next M B S = ws_run (fe_brCode I R) (ws_pop k) v ls fs u m") (lambda (%v33) (mm1-have 'hnz %v33 '(mEqTrd hnx (mEqTrd (Lsyl ws_ifF hne) (mEqTrd (Lsyl ws_ifF (mtd hz (exp (mEqTrd (anwl (opsSym hv0)) anr)))) (La1i (ws_runEq (ws_prEq (ws_prEq mEqId ws_getImmR) ws_getRestR) (ws_popEq ws_getStack) ws_getVars ws_getLabels ws_getFrames ws_getUsed ws_getMem)))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'nLA '(Lsyl fgl_isSeqLen hAseq)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_len a = ms (ws_len (ws_app f j))") (lambda (%v34) (mm1-have 'hlena %v34 '(mEqTrd (Lsyl ws_lenEq ha) (sylc fg_lenCons (La1i (ws_natSet pZeroNat)) hAseq))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_le (ws_len (ws_app f j)) p") (lambda (%v35) (mm1-have 'hlenp %v35 (irt-app 'ordTrans 'nLA '(mpbid (Lsyl fgc_ltCongR (opsSym hlena)) (Lsyl ordLtSuccSelf nLA)) 'hlep)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hle1 '(fgl_leTr (sylc pAddNat pbt nLA) (sylc pAddNat pbt pp) (fgc_leAdd pbt nLA pp hlenp) hle)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hact (irt-app 'fgc_actIP 'hfs 'hF 'hL 'hX (irt-app 'fg_ctBrCode 'hRs 'hf 'hj) 'hle1 'hseg1 'hBrs 'hAs '(Lsyl ws_natSet nLA))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hrel (irt-app 'fgc_relI 'hBrSet 'hks '(Lsyl ws_natSet n1) 'hnz 'hw 'hrg1 'hact)) mm1-refine-value) (lambda (%_) (tac-bind (refine '(!! fgc_okGo aux1 hhas hrun (sylc fgc_cfgSet hBrSet hrg1) (Lsyl orl (Lsyl orl (Lsyl orl hrel))))) mm1-refine-value))))))))))))))))))))))))
		(theorem F fgc_brIfC
			((bound c k v ls fs u m sp fp cp w fn cb g z bt a p f j q set)
				(G (wff c k v ls fs u m sp fp cp w fn cb g z bt a p f j q)) (M B D S I R class) (d set)
				(hH #"G -> fg_hyp M B D") (hS #"G -> S = ws_run c k v ls fs u m")
				(hd #"G -> d = fe_cfg c sp fp cp u w")
				(hw #"G -> fe_world word_V (fe_prog M) B w /\ fg_hr M m w") (hrg #"G -> fe_regs sp fp cp u")
				(hfs #"G -> ~ fs = mz") (hF #"G -> fg_fctx M B D w fs fn fp cb u")
				(hL #"G -> fg_locs w (fg_lt fn) v fp")
				(hX
					#"G -> fg_lctx M D fn (fg_tb fn fp) (pAdd cb D) w cb (pAdd fp (ws_len (fg_lt fn))) ls g z cp bt")
				(hct #"G -> fg_ct (ws_funcs M) (fg_lt fn) (ws_results fn) D g c a z p")
				(hle #"G -> ws_le (pAdd bt p) (fg_tb fn fp)") (hsg #"G -> fg_seg w a k bt")
				(hsp #"G -> sp = pAdd bt (ws_len k)") (hsub #"G -> c e. fe_sub M")
				(hc #"G -> c = ws_cons (ws_inst ws_tBrIf I) R") (hf #"G -> ws_nth g I f")
				(ha #"G -> a = seq_cons mz (ws_app f j)") (hj #"G -> ws_tys j")
				(hq #"G -> fg_der (ws_funcs M) (fg_lt fn) (ws_results fn) D (ws_jdg g R (ws_app f j) z q)")
				(hqp #"G -> ws_le q p"))
			#"G -> fg_ok M B D S d"
			(list 'fgc_casesd
				(fgc-cat '(fgc_brIfZ)
					(fgc-aw '(hH hS hd hw hrg hfs hF hL hX hct hle hsg hsp hsub hc ha hq hqp)) '(anr))
				(fgc-cat '(fgc_brIfN) (fgc-aw fgc-bh) '(anr))))
		# Wrappers: unpack the relation; the root runs no instruction other than `call`
		(define (fgc-c0 i) (irt-pj 5 i))
		(define (fgc-b4 i) (list 'Lsyl (irt-pj 4 i) (fgc-c0 3)))
		(define (fgc-in8 i) (list 'Lsyl (irt-pj 8 i) (fgc-c0 5)))
		(define fgc-HC (list 'sylc 'Teqtr (list 'Lsyl 'Teqcom (list 'Lsyl 'fgc_codeOf (fgc-b4 1))) (fgc-c0 2)))
		(define (fgc-root ne)
			(list 'sylc 'absurd
				(irt-app 'fgc_rootNo '(Lsyl anr anll) (list 'La1i ne) (list 'Lsyl (irt-pj 4 1) 'anlr)) 'anr))
		# The activation hypotheses of a core lemma, from a context `u` levels above the unpacked one
		(define (fgc-base u)
			(map (lambda (p) (list 'Lsyl p u))
				(fgc-cat (list (fgc-c0 1) (fgc-b4 1) (fgc-b4 2) (fgc-b4 3) (fgc-b4 4) (fgc-c0 4))
					(map fgc-in8 '(1 2 3 4 5 6 7 8)) (list fgc-HC))))
		(define (fgc-wrap root act)
			(list 'exp (list 'exp (list 'Lmpd 'anlr (list 'Lsyl (list 'fgc_relE root act) '(iand anll anr))))))
		(theorem F pub fg_sBrIf ((M B D S I R class) (d set))
			#"fg_hyp M B D -> fg_rel M B D S d -> ws_code S = ws_cons (ws_inst ws_tBrIf I) R -> fg_ok M B D S d"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21)
				(fgc-wrap (fgc-root (list 'ax_mp (fev-nat 15) 'fgc_neSuc))
					(list 'Lmpd (list 'Lsyl 'fg_ctBrIf (list 'mpbid (list 'Lsyl 'fgc_ctC fgc-HC) (fgc-in8 4)))
						(list 'sem_eexd
							(list 'sem_eexd
								(list 'impd (list 'exp (list 'sem_eexd (list 'exp (fgc-cat '(fgc_brIfC) (fgc-base '(Lsyl anl anl)) (map (lambda (i) (list 'Lsyl (irt-pj 3 i) '(Lsyl anr anl))) '(1 2 3)) '((Lsyl anl anr) (Lsyl anr anr)))))))))))))))
