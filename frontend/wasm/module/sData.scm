# Transpiled once from R3.1.3/fg/sData.mm1 at 53d8059; this is the source
(define-library (frontend wasm module sData)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (frontend wasm module ty) F) frontend/wasm/module/ty:)
		(prefix (only (frontend wasm module arith) F) frontend/wasm/module/arith:)
		(prefix (only (frontend wasm module run2) F) frontend/wasm/module/run2:)
		(prefix (only (frontend wasm module shape) F) frontend/wasm/module/shape:)
		(prefix (only (frontend wasm module lay) F) frontend/wasm/module/lay:)
		(prefix (only (frontend wasm instr valid) F) frontend/wasm/instr/valid:)
		(prefix (only (frontend wasm module rebuild) F) frontend/wasm/module/rebuild:)
		(prefix (only (frontend wasm module sMemStore) F) frontend/wasm/module/sMemStore:)
		(only (model wasm core cong) ws-cc ws-cw ws-subst)
		(only (frontend wasm instr mem) fem-up)
		(only (frontend wasm module sMemStore) fgm-storePf fgm-storePf%m)
		(only (model yair irTyping) irt-app irt-pj)
		(only (model yair sumDen) nth)
		(only (frontend wasm module run2d) fgr-pfresh))
	(export F fgd-nat fgd-neq fes-pset fes-tw fes-tws fgd-KX fgd-KA fgd-x fgd-hr fgd-a fgd-pushGen fgd-iv fgd-pushGen2 fgd-pushBody fgd-pushBody%m fgd-pushPf fgd-rconst fgd-rconst%m fgd-opEq fgd-binPf fgd-eqPf fgd-eqzPf)
	(begin
		(define F (unit "frontend/wasm/module/sData"))
		(import-unit F frontend/wasm/module/ty:F)
		(import-unit F frontend/wasm/module/arith:F)
		(import-unit F frontend/wasm/module/run2:F)
		(import-unit F frontend/wasm/module/shape:F)
		(import-unit F frontend/wasm/module/lay:F)
		(import-unit F frontend/wasm/instr/valid:F)
		(import-unit F frontend/wasm/module/rebuild:F)
		(import-unit F frontend/wasm/module/sMemStore:F)
		# Updates of a typed cell exist (as R3.1.1 `fes_upEx`)
		(theorem F fgd_ltCongL ((A B C class)) #"A = B -> (paLT A C <-> paLT B C)"
			(mm1-proof (mm1-with-dummies (aux1) (ws-cw '(paLT A C) 'A))))
		(theorem F fgd_upI ((bound h i x set) (w d set) (H I X class))
			#"h = H /\ i = I /\ x = X /\ table_update w h i x d -> fe_up w H I X d"
			'(Lsyl iex @ Lsyl iex iex))
		(theorem F fgd_upCell ((bound d x set) (P class) (w h i a t n set))
			#"E. x (table_cell w h i x /\ ir_val word_V P t x) -> E. d table_update w h n a d"
			'(eex @ Lsyl (!! eex aux1 @ Lsyl table_updateExists anl) anl))
		(theorem F fgd_upCore ((bound d h t i x n a set) (P H E I X class) (w set))
			#"(h = H /\ t = E /\ A. i (wW word_V c64 i -> E. x (table_cell w h i x /\ ir_val word_V P t x))) /\ (finiteNat n /\ n = I) /\ paLT I word_mod64 /\ a = X -> E. d fe_up w H I X d"
			'(Lmpd
				(Lmpd
					(mpbird (La1i word_W64) @ iand (Lsyl anl anllr) @ mpbird
						(Lsyl fgd_ltCongL @ Lsyl anr anllr) @ Lsyl anr anl) @ Lsyl
					(get @ exp @ exp @ Lsyl fgd_upCell @ Lmpd (mpbird (Lsyl wWCong anll) anr)
						(Lsyl anr anl)) @ Lsyl anr an3l) @ eximd @ exp @ Lsyl fgd_upI @ iand
				(iand (iand (Lsyl anll @ Lsyl an3l anl) (Lsyl anr @ Lsyl anllr anl)) (Lsyl anr anl)) anr))
		(theorem F fgd_upEx ((bound d set) (P H E I X class) (w set))
			#"fe_cells word_V P H E w -> ws_w64 I -> ws_isSet X -> E. d fe_up w H I X d"
			'(eex @ eex @ impd @ sem_eexd @ exp @ exp @ sem_eexd @ exp (!! fgd_upCore _ aux1 aux2 aux3 aux4 aux5 aux6)))
		# Generic obligation: the block run writes one stack cell and jumps to `F`, tracked for the successor
		(theorem F fgd_relCong ((M B D S C E class)) #"C = E -> (fg_rel M B D S C <-> fg_rel M B D S E)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11) (ws-cw '(fg_rel M B D S C) 'C))))
		(theorem F fgd_wvOS ((P X class)) #"ws_w64 X -> fe_wv P fe_hOS X"
			'(Lsyl orl @ iand (La1i @ ax_mp (ax_mp (ax_mp (ax_mp (ax_mp mEqId orl) orl) orl) orl) orl) Lid))
		(theorem F fgd_ok1
			((bound o e b set) (G wff) (M B D S I X Mem class) (F (class e)) (d w set)
				(hh #"G -> yHas (ir_dom (fe_prog M)) d")
				(hr
					#"G -> (yRun (ir_den word_V (fe_prog M)) d o <-> E. e (fe_up w fe_hOS I X e /\ fe_go o F))")
				(hw #"G -> fe_world word_V (fe_prog M) B w") (hm #"G -> fg_hr M Mem w") (hi #"G -> ws_w64 I")
				(hx #"G -> ws_w64 X") (hf #"G -> ws_isSet F")
				(hS
					#"G -> fe_up w fe_hOS I X e -> fe_world word_V (fe_prog M) B e /\ fg_hr M Mem e -> b = F -> fg_rel M B D (ws_next M B S) b"))
			#"G -> fg_ok M B D S d"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind
								(mm1-formula #"G -> (yRun (ir_machine word_V (fe_prog M)) d o <-> E. e (fe_up w fe_hOS I X e /\ fe_go o F))")
								(lambda (%v3) (mm1-have 'hr2 %v3 '(syl5bb (ax_mp fe_validProg fe_machRun) hr))))
							mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (tac-bind (mm1-formula #"G -> E. o E. e (fe_up w fe_hOS I X e /\ fe_go o F)") (lambda (%v4) (mm1-have 'he %v4 `(Lsyl excom (Lmpd (Lmpd (Lsyl ws_natSet (Lsyl anl hx)) (Lmpd hi (Lsyl fgd_upEx (Lsyl ,(irt-pj 9 1) (Lsyl anl hw))))) (eximd (exp (Lmpd (Lsyl fgd_goEx (anwl hf)) (eximd (exp (iand anlr anr))))))))))) mm1-refine-value)
								(lambda (%_) (tac-bind (with-dummies (aux1 aux2) '(iand (sem_orN (sem_orN (Lsyl notnot1 hh) (nexd (sylibr notan2 (syld (bi1d hr2) (La1i (eex (Lsyl fek_goNotU anr))))))) (Lsyl notnot1 (Lmpd he (eximd (bi2d hr2))))) (iald (syld (bi1d hr2) (sem_eexd (exp (Lsyl (Lsyl orl orl) (Lmpd anrr (fgd_goJ (syl6 (Lsyl orr (Lsyl orl (Lsyl orl orl))) (Lmpd (iand (Lmpd (Lsyl fgd_wvOS (anwl hx)) (Lmpd (anwl hi) (Lmpd anrl (Lsyl fg_worldUp (anwl hw))))) (sylc fg_hrUp anrl (anwl hm))) (Lmpd anrl (anwl hS))))))))))))) mm1-refine-value))))))))
		# Congruences
		(theorem F fgd_relS ((M B D S S2 C class)) #"S = S2 -> (fg_rel M B D S C <-> fg_rel M B D S2 C)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11) (ws-cw '(fg_rel M B D S C) 'S))))
		(theorem F fgd_ctC ((F L R D G C C2 A Z P class))
			#"C = C2 -> (fg_ct F L R D G C A Z P <-> fg_ct F L R D G C2 A Z P)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (ws-cw '(fg_ct F L R D G C A Z P) 'C))))
		(theorem F fgd_upX ((H I X X2 class) (w e set)) #"X = X2 -> (fe_up w H I X e <-> fe_up w H I X2 e)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (ws-cw '(fe_up w H I X e) 'X))))
		(theorem F fgd_blkC ((P C C2 S T class)) #"C = C2 -> (fe_blk P C S T <-> fe_blk P C2 S T)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (ws-cw '(fe_blk P C S T) 'C))))
		(theorem F fgd_blkT ((P C S T T2 class)) #"T = T2 -> (fe_blk P C S T <-> fe_blk P C S T2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (ws-cw '(fe_blk P C S T) 'T))))
		# The code of a run state; a data instruction is not the root's code
		(theorem F fgd_codeOf ((S O I R C K V L F U Mem class))
			#"ws_code S = ws_cons (ws_inst O I) R -> S = ws_run C K V L F U Mem -> C = ws_cons (ws_inst O I) R"
			'(exp @ mEqTrd (La1i @ ax_mp ws_getCode Teqcom) @ mEqTrd
				(Lsyl (Lsyl ws_fstEq ws_sndEq) (Lsyl Teqcom anr)) anl))
		(theorem F fgd_notRoot ((S O I R C K V L F U Mem class))
			#"ws_code S = ws_cons (ws_inst O I) R -> ~ O = ws_tCall -> S = ws_run C K V L F U Mem -> ~ (C = fe_cInvoke \/ C = mz)"
			'(exp @ exp @ sem_orN
				(mtd anlr @ exp @ Lsyl anl @ Lsyl ws_prInj @ Lsyl anl @ Lsyl ws_prInj @ sylc Teqtr3
					(anwl @ sylc fgd_codeOf anll anr) anr)
				(mtd (La1i ws_prNe) @ exp @ sylc Teqtr3 (anwl @ sylc fgd_codeOf anll anr) anr)))
		# An unpacked running activation of `S` at configuration `d`
		(def F fgd_K ((M B D S class) (d c k v ls fs u m sp fp cp w fn cb g z bt a p set)) wff
			#"(S = ws_run c k v ls fs u m /\ d = fe_cfg c sp fp cp u w /\ (fe_world word_V (fe_prog M) B w /\ fg_hr M m w) /\ fe_regs sp fp cp u) /\ ~ fs = mz /\ (fg_fctx M B D w fs fn fp cb u /\ fg_locs w (fg_lt fn) v fp /\ fg_lctx M D fn (fg_tb fn fp) (pAdd cb D) w cb (pAdd fp (ws_len (fg_lt fn))) ls g z cp bt /\ fg_ct (ws_funcs M) (fg_lt fn) (ws_results fn) D g c a z p /\ ws_le (pAdd bt p) (fg_tb fn fp) /\ fg_seg w a k bt /\ sp = pAdd bt (ws_len k) /\ c e. fe_sub M)")
		# A step from a running activation: the root is excluded, the activation is unpacked
		(theorem F fgd_lift
			((bound c k v ls fs u m sp fp cp w fn cb g z bt a p set) (G wff) (M B D S O I R class) (d set)
				(hc #"G -> ws_code S = ws_cons (ws_inst O I) R") (ho #"G -> ~ O = ws_tCall")
				(h #"G /\ fgd_K M B D S d c k v ls fs u m sp fp cp w fn cb g z bt a p -> fg_ok M B D S d"))
			#"G -> fg_rel M B D S d -> fg_ok M B D S d"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
				`(sem_eexd @ sem_eexd @ sem_eexd @ sem_eexd @ sem_eexd @ sem_eexd @ sem_eexd @ sem_eexd @
					sem_eexd @ sem_eexd @ sem_eexd @ exp @ Lmpd anrr @ eord
					(exp @ Lmpd (Lsyl (eori (Lsyl orl anl) (Lsyl orr anl)) @ Lsyl ,(irt-pj 8 7) anr) @ Lsyl
						absurd @ Lmpd (Lsyl ,(irt-pj 4 1) @ Lsyl anrl anl) @ Lmpd (Lsyl ho @ Lsyl anl anl) @
						Lsyl fgd_notRoot @ Lsyl hc @ Lsyl anl anl)
					(exp @ Lmpd (Lsyl anr anr) @ sem_eexd @ sem_eexd @ sem_eexd @ sem_eexd @ sem_eexd @
						sem_eexd @ sem_eexd @ exp @ Lsyl h @ iand (Lsyl anl anll)
						(iand (iand (Lsyl anrl anll) (Lsyl anl anlr)) anr)))))
		# Tags differ; sets of configurations
		(define (fgd-nat n) (if (= n 0) 'pZeroNat (list 'pSuccNat (fgd-nat (- n 1)))))
		# `~ ms^a mz = ms^b mz` for numerals `a != b`
		(define (fgd-neq a b)
			(if (= a 0) (list 'ax_mp (fgd-nat (- b 1)) 'fgd_ne0)
				(if (= b 0) (list 'ax_mp (fgd-nat (- a 1)) 'pPeano1)
					(list 'ax_mp (fgd-neq (- a 1) (- b 1))
						(list 'ax_mp (fgd-nat (- b 1)) (list 'ax_mp (fgd-nat (- a 1)) 'fgd_succNe))))))
		(define (fes-pset a b) (list 'ax_mp b (list 'ax_mp a 'ir_pairIsSet)))
		(define fes-tw (fes-pset 'ir_czIsSet 'ir_n2IsSet))
		(define (fes-tws k tl) (if (= k 0) tl (fes-pset fes-tw (fes-tws (- k 1) tl))))
		(theorem F fgd_ne0 ((B class)) #"pNat B -> ~ mz = ms B"
			'(mtd pPeano1 (La1i Teqcom)))
		(theorem F fgd_succNe ((A B class)) #"pNat A -> pNat B -> ~ A = B -> ~ ms A = ms B"
			'(exp @ exp @ mtd anr (bi1d @ sylc pPeano2 anll anlr)))
		(theorem F fgd_neSub ((O X Y class)) #"O = X -> ~ X = Y -> ~ O = Y"
			'(exp @ mtd anr @ exp @ sylc Teqtr3 anll anr))
		(theorem F fgd_w64Cong ((A A2 class)) #"A = A2 -> (ws_w64 A <-> ws_w64 A2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (ws-cw '(ws_w64 A) 'A))))
		(theorem F fgd_upIdx ((H I I2 X class) (w e set)) #"I = I2 -> (fe_up w H I X e <-> fe_up w H I2 X e)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (ws-cw '(fe_up w H I X e) 'I))))
		(theorem F fgd_w64Set ((A class)) #"ws_w64 A -> ws_isSet A"
			'(Lsyl ws_natSet anl))
		(theorem F fgd_regsSet ((SP FP CP U T class))
			#"fe_regs SP FP CP U -> ws_isSet T -> ws_isSet (ir_pair SP (ir_pair FP (ir_pair CP (ir_pair U T))))"
			'(exp @ sylc ir_pairIsSet (Lsyl fgd_w64Set @ Lsyl an3l anl) @ sylc ir_pairIsSet
				(Lsyl fgd_w64Set @ Lsyl anllr anl) @ sylc ir_pairIsSet (Lsyl fgd_w64Set @ Lsyl anlr anl) @
				sylc ir_pairIsSet (Lsyl fgd_w64Set @ Lsyl anr anl) anr))
		(theorem F fgd_cfgSet ((Cv SP FP CP U class) (w set))
			#"ws_isSet Cv -> fe_regs SP FP CP U -> ws_isSet (fe_cfg Cv SP FP CP U w)"
			'(exp @ sylc ir_pairIsSet anl @ Lsyl
				(Lcom12 fgd_regsSet @ ir_pairIsSet ir_setIsSet ir_czIsSet) anr))
		(theorem F fgd_s0Set () #"ws_isSet fe_S0"
			(fes-tws 4 'ir_czIsSet))
		(theorem F fgd_hasCfg ((P Cv SP FP CP U class) (a w set))
			#"fe_has P Cv fe_S0 -> ws_isSet Cv -> fe_regs SP FP CP U -> a = fe_cfg Cv SP FP CP U w -> yHas (ir_dom P) a"
			`(exp @ exp @ exp
				,(irt-app 'fe_cfgHas '(La1i fgd_s0Set) (irt-pj 4 2)
					`(Lsyl (Lcom12 fgd_regsSet (ir_pairIsSet ir_setIsSet ir_czIsSet)) ,(irt-pj 4 3)) 'anr
					(irt-pj 4 1))))
		# The top frame: the running function, its frame within the used slots, the used slots within the budget
		(theorem F fgd_frame
			((G wff) (M B D Fs Fn Fp Cpb U class) (w set) (hfc #"G -> fg_fctx M B D w Fs Fn Fp Cpb U")
				(nfs #"G -> ~ Fs = mz"))
			#"G -> fg_fnOf M Fn /\ ws_le (pAdd Fp (ws_cost Fn)) U /\ ws_le U B"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
				`(Lmpd (sylc fg_fctxPop hfc nfs) @ sem_eexd @ sem_eexd @ sem_eexd @ sem_eexd @ exp @ Lsyl
					(iand (iand ,(irt-pj 8 1) ,(irt-pj 8 6)) ,(irt-pj 8 5)) @ Lsyl anr anr)))
		# A slot within the frame top of the running function is a 64-bit word
		(theorem F fgd_tbW64
			((G wff) (M B D Fs Fn Fp Cpb U X class) (w set) (hy #"G -> fg_hyp M B D") (nfs #"G -> ~ Fs = mz")
				(hfc #"G -> fg_fctx M B D w Fs Fn Fp Cpb U") (nX #"G -> pNat X")
				(hX #"G -> ws_le X (fg_tb Fn Fp)"))
			#"G -> ws_w64 X"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind (mm1-formula #"G -> fg_room M B D")
								(lambda (%v12) (mm1-have 'room %v12 `(Lsyl ,(irt-pj 5 4) hy))))
							mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (tac-bind (mm1-formula #"G -> fg_fnOf M Fn /\ ws_le (pAdd Fp (ws_cost Fn)) U /\ ws_le U B") (lambda (%v13) (mm1-have 'fr %v13 '(fgd_frame hfc nfs)))) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ~ Fn = mz /\ ws_sig (ws_params Fn) /\ ws_sig (ws_results Fn) /\ ws_tys (ws_locals Fn) /\ pNat (ws_peak Fn)") (lambda (%v14) (mm1-have 'vf %v14 `(sylc fg_validFn (Lsyl ,(irt-pj 5 1) hy) (Lsyl anll fr))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat Fp /\ pNat Cpb /\ pNat U /\ ws_le U B") (lambda (%v15) (mm1-have 'nfn %v15 `(sylc fg_fctxNum hfc (Lsyl ,(irt-pj 4 1) room))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat (fg_tb Fn Fp)") (lambda (%v16) (mm1-have 'ntb %v16 '(sylc fgl_leNatR nX hX)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pAdd (fg_tb Fn Fp) c2 = pAdd Fp (ws_cost Fn)") (lambda (%v17) (mm1-have 'te %v17 `(Lmpd (Lsyl ,(irt-pj 5 5) vf) (Lmpd (Lsyl fg_tysIsSeq (Lsyl ,(irt-pj 5 4) vf)) (Lmpd (Lsyl fg_tysIsSeq (Lsyl fg_tysSig (Lsyl ,(irt-pj 5 2) vf))) (Lsyl fg_tbCost (Lsyl an3l nfn)))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_le (fg_tb Fn Fp) (pAdd Fp (ws_cost Fn))") (lambda (%v18) (mm1-have 'l1 %v18 '(mpbid (sylc ws_leCong (La1i mEqId) te) (fgl_leAdd ntb (La1i fgl_nTwoNat)))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat (pAdd Fp (ws_cost Fn))") (lambda (%v19) (mm1-have 'nc %v19 '(sylc fgl_leNatR ntb l1)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_le X U") (lambda (%v20) (mm1-have 'l3 %v20 '(fgl_leTr nX nc (fgl_leTr nX ntb hX l1) (Lsyl anlr fr))))) mm1-refine-value) (lambda (%_) (tac-bind (with-dummies (aux1 aux2) '(Lmpd (fgl_leTr nX (Lsyl anlr nfn) l3 (Lsyl anr fr)) (Lmpd nX (Lsyl fg_roomW64 room)))) mm1-refine-value))))))))))))))))))))))
		(theorem F fgd_succ1 ((X class)) #"pNat X -> pAdd X (ms mz) = ms X"
			'(mEqTrd (sylc pAddS Lid (La1i pZeroNat)) (Lsyl Tsuceq (Lsyl pAdd0 Lid))))
		(theorem F fgd_w64Pred ((X class)) #"pNat X -> ws_w64 (pAdd X (ms mz)) -> ws_w64 X"
			'(exp @ iand anl @ Lmpd (mpbid (Lsyl fgd_ltCongL @ Lsyl fgd_succ1 anl) (Lsyl anr anr)) @ sylc
				ordTrans anl (Lsyl ordLtSuccSelf anl)))
		# A push step (`const`, `memory.size`, `local.get`): the block writes the word `X` of `Y : T` at `sp` and continues
		# with `R` at `sp + 1`, typed with peak `q` at most the old peak `P`
		(theorem F fgd_okPush
			((bound o e ls fs u m fp cp fn cb g z bt q set) (G (wff ls fs u m fp cp fn cb g z bt q))
				(M B D S R A K T Y X P V SP class) (W0 (class ls fs u m fp cp fn cb g z bt q)) (d w set)
				(hy #"G -> fg_hyp M B D") (hh #"G -> yHas (ir_dom (fe_prog M)) d")
				(hr
					#"G -> ws_w64 (pAdd W0 (ms mz)) -> (yRun (ir_den word_V (fe_prog M)) d o <-> E. e (fe_up w fe_hOS W0 X e /\ fe_go o (fe_cfg R (pAdd W0 (ms mz)) fp cp u e)))")
				(hw #"G -> fe_world word_V (fe_prog M) B w") (hm #"G -> fg_hr M m w")
				(hrg #"G -> fe_regs SP fp cp u") (nfs #"G -> ~ fs = mz")
				(hfc #"G -> fg_fctx M B D w fs fn fp cb u") (hlo #"G -> fg_locs w (fg_lt fn) V fp")
				(hlc
					#"G -> fg_lctx M D fn (fg_tb fn fp) (pAdd cb D) w cb (pAdd fp (ws_len (fg_lt fn))) ls g z cp bt")
				(hsg #"G -> fg_seg w A K bt") (hsp #"G -> W0 = pAdd bt (ws_len K)") (hTs #"G -> ws_isSet T")
				(hvt #"G -> fg_vt T Y") (hX #"G -> X = fg_word T Y")
				(hder #"G -> fg_der (ws_funcs M) (fg_lt fn) (ws_results fn) D (ws_jdg g R (seq_cons T A) z q)")
				(hq #"G -> ws_le q P") (hnP #"G -> pNat P") (hp #"G -> ws_le (pAdd bt P) (fg_tb fn fp)")
				(hR #"G -> R e. fe_sub M") (hnx #"G -> ws_next M B S = ws_run R (seq_cons Y K) V ls fs u m")
				(hV #"G -> ws_isSet V"))
			#"G -> fg_ok M B D S d"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind (mm1-formula #"G -> pNat B")
								(lambda (%v21) (mm1-have 'nB %v21 `(Lsyl ,(irt-pj 4 1) (Lsyl ,(irt-pj 5 4) hy)))))
							mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (tac-bind (mm1-formula #"G -> fg_fnOf M fn /\ ws_le (pAdd fp (ws_cost fn)) u /\ ws_le u B") (lambda (%v22) (mm1-have 'fr %v22 '(fgd_frame hfc nfs)))) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_tys (ws_results fn)") (lambda (%v23) (mm1-have 'hres %v23 `(Lsyl fg_tysSig (Lsyl ,(irt-pj 5 3) (sylc fg_validFn (Lsyl ,(irt-pj 5 1) hy) (Lsyl anll fr))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat fp /\ pNat cb /\ pNat u /\ ws_le u B") (lambda (%v24) (mm1-have 'nfn %v24 '(sylc fg_fctxNum hfc nB)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat (ws_len (fg_lt fn))") (lambda (%v25) (mm1-have 'nL %v25 '(Lsyl fgl_isSeqLen (Lsyl fg_tysIsSeq (Lsyl fg_stkTys (Lsyl anl (Lsyl fg_locsLen hlo)))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat bt") (lambda (%v26) (mm1-have 'nbt %v26 `(Lsyl ,(irt-pj 8 2) (Lmpd hres (Lmpd (sylc pAddNat (Lsyl an3l nfn) nL) (sylc fg_lctxNum hlc (Lsyl anllr nfn)))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fg_stk A K /\ ws_len K = ws_len A") (lambda (%v27) (mm1-have 'sl %v27 '(Lsyl fg_segLen hsg)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat (ws_len K)") (lambda (%v28) (mm1-have 'nK %v28 '(Lsyl fgl_stkLenNat (Lsyl anl sl))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fg_isSeq K") (lambda (%v29) (mm1-have 'sK %v29 '(Lsyl fgt_isSeqI (Lsyl fg_stkSeq (Lsyl anl sl)))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fg_isSeq A") (lambda (%v30) (mm1-have 'sA %v30 '(Lsyl fg_tysIsSeq (Lsyl fg_stkTys (Lsyl anl sl)))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat W0") (lambda (%v31) (mm1-have 'nsp %v31 '(mpbird (Lsyl bNatCong hsp) (sylc pAddNat nbt nK))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_len (seq_cons Y K) = ms (ws_len K)") (lambda (%v32) (mm1-have 'eYK %v32 '(sylc fg_lenCons (Lsyl fg_vtSet hvt) sK)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_len (seq_cons T A) = ms (ws_len A)") (lambda (%v33) (mm1-have 'eTA %v33 '(sylc fg_lenCons hTs sA)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pAdd W0 (ms mz) = pAdd bt (ws_len (seq_cons Y K))") (lambda (%v34) (mm1-have 'e1 %v34 '(mEqTrd (sylc pAddS nsp (La1i pZeroNat)) (mEqTrd (Lsyl Tsuceq (Lsyl pAdd0 nsp)) (mEqTrd (Lsyl Tsuceq hsp) (mEqTrd (Lsyl Teqcom (sylc pAddS nbt nK)) (sylc pAddEq (La1i mEqId) (Lsyl Teqcom eYK))))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_len (seq_cons Y K) = ws_len (seq_cons T A)") (lambda (%v35) (mm1-have 'eYA %v35 '(mEqTrd eYK (mEqTrd (Lsyl Tsuceq (Lsyl anr sl)) (Lsyl Teqcom eTA)))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_tys (seq_cons T A) /\ ws_tys z /\ pNat q /\ ws_le (ws_len (seq_cons T A)) q") (lambda (%v36) (mm1-have 'pk %v36 '(Lsyl fg_derPeak hder)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat q") (lambda (%v37) (mm1-have 'nq %v37 '(Lsyl anlr pk)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat (ws_len (seq_cons Y K))") (lambda (%v38) (mm1-have 'nYK %v38 '(mpbird (Lsyl bNatCong eYK) (Lsyl pSuccNat nK))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_le (pAdd bt (ws_len (seq_cons Y K))) (pAdd bt q)") (lambda (%v39) (mm1-have 'l1 %v39 '(mpbid (Lsyl fgb_ltR (sylc pAddS nbt nq)) (fgl_ltAdd nbt nYK (mpbird (sylc ws_leCong eYA (La1i mEqId)) (Lsyl anr pk))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_le (pAdd bt q) (pAdd bt P)") (lambda (%v40) (mm1-have 'l2 %v40 '(mpbid (Lsyl fgb_ltR (sylc pAddS nbt hnP)) (fgl_ltAdd nbt nq hq))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_le (pAdd bt (ws_len (seq_cons Y K))) (fg_tb fn fp)") (lambda (%v41) (mm1-have 'l4 %v41 '(fgl_leTr (sylc pAddNat nbt nYK) (sylc pAddNat nbt nq) l1 (fgl_leTr (sylc pAddNat nbt nq) (sylc pAddNat nbt hnP) l2 hp))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_w64 (pAdd W0 (ms mz))") (lambda (%v42) (mm1-have 'w1 %v42 '(mpbird (Lsyl fgd_w64Cong e1) (fgd_tbW64 hy nfs hfc (sylc pAddNat nbt nYK) l4))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_w64 W0") (lambda (%v43) (mm1-have 'hi %v43 '(sylc fgd_w64Pred nsp w1)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fe_regs (pAdd W0 (ms mz)) fp cp u") (lambda (%v44) (mm1-have 'rg1 %v44 '(iand (iand (iand w1 (Lsyl anllr hrg)) (Lsyl anlr hrg)) (Lsyl anr hrg))))) mm1-refine-value) (lambda (%_) (tac-bind (with-dummies (aux1 aux2 aux3) '(fgd_ok1 hh (Lmpd w1 hr) hw hm hi (mpbird (Lsyl fgd_w64Cong hX) (Lsyl fg_wordVt hvt)) (sylc fgd_cfgSet (Lsyl fgt_tySet hR) rg1) (exp (exp (exp (fgb_pushV2 (Lsyl nB an3l) (Lsyl hres an3l) (Lsyl nfs an3l) (Lsyl hfc an3l) (Lsyl hlo an3l) (Lsyl hlc an3l) (Lsyl hsg an3l) (Lsyl hvt an3l) (mpbid (Lsyl fgd_upX (Lsyl hX an3l)) (mpbid (Lsyl fgd_upIdx (Lsyl hsp an3l)) anllr)) anlr (Lsyl hder an3l) (Lsyl hq an3l) (Lsyl hnP an3l) (Lsyl hp an3l) (Lsyl hR an3l) (Lsyl hnx an3l) (Lsyl hV an3l) anr (Lsyl e1 an3l) (Lsyl rg1 an3l))))))) mm1-refine-value))))))))))))))))))))))))))))))))))))))))))))))))))))
		# In the unpacked context `fg_hyp /\ code /\ fgd_K`: its first part (state, configuration, world, registers) and the
		# activation; then a push step from the template proof `tmpl`, the inversion `ctinv`, its existential `exq`, the
		# block run `run` and the WASM rule `rule` (`SR` `IV` `CT` stand for the subcode facts, inversion and typing)
		(define fgd-KX '(Lsyl anll anr))
		(define fgd-KA '(Lsyl anr anr))
		# Index 3 is the world; `fgd-hr` its heap relation
		(define (fgd-x i)
			(if (= i 3) (list 'Lsyl 'anl (list 'Lsyl (irt-pj 4 3) fgd-KX)) (list 'Lsyl (irt-pj 4 i) fgd-KX)))
		(define fgd-hr (list 'Lsyl 'anr (list 'Lsyl (irt-pj 4 3) fgd-KX)))
		(define (fgd-a i) (list 'Lsyl (irt-pj 8 i) fgd-KA))
		(define-values (fgd-pushGen fgd-iv fgd-pushGen2 fgd-pushBody fgd-pushBody%m)
			(letrec
				((fgd-pushGen
						(lambda (tmpl ctinv wrap lift run hTs hvt hX rule)
							(mm1-lazy
								(tac-bind (tac-bind (mm1-call lift (fgd-a 6)) (lambda (%v45) (tac-bind (mm1-call lift (fgd-a 7)) (lambda (%v46) (tac-return (list %v45 %v46)))))) (lambda (%v47) (fgd-pushGen2 tmpl ctinv wrap lift run hTs hvt hX rule %v47))))))
					(fgd-iv
						(lambda (ctinv)
							(list 'Lsyl ctinv
								(list 'mpbid (list 'Lsyl 'fgd_ctC (list 'sylc 'fgd_codeOf 'anlr (fgd-x 1))) (fgd-a 4)))))
					(fgd-pushGen2
						(lambda (tmpl ctinv wrap lift run hTs hvt hX rule ex)
							(mm1-lazy
								(tac-bind (fgd-pushBody%m tmpl ctinv lift (lambda (p) p) run hTs hvt hX rule ex) (lambda (%v48) (mm1-call wrap (fgd-iv ctinv) %v48))))))
					(fgd-pushBody
						(lambda (tmpl ctinv lift liftF run hTs hvt hX rule ex)
							(let* ((E (list 'sylc 'fgd_codeOf 'anlr (fgd-x 1))) (SUB (fgd-a 8)))
								(let* ((CS (list 'mpbid (list 'Lsyl 'fek_elEq E) SUB)) (CT (list 'mpbid (list 'Lsyl 'fgd_ctC E) (fgd-a 4)))) (let* ((SR (list 'Lsyl 'fg_subRest CS)) (IV (list 'Lsyl ctinv CT))) (let* ((sb (lambda (t) (ws-subst t '(SR IV CT) (list SR IV CT)))) (Lw (lambda (p) (list 'Lsyl (lift p) 'anl)))) (let* ((BLK `(mpbid (Lsyl fgd_blkC (Lsyl Teqcom ,E)) (mpbid (Lsyl fgd_blkT ,(sb tmpl)) (Lsyl anr (sylc fg_blkSub anll ,CS))))) (NX `(mEqTrd (Lsyl ws_nextCong (mEqTrd ,(fgd-x 1) (ws_runEqd ,E (La1i mEqId) (La1i mEqId) (La1i mEqId) (La1i mEqId) (La1i mEqId) (La1i mEqId)))) (La1i ,rule))) (HH `(Lmpd ,(fgd-x 2) (Lmpd ,(fgd-x 4) (Lmpd (La1i ws_setSet) (Lsyl fgd_hasCfg (Lsyl fg_hasSub ,SUB))))))) `(fgd_okPush ,(lift 'anll) ,(lift HH) (exp ,(run BLK SR IV Lw)) ,(lift (fgd-x 3)) ,(lift fgd-hr) ,(lift (fgd-x 4)) ,(lift '(Lsyl anlr anr)) ,(lift (fgd-a 1)) ,(lift (fgd-a 2)) ,(lift (fgd-a 3)) ,(sb (nth 0 ex)) ,(sb (nth 1 ex)) ,(sb hTs) ,(sb hvt) ,(sb hX) ,(liftF 'anrl) ,(liftF 'anrr) ,(lift (list 'Lsyl 'anl (list 'Lsyl 'fg_ctPeak CT))) ,(lift (fgd-a 5)) ,(lift (list 'Lsyl 'anr SR)) ,(if (and (mm1-pair? rule) (mm1-equal? (car rule) 'NXF)) (sb (nth 1 rule)) (lift NX)) (La1i ws_setSet)))))))))
					(fgd-pushBody%m
						(lambda (tmpl ctinv lift liftF run hTs hvt hX rule ex)
							(mm1-lazy
								(let* ((E (list 'sylc 'fgd_codeOf 'anlr (fgd-x 1))) (SUB (fgd-a 8))) (let* ((CS (list 'mpbid (list 'Lsyl 'fek_elEq E) SUB)) (CT (list 'mpbid (list 'Lsyl 'fgd_ctC E) (fgd-a 4)))) (let* ((SR (list 'Lsyl 'fg_subRest CS)) (IV (list 'Lsyl ctinv CT))) (let* ((sb (lambda (t) (ws-subst t '(SR IV CT) (list SR IV CT)))) (Lw (mm1-efn (lambda (p) (mm1-lazy (tac-bind (mm1-call lift p) (lambda (%v50) (tac-return (list 'Lsyl %v50 'anl))))))))) (let* ((BLK `(mpbid (Lsyl fgd_blkC (Lsyl Teqcom ,E)) (mpbid (Lsyl fgd_blkT ,(sb tmpl)) (Lsyl anr (sylc fg_blkSub anll ,CS))))) (NX `(mEqTrd (Lsyl ws_nextCong (mEqTrd ,(fgd-x 1) (ws_runEqd ,E (La1i mEqId) (La1i mEqId) (La1i mEqId) (La1i mEqId) (La1i mEqId) (La1i mEqId)))) (La1i ,rule))) (HH `(Lmpd ,(fgd-x 2) (Lmpd ,(fgd-x 4) (Lmpd (La1i ws_setSet) (Lsyl fgd_hasCfg (Lsyl fg_hasSub ,SUB))))))) (tac-bind (mm1-call lift 'anll) (lambda (%u51) (tac-bind (mm1-call lift HH) (lambda (%u52) (tac-bind (mm1-call run BLK SR IV Lw) (lambda (%u53) (tac-bind (mm1-call lift (fgd-x 3)) (lambda (%u54) (tac-bind (mm1-call lift fgd-hr) (lambda (%u55) (tac-bind (mm1-call lift (fgd-x 4)) (lambda (%u56) (tac-bind (mm1-call lift '(Lsyl anlr anr)) (lambda (%u57) (tac-bind (mm1-call lift (fgd-a 1)) (lambda (%u58) (tac-bind (mm1-call lift (fgd-a 2)) (lambda (%u59) (tac-bind (mm1-call lift (fgd-a 3)) (lambda (%u60) (tac-bind (mm1-call liftF 'anrl) (lambda (%u61) (tac-bind (mm1-call liftF 'anrr) (lambda (%u62) (tac-bind (mm1-call lift (list 'Lsyl 'anl (list 'Lsyl 'fg_ctPeak CT))) (lambda (%u63) (tac-bind (mm1-call lift (fgd-a 5)) (lambda (%u64) (tac-bind (mm1-call lift (list 'Lsyl 'anr SR)) (lambda (%u65) (tac-bind (if (and (mm1-pair? rule) (mm1-equal? (car rule) 'NXF)) (tac-return (sb (nth 1 rule))) (mm1-call lift NX)) (lambda (%u66) (tac-return `(fgd_okPush ,%u51 ,%u52 (exp ,%u53) ,%u54 ,%u55 ,%u56 ,%u57 ,%u58 ,%u59 ,%u60 ,(sb (nth 0 ex)) ,(sb (nth 1 ex)) ,(sb hTs) ,(sb hvt) ,(sb hX) ,%u61 ,%u62 ,%u63 ,%u64 ,%u65 ,%u66 (La1i ws_setSet))))))))))))))))))))))))))))))))))))))))))))
				(values fgd-pushGen fgd-iv fgd-pushGen2 fgd-pushBody fgd-pushBody%m)))
		(define (fgd-pushPf tmpl ctinv exq run hTs hvt hX rule)
			(mm1-lazy
				(fgd-pushGen tmpl ctinv
					(lambda (iv b) `(Lmpd ,(ws-subst exq '(IV) (list iv)) (sem_eexd (exp ,b))))
					(lambda (p) (list 'anwl p)) run hTs hvt hX rule)))
		(define (fgd-rconst blk sr L Lw)
			(irt-app 'fe_rConst (Lw blk) '(La1i ws_setSet) (Lw (fgd-x 2)) (Lw (fgd-x 4))
				(list 'Lsyl 'anl (Lw (fgd-x 3))) L '(La1i mEqId) 'anr (list 'Lsyl 'anlr (Lw sr))
				(list 'Lsyl 'fg_hasSub (list 'Lsyl 'anr (Lw sr)))))
		(define (fgd-rconst%m blk sr L Lw)
			(mm1-lazy
				(tac-bind (mm1-call Lw blk)
					(lambda (%v71)
						(tac-bind (mm1-call Lw (fgd-x 2))
							(lambda (%v72)
								(tac-bind (mm1-call Lw (fgd-x 4)) (lambda (%v73) (tac-bind (tac-bind (mm1-call Lw (fgd-x 3)) (lambda (%v67) (tac-return (list 'Lsyl 'anl %v67)))) (lambda (%v74) (tac-bind (tac-bind (mm1-call Lw sr) (lambda (%v68) (tac-return (list 'Lsyl 'anlr %v68)))) (lambda (%v75) (tac-bind (tac-bind (tac-bind (mm1-call Lw sr) (lambda (%v69) (tac-return (list 'Lsyl 'anr %v69)))) (lambda (%v70) (tac-return (list 'Lsyl 'fg_hasSub %v70)))) (lambda (%v76) (tac-return (irt-app 'fe_rConst %v71 '(La1i ws_setSet) %v72 %v73 %v74 L '(La1i mEqId) 'anr %v75 %v76))))))))))))))))
		# `i64.const`
		(theorem F fgd_cC64
			((bound c k v ls fs u m sp fp cp w fn cb g z bt a p set) (M B D S I R class) (d set))
			#"fg_hyp M B D /\ ws_code S = ws_cons (ws_inst ws_tC64 I) R /\ fgd_K M B D S d c k v ls fs u m sp fp cp w fn cb g z bt a p -> fg_ok M B D S d"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5)
					(fgd-pushPf '(sylc fg_tmplC64 (Lsyl anllr SR) (Lsyl anlr SR)) 'fg_ctC64 '(Lsyl anr IV)
						(mm1-efn
							(lambda (blk sr iv Lw)
								(mm1-lazy
									(tac-bind (tac-bind (mm1-call Lw iv) (lambda (%v77) (tac-return (list 'Lsyl 'anl %v77)))) (lambda (%v78) (fgd-rconst%m blk sr %v78 Lw))))))
						'(La1i (ws_natSet (pSuccNat pZeroNat))) '(anwl (Lsyl fg_vt64 (Lsyl anl IV)))
						'(La1i (ax_mp fg_word64 Teqcom))
						'(ax_mp ws_ruleConst (ax_mp (ws_doC64 ws_runLive ws_getCode) Teqtr))))))
		(theorem F fg_sC64 ((M B D S I R class) (d set))
			#"fg_hyp M B D -> fg_rel M B D S d -> ws_code S = ws_cons (ws_inst ws_tC64 I) R -> fg_ok M B D S d"
			`(exp @ exp @ Lmpd anlr @ Lsyl (!! fgd_lift aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 anr (La1i ,(fgd-neq 1 16)) fgd_cC64) @ iand anll anr))
		# The literal of an i32 is its word
		(theorem F fgd_isSetCong ((A A2 class)) #"A = A2 -> (ws_isSet A <-> ws_isSet A2)"
			(mm1-proof (mm1-with-dummies (aux1) (ws-cw '(ws_isSet A) 'A))))
		(theorem F fgd_l32 ((I class)) #"ws_w32 I -> fe_set (fe_l32 I) = fg_word mz I"
			'(mEqTrd
				(Lsyl fg_setId @ mpbird
					(Lsyl fgd_isSetCong @ mEqTrd (Lsyl fg_l32 anl) (La1i @ ax_mp fg_word32 Teqcom))
					(Lsyl fgd_w64Set @ Lsyl fg_wordVt fg_vt32))
				(mEqTrd (Lsyl fg_l32 anl) (La1i @ ax_mp fg_word32 Teqcom))))
		(theorem F fgd_l32W ((I class)) #"ws_w32 I -> ws_w64 (fe_set (fe_l32 I))"
			'(mpbird (Lsyl fgd_w64Cong fgd_l32) (Lsyl fg_wordVt fg_vt32)))
		# `i32.const`
		(theorem F fgd_cC32
			((bound c k v ls fs u m sp fp cp w fn cb g z bt a p set) (M B D S I R class) (d set))
			#"fg_hyp M B D /\ ws_code S = ws_cons (ws_inst ws_tC32 I) R /\ fgd_K M B D S d c k v ls fs u m sp fp cp w fn cb g z bt a p -> fg_ok M B D S d"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
					(fgd-pushPf '(sylc fg_tmplC32 (Lsyl anllr SR) (Lsyl anlr SR)) 'fg_ctC32 '(Lsyl anr IV)
						(mm1-efn
							(lambda (blk sr iv Lw)
								(mm1-lazy
									(tac-bind (tac-bind (tac-bind (mm1-call Lw iv) (lambda (%v80) (tac-return (list 'Lsyl 'anl %v80)))) (lambda (%v81) (tac-return (list 'Lsyl 'fgd_l32W %v81)))) (lambda (%v82) (fgd-rconst%m blk sr %v82 Lw))))))
						'(La1i (ws_natSet pZeroNat)) '(anwl (Lsyl fg_vt32 (Lsyl anl IV)))
						'(anwl (Lsyl fgd_l32 (Lsyl anl IV)))
						'(ax_mp ws_ruleConst (ax_mp (ws_doC32 ws_runLive ws_getCode) Teqtr))))))
		(theorem F fg_sC32 ((M B D S I R class) (d set))
			#"fg_hyp M B D -> fg_rel M B D S d -> ws_code S = ws_cons (ws_inst ws_tC32 I) R -> fg_ok M B D S d"
			`(exp @ exp @ Lmpd anlr @ Lsyl (!! fgd_lift aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 anr (La1i ,(fgd-neq 0 16)) fgd_cC32) @ iand anll anr))
		# `memory.size`
		(theorem F fgd_cSize
			((bound c k v ls fs u m sp fp cp w fn cb g z bt a p set) (M B D S I R class) (d set))
			#"fg_hyp M B D /\ ws_code S = ws_cons (ws_inst ws_tSize I) R /\ fgd_K M B D S d c k v ls fs u m sp fp cp w fn cb g z bt a p -> fg_ok M B D S d"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(let* ((P32 (list 'Lsyl 'fg_validPages (list 'Lsyl (irt-pj 5 1) 'anll))))
						(fgd-pushPf '(sylc fg_tmplSize (Lsyl anllr SR) (Lsyl anlr SR)) 'fg_ctSize 'IV
							(mm1-efn
								(lambda (blk sr iv Lw)
									(mm1-lazy (tac-bind (tac-bind (mm1-call Lw P32) (lambda (%v83) (tac-return (list 'Lsyl 'fgd_l32W %v83)))) (lambda (%v84) (fgd-rconst%m blk sr %v84 Lw))))))
							'(La1i (ws_natSet pZeroNat)) `(anwl (Lsyl fg_vt32 ,P32)) `(anwl (Lsyl fgd_l32 ,P32))
							'(ax_mp ws_ruleSize (ax_mp (ws_doSize ws_runLive ws_getCode) Teqtr)))))))
		(theorem F fg_sSize ((M B D S I R class) (d set))
			#"fg_hyp M B D -> fg_rel M B D S d -> ws_code S = ws_cons (ws_inst ws_tSize I) R -> fg_ok M B D S d"
			`(exp @ exp @ Lmpd anlr @ Lsyl (!! fgd_lift aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 anr (La1i ,(fgd-neq 20 16)) fgd_cSize) @ iand anll
				anr))
		# A local index and its slot are 64-bit words
		(theorem F fgd_getNum
			((G wff) (M B D Fs Fn Fp Cpb U V I T class) (w set) (hy #"G -> fg_hyp M B D")
				(nfs #"G -> ~ Fs = mz") (hfc #"G -> fg_fctx M B D w Fs Fn Fp Cpb U")
				(hlo #"G -> fg_locs w (fg_lt Fn) V Fp") (hn #"G -> ws_nth (fg_lt Fn) I T"))
			#"G -> ws_w64 I /\ ws_w64 (pAdd Fp I)"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind (mm1-formula #"G -> pNat Fp")
								(lambda (%v85) (mm1-have 'nfp %v85 `(Lsyl an3l (sylc fg_fctxNum hfc (Lsyl ,(irt-pj 4 1) (Lsyl ,(irt-pj 5 4) hy)))))))
							mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (tac-bind (mm1-formula #"G -> fg_isSeq (fg_lt Fn)") (lambda (%v86) (mm1-have 'sL %v86 '(Lsyl fg_tysIsSeq (Lsyl fg_stkTys (Lsyl anl (Lsyl fg_locsLen hlo))))))) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat I /\ paLT I (ws_len (fg_lt Fn)) /\ ws_isSet T") (lambda (%v87) (mm1-have 'nt %v87 '(sylc fg_nthNat sL hn)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat I") (lambda (%v88) (mm1-have 'nI %v88 '(Lsyl anll nt)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat (ws_len (fg_lt Fn))") (lambda (%v89) (mm1-have 'nL %v89 '(Lsyl fgl_isSeqLen sL)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat (ws_peak Fn)") (lambda (%v90) (mm1-have 'npk %v90 `(Lsyl ,(irt-pj 5 5) (sylc fg_validFn (Lsyl ,(irt-pj 5 1) hy) (Lsyl anll (fgd_frame hfc nfs))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat (pAdd Fp (ws_len (fg_lt Fn)))") (lambda (%v91) (mm1-have 'nFL %v91 '(sylc pAddNat nfp nL)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat (pAdd Fp I)") (lambda (%v92) (mm1-have 'nFI %v92 '(sylc pAddNat nfp nI)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_le (pAdd Fp I) (pAdd Fp (ws_len (fg_lt Fn)))") (lambda (%v93) (mm1-have 'le1 %v93 '(fgl_ltLe nFI (Lsyl pSuccNat nFL) (fgl_ltAdd nfp nI (Lsyl anlr nt)) (fgl_leSuc nFL))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_le (pAdd Fp I) (fg_tb Fn Fp)") (lambda (%v94) (mm1-have 'le3 %v94 '(fgl_leTr nFI nFL le1 (fgl_leAdd nFL npk))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_le I (pAdd Fp I)") (lambda (%v95) (mm1-have 'le4 %v95 '(mpbid (sylc ws_leCong (La1i mEqId) (Daddcom nI nfp)) (fgl_leAdd nI nfp))))) mm1-refine-value) (lambda (%_) (tac-bind (with-dummies (aux1 aux2) '(iand (fgd_tbW64 hy nfs hfc nI (fgl_leTr nI nFI le4 le3)) (fgd_tbW64 hy nfs hfc nFI le3))) mm1-refine-value))))))))))))))))))))))))))
		# `local.get`
		(theorem F fgd_cGet
			((bound c k v ls fs u m sp fp cp w fn cb g z bt a p set) (M B D S I R class) (d set))
			#"fg_hyp M B D /\ ws_code S = ws_cons (ws_inst ws_tGet I) R /\ fgd_K M B D S d c k v ls fs u m sp fp cp w fn cb g z bt a p -> fg_ok M B D S d"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(let* ((lift (lambda (p) (list 'anwl (list 'anwl p)))))
						(let*
							((LR (list 'sylc 'fg_locsRead (lift (fgd-a 2)) 'anlr))
								(GN
									(list 'fgd_getNum (lift 'anll) (lift '(Lsyl anlr anr)) (lift (fgd-a 1)) (lift (fgd-a 2)) 'anlr)))
							(fgd-pushGen '(sylc fg_tmplGet (Lsyl anllr SR) (Lsyl anlr SR)) 'fg_ctGet
								(lambda (iv b)
									`(Lmpd ,iv (sem_eexd (exp (Lmpd (Lsyl anr anr) (Lsyl (sem_eexd (exp ,b)) (iand anl (Lsyl anl anr))))))))
								lift
								(mm1-efn
									(lambda (blk sr iv Lw) (mm1-lazy (tac-bind (mm1-call Lw blk) (lambda (%v100) (tac-bind (mm1-call Lw (fgd-x 2)) (lambda (%v101) (tac-bind (mm1-call Lw (fgd-x 4)) (lambda (%v102) (tac-bind (tac-bind (mm1-call Lw (fgd-x 3)) (lambda (%v96) (tac-return (list 'Lsyl 'anl %v96)))) (lambda (%v103) (tac-bind (tac-bind (mm1-call Lw sr) (lambda (%v97) (tac-return (list 'Lsyl 'anlr %v97)))) (lambda (%v104) (tac-bind (tac-bind (tac-bind (mm1-call Lw sr) (lambda (%v98) (tac-return (list 'Lsyl 'anr %v98)))) (lambda (%v99) (tac-return (list 'Lsyl 'fg_hasSub %v99)))) (lambda (%v105) (tac-return (irt-app 'fe_rGet %v100 '(La1i ws_setSet) %v101 %v102 %v103 (list 'Lsyl 'anl (list 'Lsyl GN 'anl)) '(La1i mEqId) (list 'Lsyl 'anr (list 'Lsyl GN 'anl)) (list 'Lsyl 'anr (list 'Lsyl LR 'anl)) (list 'Lsyl 'fg_wordVt (list 'Lsyl 'anll (list 'Lsyl LR 'anl))) '(La1i mEqId) 'anr %v104 %v105)))))))))))))))))
								'(La1i ws_setSet) (list 'Lsyl 'anll LR) '(La1i mEqId)
								'(ax_mp ws_ruleGet (ax_mp (ws_doGet ws_runLive ws_getCode) Teqtr))))))))
		(theorem F fg_sGet ((M B D S I R class) (d set))
			#"fg_hyp M B D -> fg_rel M B D S d -> ws_code S = ws_cons (ws_inst ws_tGet I) R -> fg_ok M B D S d"
			`(exp @ exp @ Lmpd anlr @ Lsyl (!! fgd_lift aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 anr (La1i ,(fgd-neq 10 16)) fgd_cGet) @ iand anll anr))
		# Numbers of the activation: locals base and control base, the label context's numbers
		(theorem F fgd_lcN
			((G wff) (M B D Fs Fn Fp Cpb U V Ls Gl Z Cp Bt class) (w set) (hy #"G -> fg_hyp M B D")
				(nfs #"G -> ~ Fs = mz") (hfc #"G -> fg_fctx M B D w Fs Fn Fp Cpb U")
				(hlo #"G -> fg_locs w (fg_lt Fn) V Fp")
				(hlc
					#"G -> fg_lctx M D Fn (fg_tb Fn Fp) (pAdd Cpb D) w Cpb (pAdd Fp (ws_len (fg_lt Fn))) Ls Gl Z Cp Bt"))
			#"G -> (pNat Fp /\ pNat Cpb /\ pNat (ws_len (fg_lt Fn))) /\ (pNat Cp /\ pNat Bt /\ ws_le Cpb Cp /\ ws_le (pAdd Fp (ws_len (fg_lt Fn))) Bt /\ fg_isSeq Gl /\ ws_tys Z /\ pAdd Cp (ms mz) = pAdd Cpb (ws_len Gl) /\ (~ Ls = mz -> ws_le Cp (pAdd Cpb D)))"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind (mm1-formula #"G -> pNat Fp /\ pNat Cpb /\ pNat U /\ ws_le U B")
								(lambda (%v106) (mm1-have 'nfn %v106 `(sylc fg_fctxNum hfc (Lsyl ,(irt-pj 4 1) (Lsyl ,(irt-pj 5 4) hy))))))
							mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (tac-bind (mm1-formula #"G -> pNat (ws_len (fg_lt Fn))") (lambda (%v107) (mm1-have 'nL %v107 '(Lsyl fgl_isSeqLen (Lsyl fg_tysIsSeq (Lsyl fg_stkTys (Lsyl anl (Lsyl fg_locsLen hlo)))))))) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_tys (ws_results Fn)") (lambda (%v108) (mm1-have 'hres %v108 `(Lsyl fg_tysSig (Lsyl ,(irt-pj 5 3) (sylc fg_validFn (Lsyl ,(irt-pj 5 1) hy) (Lsyl anll (fgd_frame hfc nfs)))))))) mm1-refine-value) (lambda (%_) (tac-bind (with-dummies (aux1 aux2) '(iand (iand (iand (Lsyl an3l nfn) (Lsyl anllr nfn)) nL) (Lmpd hres (Lmpd (sylc pAddNat (Lsyl an3l nfn) nL) (sylc fg_lctxNum hlc (Lsyl anllr nfn)))))) mm1-refine-value))))))))))
		(theorem F fgd_setRun ((O I R K V L F U Mem class))
			#"ws_cSet (ws_run (ws_cons (ws_inst O I) R) K V L F U Mem) = ws_run R (ws_pop K) (seq_write V I (bytes_one (ws_at K mz)) (ms mz)) L F U Mem"
			'(ws_runEq ws_getRestR (ws_popEq ws_getStack)
				(ws_writeEq ws_getVars ws_getImmR (seq_oneCong (ws_atEq ws_getStack mEqId))) ws_getLabels
				ws_getFrames ws_getUsed ws_getMem))
		# A load writes the unsigned byte over the address, or traps with the old memory
		(theorem F fgd_cLoad
			((bound c k v ls fs u m sp fp cp w fn cb g z bt a p set) (M B D S I R class) (d set))
			#"fg_hyp M B D /\ ws_code S = ws_cons (ws_inst ws_tLoad I) R /\ fgd_K M B D S d c k v ls fs u m sp fp cp w fn cb g z bt a p -> fg_ok M B D S d"
			(mm1-proof
				(letrec ((lift (lambda (p) (fem-up p 2))))
					(letrec ((branch (lambda (p) (fem-up p 1))))
						(letrec ((lb (lambda (p) (branch (lift p)))))
							(let ((iv (fgd-iv 'fg_ctLoad)))
								(let ((off (list 'Lsyl 'anl iv))) (let ((ce (list 'sylc 'fgd_codeOf 'anlr (fgd-x 1)))) (let ((sub (list 'mpbid (list 'Lsyl 'fek_elEq ce) (fgd-a 8)))) (let ((sr (list 'Lsyl 'fg_subRest sub))) (let ((tmpl '(mEqTrd (sylc fg_tmplLoad (Lsyl anllr SR) (Lsyl anlr SR)) (Lsyl fgr_tLoad1 (Lsyl fgm_lit (Lsyl anl IV)))))) (let ((blk `(mpbid (Lsyl fgd_blkC (Lsyl Teqcom ,ce)) (mpbid (Lsyl fgd_blkT ,(ws-subst tmpl '(SR IV) (list sr iv))) (Lsyl anr (sylc fg_blkSub anll ,sub)))))) (let ((hh `(Lmpd ,(fgd-x 2) (Lmpd ,(fgd-x 4) (Lmpd (La1i ws_setSet) (Lsyl fgd_hasCfg (Lsyl fg_hasSub ,(fgd-a 8)))))))) (let ((nx `(Lsyl ws_nextCong (mEqTrd ,(fgd-x 1) (ws_runEqd ,ce (La1i mEqId) (La1i mEqId) (La1i mEqId) (La1i mEqId) (La1i mEqId) (La1i mEqId)))))) (let ((ln (list 'fgd_lcN 'anll '(Lsyl anlr anr) (fgd-a 1) (fgd-a 2) (fgd-a 3)))) (let ((nb (lift (list 'Lsyl (irt-pj 8 2) (list 'Lsyl 'anr ln))))) (let ((seg `(mpbid (Lsyl fgb_segA (Lsyl anl anlr)) ,(lift (fgd-a 6))))) (let ((pop `(Lmpd ,nb (Lmpd (Lsyl fg_tysIsSeq (Lsyl anr anlr)) (Lmpd (La1i (ws_natSet pZeroNat)) (Lsyl fg_segPop ,seg)))))) (letrec ((getp (lambda (i) (list 'Lsyl (irt-pj 5 i) pop)))) (let ((vt (getp 2))) (let ((sx (getp 5))) (let ((x32 (list 'Lsyl 'fg_vtI32 vt))) (let ((nk `(Lsyl fgl_stkLenNat (Lsyl anl (Lsyl fg_segLen ,sx))))) (let ((nw (list 'sylc 'pAddNat nb nk))) (let ((speq `(mEqTrd (Lsyl fgd_succ1 ,nw) (mEqTrd (Lsyl Teqcom (sylc pAddS ,nb ,nk)) (mEqTrd (sylc pAddEq (La1i mEqId) (Lsyl Teqcom ,(getp 3))) (Lsyl Teqcom ,(lift (fgd-a 7)))))))) (let ((w1 `(sylc fgd_w64Pred ,nw (mpbird (Lsyl fgd_w64Cong ,speq) (Lsyl an3l ,(lift (fgd-x 4))))))) (let ((inh `(Lsyl fgm_in ,(lb 'anll)))) (let ((hit (list 'mpbid inh 'anr))) (let ((miss (list 'mtd 'anr (list 'bi2d inh)))) (let ((ne `(sylc pAddNat (Lsyl anl ,x32) (Lsyl anl ,(lift off))))) (let ((hb `(Lmpd anr (sylc fgm_hrRead ,(lb fgd-hr) ,(branch ne))))) (letrec ((by (lambda (p) (branch (lb p))))) (let ((hby `(mpbird (Lsyl fem_hbCongB anr) ,(branch hb)))) (let ((wh `(Lsyl fg_vt32 (Lsyl fgm_read32 ,hby)))) (let ((nxhit `(mEqTrd ,(branch (list 'mEqTrd (lb nx) (list 'Lsyl 'fgm_loadHit hit))) (ws_runEqd (La1i mEqId) (sylc ws_consEq2 (Lsyl Teqcom anr) (La1i mEqId)) (La1i mEqId) (La1i mEqId) (La1i mEqId) (La1i mEqId) (La1i mEqId))))) (letrec ((run (lambda (blk sr iv Lw) (mm1-lazy (tac-bind (mm1-call Lw blk) (lambda (%v122) (tac-bind (tac-bind (mm1-call Lw (fgd-x 2)) (lambda (%v119) (tac-return (list 'mEqTrd %v119 (list 'Lsyl 'fgb_cfgSp (fem-up (list 'Lsyl 'Teqcom speq) 3)))))) (lambda (%v123) (tac-bind (tac-bind (mm1-call Lw (fgd-x 4)) (lambda (%v120) (tac-return (list 'mpbid (list 'Lsyl 'fgb_regsCong (fem-up (list 'Lsyl 'Teqcom speq) 3)) %v120)))) (lambda (%v124) (tac-bind (tac-bind (mm1-call Lw (fgd-x 3)) (lambda (%v121) (tac-return (list 'Lsyl 'anl %v121)))) (lambda (%v125) (tac-bind (mm1-call Lw (list 'Lsyl 'anlr sr)) (lambda (%v126) (tac-bind (mm1-call Lw (list 'Lsyl 'fg_hasSub (list 'Lsyl 'anr sr))) (lambda (%v127) (tac-bind (mm1-call Lw off) (lambda (%v128) (tac-return (irt-app 'fe_rLoadHit %v122 '(La1i ws_setSet) %v123 %v124 %v125 %v126 %v127 '(La1i mEqId) (fem-up w1 3) (fem-up (getp 4) 3) '(La1i (ax_mp fg_word32 Teqcom)) (fem-up (list 'Lsyl 'anl x32) 3) (fem-up (list 'Lsyl 'anr x32) 3) %v128 '(La1i mEqId) '(La1i fe_hzW) (fem-up 'anr 2) (branch hby) '(La1i (ax_mp fg_word32 Teqcom)))))))))))))))))))))) (tac-bind (fgd-pushBody%m tmpl 'fg_ctLoad by (lambda (p) (fem-up p 2)) (mm1-efn run) '(La1i (ws_natSet pZeroNat)) wh '(La1i mEqId) (list 'NXF nxhit) (list (fem-up sx 2) '(La1i mEqId))) (lambda (good) (let ((bad (list 'fgm_okMiss (lb hh) (irt-app 'fe_rLoadMiss (lb blk) '(La1i ws_setSet) (lb (fgd-x 2)) (lb (fgd-x 4)) (lb (list 'Lsyl 'anlr sr)) (branch speq) (branch w1) (branch (getp 4)) '(La1i (ax_mp fg_word32 Teqcom)) (branch (list 'Lsyl 'anl x32)) (branch (list 'Lsyl 'anr x32)) (lb off) '(La1i mEqId) '(La1i fe_hzW) 'anr) (list 'mEqTrd (lb nx) (list 'Lsyl 'fgm_loadMiss miss))))) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19) `(Lmpd (Lsyl anr ,iv) (sem_eexd (exp (Lmpd (Lsyl anr anr) (Lsyl (sem_eexd (exp (casesd (exp (Lmpd (Lsyl ws_natSet (Lsyl anl (Lsyl fgm_read32 ,hb))) (!! sem_eexd y (exp ,good)))) (exp ,bad)))) (iand anl (Lsyl anl anr)))))))))))))))))))))))))))))))))))))))))))))))
		# `local.set`
		(theorem F fgd_cSet
			((bound c k v ls fs u m sp fp cp w fn cb g z bt a p set) (M B D S I R class) (d set))
			#"fg_hyp M B D /\ ws_code S = ws_cons (ws_inst ws_tSet I) R /\ fgd_K M B D S d c k v ls fs u m sp fp cp w fn cb g z bt a p -> fg_ok M B D S d"
			(mm1-proof
				(let*
					((lift (lambda (p) (list 'anwl (list 'anwl p))))
						(E (list 'sylc 'fgd_codeOf 'anlr (fgd-x 1))))
					(let*
						((CS (list 'mpbid (list 'Lsyl 'fek_elEq E) (fgd-a 8)))
							(CT (list 'mpbid (list 'Lsyl 'fgd_ctC E) (fgd-a 4))))
						(let*
							((SR (list 'Lsyl 'fg_subRest CS)) (IV (list 'Lsyl 'fg_ctSet CT))
								(NTH '(Lsyl anll anlr)) (AEQ '(Lsyl anlr anlr)) (TYS '(Lsyl anr anlr)))
							(let*
								((BLK `(mpbid (Lsyl fgd_blkC (Lsyl Teqcom ,E)) (mpbid (Lsyl fgd_blkT (sylc fg_tmplSet (Lsyl anllr ,SR) (Lsyl anlr ,SR))) (Lsyl anr (sylc fg_blkSub anll ,CS))))) (LN (list 'fgd_lcN (lift 'anll) (lift '(Lsyl anlr anr)) (lift (fgd-a 1)) (lift (fgd-a 2)) (lift (fgd-a 3)))) (GN (list 'fgd_getNum (lift 'anll) (lift '(Lsyl anlr anr)) (lift (fgd-a 1)) (lift (fgd-a 2)) NTH)) (SEG (list 'mpbid (list 'Lsyl 'fgb_segA AEQ) (lift (fgd-a 6)))))
								(let* ((NFP (list 'Lsyl 'anll (list 'Lsyl 'anl LN))) (NCB (list 'Lsyl 'anlr (list 'Lsyl 'anl LN))) (NL (list 'Lsyl 'anr (list 'Lsyl 'anl LN))) (NCP (list 'Lsyl (irt-pj 8 1) (list 'Lsyl 'anr LN))) (NBT (list 'Lsyl (irt-pj 8 2) (list 'Lsyl 'anr LN))) (B0BT (list 'Lsyl (irt-pj 8 4) (list 'Lsyl 'anr LN)))) (let* ((P1 `(Lmpd ,NBT (Lmpd (Lsyl fg_tysIsSeq ,TYS) (Lmpd (La1i ws_setSet) (Lsyl fg_segPop ,SEG))))) (NI (list 'Lsyl 'anl (list 'Lsyl 'anl GN))) (NFI (list 'Lsyl 'anl (list 'Lsyl 'anr GN))) (NB0 (list 'sylc 'pAddNat NFP NL))) (let* ((VT (list 'Lsyl (irt-pj 5 2) P1)) (LENK (list 'Lsyl (irt-pj 5 3) P1)) (CELL (list 'Lsyl (irt-pj 5 4) P1)) (SEG1 (list 'Lsyl (irt-pj 5 5) P1)) (LT1 `(fgl_ltAdd ,NFP ,NI (Lsyl anlr (sylc fg_nthNat (Lsyl fg_tysIsSeq (Lsyl fg_stkTys (Lsyl anl (Lsyl fg_locsLen ,(lift (fgd-a 2)))))) ,NTH))))) (let* ((NPK (list 'Lsyl 'fgl_stkLenNat (list 'Lsyl 'anl (list 'Lsyl 'fg_segLen SEG1)))) (LTB (list 'fgl_ltLe NFI NBT LT1 B0BT))) (let* ((NSP1 (list 'sylc 'pAddNat NBT NPK))) (let* ((EQSP `(mEqTrd (Lsyl fgd_succ1 ,NSP1) (mEqTrd (Lsyl Teqcom (sylc pAddS ,NBT ,NPK)) (mEqTrd (sylc pAddEq (La1i mEqId) (Lsyl Teqcom ,LENK)) (Lsyl Teqcom ,(lift (fgd-a 7)))))))) (let* ((W1 `(sylc fgd_w64Pred ,NSP1 (mpbird (Lsyl fgd_w64Cong ,EQSP) (Lsyl an3l ,(lift (fgd-x 4))))))) (let* ((RG1 `(iand (iand (iand ,W1 (Lsyl anllr ,(lift (fgd-x 4)))) (Lsyl anlr ,(lift (fgd-x 4)))) (Lsyl anr ,(lift (fgd-x 4))))) (NX `(mEqTrd (Lsyl ws_nextCong (mEqTrd ,(lift (fgd-x 1)) (ws_runEqd ,(lift E) (La1i mEqId) (La1i mEqId) (La1i mEqId) (La1i mEqId) (La1i mEqId) (La1i mEqId)))) (La1i (ax_mp fgd_setRun (ax_mp (ws_doSet ws_runLive ws_getCode) Teqtr))))) (HS (lambda (p) (list 'Lsyl p 'an3l)))) (let* ((LOC2 `(Lmpd anllr (Lmpd ,(HS NFP) (Lmpd ,(HS VT) (Lmpd ,(HS NTH) (Lsyl fg_locsWrite ,(HS (lift (fgd-a 2))))))))) (AF `(Lmpd (La1i fgb_noCtl) (Lmpd (a1d (Lsyl orr (fgl_leAdd ,(HS NFP) ,(HS NI)))) (Lmpd ,(HS NCB) (Lmpd (La1i pZeroNat) (Lmpd ,(HS NFP) (Lmpd (La1i pZeroNat) (Lmpd ,(HS NFI) (Lsyl fg_agrUp anllr))))))))) (AC `(Lmpd (La1i fgb_noCtl) (Lmpd (a1d (Lsyl orl ,(HS LT1))) (Lmpd ,(HS NCP) (Lmpd ,(HS NCB) (Lmpd ,(HS NBT) (Lmpd ,(HS NB0) (Lmpd ,(HS NFI) (Lsyl fg_agrUp anllr))))))))) (AS `(Lmpd (La1i fgb_noCtl) (Lmpd (a1d (Lsyl orl ,(HS LTB))) (Lmpd (La1i pZeroNat) (Lmpd (La1i pZeroNat) (Lmpd ,(HS NSP1) (Lmpd ,(HS NBT) (Lmpd ,(HS NFI) (Lsyl fg_agrUp anllr)))))))))) (refine `(Lmpd ,IV (!! sem_eexd aux1 (!! sem_eexd aux2 (exp (Lmpd (Lsyl anr anr) (Lsyl (!! sem_eexd aux3 (exp (!! fgd_ok1 aux5 aux6 aux4 ,(lift `(Lmpd ,(fgd-x 2) (Lmpd ,(fgd-x 4) (Lmpd (La1i ws_setSet) (Lsyl fgd_hasCfg (Lsyl fg_hasSub ,(fgd-a 8))))))) ,(irt-app 'fg_rSet (lift BLK) '(La1i ws_setSet) (lift (fgd-x 2)) (lift (fgd-x 4)) (list 'Lsyl 'anl (lift (fgd-x 3))) (list 'Lsyl 'anl GN) EQSP W1 CELL (list 'Lsyl 'fg_wordVt VT) '(La1i mEqId) (list 'Lsyl 'anr GN) (lift (list 'Lsyl 'anlr SR)) (list 'Lsyl 'fg_hasSub (lift (list 'Lsyl 'anr SR)))) ,(lift (fgd-x 3)) ,(lift fgd-hr) (Lsyl anr ,GN) (Lsyl fg_wordVt ,VT) (sylc fgd_cfgSet ,(lift (list 'Lsyl 'fgt_tySet (list 'Lsyl 'anr SR))) ,RG1) (exp (exp (exp (fgb_close2 ,(HS (lift '(Lsyl anlr anr))) (sylc fg_fctxAgr ,(HS (lift (fgd-a 1))) ,AF) ,LOC2 (Lmpd ,(HS NB0) (Lmpd ,(HS NCB) (sylc fg_lctxAgr ,(HS (lift (fgd-a 3))) ,AC))) (Lmpd ,AS (Lmpd ,(HS NBT) (Lsyl fg_segAgr ,(HS SEG1)))) ,(HS NBT) anlr ,(HS 'anrl) ,(HS 'anrr) ,(HS (lift (list 'Lsyl 'anl (list 'Lsyl 'fg_ctPeak CT)))) ,(HS (lift (fgd-a 5))) ,(HS (lift (list 'Lsyl 'anr SR))) ,(HS NX) (Lsyl fg_stkSet (Lsyl anl (Lsyl fg_locsLen ,LOC2))) anr (La1i mEqId) ,(HS RG1)))))))) (iand anl (Lsyl anl anr))))))))))))))))))))))))
		(theorem F fg_sSet ((M B D S I R class) (d set))
			#"fg_hyp M B D -> fg_rel M B D S d -> ws_code S = ws_cons (ws_inst ws_tSet I) R -> fg_ok M B D S d"
			`(exp @ exp @ Lmpd anlr @ Lsyl (!! fgd_lift aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 anr (La1i ,(fgd-neq 11 16)) fgd_cSet) @ iand anll anr))
		# Binary operators: the run of a binary data rule, congruences
		(theorem F fgd_binRun ((Y O I R K V L F U Mem class))
			#"ws_cBin Y (ws_run (ws_cons (ws_inst O I) R) K V L F U Mem) = ws_run R (seq_cons Y (ws_pop (ws_pop K))) V L F U Mem"
			'(ws_runEq ws_getRestR (seq_consCong (ws_popEq (ws_popEq ws_getStack))) ws_getVars ws_getLabels
				ws_getFrames ws_getUsed ws_getMem))
		(theorem F fgd_clIdx ((H I I2 X class) (w set)) #"I = I2 -> (fe_cl w H I X <-> fe_cl w H I2 X)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (ws-cw '(fe_cl w H I X) 'I))))
		(theorem F fgd_codeO ((S O O2 I R class))
			#"O = O2 -> (ws_code S = ws_cons (ws_inst O I) R <-> ws_code S = ws_cons (ws_inst O2 I) R)"
			(mm1-proof
				(ws-cw '(wceq (ws_code S) (ws_cons (ws_inst O I) R)) 'O)))
		(define (fgd-opEq op)
			(mm1-lazy
				(tac-bind (ws-cc (list op 'A 'B) 'A)
					(lambda (%u133)
						(tac-bind (ws-cc (list op 'A2 'B) 'B)
							(lambda (%u134) (tac-return `(exp (mEqTrd (Lsyl ,%u133 anl) (Lsyl ,%u134 anr))))))))))
		(theorem F fgd_a32Eq ((A B A2 B2 class)) #"A = A2 -> B = B2 -> ws_add32 A B = ws_add32 A2 B2"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (fgd-opEq 'ws_add32))))
		(theorem F fgd_a64Eq ((A B A2 B2 class)) #"A = A2 -> B = B2 -> ws_add64 A B = ws_add64 A2 B2"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (fgd-opEq 'ws_add64))))
		(theorem F fgd_s32Eq ((A B A2 B2 class)) #"A = A2 -> B = B2 -> ws_sub32 A B = ws_sub32 A2 B2"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (fgd-opEq 'ws_sub32))))
		(theorem F fgd_s64Eq ((A B A2 B2 class)) #"A = A2 -> B = B2 -> ws_sub64 A B = ws_sub64 A2 B2"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (fgd-opEq 'ws_sub64))))
		(define (fgd-binPf ctinv tmpl doThm opEq vtf sumf rlem TS TT US)
			(mm1-lazy
				(let*
					((lift (lambda (p) (list 'anwl (list 'anwl p))))
						(E (list 'sylc 'fgd_codeOf 'anlr (fgd-x 1))) (AEQ '(Lsyl anl anlr))
						(TYS '(Lsyl anr anlr)))
					(let*
						((LN
								(list 'fgd_lcN (lift 'anll) (lift '(Lsyl anlr anr)) (lift (fgd-a 1)) (lift (fgd-a 2)) (lift (fgd-a 3))))
							(SEG (list 'mpbid (list 'Lsyl 'fgb_segA AEQ) (lift (fgd-a 6)))))
						(let* ((NBT (list 'Lsyl (irt-pj 8 2) (list 'Lsyl 'anr LN))))
							(let*
								((P1 `(Lmpd ,NBT (Lmpd (Lsyl fg_tysIsSeq (Lsyl (fg_tysCons ,TT) ,TYS)) (Lmpd (La1i ,TS) (Lsyl fg_segPop ,SEG))))))
								(let* ((P2 `(Lmpd ,NBT (Lmpd (Lsyl fg_tysIsSeq ,TYS) (Lmpd (La1i ,TS) (Lsyl fg_segPop (Lsyl ,(irt-pj 5 5) ,P1))))))) (let* ((EQK (list 'Lsyl (irt-pj 5 1) P1)) (VTB (list 'Lsyl (irt-pj 5 2) P1)) (LENK (list 'Lsyl (irt-pj 5 3) P1)) (CELLB (list 'Lsyl (irt-pj 5 4) P1)) (SEG1 (list 'Lsyl (irt-pj 5 5) P1)) (VTA (list 'Lsyl (irt-pj 5 2) P2)) (LENPK (list 'Lsyl (irt-pj 5 3) P2)) (CELLA (list 'Lsyl (irt-pj 5 4) P2)) (SEG2 (list 'Lsyl (irt-pj 5 5) P2))) (let ((NPK (list 'Lsyl 'fgl_stkLenNat (list 'Lsyl 'anl (list 'Lsyl 'fg_segLen SEG1))))) (let ((NPPK (list 'Lsyl 'fgl_stkLenNat (list 'Lsyl 'anl (list 'Lsyl 'fg_segLen SEG2))))) (tac-bind (mm1-call vtf VTA VTB) (lambda (HVT) (let* ((NW0 (list 'sylc 'pAddNat NBT NPPK))) (let* ((EQ1 `(mEqTrd (Lsyl fgd_succ1 ,NW0) (mEqTrd (Lsyl Teqcom (sylc pAddS ,NBT ,NPPK)) (sylc pAddEq (La1i mEqId) (Lsyl Teqcom ,LENPK)))))) (let* ((EQ0 `(mEqTrd (sylc pAddEq ,EQ1 (La1i mEqId)) (mEqTrd (Lsyl fgd_succ1 (sylc pAddNat ,NBT ,NPK)) (mEqTrd (Lsyl Teqcom (sylc pAddS ,NBT ,NPK)) (mEqTrd (sylc pAddEq (La1i mEqId) (Lsyl Teqcom ,LENK)) (Lsyl Teqcom ,(lift (fgd-a 7)))))))) (V1EQ `(mEqTrd (La1i (ws_atEq ws_getStack mEqId)) (mEqTrd (sylc ws_atEq ,EQK (La1i mEqId)) (sylc ws_atConsS (La1i pZeroNat) (Lsyl fg_stkSeq (Lsyl anl (Lsyl fg_segLen ,SEG1))))))) (L (lambda (p) (list 'Lsyl p 'anl)))) (let* ((NX `(mEqTrd (Lsyl ws_nextCong (mEqTrd ,(lift (fgd-x 1)) (ws_runEqd ,(lift E) (La1i mEqId) (La1i mEqId) (La1i mEqId) (La1i mEqId) (La1i mEqId) (La1i mEqId)))) (mEqTrd (La1i (ax_mp fgd_binRun (ax_mp (,doThm ws_runLive ws_getCode) Teqtr))) (ws_runEqd (La1i mEqId) (sylc ws_consEq2 (sylc ,opEq ,V1EQ (La1i (ws_atEq ws_getStack mEqId))) (La1i mEqId)) (La1i mEqId) (La1i mEqId) (La1i mEqId) (La1i mEqId) (La1i mEqId)))))) (fgd-pushGen2 tmpl ctinv (lambda (iv b) `(Lmpd ,iv (sem_eexd (exp (Lmpd (Lsyl anr anr) (Lsyl (sem_eexd (exp ,b)) (iand anl (Lsyl anl anr)))))))) lift (mm1-efn (lambda (blk sr iv Lw) (mm1-lazy (tac-bind (mm1-call Lw blk) (lambda (%v154) (tac-bind (mm1-call Lw (fgd-x 2)) (lambda (%v155) (tac-bind (mm1-call Lw (fgd-x 4)) (lambda (%v156) (tac-bind (tac-bind (mm1-call Lw (fgd-x 3)) (lambda (%v149) (tac-return (list 'Lsyl 'anl %v149)))) (lambda (%v157) (tac-bind (tac-bind (mm1-call sumf VTA VTB) (lambda (%v150) (tac-return (L %v150)))) (lambda (%v158) (tac-bind (tac-bind (mm1-call Lw sr) (lambda (%v151) (tac-return (list 'Lsyl 'anlr %v151)))) (lambda (%v159) (tac-bind (tac-bind (tac-bind (mm1-call Lw sr) (lambda (%v152) (tac-return (list 'Lsyl 'anr %v152)))) (lambda (%v153) (tac-return (list 'Lsyl 'fg_hasSub %v153)))) (lambda (%v160) (tac-return (irt-app rlem %v154 '(La1i ws_setSet) %v155 %v156 %v157 (L EQ0) 'anr '(La1i mEqId) (list 'sylc 'fgd_w64Pred (L NW0) 'anr) (L CELLA) (L (list 'Lsyl 'fg_wordVt VTA)) (L (list 'mpbid (list 'Lsyl 'fgd_clIdx (list 'Lsyl 'Teqcom EQ1)) CELLB)) (L (list 'Lsyl 'fg_wordVt VTB)) (L (list 'Lsyl 'fg_wordVt HVT)) %v158 %v159 %v160))))))))))))))))))) (list 'La1i US) HVT '(La1i mEqId) (list 'NXF NX) (list SEG2 '(La1i mEqId)))))))))))))))))))
		# `i32.add`, `i64.add`
		(theorem F fgd_cA32
			((bound c k v ls fs u m sp fp cp w fn cb g z bt a p set) (M B D S I R class) (d set))
			#"fg_hyp M B D /\ ws_code S = ws_cons (ws_inst ws_tA32 I) R /\ fgd_K M B D S d c k v ls fs u m sp fp cp w fn cb g z bt a p -> fg_ok M B D S d"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(fgd-binPf '(ax_mp (orl (orl (iani (iani (orl (orl mEqId)) mEqId) mEqId))) (Lcom12 fg_ctBin))
						'(sylc (fg_tmplAdd (orl mEqId)) (Lsyl anllr SR) (Lsyl anlr SR)) 'ws_doA32 'fgd_a32Eq
						(lambda (a b)
							(list 'Lsyl 'fg_vt32
								(list 'sylc 'fg_vtAdd32 (list 'Lsyl 'fg_vtI32 a) (list 'Lsyl 'fg_vtI32 b))))
						(lambda (a b)
							(list 'Lmpd '(La1i (ax_mp (fgd_ne0 pZeroNat) absurd))
								(list 'Lmpd '(La1i (La1i mEqId)) (list 'sylc 'fg_arAdd a b)))) 'fg_rAdd
						'(ws_natSet pZeroNat) '(orl mEqId) '(ws_natSet pZeroNat)))))
		(theorem F fgd_cA64
			((bound c k v ls fs u m sp fp cp w fn cb g z bt a p set) (M B D S I R class) (d set))
			#"fg_hyp M B D /\ ws_code S = ws_cons (ws_inst ws_tA64 I) R /\ fgd_K M B D S d c k v ls fs u m sp fp cp w fn cb g z bt a p -> fg_ok M B D S d"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(fgd-binPf '(ax_mp (orl (orr (iani (iani (orl mEqId) mEqId) mEqId))) (Lcom12 fg_ctBin))
						'(sylc (fg_tmplAdd (orr mEqId)) (Lsyl anllr SR) (Lsyl anlr SR)) 'ws_doA64 'fgd_a64Eq
						(lambda (a b)
							(list 'Lsyl 'fg_vt64
								(list 'sylc 'fg_vtAdd64 (list 'Lsyl 'fg_vtI64 a) (list 'Lsyl 'fg_vtI64 b))))
						(lambda (a b)
							(list 'Lmpd '(La1i (La1i mEqId))
								(list 'Lmpd '(La1i (ax_mp (pPeano1 pZeroNat) absurd)) (list 'sylc 'fg_arAdd a b))))
						'fg_rAdd '(ws_natSet (pSuccNat pZeroNat)) '(orr mEqId) '(ws_natSet (pSuccNat pZeroNat))))))
		(theorem F fgd_sA32 ((M B D S I R class) (d set))
			#"fg_hyp M B D -> fg_rel M B D S d -> ws_code S = ws_cons (ws_inst ws_tA32 I) R -> fg_ok M B D S d"
			`(exp @ exp @ Lmpd anlr @ Lsyl (!! fgd_lift aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 anr (La1i ,(fgd-neq 2 16)) fgd_cA32) @ iand anll anr))
		(theorem F fgd_sA64 ((M B D S I R class) (d set))
			#"fg_hyp M B D -> fg_rel M B D S d -> ws_code S = ws_cons (ws_inst ws_tA64 I) R -> fg_ok M B D S d"
			`(exp @ exp @ Lmpd anlr @ Lsyl (!! fgd_lift aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 anr (La1i ,(fgd-neq 3 16)) fgd_cA64) @ iand anll anr))
		(theorem F fg_sAdd ((M B D S O I R class) (d set))
			#"fg_hyp M B D -> fg_rel M B D S d -> O = ws_tA32 \/ O = ws_tA64 -> ws_code S = ws_cons (ws_inst O I) R -> fg_ok M B D S d"
			'(exp @ exp @ exp @ Lmpd anlr @ eord
				(exp @ Lmpd (mpbid (Lsyl fgd_codeO anr) (Lsyl anr anl)) @ Lmpd (Lsyl anllr anl) @ Lsyl
					fgd_sA32 (Lsyl an3l anl))
				(exp @ Lmpd (mpbid (Lsyl fgd_codeO anr) (Lsyl anr anl)) @ Lmpd (Lsyl anllr anl) @ Lsyl
					fgd_sA64 (Lsyl an3l anl))))
		(theorem F fgd_wordX ((T X X2 class)) #"X = X2 -> fg_word T X = fg_word T X2"
			(mm1-proof (ws-cc '(fg_word T X) 'X)))
		(theorem F fgd_e32Eq ((A B A2 B2 class)) #"A = A2 -> B = B2 -> ws_eq32 A B = ws_eq32 A2 B2"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (fgd-opEq 'ws_eq32))))
		(theorem F fgd_e64Eq ((A B A2 B2 class)) #"A = A2 -> B = B2 -> ws_eq64 A B = ws_eq64 A2 B2"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (fgd-opEq 'ws_eq64))))
		(define (fgd-eqPf ctinv tmpl doThm opEq arEq wI TS TT)
			(mm1-lazy
				(let*
					((lift (lambda (p) (list 'anwl (list 'anwl p))))
						(E (list 'sylc 'fgd_codeOf 'anlr (fgd-x 1))) (AEQ '(Lsyl anl anlr))
						(TYS '(Lsyl anr anlr)))
					(let*
						((LN
								(list 'fgd_lcN (lift 'anll) (lift '(Lsyl anlr anr)) (lift (fgd-a 1)) (lift (fgd-a 2)) (lift (fgd-a 3))))
							(SEG (list 'mpbid (list 'Lsyl 'fgb_segA AEQ) (lift (fgd-a 6)))))
						(let* ((NBT (list 'Lsyl (irt-pj 8 2) (list 'Lsyl 'anr LN))))
							(let*
								((P1 `(Lmpd ,NBT (Lmpd (Lsyl fg_tysIsSeq (Lsyl (fg_tysCons ,TT) ,TYS)) (Lmpd (La1i ,TS) (Lsyl fg_segPop ,SEG))))))
								(let* ((P2 `(Lmpd ,NBT (Lmpd (Lsyl fg_tysIsSeq ,TYS) (Lmpd (La1i ,TS) (Lsyl fg_segPop (Lsyl ,(irt-pj 5 5) ,P1))))))) (let* ((EQK (list 'Lsyl (irt-pj 5 1) P1)) (VTB (list 'Lsyl (irt-pj 5 2) P1)) (LENK (list 'Lsyl (irt-pj 5 3) P1)) (CELLB (list 'Lsyl (irt-pj 5 4) P1)) (SEG1 (list 'Lsyl (irt-pj 5 5) P1)) (VTA (list 'Lsyl (irt-pj 5 2) P2)) (LENPK (list 'Lsyl (irt-pj 5 3) P2)) (CELLA (list 'Lsyl (irt-pj 5 4) P2)) (SEG2 (list 'Lsyl (irt-pj 5 5) P2))) (let* ((NPK (list 'Lsyl 'fgl_stkLenNat (list 'Lsyl 'anl (list 'Lsyl 'fg_segLen SEG1)))) (NPPK (list 'Lsyl 'fgl_stkLenNat (list 'Lsyl 'anl (list 'Lsyl 'fg_segLen SEG2)))) (AR (list 'sylc arEq (list 'Lsyl wI VTA) (list 'Lsyl wI VTB)))) (let* ((NW0 (list 'sylc 'pAddNat NBT NPPK))) (let* ((EQ1 `(mEqTrd (Lsyl fgd_succ1 ,NW0) (mEqTrd (Lsyl Teqcom (sylc pAddS ,NBT ,NPPK)) (sylc pAddEq (La1i mEqId) (Lsyl Teqcom ,LENPK)))))) (let* ((EQ0 `(mEqTrd (sylc pAddEq ,EQ1 (La1i mEqId)) (mEqTrd (Lsyl fgd_succ1 (sylc pAddNat ,NBT ,NPK)) (mEqTrd (Lsyl Teqcom (sylc pAddS ,NBT ,NPK)) (mEqTrd (sylc pAddEq (La1i mEqId) (Lsyl Teqcom ,LENK)) (Lsyl Teqcom ,(lift (fgd-a 7)))))))) (V1EQ `(mEqTrd (La1i (ws_atEq ws_getStack mEqId)) (mEqTrd (sylc ws_atEq ,EQK (La1i mEqId)) (sylc ws_atConsS (La1i pZeroNat) (Lsyl fg_stkSeq (Lsyl anl (Lsyl fg_segLen ,SEG1))))))) (LC (lambda (p) (list 'anwl p)))) (let* ((NX `(mEqTrd (Lsyl ws_nextCong (mEqTrd ,(lift (fgd-x 1)) (ws_runEqd ,(lift E) (La1i mEqId) (La1i mEqId) (La1i mEqId) (La1i mEqId) (La1i mEqId) (La1i mEqId)))) (mEqTrd (La1i (ax_mp fgd_binRun (ax_mp (,doThm ws_runLive ws_getCode) Teqtr))) (ws_runEqd (La1i mEqId) (sylc ws_consEq2 (sylc ,opEq ,V1EQ (La1i (ws_atEq ws_getStack mEqId))) (La1i mEqId)) (La1i mEqId) (La1i mEqId) (La1i mEqId) (La1i mEqId) (La1i mEqId))))) (lq (lambda (p) (list 'anwl (lift p)))) (L (lambda (p) (list 'Lsyl (list 'anwl p) 'anl))) (WI (list 'sylc 'fg_wordInj (list 'anwl VTA) (list 'anwl VTB)))) (let* ((run (lambda (rlem weq) (mm1-efn (lambda (blk sr iv Lw) (mm1-lazy (tac-bind (mm1-call Lw blk) (lambda (%v181) (tac-bind (mm1-call Lw (fgd-x 2)) (lambda (%v182) (tac-bind (mm1-call Lw (fgd-x 4)) (lambda (%v183) (tac-bind (tac-bind (mm1-call Lw (fgd-x 3)) (lambda (%v177) (tac-return (list 'Lsyl 'anl %v177)))) (lambda (%v184) (tac-bind (tac-bind (mm1-call Lw sr) (lambda (%v178) (tac-return (list 'Lsyl 'anlr %v178)))) (lambda (%v185) (tac-bind (tac-bind (tac-bind (mm1-call Lw sr) (lambda (%v179) (tac-return (list 'Lsyl 'anr %v179)))) (lambda (%v180) (tac-return (list 'Lsyl 'fg_hasSub %v180)))) (lambda (%v186) (tac-return (irt-app rlem %v181 '(La1i ws_setSet) %v182 %v183 %v184 '(La1i fg_w64u32) (L EQ0) 'anr '(La1i mEqId) (list 'sylc 'fgd_w64Pred (L NW0) 'anr) (L CELLA) (L (list 'Lsyl 'fg_wordVt VTA)) (L (list 'mpbid (list 'Lsyl 'fgd_clIdx (list 'Lsyl 'Teqcom EQ1)) CELLB)) (L (list 'Lsyl 'fg_wordVt VTB)) (list 'Lsyl weq 'anl) %v185 %v186))))))))))))))))))) (YT (list 'Lmpd 'anr (list 'Lsyl 'anl (list 'anwl AR)))) (YF (list 'Lmpd 'anr (list 'Lsyl 'anr (list 'anwl AR))))) (let* ((body (mm1-efn (lambda (rlem weq Y wlem vtl) (mm1-lazy (fgd-pushBody%m tmpl ctinv lq LC (run rlem weq) '(La1i (ws_natSet pZeroNat)) (list 'mpbird (list 'sylc 'fgt_vtCong '(La1i mEqId) Y) (list 'La1i vtl)) (list 'Lsyl 'Teqcom (list 'mEqTrd (list 'Lsyl 'fgd_wordX Y) (list 'La1i wlem))) (list 'NXF (LC NX)) (list (LC SEG2) '(La1i mEqId)))))))) (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (tac-bind (mm1-call body 'fg_rEqT (list 'mpbird WI 'anr) YT 'fg_wordTrue '(fg_vt32 fg_w32One)) (lambda (%u187) (tac-bind (mm1-call body 'fg_rEqF (list 'mtd 'anr (list 'bi1d WI)) YF 'fg_wordZero '(fg_vt32 fg_w32Zero)) (lambda (%u188) (tac-return `(Lmpd ,(fgd-iv ctinv) (sem_eexd (exp (Lmpd (Lsyl anr anr) (Lsyl (sem_eexd (exp (casesd (exp ,%u187) (exp ,%u188)))) (iand anl (Lsyl anl anr))))))))))))))))))))))))))))
		# `i32.eq`, `i64.eq`
		(theorem F fgd_cE32
			((bound c k v ls fs u m sp fp cp w fn cb g z bt a p set) (M B D S I R class) (d set))
			#"fg_hyp M B D /\ ws_code S = ws_cons (ws_inst ws_tE32 I) R /\ fgd_K M B D S d c k v ls fs u m sp fp cp w fn cb g z bt a p -> fg_ok M B D S d"
			(mm1-proof
				(fgd-eqPf '(ax_mp (orl (orl (iani (iani (orr mEqId) mEqId) mEqId))) (Lcom12 fg_ctBin))
					'(sylc (fg_tmplEq (orl mEqId)) (Lsyl anllr SR) (Lsyl anlr SR)) 'ws_doE32 'fgd_e32Eq
					'fg_arEq32 'fg_vtI32 '(ws_natSet pZeroNat) '(orl mEqId))))
		(theorem F fgd_cE64
			((bound c k v ls fs u m sp fp cp w fn cb g z bt a p set) (M B D S I R class) (d set))
			#"fg_hyp M B D /\ ws_code S = ws_cons (ws_inst ws_tE64 I) R /\ fgd_K M B D S d c k v ls fs u m sp fp cp w fn cb g z bt a p -> fg_ok M B D S d"
			(mm1-proof
				(fgd-eqPf '(ax_mp (orr (iani (iani mEqId mEqId) mEqId)) (Lcom12 fg_ctBin))
					'(sylc (fg_tmplEq (orr mEqId)) (Lsyl anllr SR) (Lsyl anlr SR)) 'ws_doE64 'fgd_e64Eq
					'fg_arEq64 'fg_vtI64 '(ws_natSet (pSuccNat pZeroNat)) '(orr mEqId))))
		(theorem F fgd_sE32 ((M B D S I R class) (d set))
			#"fg_hyp M B D -> fg_rel M B D S d -> ws_code S = ws_cons (ws_inst ws_tE32 I) R -> fg_ok M B D S d"
			`(exp @ exp @ Lmpd anlr @ Lsyl (!! fgd_lift aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 anr (La1i ,(fgd-neq 6 16)) fgd_cE32) @ iand anll anr))
		(theorem F fgd_sE64 ((M B D S I R class) (d set))
			#"fg_hyp M B D -> fg_rel M B D S d -> ws_code S = ws_cons (ws_inst ws_tE64 I) R -> fg_ok M B D S d"
			`(exp @ exp @ Lmpd anlr @ Lsyl (!! fgd_lift aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 anr (La1i ,(fgd-neq 7 16)) fgd_cE64) @ iand anll anr))
		(theorem F fg_sEq ((M B D S O I R class) (d set))
			#"fg_hyp M B D -> fg_rel M B D S d -> O = ws_tE32 \/ O = ws_tE64 -> ws_code S = ws_cons (ws_inst O I) R -> fg_ok M B D S d"
			'(exp @ exp @ exp @ Lmpd anlr @ eord
				(exp @ Lmpd (mpbid (Lsyl fgd_codeO anr) (Lsyl anr anl)) @ Lmpd (Lsyl anllr anl) @ Lsyl
					fgd_sE32 (Lsyl an3l anl))
				(exp @ Lmpd (mpbid (Lsyl fgd_codeO anr) (Lsyl anr anl)) @ Lmpd (Lsyl anllr anl) @ Lsyl
					fgd_sE64 (Lsyl an3l anl))))
		(theorem F fgd_unRun ((Y O I R K V L F U Mem class))
			#"ws_cUn Y (ws_run (ws_cons (ws_inst O I) R) K V L F U Mem) = ws_run R (seq_cons Y (ws_pop K)) V L F U Mem"
			'(ws_runEq ws_getRestR (seq_consCong (ws_popEq ws_getStack)) ws_getVars ws_getLabels ws_getFrames
				ws_getUsed ws_getMem))
		(theorem F fgd_z32Eq ((A A2 class)) #"A = A2 -> ws_eqz32 A = ws_eqz32 A2"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (ws-cc '(ws_eqz32 A) 'A))))
		(theorem F fgd_z64Eq ((A A2 class)) #"A = A2 -> ws_eqz64 A = ws_eqz64 A2"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (ws-cc '(ws_eqz64 A) 'A))))
		(define (fgd-eqzPf ctinv tmpl doThm opEq arEq wI TS TT)
			(mm1-lazy
				(let*
					((lift (lambda (p) (list 'anwl (list 'anwl p))))
						(E (list 'sylc 'fgd_codeOf 'anlr (fgd-x 1))) (AEQ '(Lsyl anl anlr))
						(TYS '(Lsyl anr anlr)))
					(let*
						((LN
								(list 'fgd_lcN (lift 'anll) (lift '(Lsyl anlr anr)) (lift (fgd-a 1)) (lift (fgd-a 2)) (lift (fgd-a 3))))
							(SEG (list 'mpbid (list 'Lsyl 'fgb_segA AEQ) (lift (fgd-a 6)))))
						(let* ((NBT (list 'Lsyl (irt-pj 8 2) (list 'Lsyl 'anr LN))))
							(let*
								((P1 `(Lmpd ,NBT (Lmpd (Lsyl fg_tysIsSeq ,TYS) (Lmpd (La1i ,TS) (Lsyl fg_segPop ,SEG))))))
								(let* ((VTB (list 'Lsyl (irt-pj 5 2) P1)) (LENK (list 'Lsyl (irt-pj 5 3) P1)) (CELLB (list 'Lsyl (irt-pj 5 4) P1)) (SEG1 (list 'Lsyl (irt-pj 5 5) P1))) (let* ((NPK (list 'Lsyl 'fgl_stkLenNat (list 'Lsyl 'anl (list 'Lsyl 'fg_segLen SEG1)))) (AR (list 'Lsyl arEq (list 'Lsyl wI VTB)))) (let* ((NW0 (list 'sylc 'pAddNat NBT NPK))) (let* ((SPEQ `(Lsyl Teqcom (mEqTrd (Lsyl fgd_succ1 ,NW0) (mEqTrd (Lsyl Teqcom (sylc pAddS ,NBT ,NPK)) (mEqTrd (sylc pAddEq (La1i mEqId) (Lsyl Teqcom ,LENK)) (Lsyl Teqcom ,(lift (fgd-a 7)))))))) (LC (lambda (p) (list 'anwl p)))) (let* ((NX `(mEqTrd (Lsyl ws_nextCong (mEqTrd ,(lift (fgd-x 1)) (ws_runEqd ,(lift E) (La1i mEqId) (La1i mEqId) (La1i mEqId) (La1i mEqId) (La1i mEqId) (La1i mEqId)))) (mEqTrd (La1i (ax_mp fgd_unRun (ax_mp (,doThm ws_runLive ws_getCode) Teqtr))) (ws_runEqd (La1i mEqId) (sylc ws_consEq2 (Lsyl ,opEq (La1i (ws_atEq ws_getStack mEqId))) (La1i mEqId)) (La1i mEqId) (La1i mEqId) (La1i mEqId) (La1i mEqId) (La1i mEqId))))) (lq (lambda (p) (list 'anwl (lift p)))) (L (lambda (p) (list 'Lsyl (list 'anwl p) 'anl))) (WI (list 'sylc 'fg_wordInj (list 'anwl VTB) (list 'La1i (list 'fg_vtZero TT))))) (let* ((run (lambda (rlem weq) (mm1-efn (lambda (blk sr iv Lw) (mm1-lazy (tac-bind (mm1-call Lw blk) (lambda (%v213) (tac-bind (tac-bind (mm1-call Lw (fgd-x 2)) (lambda (%v207) (tac-return (list 'mEqTrd %v207 (list 'Lsyl 'fgb_cfgSp (L SPEQ)))))) (lambda (%v214) (tac-bind (tac-bind (mm1-call Lw (fgd-x 4)) (lambda (%v208) (tac-return (list 'mpbid (list 'Lsyl 'fgb_regsCong (L SPEQ)) %v208)))) (lambda (%v215) (tac-bind (tac-bind (mm1-call Lw (fgd-x 3)) (lambda (%v209) (tac-return (list 'Lsyl 'anl %v209)))) (lambda (%v216) (tac-bind (tac-bind (mm1-call Lw sr) (lambda (%v210) (tac-return (list 'Lsyl 'anlr %v210)))) (lambda (%v217) (tac-bind (tac-bind (tac-bind (mm1-call Lw sr) (lambda (%v211) (tac-return (list 'Lsyl 'anr %v211)))) (lambda (%v212) (tac-return (list 'Lsyl 'fg_hasSub %v212)))) (lambda (%v218) (tac-return (irt-app rlem %v213 '(La1i ws_setSet) %v214 %v215 %v216 '(La1i fg_w64u32) '(La1i mEqId) (list 'sylc 'fgd_w64Pred (L NW0) 'anr) (L CELLB) (L (list 'Lsyl 'fg_wordVt VTB)) (list 'Lsyl weq 'anl) %v217 %v218))))))))))))))))))) (YT (list 'Lmpd 'anr (list 'Lsyl 'anl (list 'anwl AR)))) (YF (list 'Lmpd 'anr (list 'Lsyl 'anr (list 'anwl AR))))) (let* ((body (mm1-efn (lambda (rlem weq Y wlem vtl) (mm1-lazy (fgd-pushBody%m tmpl ctinv lq LC (run rlem weq) '(La1i (ws_natSet pZeroNat)) (list 'mpbird (list 'sylc 'fgt_vtCong '(La1i mEqId) Y) (list 'La1i vtl)) (list 'Lsyl 'Teqcom (list 'mEqTrd (list 'Lsyl 'fgd_wordX Y) (list 'La1i wlem))) (list 'NXF (LC NX)) (list (LC SEG1) '(La1i mEqId)))))))) (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (tac-bind (mm1-call body 'fg_rEqzT '(mEqTrd (Lsyl fgd_wordX anr) (La1i fg_wordZero)) YT 'fg_wordTrue '(fg_vt32 fg_w32One)) (lambda (%u219) (tac-bind (mm1-call body 'fg_rEqzF (list 'mtd 'anr (list 'exp (list 'mpbid (list 'anwl WI) '(mEqTrd anr (La1i (ax_mp fg_wordZero Teqcom)))))) YF 'fg_wordZero '(fg_vt32 fg_w32Zero)) (lambda (%u220) (tac-return `(Lmpd ,(fgd-iv ctinv) (sem_eexd (exp (Lmpd (Lsyl anr anr) (Lsyl (sem_eexd (exp (casesd (exp ,%u219) (exp ,%u220)))) (iand anl (Lsyl anl anr))))))))))))))))))))))))))
		# `i32.eqz`, `i64.eqz`
		(theorem F fgd_cZ32
			((bound c k v ls fs u m sp fp cp w fn cb g z bt a p set) (M B D S I R class) (d set))
			#"fg_hyp M B D /\ ws_code S = ws_cons (ws_inst ws_tZ32 I) R /\ fgd_K M B D S d c k v ls fs u m sp fp cp w fn cb g z bt a p -> fg_ok M B D S d"
			(mm1-proof
				(fgd-eqzPf '(ax_mp (orl (iani mEqId mEqId)) (Lcom12 fg_ctEqz))
					'(sylc (fg_tmplEqz (orl mEqId)) (Lsyl anllr SR) (Lsyl anlr SR)) 'ws_doZ32 'fgd_z32Eq
					'fg_arEqz32 'fg_vtI32 '(ws_natSet pZeroNat) '(orl mEqId))))
		(theorem F fgd_cZ64
			((bound c k v ls fs u m sp fp cp w fn cb g z bt a p set) (M B D S I R class) (d set))
			#"fg_hyp M B D /\ ws_code S = ws_cons (ws_inst ws_tZ64 I) R /\ fgd_K M B D S d c k v ls fs u m sp fp cp w fn cb g z bt a p -> fg_ok M B D S d"
			(mm1-proof
				(fgd-eqzPf '(ax_mp (orr (iani mEqId mEqId)) (Lcom12 fg_ctEqz))
					'(sylc (fg_tmplEqz (orr mEqId)) (Lsyl anllr SR) (Lsyl anlr SR)) 'ws_doZ64 'fgd_z64Eq
					'fg_arEqz64 'fg_vtI64 '(ws_natSet (pSuccNat pZeroNat)) '(orr mEqId))))
		(theorem F fgd_sZ32 ((M B D S I R class) (d set))
			#"fg_hyp M B D -> fg_rel M B D S d -> ws_code S = ws_cons (ws_inst ws_tZ32 I) R -> fg_ok M B D S d"
			`(exp @ exp @ Lmpd anlr @ Lsyl (!! fgd_lift aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 anr (La1i ,(fgd-neq 8 16)) fgd_cZ32) @ iand anll anr))
		(theorem F fgd_sZ64 ((M B D S I R class) (d set))
			#"fg_hyp M B D -> fg_rel M B D S d -> ws_code S = ws_cons (ws_inst ws_tZ64 I) R -> fg_ok M B D S d"
			`(exp @ exp @ Lmpd anlr @ Lsyl (!! fgd_lift aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 anr (La1i ,(fgd-neq 9 16)) fgd_cZ64) @ iand anll anr))
		(theorem F fg_sEqz ((M B D S O I R class) (d set))
			#"fg_hyp M B D -> fg_rel M B D S d -> O = ws_tZ32 \/ O = ws_tZ64 -> ws_code S = ws_cons (ws_inst O I) R -> fg_ok M B D S d"
			'(exp @ exp @ exp @ Lmpd anlr @ eord
				(exp @ Lmpd (mpbid (Lsyl fgd_codeO anr) (Lsyl anr anl)) @ Lmpd (Lsyl anllr anl) @ Lsyl
					fgd_sZ32 (Lsyl an3l anl))
				(exp @ Lmpd (mpbid (Lsyl fgd_codeO anr) (Lsyl anr anl)) @ Lmpd (Lsyl anllr anl) @ Lsyl
					fgd_sZ64 (Lsyl an3l anl))))
		# `i32.sub`, `i64.sub`
		(theorem F fgd_cS32
			((bound c k v ls fs u m sp fp cp w fn cb g z bt a p set) (M B D S I R class) (d set))
			#"fg_hyp M B D /\ ws_code S = ws_cons (ws_inst ws_tS32 I) R /\ fgd_K M B D S d c k v ls fs u m sp fp cp w fn cb g z bt a p -> fg_ok M B D S d"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(fgd-binPf '(ax_mp (orl (orl (iani (iani (orl (orr mEqId)) mEqId) mEqId))) (Lcom12 fg_ctBin))
						'(sylc (fg_tmplSub (orl mEqId)) (Lsyl anllr SR) (Lsyl anlr SR)) 'ws_doS32 'fgd_s32Eq
						(lambda (a b)
							(list 'Lsyl 'fg_vt32
								(list 'sylc 'fg_vtSub32 (list 'Lsyl 'fg_vtI32 a) (list 'Lsyl 'fg_vtI32 b))))
						(lambda (a b)
							(list 'Lmpd '(La1i (ax_mp (fgd_ne0 pZeroNat) absurd))
								(list 'Lmpd '(La1i (La1i mEqId)) (list 'sylc 'fg_arSub a b)))) 'fg_rSub
						'(ws_natSet pZeroNat) '(orl mEqId) '(ws_natSet pZeroNat)))))
		(theorem F fgd_cS64
			((bound c k v ls fs u m sp fp cp w fn cb g z bt a p set) (M B D S I R class) (d set))
			#"fg_hyp M B D /\ ws_code S = ws_cons (ws_inst ws_tS64 I) R /\ fgd_K M B D S d c k v ls fs u m sp fp cp w fn cb g z bt a p -> fg_ok M B D S d"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(fgd-binPf '(ax_mp (orl (orr (iani (iani (orr mEqId) mEqId) mEqId))) (Lcom12 fg_ctBin))
						'(sylc (fg_tmplSub (orr mEqId)) (Lsyl anllr SR) (Lsyl anlr SR)) 'ws_doS64 'fgd_s64Eq
						(lambda (a b)
							(list 'Lsyl 'fg_vt64
								(list 'sylc 'fg_vtSub64 (list 'Lsyl 'fg_vtI64 a) (list 'Lsyl 'fg_vtI64 b))))
						(lambda (a b)
							(list 'Lmpd '(La1i (La1i mEqId))
								(list 'Lmpd '(La1i (ax_mp (pPeano1 pZeroNat) absurd)) (list 'sylc 'fg_arSub a b))))
						'fg_rSub '(ws_natSet (pSuccNat pZeroNat)) '(orr mEqId) '(ws_natSet (pSuccNat pZeroNat))))))
		(theorem F fgd_sS32 ((M B D S I R class) (d set))
			#"fg_hyp M B D -> fg_rel M B D S d -> ws_code S = ws_cons (ws_inst ws_tS32 I) R -> fg_ok M B D S d"
			`(exp @ exp @ Lmpd anlr @ Lsyl (!! fgd_lift aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 anr (La1i ,(fgd-neq 4 16)) fgd_cS32) @ iand anll anr))
		(theorem F fgd_sS64 ((M B D S I R class) (d set))
			#"fg_hyp M B D -> fg_rel M B D S d -> ws_code S = ws_cons (ws_inst ws_tS64 I) R -> fg_ok M B D S d"
			`(exp @ exp @ Lmpd anlr @ Lsyl (!! fgd_lift aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 anr (La1i ,(fgd-neq 5 16)) fgd_cS64) @ iand anll anr))
		(theorem F fg_sSub ((M B D S O I R class) (d set))
			#"fg_hyp M B D -> fg_rel M B D S d -> O = ws_tS32 \/ O = ws_tS64 -> ws_code S = ws_cons (ws_inst O I) R -> fg_ok M B D S d"
			'(exp @ exp @ exp @ Lmpd anlr @ eord
				(exp @ Lmpd (mpbid (Lsyl fgd_codeO anr) (Lsyl anr anl)) @ Lmpd (Lsyl anllr anl) @ Lsyl
					fgd_sS32 (Lsyl an3l anl))
				(exp @ Lmpd (mpbid (Lsyl fgd_codeO anr) (Lsyl anr anl)) @ Lmpd (Lsyl anllr anl) @ Lsyl
					fgd_sS64 (Lsyl an3l anl))))
		(theorem F fgd_cStore
			((bound c k v ls fs u m sp fp cp w fn cb g z bt a p set) (M B D S I R class) (d set))
			#"fg_hyp M B D /\ ws_code S = ws_cons (ws_inst ws_tStore I) R /\ fgd_K M B D S d c k v ls fs u m sp fp cp w fn cb g z bt a p -> fg_ok M B D S d"
			(mm1-proof (fgm-storePf%m fgd-x fgd-a fgd-hr (mm1-efn fgr-pfresh))))
		(theorem F fgd_cMem
			((bound c k v ls fs u m sp fp cp w fn cb g z bt a p set) (M B D S O I R class) (d set))
			#"(fg_hyp M B D /\ ws_code S = ws_cons (ws_inst O I) R) /\ (O = ws_tLoad \/ O = ws_tStore) /\ fgd_K M B D S d c k v ls fs u m sp fp cp w fn cb g z bt a p -> fg_ok M B D S d"
			(mm1-proof
				(letrec
					((arm
							(lambda (pf)
								`(exp (Lsyl ,pf (iand (iand (Lsyl an3l anl) (mpbid (Lsyl fgd_codeO anr) (Lsyl anllr anl))) (Lsyl anr anl)))))))
					(refine `(Lmpd anlr (eord ,(arm 'fgd_cLoad) ,(arm 'fgd_cStore)))))))
		(theorem F fg_sMem ((M B D S O I R class) (d set))
			#"fg_hyp M B D -> fg_rel M B D S d -> O = ws_tLoad \/ O = ws_tStore -> ws_code S = ws_cons (ws_inst O I) R -> fg_ok M B D S d"
			`(exp @ exp @ exp @ Lmpd anllr @ Lsyl
				(!! fgd_lift aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 anlr
					(Lsyl
						(eori (ax_mp ,(fgd-neq 18 16) (Lcom12 fgd_neSub))
							(ax_mp ,(fgd-neq 19 16) (Lcom12 fgd_neSub))) anr) fgd_cMem) @ iand
				(iand an3l anr) anlr))))
