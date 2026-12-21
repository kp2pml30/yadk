# Transpiled once from R3.1.3/fg/sCallE.mm1 at 53d8059; this is the source
(define-library (frontend wasm module sCallE)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (frontend wasm module sCallD) F) frontend/wasm/module/sCallD:)
		(rename (only (frontend wasm tactic rules) call-cw) (call-cw ws-cw))
		(only (frontend wasm module run2a) append)
		(rename (only (frontend wasm module sCallA) fgk-intro fgk-cc-chain) (fgk-cc-chain unfold-chain))
		(rename (only (frontend wasm module sCallB) call-cc-chain fgk-cw-chain) (call-cc-chain fgk-cc-chain))
		(only (frontend wasm module sData) fes-pset fes-tw fes-tws)
		(only (model yair irTyping) irt-app irt-expn irt-iands irt-iexs irt-pj irt-up))
	(export F fgk-pairsZ)
	(begin
		(define F (unit "frontend/wasm/module/sCallE"))
		(import-unit F frontend/wasm/module/sCallD:F)
		# Signatures and configurations of the zero-fill helper
		(theorem F fgk_sZfSet () #"ws_isSet fe_sZf"
			(fes-tws 6 (fes-pset (fes-pset 'ir_n1IsSet 'fgd_s0Set) 'ir_czIsSet)))
		(theorem F fgk_sCpSet () #"ws_isSet fe_sCp"
			(fes-pset fes-tw 'fgk_sZfSet))
		(theorem F fgk_cfgZEq ((V P N Sp Fp Cp U K P2 N2 Sp2 Fp2 Cp2 U2 K2 W class))
			#"P = P2 -> N = N2 -> Sp = Sp2 -> Fp = Fp2 -> Cp = Cp2 -> U = U2 -> K = K2 -> fe_cfgZ V P N Sp Fp Cp U K W = fe_cfgZ V P2 N2 Sp2 Fp2 Cp2 U2 K2 W"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16)
					(tac-bind
						(unfold-chain '(fe_cfgZ V P N Sp Fp Cp U K W) '(P N Sp Fp Cp U K)
							'(P2 N2 Sp2 Fp2 Cp2 U2 K2) 7 1) (lambda (%v1) (tac-return (irt-expn 7 %v1)))))))
		(define (fgk-pairsZ i)
			(if (> i 8) '(La1i (ir_pairIsSet ir_setIsSet ir_czIsSet))
				(list 'sylc 'ir_pairIsSet (irt-pj 8 i) (fgk-pairsZ (+ i 1)))))
		(theorem F fgk_cfgZSet ((V P N Sp Fp Cp U K class) (w set))
			#"ws_isSet V -> ws_isSet P -> ws_isSet N -> ws_isSet Sp -> ws_isSet Fp -> ws_isSet Cp -> ws_isSet U -> ws_isSet K -> ws_isSet (fe_cfgZ V P N Sp Fp Cp U K w)"
			(irt-expn 8 (fgk-pairsZ 1)))
		(theorem F fgk_zfCong ((M B D X C E class)) #"C = E -> (fg_zf M B D X C <-> fg_zf M B D X E)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10) (ws-cw '(fg_zf M B D X C) 'C))))
		(theorem F fgk_zfAll
			((bound e j set) (M B D X P N Sp Fp Cp U K P2 N2 Sp2 Fp2 Cp2 U2 K2 class) (w set))
			#"P = P2 -> N = N2 -> Sp = Sp2 -> Fp = Fp2 -> Cp = Cp2 -> U = U2 -> K = K2 -> (A. e ((fe_world word_V (fe_prog M) B e /\ fg_same w e P N /\ A. j (word_below N j -> fe_cl e fe_hOS (pAdd P j) mz)) -> fg_rel M B D X (fe_cfg K Sp Fp Cp U e)) <-> A. e ((fe_world word_V (fe_prog M) B e /\ fg_same w e P2 N2 /\ A. j (word_below N2 j -> fe_cl e fe_hOS (pAdd P2 j) mz)) -> fg_rel M B D X (fe_cfg K2 Sp2 Fp2 Cp2 U2 e)))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
					(tac-bind
						(fgk-cw-chain
							'(wal e
								(wi (wa (wa (fe_world word_V (fe_prog M) B e) (fg_same w e P N)) (wal j (wi (word_below N j) (fe_cl e fe_hOS (pAdd P j) mz)))) (fg_rel M B D X (fe_cfg K Sp Fp Cp U e))))
							'(P N Sp Fp Cp U K) '(P2 N2 Sp2 Fp2 Cp2 U2 K2) 7 1)
						(lambda (%v4) (tac-return (irt-expn 7 %v4)))))))
		(theorem F fgk_zfI0 ((bound p n sp fp cp u k w e j set) (M B D X d class))
			#"ws_isSet X -> ws_live X -> d = fe_cfgZ fe_aZf p n sp fp cp u k w -> fe_world word_V (fe_prog M) B w -> fe_regs sp fp cp u -> ws_w64 p -> ws_w64 n -> ws_w64 (pAdd p n) -> A. e ((fe_world word_V (fe_prog M) B e /\ fg_same w e p n /\ A. j (word_below n j -> fe_cl e fe_hOS (pAdd p j) mz)) -> fg_rel M B D X (fe_cfg k sp fp cp u e)) -> fg_zf M B D X d"
			(irt-expn 9
				(list 'iand (list 'iand (irt-pj 9 1) (irt-pj 9 2))
					(irt-iexs 8
						(mm1-apply-variadic irt-iands (map (lambda (i) (irt-pj 9 i)) '(3 4 5 6 7 8 9)))))))
		(theorem F fgk_zfI ((bound w e j set) (M B D X P N Sp Fp Cp U K class))
			#"ws_isSet X -> ws_live X -> ws_isSet P -> ws_isSet N -> ws_isSet K -> fe_world word_V (fe_prog M) B w -> fe_regs Sp Fp Cp U -> ws_w64 P -> ws_w64 N -> ws_w64 (pAdd P N) -> A. e ((fe_world word_V (fe_prog M) B e /\ fg_same w e P N /\ A. j (word_below N j -> fe_cl e fe_hOS (pAdd P j) mz)) -> fg_rel M B D X (fe_cfg K Sp Fp Cp U e)) -> fg_zf M B D X (fe_cfgZ fe_aZf P N Sp Fp Cp U K w)"
			(mm1-proof
				(let*
					((H (lambda (i) (irt-up 8 (irt-pj 11 i)))) (E (lambda (l) (irt-up (- 8 l) 'anr)))
						(rg (lambda (i) (list 'Lsyl 'fgc_w64Set (list 'Lsyl (irt-pj 4 i) (irt-pj 11 7))))))
					(let* ((Q (lambda (l) (list 'Lsyl 'Teqcom (E l)))))
						(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
							(irt-expn 11
								(fgk-intro (list (irt-app 'fgk_cfgZSet '(La1i fgk_aZfSet) (irt-pj 11 3) (irt-pj 11 4) (rg 1) (rg 2) (rg 3) (rg 4) (irt-pj 11 5)) (irt-pj 11 3) (irt-pj 11 4) (rg 1) (rg 2) (rg 3) (rg 4) (irt-pj 11 5)) (list 'mpbid (list 'Lsyl 'fgk_zfCong (E 1)) (irt-app 'fgk_zfI0 (H 1) (H 2) (list 'mEqTrd (E 1) (irt-app 'fgk_cfgZEq (Q 2) (Q 3) (Q 4) (Q 5) (Q 6) (Q 7) (Q 8))) (H 6) (list 'mpbid (irt-app 'fgk_regsEq (Q 4) (Q 5) (Q 6) (Q 7)) (H 7)) (list 'mpbid (list 'Lsyl 'fgc_w64Cong (Q 2)) (H 8)) (list 'mpbid (list 'Lsyl 'fgc_w64Cong (Q 3)) (H 9)) (list 'mpbid (list 'Lsyl 'fgc_w64Cong (list 'sylc 'pAddEq (Q 2) (Q 3))) (H 10)) (list 'mpbid (irt-app 'fgk_zfAll (Q 2) (Q 3) (Q 4) (Q 5) (Q 6) (Q 7) (Q 8)) (H 11)))) 1)))))))
		# Specialization of a zero window at a cell `J` below its count
		(theorem F fgk_zSpec ((bound j set) (a e set) (T Y J class))
			#"A. j (word_below Y j -> fe_cl e fe_hOS (pAdd T j) mz) -> a = J -> paLT J Y -> pNat J -> fe_cl e fe_hOS (pAdd T J) mz"
			(mm1-proof
				(let* ((jJ (list 'mEqTrd (list 'Lsyl '(bi2i mSetEq) (irt-pj 5 1)) (irt-pj 5 3))))
					(refine
						(list 'get
							(irt-expn 5
								(irt-app 'fgl_sClEq (list 'Lmpd (list 'mpbird (list 'Lsyl 'fer_belowEq jJ) (list 'iand (irt-pj 5 5) (irt-pj 5 4))) (irt-pj 5 2)) (list 'Taddeq2d (list 'opsSym jJ)) '(La1i mEqId))))))))
		# A zero-filled world exists (induction on the count)
		(def F fgk_zw ((M B T N class) (w set) (dummy e j set)) wff
			#"E. e (fe_world word_V (fe_prog M) B e /\ fg_same w e T N /\ A. j (word_below N j -> fe_cl e fe_hOS (pAdd T j) mz))")
		(theorem F fgk_zwN ((M B T N N2 class) (w set))
			#"N = N2 -> ((ws_w64 (pAdd T N) -> fgk_zw M B T N w) <-> (ws_w64 (pAdd T N2) -> fgk_zw M B T N2 w))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10) (ws-cw '(wi (ws_w64 (pAdd T N)) (fgk_zw M B T N w)) 'N))))
		(theorem F fgk_zwBase ((G wff) (M B T class) (w set) (hw #"G -> fe_world word_V (fe_prog M) B w"))
			#"G -> fgk_zw M B T mz w"
			'(Lmpd (La1i ax_6) @ !! sem_eexd aux1 @ exp @ Lsyl iex @ iand
				(iand (mpbird (Lsyl fgk_worldW anr) (anwl hw)) (Lsyl fgk_sameEq (Lsyl eqcom anr)))
				(!! iald aux2 (La1i fgk_below0))))
		(theorem F fgk_zwStep
			((G wff) (M B T Y class) (w set) (nT #"G -> pNat T") (nY #"G -> pNat Y")
				(hP #"G -> ws_w64 (pAdd T Y) -> fgk_zw M B T Y w") (h2 #"G -> ws_w64 (pAdd T (ms Y))"))
			#"G -> fgk_zw M B T (ms Y) w"
			(mm1-proof
				(mm1-focus
					(tac-bind (tac-bind (mm1-have 'nTY '(sylc pAddNat nT nY)) mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (mm1-have 'wTY '(sylc fgd_w64Pred nTY (mpbid (Lsyl fgc_w64Cong (mEqTrd (DaddS2 nT nY) (opsSym (Lsyl fgd_succ1 nTY)))) h2))) mm1-refine-value)
								(lambda (%_) (let ((nj '(Lsyl indNatCv (Lsyl anl anr)))) (let ((UP '(Lsyl anr anl))) (let ((nY3 (irt-up 3 'nY))) (let ((nT3 (irt-up 3 'nT))) (let ((ZE '(Lsyl anr (Lsyl anr (Lsyl anl anl))))) (let ((EQ (list 'exp (irt-app 'fgl_sClEq (list 'mpbird (list 'Lsyl 'fe_upSame (list 'anwl UP)) '(La1i mEqId)) (list 'Taddeq2d (list 'mpbid (list 'sylc 'pPeano2 (list 'anwl nj) (list 'anwl nY3)) 'anr)) '(La1i mEqId))))) (let ((LT (list 'exp (list 'mpbird (list 'sylc 'fe_upOther (list 'anwl UP) (list 'fgl_sOffNe (list 'anwl nT3) (list 'anwl nj) (list 'anwl nY3) (list 'mpbid (list 'sylc 'ordSucc (list 'anwl nj) (list 'anwl nY3)) 'anr))) (irt-app 'fgk_zSpec (list 'anwl ZE) '(La1i mEqId) (list 'mpbid (list 'sylc 'ordSucc (list 'anwl nj) (list 'anwl nY3)) 'anr) (list 'anwl nj)))))) (tac-bind (with-dummies (aux1 aux2 aux3 aux4) (list 'Lmpd '(Lmpd wTY hP) (list 'sem_eexd (list 'exp (list 'Lmpd (irt-app 'fgd_upEx '(Lsyl (Lsyl an6l (Lsyl anl anl)) (Lsyl anl (Lsyl anll anr))) '(anwl wTY) '(La1i (ws_natSet pZeroNat))) (list 'sem_eexd (list 'exp (list 'Lsyl 'iex (list 'iand (list 'iand (irt-app 'fg_worldUp '(Lsyl anll (Lsyl anr anl)) 'anr (irt-up 2 'wTY) '(La1i (ax_mp fgk_w64z fgd_wvOS))) (irt-app 'fgk_sameStep '(Lsyl anlr (Lsyl anr anl)) 'anr (irt-up 2 'nY))) (list 'iald (list 'exp (list 'Lmpd (list 'sylc 'ordSuccBound nj '(Lsyl anr anr)) (list 'eord EQ LT))))))))))))) mm1-refine-value)))))))))))))))
		(theorem F fgk_zwAll
			((G wff) (M B T N class) (w set) (hw #"G -> fe_world word_V (fe_prog M) B w") (nT #"G -> pNat T"))
			#"G -> pNat N -> ws_w64 (pAdd T N) -> fgk_zw M B T N w"
			`(!! interpIndD aux1 aux2 fgk_zwN fgk_zwN fgk_zwN fgk_zwN (a1d (fgk_zwBase hw))
				(exp @ exp @ fgk_zwStep ,(irt-up 3 'nT) (Lsyl anr (Lsyl anl anl)) (Lsyl anr anl) anr)))
		# Renaming the window variable; instantiating the pending continuation at another world
		(theorem F fgk_zCbv ((bound j j2 set) (e set) (T N class))
			#"A. j2 (word_below N j2 -> fe_cl e fe_hOS (pAdd T j2) mz) -> A. j (word_below N j -> fe_cl e fe_hOS (pAdd T j) mz)"
			(list 'iald
				(list 'exp
					(irt-app 'fgk_zSpec 'anl '(La1i mEqId) '(Lsyl anr anr) '(Lsyl indNatCv (Lsyl anl anr))))))
		(theorem F fgk_sameW2 ((w e e2 set) (P N class)) #"e =s e2 -> (fg_same w e P N <-> fg_same w e2 P N)"
			'(aneqd (!! aleqd h @ !! aleqd i @ !! aleqd x @ imeq2d @ bieq2d fgk_tcW)
				(!! aleqd j @ !! aleqd y @ bieq1d state_memCongS)))
		(theorem F fgk_zPhiW ((bound j set) (w e e2 set) (M B P N class))
			#"e =s e2 -> (fe_world word_V (fe_prog M) B e /\ fg_same w e P N /\ A. j (word_below N j -> fe_cl e fe_hOS (pAdd P j) mz) <-> fe_world word_V (fe_prog M) B e2 /\ fg_same w e2 P N /\ A. j (word_below N j -> fe_cl e2 fe_hOS (pAdd P j) mz))"
			'(aneqd (aneqd fgk_worldW fgk_sameW2) (aleqd (imeq2d fgk_clW))))
		(theorem F fgk_zfSpec ((bound e j set) (e2 w set) (M B D X P N Sp Fp Cp U K class))
			#"A. e ((fe_world word_V (fe_prog M) B e /\ fg_same w e P N /\ A. j (word_below N j -> fe_cl e fe_hOS (pAdd P j) mz)) -> fg_rel M B D X (fe_cfg K Sp Fp Cp U e)) -> (fe_world word_V (fe_prog M) B e2 /\ fg_same w e2 P N /\ A. j (word_below N j -> fe_cl e2 fe_hOS (pAdd P j) mz)) -> fg_rel M B D X (fe_cfg K Sp Fp Cp U e2)"
			(list 'get
				(irt-expn 3
					(list 'mpbid
						(list 'Lsyl 'fgc_relCong
							(list 'Lsyl 'fgk_cfgW (list 'Lsyl '(bi2i mSetEq) (irt-pj 3 1))))
						(list 'Lmpd (list 'mpbird (list 'Lsyl 'fgk_zPhiW (irt-pj 3 1)) (irt-pj 3 3))
							(irt-pj 3 2))))))
		# Generic obligation: the block writes one stack cell and jumps to a configuration tracked for the same state
		(theorem F fgk_okUp
			((bound o e b set) (G wff) (M B D S I X class) (F (class e)) (d w set)
				(hh #"G -> yHas (ir_dom (fe_prog M)) d")
				(hr
					#"G -> (yRun (ir_den word_V (fe_prog M)) d o <-> E. e (fe_up w fe_hOS I X e /\ fe_go o F))")
				(hw #"G -> fe_world word_V (fe_prog M) B w") (hi #"G -> ws_w64 I") (hx #"G -> ws_w64 X")
				(hf #"G -> ws_isSet F") (hdn #"G -> fg_dn F d")
				(hS
					#"G -> fe_up w fe_hOS I X e -> fe_world word_V (fe_prog M) B e -> b = F -> fg_in M B D S b"))
			#"G -> fg_ok M B D S d"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind
								(mm1-formula #"G -> (yRun (ir_machine word_V (fe_prog M)) d o <-> E. e (fe_up w fe_hOS I X e /\ fe_go o F))")
								(lambda (%v7) (mm1-have 'hr2 %v7 '(syl5bb (ax_mp fe_validProg fe_machRun) hr))))
							mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (tac-bind (mm1-formula #"G -> E. o E. e (fe_up w fe_hOS I X e /\ fe_go o F)") (lambda (%v8) (mm1-have 'he %v8 `(Lsyl excom (Lmpd (Lmpd (Lsyl ws_natSet (Lsyl anl hx)) (Lmpd hi (Lsyl fgd_upEx (Lsyl ,(irt-pj 9 1) (Lsyl anl hw))))) (eximd (exp (Lmpd (Lsyl fgd_goEx (anwl hf)) (eximd (exp (iand anlr anr))))))))))) mm1-refine-value)
								(lambda (%_) (tac-bind (with-dummies (aux1 aux2) '(iand (sem_orN (sem_orN (Lsyl notnot1 hh) (nexd (sylibr notan2 (syld (bi1d hr2) (La1i (eex (Lsyl fek_goNotU anr))))))) (Lsyl notnot1 (Lmpd he (eximd (bi2d hr2))))) (iald (syld (bi1d hr2) (sem_eexd (exp (Lsyl (Lsyl orl orl) (Lmpd anrr (fgd_goJ (syl6 orl (exp (iand (imp (Lmpd (Lmpd (Lsyl fgd_wvOS (anwl hx)) (Lmpd (anwl hi) (Lmpd anrl (Lsyl fg_worldUp (anwl hw))))) (Lmpd anrl (anwl hS)))) (mpbird (Lsyl fgt_dnCong anr) (Lsyl (anwl hdn) anl)))))))))))))) mm1-refine-value))))))))
		(theorem F fgk_hasZ ((P V Q N Sp Fp Cp U K class) (a w set))
			#"fe_has P V fe_sZf -> ws_isSet V -> ws_isSet Q -> ws_isSet N -> fe_regs Sp Fp Cp U -> ws_isSet K -> a = fe_cfgZ V Q N Sp Fp Cp U K w -> yHas (ir_dom P) a"
			(irt-expn 7
				(irt-app 'fe_cfgHas '(La1i fgk_sZfSet) (irt-pj 7 2)
					(list 'sylc 'ir_pairIsSet (irt-pj 7 3)
						(list 'sylc 'ir_pairIsSet (irt-pj 7 4)
							(list 'sylc 'fgc_regsSet (irt-pj 7 5) (list 'sylc 'ir_pairIsSet (irt-pj 7 6) '(La1i (ir_pairIsSet ir_setIsSet ir_czIsSet))))))
					(irt-pj 7 7) (irt-pj 7 1))))
		(theorem F fgk_sameN ((w e set) (P N N2 class)) #"N = N2 -> (fg_same w e P N <-> fg_same w e P N2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (ws-cw '(fg_same w e P N) 'N))))
		(theorem F fgk_belowN ((N N2 class) (j set)) #"N = N2 -> (word_below N j <-> word_below N2 j)"
			(mm1-proof (mm1-with-dummies (aux1) (ws-cw '(word_below N j) 'N))))
		# Zero fill done: enter the continuation
		(theorem F fgk_zf0
			((bound p n sp fp cp u k w e j set) (G (wff p n sp fp cp u k w e j)) (M B D S class) (d set)
				(hy #"G -> fg_hyp M B D") (hd #"G -> d = fe_cfgZ fe_aZf p n sp fp cp u k w")
				(hw #"G -> fe_world word_V (fe_prog M) B w") (hrg #"G -> fe_regs sp fp cp u")
				(wp #"G -> ws_w64 p") (wn #"G -> ws_w64 n")
				(hall
					#"G -> A. e ((fe_world word_V (fe_prog M) B e /\ fg_same w e p n /\ A. j (word_below n j -> fe_cl e fe_hOS (pAdd p j) mz)) -> fg_rel M B D S (fe_cfg k sp fp cp u e))")
				(hasK #"G -> fe_has (fe_prog M) k fe_S0") (hn0 #"G -> n = mz"))
			#"G -> fg_ok M B D S d"
			(mm1-proof
				(let*
					((r '(La1i mEqId)) (s '(La1i ws_setSet))
						(rel
							(irt-app 'fgk_zfSpec 'hall
								'(iand (iand hw (La1i (fgk_sameEq eqid))) (Lsyl fgk_zCbv (iald (exp (Lsyl fgk_below0 (mpbid (Lsyl fgk_belowN (anwl hn0)) anr)))))))))
					(with-dummies (aux1 aux2 aux3)
						(list 'fgc_okGoS
							(irt-app 'fgk_hasZ '(La1i fg_hasZf) '(La1i fgk_aZfSet) '(Lsyl fgc_w64Set wp)
								'(Lsyl fgc_w64Set wn) 'hrg '(La1i ws_setSet) 'hd)
							(irt-app 'fe_rZf0 '(Lsyl fg_blkZf hy) '(La1i fgk_aZfSet)
								(list 'mEqTrd 'hd (irt-app 'fgk_cfgZEq r 'hn0 r r r r r)) 'wp 'hrg
								'(La1i ws_setSet) 'hasK) '(sylc fgc_cfgSet (La1i ws_setSet) hrg)
							(irt-app 'fgt_dnZf0 'hy rel 'hd s s 'hn0 'hrg s)
							(list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl 'orl rel))))))))
		# Zero fill under way: one cell zeroed, the rest pending
		(theorem F fgk_zf1
			((bound p n sp fp cp u k w e j k1 set) (G (wff p n sp fp cp u k w e j k1)) (M B D S class) (d set)
				(hy #"G -> fg_hyp M B D") (isS #"G -> ws_isSet S") (lv #"G -> ws_live S")
				(hd #"G -> d = fe_cfgZ fe_aZf p n sp fp cp u k w")
				(hw #"G -> fe_world word_V (fe_prog M) B w") (hrg #"G -> fe_regs sp fp cp u")
				(wp #"G -> ws_w64 p") (wn #"G -> ws_w64 n") (wpn #"G -> ws_w64 (pAdd p n)")
				(hall
					#"G -> A. e ((fe_world word_V (fe_prog M) B e /\ fg_same w e p n /\ A. j (word_below n j -> fe_cl e fe_hOS (pAdd p j) mz)) -> fg_rel M B D S (fe_cfg k sp fp cp u e))")
				(hasK #"G -> fe_has (fe_prog M) k fe_S0") (hk1 #"G -> finiteNat k1") (hn1 #"G -> n = ms k1"))
			#"G -> fg_ok M B D S d"
			(mm1-proof
				(mm1-focus
					(tac-bind (tac-bind (mm1-have 'nP '(Lsyl anl wp)) mm1-refine-value)
						(lambda (%_)
							(tac-bind (tac-bind (mm1-have 'nN '(Lsyl anl wn)) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (mm1-have 'nk1 '(Lsyl indNatCv hk1)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'n1 '(La1i (pSuccNat pZeroNat))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'wk1 '(fgk_w64Le nk1 (mpbird (sylc ws_leCong (La1i mEqId) hn1) (fgl_leSuc nk1)) wn)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'le1n '(mpbird (sylc ws_leCong (La1i mEqId) hn1) (mpbird (sylc ordSucc (La1i pZeroNat) (Lsyl pSuccNat nk1)) (fgc_le0 nk1)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'wp1 '(fgk_w64Le (sylc pAddNat nP n1) (fgc_leAdd nP n1 nN le1n) wpn)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'wsum '(mpbird (Lsyl fgc_w64Cong (mEqTrd (fgk_idxS nP nk1) (Taddeq2d (opsSym hn1)))) wpn)) mm1-refine-value) (lambda (%_) (letrec ((L (lambda (k p) (irt-up k p)))) (let ((UP '(Lsyl anr (Lsyl anl anl)))) (let ((nj '(Lsyl indNatCv (Lsyl anl anr)))) (let ((Z0 (list 'exp (irt-app 'fgl_sClEq (irt-app 'fgk_cellShift (L 3 UP) (L 2 '(Lsyl anlr anr)) (L 6 'nP) (L 6 'nk1)) (list 'mEqTrd '(Taddeq2d anr) (list 'Dadd02 (L 6 'nP))) '(La1i mEqId))))) (let ((Z1 (let* ((nk2 '(Lsyl indNatCv (Lsyl anl anr))) (jk '(Lsyl anr anr))) (list 'exp (irt-app 'fgl_sClEq (irt-app 'fgk_zSpec (L 2 '(Lsyl anr anr)) '(La1i mEqId) (list 'mpbid (list 'sylc 'ordSucc nk2 (L 6 'nk1)) (list 'mpbid (list 'bitrd (list 'Lsyl 'word_ltCongL jk) (list 'Lsyl 'fgc_ltCongR (L 6 'hn1))) '(Lsyl anr (Lsyl anr anl)))) nk2) (list 'opsSym (list 'mEqTrd (list 'fgk_idxS (L 6 'nP) nk2) (list 'Taddeq2d (list 'opsSym jk)))) '(La1i mEqId)))))) (let ((ZEROS (list 'Lsyl 'fgk_zCbv (list 'iald (list 'exp (list 'Lmpd (list 'Lsyl 'word_splitNat nj) (list 'eord Z0 (list 'sem_eexd Z1)))))))) (let ((REL (irt-app 'fgk_zfSpec (L 4 'hall) (list 'iand (list 'iand '(Lsyl anll anr) (list 'mpbird (list 'Lsyl 'fgk_sameN (L 4 'hn1)) (irt-app 'fgk_sameShift (list 'anwl UP) '(Lsyl anlr anr) (L 4 'nP) (L 4 'nk1)))) ZEROS)))) (let ((ZF (irt-app 'fgk_zfI (L 3 'isS) (L 3 'lv) (L 3 '(Lsyl fgc_w64Set wp1)) '(La1i ws_setSet) '(La1i ws_setSet) '(Lsyl anr anl) (L 3 'hrg) (L 3 'wp1) (L 3 'wk1) (L 3 'wsum) (list 'iald (list 'exp REL))))) (let ((rg (lambda (i) (list 'Lsyl 'fgc_w64Set (list 'Lsyl (irt-pj 4 i) 'hrg))))) (tac-bind (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (list 'fgk_okUp (irt-app 'fgk_hasZ '(La1i fg_hasZf) '(La1i fgk_aZfSet) '(Lsyl fgc_w64Set wp) '(Lsyl fgc_w64Set wn) 'hrg '(La1i ws_setSet) 'hd) (irt-app 'fg_rZf1 '(Lsyl fg_blkZf hy) '(La1i fgk_aZfSet) 'hd 'wp 'wn 'hrg '(La1i ws_setSet) 'hasK '(Lsyl anl hw) '(mEqTrd (Lsyl fgd_succ1 nk1) (opsSym hn1)) 'wk1 '(La1i mEqId) 'wp1 '(La1i fg_hasZf)) 'hw 'wp '(La1i fgk_w64z) (irt-app 'fgk_cfgZSet '(La1i fgk_aZfSet) '(Lsyl fgc_w64Set wp1) '(La1i ws_setSet) (rg 1) (rg 2) (rg 3) (rg 4) '(La1i ws_setSet)) (irt-app 'fgt_dnZf1 'hd '(La1i ws_setSet) '(La1i ws_setSet) 'hrg '(La1i ws_setSet) '(Lsyl fgc_w64Set wp1) 'nk1 'hn1) (list 'exp (list 'exp (list 'exp (list 'mpbird '(Lsyl fgc_inCong anr) (list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl 'orr ZF))))))))) mm1-refine-value)))))))))))))))))))))))))))))
		(theorem F fgk_zfK ((bound p n sp fp cp u k w e j set) (M B D S class) (d set))
			#"(fg_hyp M B D /\ (ws_isSet S /\ ws_live S)) /\ (d = fe_cfgZ fe_aZf p n sp fp cp u k w /\ fe_world word_V (fe_prog M) B w /\ fe_regs sp fp cp u /\ ws_w64 p /\ ws_w64 n /\ ws_w64 (pAdd p n) /\ A. e ((fe_world word_V (fe_prog M) B e /\ fg_same w e p n /\ A. j (word_below n j -> fe_cl e fe_hOS (pAdd p j) mz)) -> fg_rel M B D S (fe_cfg k sp fp cp u e))) -> fg_ok M B D S d"
			(mm1-proof
				(let* ((b (lambda (i) (list 'Lsyl (irt-pj 7 i) 'anr))))
					(let*
						((hasK
								(list 'Lmpd (list 'Lmpd (b 6) (list 'Lmpd (list 'Lsyl 'anl (b 5)) (list 'fgk_zwAll (b 2) (list 'Lsyl 'anl (b 4))))) (list 'sem_eexd (list 'exp (irt-app 'fgk_relCode '(La1i ws_setSet) (list 'anwl (b 3)) (irt-app 'fgk_zfSpec (list 'anwl (b 7)) '(iand (Lsyl anl anr) (Lsyl fgk_zCbv (Lsyl anr anr)))))))))
							(base
								(lambda (n) (map (lambda (h) (irt-up n h)) (list '(Lsyl anl anl) (b 1) (b 2) (b 3) (b 4) (b 5))))))
						(with-dummies (aux1 aux2 aux3 aux4 aux5)
							(list 'Lmpd (list 'Lsyl 'word_splitNat (list 'Lsyl 'anl (b 5)))
								(list 'eord (list 'exp (cons 'fgk_zf0 (append (base 1) (list (irt-up 1 (b 7)) (irt-up 1 hasK) 'anr)))) (list 'sem_eexd (list 'exp (list 'fgk_zf1 '(Lsyl anl (Lsyl anl anl)) '(Lsyl anl (Lsyl anr (Lsyl anl anl))) '(Lsyl anr (Lsyl anr (Lsyl anl anl))) (irt-up 1 (b 1)) (irt-up 1 (b 2)) (irt-up 1 (b 3)) (irt-up 1 (b 4)) (irt-up 1 (b 5)) (irt-up 1 (b 6)) (irt-up 1 (b 7)) (irt-up 1 hasK) '(Lsyl anl anr) '(Lsyl anr anr)))))))))))
		(theorem F pub fg_okZf ((M B D S class) (d set)) #"fg_hyp M B D -> fg_zf M B D S d -> fg_ok M B D S d"
			'(impd @ exp @ sem_eexd @ sem_eexd @ sem_eexd @ sem_eexd @ sem_eexd @ sem_eexd @ sem_eexd @
				sem_eexd @ exp (!! fgk_zfK aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)))))
