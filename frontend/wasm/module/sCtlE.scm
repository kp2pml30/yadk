# Transpiled once from R3.1.3/fg/sCtlE.mm1 at 53d8059; this is the source
(define-library (frontend wasm module sCtlE)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (frontend wasm module sCtlD) F) frontend/wasm/module/sCtlD:)
		(only (model wasm core cong) ws-cc ws-cw)
		(only (frontend wasm module sCtlA) fgc-HC fgc-cat fgc-in8 fgc-pset fgc-root fgc-wrap)
		(only (frontend wasm module sCtlB) fgc-ne)
		(only (frontend wasm module sCtlC) fgc-bl)
		(only (model yair irTyping) irt-app irt-expn irt-iands irt-iexs irt-pj irt-up))
	(export F fgc-anl fgc-ex fgc-pop fgc-exs fgc-pops fgc-brFrmP fgc-brUpP fgc-brLoopP fgc-brBlkP fgc-brBlkC)
	(begin
		(define F (unit "frontend/wasm/module/sCtlE"))
		(import-unit F frontend/wasm/module/sCtlD:F)
		# Label types of a label context are type lists
		(def F fgc_ltys ((G class) (dummy f i set)) wff #"fg_isSeq G /\ A. i A. f (ws_nth G i f -> ws_tys f)")
		(def F fgc_ltysR ((dummy a b set)) class #"relationClass a b (fgc_ltys (ws_fst (ws_snd b)))")
		(theorem F fgc_ltysCong ((A B class)) #"A = B -> (fgc_ltys A <-> fgc_ltys B)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (ws-cw '(fgc_ltys A) 'A))))
		(theorem F fgc_ltysAt ((n v set)) #"iterEdge n v fgc_ltysR <-> fgc_ltys (ws_fst (ws_snd v))"
			'(!! relationAt aux1 aux2 @ La1i @ Lsyl fgc_ltysCong @ Lsyl ws_fstEq @ Lsyl ws_sndEq (bi2i mSetEq)))
		(theorem F fgc_nthI ((G I I2 F class)) #"I = I2 -> (ws_nth G I F <-> ws_nth G I2 F)"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (ws-cw '(ws_nth G I F) 'I))))
		(theorem F fgc_ltysNil () #"fgc_ltys bytes_empty"
			(mm1-proof
				(let* ((nn '(ax_mp fgl_isSeqNil fg_nthNat)))
					(refine
						(list 'iani 'fgl_isSeqNil
							(list '!! 'ax_gen 'i
								(list '!! 'ax_gen 'f (list 'sylc 'absurd (list 'Lsyl 'ordZeroLeast (list 'Lsyl (irt-pj 3 1) nn)) (list 'mpbid '(La1i (ax_mp ws_lenEmpty fgc_ltCongR)) (list 'Lsyl (irt-pj 3 2) nn))))))))))
		(theorem F fgc_lt1 ((I class)) #"pNat I -> paLT I (ms mz) -> I = mz"
			'(exp @ Lmpd (sylc ordSuccBound anl anr) @ eord
				(exp @ mpbid (sylc pPeano2 (Lsyl anl anl) (La1i pZeroNat)) anr)
				(exp @ sylc absurd (Lsyl ordZeroLeast (Lsyl anl anl))
					(mpbid (sylc ordSucc (Lsyl anl anl) (La1i pZeroNat)) anr))))
		(theorem F fgc_ltysCons ((T G class)) #"ws_tys T -> fgc_ltys G -> fgc_ltys (seq_cons T G)"
			(mm1-proof
				(let* ((sq '(sylc fgl_isSeqCons (Lsyl fg_tysSet anl) (Lsyl anl anr))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14)
						(list 'exp
							(list 'iand sq
								(list '!! 'iald 'i (list '!! 'iald 'f (list 'exp (list 'fgc_casesd (list 'mpbird (list 'Lsyl 'fgc_tysC (list 'mEqTrd (list 'opsSym (list 'sylc 'fg_nthAt (list 'Lsyl sq 'anll) '(Lsyl anr anl))) (list 'mEqTrd '(sylc ws_atEq (La1i mEqId) anr) (list 'sylc 'fg_nthAt (list 'Lsyl sq 'anll) '(sylc fg_nthCons0 (Lsyl fg_tysSet (Lsyl anl anll)) (Lsyl anl (Lsyl anr anll))))))) '(Lsyl anl anll)) (list 'Lmpd (list 'sylc 'word_compare (list 'Lsyl (irt-pj 3 1) (list 'sylc 'fg_nthNat (list 'Lsyl sq 'anll) '(Lsyl anr anl))) '(La1i (pSuccNat pZeroNat))) (list 'eord (list 'exp (list '!! 'opsUse 'd 'anr (list 'Lmpd (list 'mpbid (list 'sylc 'fg_nthConsS '(Lsyl anl (Lsyl anr (Lsyl anl (Lsyl anll anl)))) '(Lsyl indNatCv (Lsyl anl anr))) (list 'mpbid '(Lsyl fgc_nthI (mEqTrd (opsSym (Lsyl anr anr)) (mEqTrd (DaddS1 (La1i pZeroNat) (Lsyl indNatCv (Lsyl anl anr))) (Tsuceqd (Dadd01 (Lsyl indNatCv (Lsyl anl anr))))))) '(Lsyl anr (Lsyl anll anl)))) '(Lsyl (!! eal f) (Lsyl (!! eal d) (Lsyl anr (Lsyl anr (Lsyl anl (Lsyl anll anl))))))))) (list 'exp (list 'sylc 'absurd '(Lsyl anr anl) (list 'sylc 'fgc_lt1 (list 'Lsyl (irt-pj 3 1) (list 'sylc 'fg_nthNat (list 'Lsyl sq '(Lsyl anll anl)) '(Lsyl anr (Lsyl anl anl)))) 'anr)))))))))))))))
		(theorem F fgc_ltysStep ((M D Fn Tb Cm class) (w v u set))
			#"fgc_ltys (ws_fst (ws_snd v)) -> fg_lstep M D Fn Tb Cm w v u -> fgc_ltys (ws_fst (ws_snd u))"
			`(Lcom12 @ !! eex aux1 @ !! eex aux2 @ !! eex aux3 @ !! eex aux4 @ !! eex aux5 @ !! eex aux6 @ !! eex aux7 @ !! eex aux8 @ !! eex aux9 @ !! eex aux10 @ !! eex aux11 @ Lcom12 @ exp @
				mpbird (Lsyl fgc_ltysCong (Lsyl ,(irt-pj 5 2) (Lsyl fgl_lcProj (Lsyl anlr anr)))) @ sylc
				fgc_ltysCons (Lsyl ,(irt-pj 12 2) (Lsyl anr anr))
				(mpbid (Lsyl fgc_ltysCong (Lsyl ,(irt-pj 5 2) (Lsyl fgl_lcProj (Lsyl anll anr)))) anl)))
		(theorem F fgc_ltysStable ((M D Fn Tb Cm Cpb B0 class) (w s set))
			#"s = fg_lc mz (seq_cons (ws_results Fn) bytes_empty) (ws_results Fn) Cpb B0 -> ws_tys (ws_results Fn) -> foldStable s (fg_lrel M D Fn Tb Cm w) fgc_ltysR"
			`(exp @ iand
				(!! iald e @ Lsyl ax_1 @ mpbird (La1i fgc_ltysAt) @ mpbird
					(Lsyl fgc_ltysCong (Lsyl ,(irt-pj 5 2) (Lsyl fgl_lcProj anl))) @ sylc fgc_ltysCons anr
					(La1i fgc_ltysNil))
				(!! iald n @ !! iald m @ !! iald v @ !! iald u @ exp @ exp @ exp @ mpbird
					(La1i fgc_ltysAt) @ Lmpd (Lsyl (bi1i fgl_fLrelAt) anr) @ Lsyl fgc_ltysStep
					(Lsyl (bi1i fgc_ltysAt) anllr))))
		(theorem F fgc_lctxTys ((M D Fn Tb Cm class) (w set) (Cpb B0 Ls G Z Cp Bt class))
			#"fg_lctx M D Fn Tb Cm w Cpb B0 Ls G Z Cp Bt -> ws_tys (ws_results Fn) -> fgc_ltys G"
			`(!! eex aux1 @ !! eex aux3 @ !! eex aux2 @ exp @ mpbid
				(Lsyl fgc_ltysCong (Lsyl ,(irt-pj 5 2) (Lsyl fgl_lcProj (Lsyl anlr anl)))) @ Lsyl
				(bi1i fgc_ltysAt) @ sylc foldInduction (Lmpd anr @ Lsyl fgc_ltysStable (Lsyl anll anl))
				(Lsyl anr anl)))
		(theorem F fgc_nthOfAt ((G class) (i b set)) #"bytes_at G i b -> ws_nth G i b"
			'(!! fgl_fEx2 aux1 aux2 (La1i ws_setSet) (La1i ws_setSet) @ iand
				(iand (Lsyl anr anl)
					(mpbird
						(bitrd (Lsyl edgeL @ Lsyl (bi1i mSetEq) @ Lsyl anr anl)
							(Lsyl edgeR @ Lsyl (bi1i mSetEq) anr)) (Lsyl anl anl))) anr))
		(theorem F fgc_ltysNth ((G I F class)) #"fgc_ltys G -> ws_nth G I F -> ws_tys F"
			'(Lcom12 @ !! eex i @ !! eex b @ Lcom12 @ exp @ mpbid (Lsyl fgc_tysC (Lsyl anr anr)) @ Lmpd
				(Lsyl fgc_nthOfAt (Lsyl anlr anr)) (Lsyl (!! eal b) @ Lsyl (!! eal i) @ Lsyl anr anl)))
		# Small facts
		(theorem F fgc_predE ((I class)) #"pNat I -> ~ I = mz -> I = ms (ws_pred I) /\ pNat (ws_pred I)"
			(mm1-proof
				(let* ((nd '(Lsyl indNatCv (Lsyl anl anr))))
					(let*
						((eI
								(list 'mEqTrd '(opsSym (Lsyl anr anr)) (list 'mEqTrd (list 'DaddS1 '(La1i pZeroNat) nd) (list 'Tsuceqd (list 'Dadd01 nd))))))
						(let* ((ep (list 'mEqTrd (list 'Lsyl 'ws_predEq eI) (list 'Lsyl 'ws_predS nd))))
							(refine
								(list 'exp (list 'Lmpd '(sylc word_compare anl (La1i (pSuccNat pZeroNat))) (list 'eord (list 'exp (list '!! 'opsUse 'd 'anr (list 'iand (list 'mEqTrd eI (list 'Tsuceqd (list 'opsSym ep))) (list 'mpbird (list 'Lsyl 'bNatCong ep) nd)))) '(exp (sylc absurd (Lsyl anr anl) (sylc fgc_lt1 (Lsyl anl anl) anr))))))))))))
		(theorem F fgc_w64Le ((X Y class)) #"pNat X -> ws_le X Y -> ws_w64 Y -> ws_w64 X"
			(irt-expn 3
				(list 'iand (irt-pj 3 1)
					(list 'fgl_nLeLt (irt-pj 3 1) (list 'Lsyl 'anl (irt-pj 3 3)) (irt-pj 3 2)
						(list 'Lsyl 'anr (irt-pj 3 3))))))
		(theorem F fgc_jdgG ((G G2 C A Z P class)) #"G = G2 -> ws_jdg G C A Z P = ws_jdg G2 C A Z P"
			(mm1-proof (ws-cc '(ws_jdg G C A Z P) 'G)))
		# `br` at a frame (only `br 0` types): return through it
		(theorem F fgc_brFrm
			((bound c k v ls fs u m sp fp cp w fn cb g z bt a f j set)
				(G (wff c k v ls fs u m sp fp cp w fn cb g z bt a f j)) (M B D S I R class) (d set)
				(hH #"G -> fg_hyp M B D") (hS #"G -> S = ws_run c k v ls fs u m")
				(hd #"G -> d = fe_cfg c sp fp cp u w")
				(hw #"G -> fe_world word_V (fe_prog M) B w /\ fg_hr M m w") (hrg #"G -> fe_regs sp fp cp u")
				(hfs #"G -> ~ fs = mz") (hF #"G -> fg_fctx M B D w fs fn fp cb u")
				(hL #"G -> fg_locs w (fg_lt fn) v fp")
				(hX
					#"G -> fg_lctx M D fn (fg_tb fn fp) (pAdd cb D) w cb (pAdd fp (ws_len (fg_lt fn))) ls g z cp bt")
				(hsg #"G -> fg_seg w a k bt") (hsp #"G -> sp = pAdd bt (ws_len k)")
				(hsub #"G -> c e. fe_sub M") (hc #"G -> c = ws_cons (ws_inst ws_tBr I) R")
				(hls #"G -> ls = mz") (hf #"G -> ws_nth g I f") (ha #"G -> a = ws_app f j")
				(hj #"G -> ws_tys j"))
			#"G -> fg_ok M B D S d"
			(mm1-proof
				(let* ((r '(La1i mEqId)))
					(mm1-focus
						(tac-bind
							(tac-bind
								(mm1-have 'hnil (list 'Lsyl 'fg_lctxNil (list 'mpbid (irt-app 'fgl_fLctxCong r r r r r 'hls r r r r) 'hX)))
								mm1-refine-value)
							(lambda (%_)
								(tac-bind (tac-bind (mm1-have 'hg (list 'Lsyl (irt-pj 4 1) 'hnil)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hcp (list 'Lsyl (irt-pj 4 3) 'hnil)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hn (irt-app 'fgc_num 'hH 'hF 'hfs 'hX)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hval (list 'Lsyl (irt-pj 5 1) 'hH)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'htr (list 'Lsyl 'fg_tysSig (list 'Lsyl (irt-pj 5 3) (list 'sylc 'fg_validFn 'hval (list 'Lsyl (irt-pj 4 1) 'hn))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hRst '(Lsyl fg_tysSet htr)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hgs (list 'Lsyl (irt-pj 8 5) '(Lsyl anr hn))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hnn '(sylc fg_nthNat hgs hf)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_len g = ms mz") (lambda (%v4) (mm1-have 'hlg %v4 '(mEqTrd (Lsyl ws_lenEq hg) (mEqTrd (sylc fg_lenCons hRst (La1i fgl_isSeqNil)) (La1i (Tsuceq ws_lenEmpty))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> I = mz") (lambda (%v5) (mm1-have 'hI %v5 (list 'sylc 'fgc_lt1 (list 'Lsyl (irt-pj 3 1) 'hnn) (list 'mpbid '(Lsyl fgc_ltCongR hlg) (list 'Lsyl (irt-pj 3 2) 'hnn)))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hs1 '(sylc fgl_isSeqCons hRst (La1i fgl_isSeqNil))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> f = ws_results fn") (lambda (%v6) (mm1-have 'hff %v6 '(mEqTrd (opsSym (sylc fg_nthAt hgs hf)) (mEqTrd (sylc ws_atEq hg hI) (sylc fg_nthAt hs1 (sylc fg_nthCons0 hRst (La1i fgl_isSeqNil)))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> c = ws_cons (ws_inst ws_tBr mz) R") (lambda (%v7) (mm1-have 'hc0 %v7 '(mEqTrd hc (sylc ws_prEq (sylc ws_prEq (La1i mEqId) hI) (La1i mEqId)))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hsubc '(mpbid (Lsyl fek_elEq hc0) hsub)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hRs (list 'Lsyl (irt-pj 4 3) '(Lsyl fg_subRest hsubc))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hCs '(Lsyl anl (sylc fg_blkSub hH hsubc))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hblk '(mpbid (Lsyl fgc_blkCong (Lsyl fg_tmplBr0 hRs)) (Lsyl anr (sylc fg_blkSub hH hsubc)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hd1 '(mEqTrd hd (Lsyl fgb_cfgC hc0))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hft (irt-app 'fgc_frameTop 'hH 'hF 'hfs)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'pj (list 'Lsyl (irt-pj 3 1) 'hft)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> cp = ms (ws_pred cb)") (lambda (%v8) (mm1-have 'hcpE %v8 (list 'mEqTrd 'hcp (list 'Lsyl (irt-pj 3 2) 'hft))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hcl (list 'Lsyl (irt-pj 3 3) 'hft)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hcp1 '(mEqTrd (DaddS2 pj (La1i pZeroNat)) (mEqTrd (Tsuceqd (Dadd02 pj)) (opsSym hcpE)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hjw (list 'iand 'pj (irt-app 'ordTrans 'pj '(mpbid (Lsyl fgc_ltCongR (opsSym hcpE)) (Lsyl ordLtSuccSelf pj)) (list 'Lsyl 'anr (list 'Lsyl (irt-pj 4 3) 'hrg))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hrun (irt-app 'fg_rBr0Frm 'hblk 'hCs 'hd1 'hrg '(Lsyl anl (Lsyl anl hw)) 'hcp1 'hjw 'hcl '(La1i fg_hasRet) '(La1i fg_hasCp))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hhas (irt-app 'fgc_hasCfg '(Lsyl fg_hasSub hsubc) 'hCs 'hrg 'hd1)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hnx0 '(mEqTrd (Lsyl fgc_nextCong (mEqTrd hS (Lsyl fgc_runC hc0))) (La1i (ws_doBr ws_runLive ws_getCode)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_labels (ws_run (ws_cons (ws_inst ws_tBr mz) R) k v ls fs u m) = mz") (lambda (%v9) (mm1-have 'hl0 %v9 '(mEqTrd (La1i ws_getLabels) hls)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_next M B S = ws_return k fs m") (lambda (%v10) (mm1-have 'hnx %v10 '(mEqTrd hnx0 (mEqTrd (Lsyl ws_ifT hl0) (mEqTrd (La1i (ax_mp ws_getImmR ws_ifT)) (La1i (ws_returnEq ws_getStack ws_getFrames ws_getMem)))))))) mm1-refine-value) (lambda (%_) (tac-bind (refine '(!! fgc_okGoS aux1 hhas hrun (sylc fgc_cfgSet (La1i fgc_aRetSet) hrg) (Lmpd hrg (Lmpd hd (Lmpd hsub (Lsyl fgt_dnRet hH)))) (Lsyl orr (fgc_arI hS hls hw hrg hfs hF hL hX hsg hsp (mEqTrd ha (sylc ws_appEq hff (La1i mEqId))) hj hnx)))) mm1-refine-value)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
		# `br 0` at a loop label: restart its body with no operands
		(theorem F fgc_brLoop
			((bound c k v ls fs u m sp fp cp w fn cb g z bt g2 z2 cp2 bt2 t o h q set)
				(G (wff c k v ls fs u m sp fp cp w fn cb g z bt g2 z2 cp2 bt2 t o h q)) (M B D S I R class)
				(d set) (hH #"G -> fg_hyp M B D") (hS #"G -> S = ws_run c k v ls fs u m")
				(hd #"G -> d = fe_cfg c sp fp cp u w")
				(hw #"G -> fe_world word_V (fe_prog M) B w /\ fg_hr M m w") (hrg #"G -> fe_regs sp fp cp u")
				(hfs #"G -> ~ fs = mz") (hF #"G -> fg_fctx M B D w fs fn fp cb u")
				(hL #"G -> fg_locs w (fg_lt fn) v fp")
				(hX
					#"G -> fg_lctx M D fn (fg_tb fn fp) (pAdd cb D) w cb (pAdd fp (ws_len (fg_lt fn))) ls g z cp bt")
				(hsp #"G -> sp = pAdd bt (ws_len k)") (hsub #"G -> c e. fe_sub M")
				(hc #"G -> c = ws_cons (ws_inst ws_tBr I) R") (hls #"G -> ~ ls = mz")
				(hcpE #"G -> cp = ms cp2") (hbtE #"G -> bt = pAdd bt2 (ws_len (ws_lOuter (ws_fst ls)))")
				(hgE #"G -> g = seq_cons t g2")
				(hX2
					#"G -> fg_lctx M D fn (fg_tb fn fp) (pAdd cb D) w cb (pAdd fp (ws_len (fg_lt fn))) (ws_snd ls) g2 z2 cp2 bt2")
				(hlok #"G -> fg_lok M D fn (fg_tb fn fp) (pAdd cb D) w g2 z2 cp2 bt2 (ws_fst ls) t z o h q")
				(hI #"G -> I = mz") (hkd #"G -> ws_lKind (ws_fst ls) = ms mz"))
			#"G -> fg_ok M B D S d"
			(mm1-proof
				(let* ((r '(La1i mEqId)))
					(mm1-focus
						(tac-bind
							(tac-bind
								(tac-bind (mm1-formula #"G -> c = ws_cons (ws_inst ws_tBr mz) R") (lambda (%v11) (mm1-have 'hc0 %v11 '(mEqTrd hc (sylc ws_prEq (sylc ws_prEq (La1i mEqId) hI) (La1i mEqId))))))
								mm1-refine-value)
							(lambda (%_)
								(tac-bind (tac-bind (mm1-have 'hsubc '(mpbid (Lsyl fek_elEq hc0) hsub)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hRs (list 'Lsyl (irt-pj 4 3) '(Lsyl fg_subRest hsubc))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hCs '(Lsyl anl (sylc fg_blkSub hH hsubc))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hblk '(mpbid (Lsyl fgc_blkCong (Lsyl fg_tmplBr0 hRs)) (Lsyl anr (sylc fg_blkSub hH hsubc)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hd1 '(mEqTrd hd (Lsyl fgb_cfgC hc0))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hn (irt-app 'fgc_num 'hH 'hF 'hfs 'hX)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'pbt (list 'Lsyl (irt-pj 8 2) '(Lsyl anr hn))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hn2 (irt-app 'fgc_num 'hH 'hF 'hfs 'hX2)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'pcp2 (list 'Lsyl (irt-pj 8 1) '(Lsyl anr hn2))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'l11 (list 'Lsyl (irt-pj 12 11) 'hlok)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hl2 (list 'Lmpd (list 'Lsyl (irt-pj 12 6) 'hlok) (list 'eord '(exp (sylc absurd (La1i (ax_mp pZeroNat fgc_ne0)) (mEqTrd (opsSym (Lsyl anl anr)) (anwl hkd)))) '(exp anr)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hcp1 '(mEqTrd (DaddS2 pcp2 (La1i pZeroNat)) (mEqTrd (Tsuceqd (Dadd02 pcp2)) (opsSym hcpE)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hw2 (list 'iand 'pcp2 (irt-app 'ordTrans 'pcp2 '(mpbid (Lsyl fgc_ltCongR (opsSym hcpE)) (Lsyl ordLtSuccSelf pcp2)) (list 'Lsyl 'anr (list 'Lsyl (irt-pj 4 3) 'hrg))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'wsp (list 'Lsyl (irt-pj 4 1) 'hrg)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hbtw '(Lmpd wsp (sylc fgc_w64Le pbt (mpbird (sylc ws_leCong (La1i mEqId) hsp) (fgl_leAdd pbt (La1i fgl_nLenNat)))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hBdy (list 'Lsyl (irt-pj 5 5) 'hl2)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hBs '(Lsyl anl (sylc fg_blkSub hH hBdy))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hrun (irt-app 'fg_rBr0Loop 'hblk 'hCs 'hd1 'hrg '(Lsyl anl (Lsyl anl hw)) 'hcp1 'hw2 (irt-app 'fgl_sClEq (list 'Lsyl (irt-pj 5 1) 'l11) '(La1i mEqId) '(mEqTrd (La1i fe_c1Ms) (opsSym hkd))) (irt-app 'fgl_sClEq (list 'Lsyl (irt-pj 5 3) 'l11) '(La1i mEqId) 'hbtE) 'hbtw (list 'Lsyl (irt-pj 5 4) 'l11) '(Lsyl fg_hasSub hBdy) '(La1i fg_hasRet) '(La1i fg_hasCp))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hhas (irt-app 'fgc_hasCfg '(Lsyl fg_hasSub hsubc) 'hCs 'hrg 'hd1)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hnx0 '(mEqTrd (Lsyl fgc_nextCong (mEqTrd hS (Lsyl fgc_runC hc0))) (La1i (ws_doBr ws_runLive ws_getCode)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ~ ws_labels (ws_run (ws_cons (ws_inst ws_tBr mz) R) k v ls fs u m) = mz") (lambda (%v12) (mm1-have 'hlne %v12 '(mtd hls (exp (mEqTrd (La1i (ax_mp ws_getLabels Teqcom)) anr)))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_next M B S = ws_run (ws_lBody (ws_fst ls)) bytes_empty v ls fs u m") (lambda (%v13) (mm1-have 'hnx %v13 '(mEqTrd hnx0 (mEqTrd (Lsyl ws_ifF hlne) (mEqTrd (La1i (ax_mp ws_getImmR ws_ifT)) (mEqTrd (Lsyl ws_ifT (mEqTrd (La1i (ws_fstEq (ws_fstEq ws_getLabels))) hkd)) (La1i (ws_runEq (ws_fstEq (ws_sndEq (ws_sndEq (ws_fstEq ws_getLabels)))) mEqId ws_getVars ws_getLabels ws_getFrames ws_getUsed ws_getMem))))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hder (list 'mpbid (irt-app 'fgl_fDerCong r r '(Lsyl fgc_jdgG (opsSym hgE))) (list 'Lsyl (irt-pj 5 3) 'hl2))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hle2 (list 'mpbird '(Lsyl fgc_leB hbtE) (list 'Lsyl (irt-pj 5 4) 'hl2))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hact (irt-app 'fgc_actIX 'hfs 'hF 'hL 'hX '(Lsyl fg_ctDer hder) 'hle2 '(La1i fg_segNil) '(opsSym (mEqTrd (Taddeq2d (La1i ws_lenEmpty)) (Dadd02 pbt))) 'hBdy '(La1i (fg_tysSet fg_tysEmpty)) '(La1i ws_setSet) '(La1i ws_setSet) '(La1i ws_setSet) '(La1i ws_setSet))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hrg1 (list 'iand (list 'iand (list 'iand 'hbtw (list 'Lsyl (irt-pj 4 2) 'hrg)) (list 'Lsyl (irt-pj 4 3) 'hrg)) (list 'Lsyl (irt-pj 4 4) 'hrg))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hrel (irt-app 'fgc_relIL 'hBs '(La1i (fg_tysSet fg_tysEmpty)) '(La1i ws_setSet) '(La1i ws_setSet) 'hnx 'hw 'hrg1 'hact)) mm1-refine-value) (lambda (%_) (tac-bind (refine '(!! fgc_okGo aux1 hhas hrun (sylc fgc_cfgSet hBs hrg1) (Lsyl orl (Lsyl orl (Lsyl orl hrel))))) mm1-refine-value)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
		# `br (d + 1)` at a label: pop it, `br d` with the operands above the outer ones
		(theorem F fgc_brUp
			((bound c k v ls fs u m sp fp cp w fn cb g z bt a p g2 z2 cp2 bt2 t o h q f j set)
				(G (wff c k v ls fs u m sp fp cp w fn cb g z bt a p g2 z2 cp2 bt2 t o h q f j))
				(M B D S I R class) (d set) (hH #"G -> fg_hyp M B D") (hS #"G -> S = ws_run c k v ls fs u m")
				(hd #"G -> d = fe_cfg c sp fp cp u w")
				(hw #"G -> fe_world word_V (fe_prog M) B w /\ fg_hr M m w") (hrg #"G -> fe_regs sp fp cp u")
				(hfs #"G -> ~ fs = mz") (hF #"G -> fg_fctx M B D w fs fn fp cb u")
				(hL #"G -> fg_locs w (fg_lt fn) v fp")
				(hX
					#"G -> fg_lctx M D fn (fg_tb fn fp) (pAdd cb D) w cb (pAdd fp (ws_len (fg_lt fn))) ls g z cp bt")
				(hct #"G -> fg_ct (ws_funcs M) (fg_lt fn) (ws_results fn) D g c a z p")
				(hle #"G -> ws_le (pAdd bt p) (fg_tb fn fp)") (hsg #"G -> fg_seg w a k bt")
				(hsp #"G -> sp = pAdd bt (ws_len k)") (hsub #"G -> c e. fe_sub M")
				(hc #"G -> c = ws_cons (ws_inst ws_tBr I) R") (hls #"G -> ~ ls = mz")
				(hcpE #"G -> cp = ms cp2") (hbtE #"G -> bt = pAdd bt2 (ws_len (ws_lOuter (ws_fst ls)))")
				(hgE #"G -> g = seq_cons t g2")
				(hX2
					#"G -> fg_lctx M D fn (fg_tb fn fp) (pAdd cb D) w cb (pAdd fp (ws_len (fg_lt fn))) (ws_snd ls) g2 z2 cp2 bt2")
				(hlok #"G -> fg_lok M D fn (fg_tb fn fp) (pAdd cb D) w g2 z2 cp2 bt2 (ws_fst ls) t z o h q")
				(hf #"G -> ws_nth g I f") (ha #"G -> a = ws_app f j") (hj #"G -> ws_tys j")
				(hIne #"G -> ~ I = mz"))
			#"G -> fg_ok M B D S d"
			(mm1-proof
				(mm1-focus
					(tac-bind (tac-bind (mm1-have 'hsubc '(mpbid (Lsyl fek_elEq hc) hsub)) mm1-refine-value)
						(lambda (%_)
							(tac-bind (tac-bind (mm1-have 'hsr '(Lsyl fg_subRest hsubc)) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (mm1-have 'hIs (list 'Lsyl (irt-pj 4 2) 'hsr)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hRs (list 'Lsyl (irt-pj 4 3) 'hsr)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hCs '(Lsyl anl (sylc fg_blkSub hH hsubc))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hup '(sylc fg_subBrUp hsubc hIne)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hBrSet '(Lsyl anl (sylc fg_blkSub hH hup))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hblk (list 'mpbid (list 'Lsyl 'fgc_blkCong (irt-app 'fg_tmplBrUp 'hIne 'hIs 'hRs)) '(Lsyl anr (sylc fg_blkSub hH hsubc)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hd1 '(mEqTrd hd (Lsyl fgb_cfgC hc))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hn0 (irt-app 'fgc_num 'hH 'hF 'hfs 'hX)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hn (irt-app 'fgc_num 'hH 'hF 'hfs 'hX2)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'pcp2 (list 'Lsyl (irt-pj 8 1) '(Lsyl anr hn))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'pbt2 (list 'Lsyl (irt-pj 8 2) '(Lsyl anr hn))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hg2s (list 'Lsyl (irt-pj 8 5) '(Lsyl anr hn))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hgs (list 'Lsyl (irt-pj 8 5) '(Lsyl anr hn0))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hval (list 'Lsyl (irt-pj 5 1) 'hH)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'htr (list 'Lsyl 'fg_tysSig (list 'Lsyl (irt-pj 5 3) (list 'sylc 'fg_validFn 'hval (list 'Lsyl (irt-pj 4 1) 'hn))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'tyf '(sylc fgc_ltysNth (sylc fgc_lctxTys hX htr) hf)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hpe (list 'sylc 'fgc_predE (list 'Lsyl (irt-pj 3 1) '(sylc fg_nthNat hgs hf)) 'hIne)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hf2 (list 'mpbid (list 'sylc 'fg_nthConsS 'hg2s '(Lsyl anr hpe)) '(mpbid (bitrd (Lsyl ws_nthCongL hgE) (Lsyl fgc_nthI (Lsyl anl hpe))) hf))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'l7 (list 'Lsyl (irt-pj 12 7) 'hlok)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hcp1 '(mEqTrd (DaddS2 pcp2 (La1i pZeroNat)) (mEqTrd (Tsuceqd (Dadd02 pcp2)) (opsSym hcpE)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hw2 (list 'iand 'pcp2 (irt-app 'ordTrans 'pcp2 '(mpbid (Lsyl fgc_ltCongR (opsSym hcpE)) (Lsyl ordLtSuccSelf pcp2)) (list 'Lsyl 'anr (list 'Lsyl (irt-pj 4 3) 'hrg))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fe_regs sp fp cp2 u") (lambda (%v14) (mm1-have 'hrg2 %v14 (list 'iand (list 'iand (list 'iand (list 'Lsyl (irt-pj 4 1) 'hrg) (list 'Lsyl (irt-pj 4 2) 'hrg)) 'hw2) (list 'Lsyl (irt-pj 4 4) 'hrg))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hrun (irt-app 'fg_rBrUp 'hblk 'hCs 'hd1 'hrg 'hcp1 'hw2 'hBrSet '(Lsyl fg_hasSub hup))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hhas (irt-app 'fgc_hasCfg '(Lsyl fg_hasSub hsubc) 'hCs 'hrg 'hd1)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hnx0 '(mEqTrd (Lsyl fgc_nextCong (mEqTrd hS (Lsyl fgc_runC hc))) (La1i (ws_doBr ws_runLive ws_getCode)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ~ ws_labels (ws_run (ws_cons (ws_inst ws_tBr I) R) k v ls fs u m) = mz") (lambda (%v15) (mm1-have 'hlne %v15 '(mtd hls (exp (mEqTrd (La1i (ax_mp ws_getLabels Teqcom)) anr)))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ~ ws_imm (ws_run (ws_cons (ws_inst ws_tBr I) R) k v ls fs u m) = mz") (lambda (%v16) (mm1-have 'hine %v16 '(mtd hIne (exp (mEqTrd (La1i (ax_mp ws_getImmR Teqcom)) anr)))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_next M B S = ws_run (fe_brCode (ws_pred I) mz) (ws_app k (ws_lOuter (ws_fst ls))) v (ws_snd ls) fs u m") (lambda (%v17) (mm1-have 'hnx %v17 '(mEqTrd hnx0 (mEqTrd (Lsyl ws_ifF hlne) (mEqTrd (Lsyl ws_ifF hine) (La1i (ws_runEq (ws_prEq (ws_prEq mEqId (ws_predEq ws_getImmR)) mEqId) (ws_appEq ws_getStack (ws_lOuterEq (ws_fstEq ws_getLabels))) ws_getVars (ws_sndEq ws_getLabels) ws_getFrames ws_getUsed ws_getMem)))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hsga '(mpbid (Lsyl fgb_segA ha) hsg)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hjn (irt-app 'fg_segJoin 'l7 '(mpbid (Lsyl fgc_segB hbtE) hsga) 'pbt2)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'tyo '(Lsyl fg_stkTys (Lsyl anl (Lsyl fg_segLen l7)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hAss '(Lmpd (Lsyl fg_tysIsSeq tyo) (sylc fgc_appAss (Lsyl fg_tysIsSeq tyf) (Lsyl fg_tysIsSeq hj)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hj2 '(mpbid (Lsyl fgb_segA hAss) hjn)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hsk '(Lsyl fgl_fSeqI (Lsyl fg_stkSeq (Lsyl anl (Lsyl fg_segLen hsg))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hso '(Lsyl fgl_fSeqI (Lsyl fg_stkSeq (Lsyl anl (Lsyl fg_segLen l7))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> sp = pAdd bt2 (ws_len (ws_app k (ws_lOuter (ws_fst ls))))") (lambda (%v18) (mm1-have 'hspE %v18 '(mEqTrd hsp (mEqTrd (Lsyl fgc_addL hbtE) (mEqTrd (Daddass pbt2 (La1i fgl_nLenNat) (La1i fgl_nLenNat)) (Taddeq2d (mEqTrd (Daddcom (La1i fgl_nLenNat) (La1i fgl_nLenNat)) (opsSym (sylc fg_lenApp hsk hso)))))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'pbt '(mpbird (Lsyl bNatCong hbtE) (Lsyl fgl_nAddNat pbt2))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'pp '(Lsyl anl (Lsyl fg_ctPeak hct))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hlkp '(mpbird (sylc ws_leCong (Lsyl anr (Lsyl fg_segLen hsg)) (La1i mEqId)) (Lsyl anr (Lsyl fg_ctPeak hct)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'e2 '(mpbird (sylc ws_leCong hsp (La1i mEqId)) (fgl_leTr (sylc pAddNat pbt (La1i fgl_nLenNat)) (sylc pAddNat pbt pp) (fgc_leAdd pbt (La1i fgl_nLenNat) pp hlkp) hle))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'e1 '(mEqTrd (Taddeq2d (opsSym (Lsyl anr (Lsyl fg_segLen hj2)))) (opsSym hspE))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hle2 '(mpbird (sylc ws_leCong e1 (La1i mEqId)) e2)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'tyK '(sylc fg_tysApp hj tyo)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hact (irt-app 'fgc_actIX 'hfs 'hF 'hL 'hX2 '(Lmpd tyK (sylc fg_ctBrCode (La1i (ws_natSet pZeroNat)) hf2)) 'hle2 'hj2 'hspE 'hup '(Lsyl fg_tysSet (sylc fg_tysApp tyf tyK)) '(La1i ws_setSet) '(La1i ws_setSet) '(La1i ws_setSet) '(La1i (ws_natSet fgl_nLenNat)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hrel (irt-app 'fgc_relIL 'hBrSet '(Lsyl fg_stkSet (Lsyl anl (Lsyl fg_segLen hj2))) '(La1i ws_setSet) '(Lsyl fgr_sndSet (La1i ws_setSet)) 'hnx 'hw 'hrg2 'hact)) mm1-refine-value) (lambda (%_) (tac-bind (refine '(!! fgc_okGo aux1 hhas hrun (sylc fgc_cfgSet hBrSet hrg2) (Lsyl orl (Lsyl orl (Lsyl orl hrel))))) mm1-refine-value))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
		# Copy pending: introduction with set witnesses, and the configuration as a set
		(theorem F fgc_cpyI0 ((bound s t n sp fp cp u k w set) (M B D S d class) (bound e i y set))
			#"ws_isSet S -> ws_live S -> d = fe_cfgC fe_aCp s t n sp fp cp u k w -> fe_world word_V (fe_prog M) B w -> fe_regs sp fp cp u -> ws_w64 s -> ws_w64 t -> ws_w64 n -> ws_w64 (pAdd s n) -> ws_le t s -> A. e ((fe_world word_V (fe_prog M) B e /\ fg_same w e t n /\ A. i A. y (word_below n i -> fe_cl w fe_hOS (pAdd s i) y -> fe_cl e fe_hOS (pAdd t i) y)) -> fg_rel M B D S (fe_cfg k sp fp cp u e)) -> fg_cpy M B D S d"
			(irt-expn 11
				(list 'iand (list 'iand (irt-pj 11 1) (irt-pj 11 2))
					(irt-iexs 9
						(mm1-apply-variadic irt-iands
							(map (lambda (i) (irt-pj 11 i)) '(3 4 5 6 7 8 9 10 11)))))))
		(theorem F fgc_cpyCong ((M B D S C E class)) #"C = E -> (fg_cpy M B D S C <-> fg_cpy M B D S E)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12) (ws-cw '(fg_cpy M B D S C) 'C))))
		(theorem F fgc_aCpSet () #"ws_isSet fe_aCp"
			(fgc-pset 'ir_czIsSet 'ir_n2IsSet))
		(theorem F fgc_cfgCSet ((V Sr Ds N SP FP CP U K class) (w set))
			#"ws_isSet V -> ws_w64 Sr -> ws_w64 Ds -> ws_w64 N -> fe_regs SP FP CP U -> ws_isSet K -> ws_isSet (fe_cfgC V Sr Ds N SP FP CP U K w)"
			'(exp @ exp @ exp @ exp @ exp @ sylc ir_pairIsSet (Lsyl an4l anl) @ sylc ir_pairIsSet
				(Lsyl fgc_w64Set @ Lsyl an3lr anl) @ sylc ir_pairIsSet (Lsyl fgc_w64Set @ Lsyl anllr anl)
				@ sylc ir_pairIsSet (Lsyl fgc_w64Set @ Lsyl anlr anl) @ sylc fgc_regsSet (Lsyl anr anl) @
				Lsyl (Lcom12 ir_pairIsSet @ ir_pairIsSet ir_setIsSet ir_czIsSet) anr))
		(theorem F fgc_cfgCs ((V S S2 T N SP FP CP U K class) (w set))
			#"S = S2 -> fe_cfgC V S T N SP FP CP U K w = fe_cfgC V S2 T N SP FP CP U K w"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (ws-cc '(fe_cfgC V S T N SP FP CP U K w) 'S))))
		(theorem F fgc_cfgCn ((V S T N N2 SP FP CP U K class) (w set))
			#"N = N2 -> fe_cfgC V S T N SP FP CP U K w = fe_cfgC V S T N2 SP FP CP U K w"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (ws-cc '(fe_cfgC V S T N SP FP CP U K w) 'N))))
		(theorem F fgc_cfgCq ((V S T N SP SP2 FP CP U K class) (w set))
			#"SP = SP2 -> fe_cfgC V S T N SP FP CP U K w = fe_cfgC V S T N SP2 FP CP U K w"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10) (ws-cc '(fe_cfgC V S T N SP FP CP U K w) 'SP))))
		(theorem F fgc_cfgCk ((V S T N SP FP CP U K K2 class) (w set))
			#"K = K2 -> fe_cfgC V S T N SP FP CP U K w = fe_cfgC V S T N SP FP CP U K2 w"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18) (ws-cc '(fe_cfgC V S T N SP FP CP U K w) 'K))))
		(theorem F fgc_runSet ((C K V L F U Mm class))
			#"ws_isSet C -> ws_isSet K -> ws_isSet V -> ws_isSet L -> ws_isSet F -> ws_isSet U -> ws_isSet Mm -> ws_isSet (ws_run C K V L F U Mm)"
			(irt-expn 7
				(list 'sylc 'ws_prSet '(La1i (ws_natSet pZeroNat))
					(list 'sylc 'ws_prSet (irt-pj 7 1)
						(list 'sylc 'ws_prSet (irt-pj 7 2)
							(list 'sylc 'ws_prSet (irt-pj 7 3) (list 'sylc 'ws_prSet (irt-pj 7 4) (list 'sylc 'ws_prSet (irt-pj 7 5) (list 'sylc 'ws_prSet (irt-pj 7 6) (irt-pj 7 7))))))))))
		(theorem F fgc_cpN ((w e set) (N N2 S T class) (bound i y set))
			#"N = N2 -> (A. i A. y (word_below N i -> fe_cl w fe_hOS (pAdd S i) y -> fe_cl e fe_hOS (pAdd T i) y) <-> A. i A. y (word_below N2 i -> fe_cl w fe_hOS (pAdd S i) y -> fe_cl e fe_hOS (pAdd T i) y))"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(tac-bind
						(mm1-formula
							#"A. i A. y (word_below N i -> fe_cl w fe_hOS (pAdd S i) y -> fe_cl e fe_hOS (pAdd T i) y)")
						(lambda (%v24) (ws-cw %v24 'N))))))
		(theorem F fgc_runTake ((C K N N2 O V L F U Mm class))
			#"N = N2 -> ws_run C (ws_app (seq_take K N) O) V L F U Mm = ws_run C (ws_app (seq_take K N2) O) V L F U Mm"
			(mm1-proof
				(ws-cc '(ws_run C (ws_app (seq_take K N) O) V L F U Mm) 'N)))
		# `br 0` at a block label, once the results are copied down: continue after the label
		(theorem F fgc_brBlkE
			((bound k v ls fs u m fp w e fn cb g2 z2 cp2 bt2 bt z o qp jj s n q kk i y set)
				(G (wff k v ls fs u m fp w e fn cb g2 z2 cp2 bt2 bt z o qp jj s n q kk)) (M B D S2 class)
				(hH #"G -> fg_hyp M B D") (hfs #"G -> ~ fs = mz")
				(hS2
					#"G -> S2 = ws_run (ws_lAfter (ws_fst ls)) (ws_app (seq_take k (ws_len z)) (ws_lOuter (ws_fst ls))) v (ws_snd ls) fs u m")
				(hF #"G -> fg_fctx M B D w fs fn fp cb u") (hL #"G -> fg_locs w (fg_lt fn) v fp")
				(hX2
					#"G -> fg_lctx M D fn (fg_tb fn fp) (pAdd cb D) w cb (pAdd fp (ws_len (fg_lt fn))) (ws_snd ls) g2 z2 cp2 bt2")
				(hl7 #"G -> fg_seg w o (ws_lOuter (ws_fst ls)) bt2")
				(hder
					#"G -> fg_der (ws_funcs M) (fg_lt fn) (ws_results fn) D (ws_jdg g2 (ws_lAfter (ws_fst ls)) (ws_app z o) z2 qp)")
				(hleq #"G -> ws_le (pAdd bt2 qp) (fg_tb fn fp)")
				(hsubA #"G -> ws_lAfter (ws_fst ls) e. fe_sub M")
				(htop #"G -> fg_seg w z (seq_take k (ws_len z)) (pAdd bt (ws_len jj))")
				(hbtE #"G -> bt = pAdd bt2 (ws_len (ws_lOuter (ws_fst ls)))")
				(hs #"G -> s = pAdd bt (ws_len jj)") (hn #"G -> n = ws_len z")
				(hq #"G -> q = pAdd bt (ws_len z)") (hk #"G -> kk = ws_lAfter (ws_fst ls)")
				(tyz #"G -> ws_tys z") (hwe #"G -> fe_world word_V (fe_prog M) B e /\ fg_hr M m e")
				(hsame #"G -> fg_same w e bt n") (hrg #"G -> fe_regs q fp cp2 u"))
			#"G -> A. i A. y (word_below n i -> fe_cl w fe_hOS (pAdd s i) y -> fe_cl e fe_hOS (pAdd bt i) y) -> fg_rel M B D S2 (fe_cfg kk q fp cp2 u e)"
			(mm1-proof
				(let* ((nL '(La1i fgl_nLenNat)))
					(let*
						((agr
								(lambda (nlo nhi lehi) (irt-app 'fg_agrSame 'hsame 'pbt 'pn nlo nhi (list 'Lsyl 'orl lehi)))))
						(mm1-focus
							(tac-bind
								(tac-bind (mm1-have 'hn2 (irt-app 'fgc_num 'hH 'hF 'hfs 'hX2)) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (mm1-have 'pfp (list 'Lsyl (irt-pj 4 2) 'hn2)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'pcb (list 'Lsyl (irt-pj 4 3) 'hn2)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'pbt2 (list 'Lsyl (irt-pj 8 2) '(Lsyl anr hn2))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hB0 (list 'Lsyl (irt-pj 8 4) '(Lsyl anr hn2))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'pB0 '(Lsyl fgl_nAddNat pfp)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'pbt '(mpbird (Lsyl bNatCong hbtE) (Lsyl fgl_nAddNat pbt2))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'pn '(mpbird (Lsyl bNatCong hn) (La1i fgl_nLenNat))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hbt2bt '(mpbird (sylc ws_leCong (La1i mEqId) hbtE) (fgl_leAdd pbt2 (La1i fgl_nLenNat)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hB0bt '(fgl_leTr pB0 pbt2 hB0 hbt2bt)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hfpbt '(fgl_leTr pfp pB0 (fgl_leAdd pfp (La1i fgl_nLenNat)) hB0bt)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hF2 (list 'sylc 'fg_fctxAgr 'hF (agr '(La1i pZeroNat) 'pfp 'hfpbt))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hL2 (irt-app 'fg_locsAgr 'hL 'pfp (agr 'pfp '(Lsyl fgl_nAddNat pfp) '(mpbird (sylc ws_leCong (Taddeq2d (Lsyl anr (Lsyl fg_locsLen hL))) (La1i mEqId)) hB0bt)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hX3 (irt-app 'fg_lctxAgr 'hX2 (agr 'pB0 'pbt2 'hbt2bt) 'pcb 'pB0)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hO2 (irt-app 'fg_segAgr 'hl7 'pbt2 (agr 'pbt2 '(Lsyl fgl_nAddNat pbt2) '(mpbird (sylc ws_leCong (opsSym hbtE) (La1i mEqId)) (fgl_leId pbt))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'htop2 '(mpbird (Lsyl fgc_segB hs) htop)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hlT '(mEqTrd (Lsyl anr (Lsyl fg_segLen htop)) (opsSym hn))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'ps '(mpbird (Lsyl bNatCong hs) (sylc pAddNat pbt (La1i fgl_nLenNat)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'htopE '(syld (bi2d (Lsyl fgc_cpN hlT)) (Lmpd pbt (Lmpd ps (Lsyl fg_segCopy htop2))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hjoin (list 'syld 'htopE (list 'exp (irt-app 'fg_segJoin '(anwl hO2) '(mpbid (Lsyl fgc_segB (anwl hbtE)) anr) '(anwl pbt2))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hsk '(Lsyl fgl_fSeqI (Lsyl fg_stkSeq (Lsyl anl (Lsyl fg_segLen htop))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hso '(Lsyl fgl_fSeqI (Lsyl fg_stkSeq (Lsyl anl (Lsyl fg_segLen hl7))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hSp (list 'mEqTrd 'hq (list 'mEqTrd '(Lsyl fgc_addL hbtE) (list 'mEqTrd (list 'Daddass 'pbt2 nL nL) (list 'Taddeq2d (list 'mEqTrd (list 'Daddcom nL nL) '(opsSym (mEqTrd (sylc fg_lenApp hsk hso) (Lsyl fgc_addL (Lsyl anr (Lsyl fg_segLen htop))))))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'tyo '(Lsyl fg_stkTys (Lsyl anl (Lsyl fg_segLen hl7)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hAs '(Lsyl fg_tysSet (sylc fg_tysApp tyz tyo))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hCa '(Lsyl anl (sylc fg_blkSub hH hsubA))) mm1-refine-value) (lambda (%_) (tac-bind (refine (list 'syld 'hjoin (list 'exp (list 'mpbid '(Lsyl fgc_relCong (Lsyl fgb_cfgC (opsSym (anwl hk)))) (irt-app 'fgc_relIL '(anwl hCa) '(Lsyl fg_stkSet (Lsyl anl (Lsyl fg_segLen anr))) '(La1i ws_setSet) '(Lsyl fgr_sndSet (La1i ws_setSet)) '(anwl hS2) '(anwl hwe) '(anwl hrg) (irt-app 'fgc_actIX '(anwl hfs) '(anwl hF2) '(anwl hL2) '(anwl hX3) '(anwl (Lsyl fg_ctDer hder)) '(anwl hleq) 'anr '(anwl hSp) '(anwl hsubA) '(anwl hAs) '(La1i ws_setSet) '(La1i ws_setSet) '(La1i ws_setSet) '(La1i ws_setSet))))))) mm1-refine-value))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
		(theorem F fgc_liveC ((A B class)) #"A = B -> (ws_live A <-> ws_live B)"
			(mm1-proof (ws-cw '(ws_live A) 'A)))
		# `br 0` at a block label: copy its results down onto the outer operands, then continue after it
		(theorem F fgc_brBlk
			((bound c k v ls fs u m sp fp cp w fn cb g z bt a g2 z2 cp2 bt2 t o h q f jj set)
				(G (wff c k v ls fs u m sp fp cp w fn cb g z bt a g2 z2 cp2 bt2 t o h q f jj))
				(M B D S I R class) (d set) (hH #"G -> fg_hyp M B D") (hS #"G -> S = ws_run c k v ls fs u m")
				(hd #"G -> d = fe_cfg c sp fp cp u w")
				(hw #"G -> fe_world word_V (fe_prog M) B w /\ fg_hr M m w") (hrg #"G -> fe_regs sp fp cp u")
				(hfs #"G -> ~ fs = mz") (hF #"G -> fg_fctx M B D w fs fn fp cb u")
				(hL #"G -> fg_locs w (fg_lt fn) v fp")
				(hX
					#"G -> fg_lctx M D fn (fg_tb fn fp) (pAdd cb D) w cb (pAdd fp (ws_len (fg_lt fn))) ls g z cp bt")
				(hsg #"G -> fg_seg w a k bt") (hsp #"G -> sp = pAdd bt (ws_len k)")
				(hsub #"G -> c e. fe_sub M") (hc #"G -> c = ws_cons (ws_inst ws_tBr I) R")
				(hls #"G -> ~ ls = mz") (hcpE #"G -> cp = ms cp2")
				(hbtE #"G -> bt = pAdd bt2 (ws_len (ws_lOuter (ws_fst ls)))") (hgE #"G -> g = seq_cons t g2")
				(hX2
					#"G -> fg_lctx M D fn (fg_tb fn fp) (pAdd cb D) w cb (pAdd fp (ws_len (fg_lt fn))) (ws_snd ls) g2 z2 cp2 bt2")
				(hlok #"G -> fg_lok M D fn (fg_tb fn fp) (pAdd cb D) w g2 z2 cp2 bt2 (ws_fst ls) t z o h q")
				(hf #"G -> ws_nth g I f") (ha #"G -> a = ws_app f jj") (hj #"G -> ws_tys jj")
				(hI #"G -> I = mz") (hkd #"G -> ws_lKind (ws_fst ls) = mz"))
			#"G -> fg_ok M B D S d"
			(mm1-proof
				(let*
					((nL '(La1i fgl_nLenNat)) (pS '(Lsyl anr (Lsyl anl (Lsyl anl anl))))
						(pN '(Lsyl anr (Lsyl anl anl))) (pQ '(Lsyl anr anl)) (pK 'anr))
					(let* ((u4 (lambda (x) (irt-up 4 x))))
						(let*
							((ws4 (list 'mpbird '(Lsyl fgc_w64Cong (Lsyl anr (Lsyl anl (Lsyl anl anl)))) (u4 'wSRC)))
								(wn4 (list 'mpbird '(Lsyl fgc_w64Cong (Lsyl anr (Lsyl anl anl))) (u4 'wN)))
								(wq4 (list 'mpbird '(Lsyl fgc_w64Cong (Lsyl anr anl)) (u4 'wSP1))))
							(let*
								((rg4 (list 'iand (list 'iand (list 'iand wq4 (u4 (list 'Lsyl (irt-pj 4 2) 'hrg))) (u4 'hw2)) (u4 '(Lsyl anr hrg)))))
								(mm1-focus (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> c = ws_cons (ws_inst ws_tBr mz) R") (lambda (%v28) (mm1-have 'hc0 %v28 '(mEqTrd hc (sylc ws_prEq (sylc ws_prEq (La1i mEqId) hI) (La1i mEqId)))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hsubc '(mpbid (Lsyl fek_elEq hc0) hsub)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hRs (list 'Lsyl (irt-pj 4 3) '(Lsyl fg_subRest hsubc))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hCs '(Lsyl anl (sylc fg_blkSub hH hsubc))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hblk '(mpbid (Lsyl fgc_blkCong (Lsyl fg_tmplBr0 hRs)) (Lsyl anr (sylc fg_blkSub hH hsubc)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hd1 '(mEqTrd hd (Lsyl fgb_cfgC hc0))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hn0 (irt-app 'fgc_num 'hH 'hF 'hfs 'hX)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hn (irt-app 'fgc_num 'hH 'hF 'hfs 'hX2)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'pcp2 (list 'Lsyl (irt-pj 8 1) '(Lsyl anr hn))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hg2s (list 'Lsyl (irt-pj 8 5) '(Lsyl anr hn))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hgs (list 'Lsyl (irt-pj 8 5) '(Lsyl anr hn0))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'pbt (list 'Lsyl (irt-pj 8 2) '(Lsyl anr hn0))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'l2 (list 'Lsyl (irt-pj 12 2) 'hlok)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'l3 (list 'Lsyl (irt-pj 12 3) 'hlok)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'l5 (list 'Lsyl (irt-pj 12 5) 'hlok)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'l6 (list 'Lsyl (irt-pj 12 6) 'hlok)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'l7 (list 'Lsyl (irt-pj 12 7) 'hlok)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'l8 (list 'Lsyl (irt-pj 12 8) 'hlok)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'l9 (list 'Lsyl (irt-pj 12 9) 'hlok)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'l10 (list 'Lsyl (irt-pj 12 10) 'hlok)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'l11 (list 'Lsyl (irt-pj 12 11) 'hlok)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hl1 '(Lmpd l6 (eord (exp anr) (exp (sylc absurd (La1i (ax_mp pZeroNat fgc_ne0)) (mEqTrd (opsSym (anwl hkd)) (Lsyl anl (Lsyl anl (Lsyl anl (Lsyl anl anr)))))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hsT '(Lsyl fg_tysSet l2)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hff '(mEqTrd (opsSym (sylc fg_nthAt hgs hf)) (mEqTrd (sylc ws_atEq hgE hI) (mEqTrd (sylc fg_nthAt (sylc fgl_isSeqCons hsT hg2s) (sylc fg_nthCons0 hsT hg2s)) (Lsyl anr hl1))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'ha2 '(mEqTrd ha (sylc ws_appEq hff (La1i mEqId)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hsga '(mpbid (Lsyl fgb_segA ha2) hsg)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hsplit (irt-app 'fg_segSplit 'hsga 'l3 'hj 'pbt)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'htop (list 'Lsyl (irt-pj 3 3) 'hsplit)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'eK '(mEqTrd (Lsyl anr (Lsyl fg_segLen hsg)) (mEqTrd (Lsyl ws_lenEq ha2) (sylc fg_lenApp (Lsyl fg_tysIsSeq l3) (Lsyl fg_tysIsSeq hj))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hspK '(mEqTrd hsp (Taddeq2d eK))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'pSRC (list 'sylc 'pAddNat 'pbt nL)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'eSRC (list 'mEqTrd (list 'Daddass 'pbt nL nL) (list 'mEqTrd (list 'Taddeq2d (list 'Daddcom nL nL)) '(opsSym hspK)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'wsp (list 'Lsyl (irt-pj 4 1) 'hrg)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'wSRC (list 'Lmpd 'wsp (list 'sylc 'fgc_w64Le 'pSRC (list 'mpbird '(sylc ws_leCong (La1i mEqId) (opsSym eSRC)) (list 'fgl_leAdd 'pSRC nL))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'pSP1 (list 'sylc 'pAddNat 'pbt nL)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'wSP1 (list 'Lmpd 'wsp (list 'sylc 'fgc_w64Le 'pSP1 (list 'mpbird '(sylc ws_leCong (La1i mEqId) hspK) (list 'fgc_leAdd 'pbt nL (list 'sylc 'pAddNat nL nL) (list 'fgl_leAdd nL nL)))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'wN (list 'Lmpd 'wSP1 (list 'sylc 'fgc_w64Le nL (list 'fgl_nLeAddL 'pbt nL)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'wbt (list 'Lmpd 'wsp (list 'sylc 'fgc_w64Le 'pbt (list 'mpbird '(sylc ws_leCong (La1i mEqId) hsp) (list 'fgl_leAdd 'pbt nL))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hcp1 '(mEqTrd (DaddS2 pcp2 (La1i pZeroNat)) (mEqTrd (Tsuceqd (Dadd02 pcp2)) (opsSym hcpE)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hw2 (list 'iand 'pcp2 (irt-app 'ordTrans 'pcp2 '(mpbid (Lsyl fgc_ltCongR (opsSym hcpE)) (Lsyl ordLtSuccSelf pcp2)) (list 'Lsyl 'anr (list 'Lsyl (irt-pj 4 3) 'hrg))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hrun (irt-app 'fe_rBr0Blk 'hblk 'hCs 'hd1 'hrg 'hcp1 'hw2 (irt-app 'fgl_sClEq (list 'Lsyl (irt-pj 5 1) 'l11) '(La1i mEqId) '(opsSym hkd)) (irt-app 'fgl_sClEq (list 'Lsyl (irt-pj 5 2) 'l11) '(La1i mEqId) '(opsSym l5)) 'wN (irt-app 'fgl_sClEq (list 'Lsyl (irt-pj 5 3) 'l11) '(La1i mEqId) 'hbtE) 'wbt (list 'Lsyl (irt-pj 5 5) 'l11) '(Lsyl fg_hasSub l10) 'eSRC 'wSRC '(La1i mEqId) 'wSP1 '(La1i fg_hasRet) '(La1i fg_hasCp))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hhas (irt-app 'fgc_hasCfg '(Lsyl fg_hasSub hsubc) 'hCs 'hrg 'hd1)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hnx0 '(mEqTrd (Lsyl fgc_nextCong (mEqTrd hS (Lsyl fgc_runC hc0))) (La1i (ws_doBr ws_runLive ws_getCode)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ~ ws_labels (ws_run (ws_cons (ws_inst ws_tBr mz) R) k v ls fs u m) = mz") (lambda (%v29) (mm1-have 'hlne %v29 '(mtd hls (exp (mEqTrd (La1i (ax_mp ws_getLabels Teqcom)) anr)))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ~ ws_lKind (ws_fst (ws_labels (ws_run (ws_cons (ws_inst ws_tBr mz) R) k v ls fs u m))) = ms mz") (lambda (%v30) (mm1-have 'hkne %v30 '(mtd (La1i (ax_mp pZeroNat fgc_ne0)) (exp (mEqTrd (opsSym (anwl (mEqTrd (La1i (ws_fstEq (ws_fstEq ws_getLabels))) hkd))) anr)))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_le (ws_lN (ws_fst (ws_labels (ws_run (ws_cons (ws_inst ws_tBr mz) R) k v ls fs u m)))) (ws_len (ws_stack (ws_run (ws_cons (ws_inst ws_tBr mz) R) k v ls fs u m)))") (lambda (%v31) (mm1-have 'hNle %v31 (list 'mpbird '(sylc ws_leCong (mEqTrd (La1i (fgc_lNC (ws_fstEq ws_getLabels))) l5) (mEqTrd (La1i (ws_lenEq ws_getStack)) eK)) (list 'fgl_leAdd nL nL))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_next M B S = ws_run (ws_lAfter (ws_fst ls)) (ws_app (seq_take k (ws_len z)) (ws_lOuter (ws_fst ls))) v (ws_snd ls) fs u m") (lambda (%v32) (mm1-have 'hnx %v32 '(mEqTrd hnx0 (mEqTrd (Lsyl ws_ifF hlne) (mEqTrd (La1i (ax_mp ws_getImmR ws_ifT)) (mEqTrd (Lsyl ws_ifF hkne) (mEqTrd (Lsyl ws_ifT hNle) (mEqTrd (La1i (ws_runEq (fgc_lAfterC (ws_fstEq ws_getLabels)) (ws_appEq (ws_takeEq ws_getStack (fgc_lNC (ws_fstEq ws_getLabels))) (ws_lOuterEq (ws_fstEq ws_getLabels))) ws_getVars (ws_sndEq ws_getLabels) ws_getFrames ws_getUsed ws_getMem)) (Lsyl fgc_runTake l5)))))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hAfs '(Lsyl anl (sylc fg_blkSub hH l10))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hS2set '(sylc fgl_fSetEq (opsSym hnx) (Lmpd (La1i ws_setSet) (Lmpd (La1i ws_setSet) (Lmpd (La1i ws_setSet) (Lmpd (Lsyl fgr_sndSet (La1i ws_setSet)) (Lmpd (La1i ws_setSet) (Lmpd (Lsyl fg_stkSet (sylc fg_stkApp (Lsyl anl (Lsyl fg_segLen htop)) (Lsyl anl (Lsyl fg_segLen l7)))) (Lsyl fgc_runSet hAfs))))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hS2live '(mpbird (Lsyl fgc_liveC hnx) (La1i ws_runLive))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hleBS (list 'fgl_leAdd 'pbt nL)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hrg1 (list 'iand (list 'iand (list 'iand 'wSP1 (list 'Lsyl (irt-pj 4 2) 'hrg)) 'hw2) (list 'Lsyl (irt-pj 4 4) 'hrg))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hCset (irt-app 'fgc_cfgCSet '(La1i fgc_aCpSet) 'wSRC 'wbt 'wN 'hrg1 'hAfs)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fg_cpy M B D (ws_next M B S) (fe_cfgC fe_aCp (pAdd bt (ws_len jj)) bt (ws_len z) (pAdd bt (ws_len z)) fp cp2 u (ws_lAfter (ws_fst ls)) w)") (lambda (%v33) (mm1-have 'hcpy %v33 (list 'Lmpd '(fgl_fEx1 (La1i fgl_fAddSet) anr) (list 'sem_eexd (list 'exp (list 'Lmpd '(fgl_fEx1 (La1i (ws_natSet fgl_nLenNat)) anr) (list 'sem_eexd (list 'exp (list 'Lmpd '(fgl_fEx1 (La1i fgl_fAddSet) anr) (list 'sem_eexd (list 'exp (list 'Lmpd (list 'fgl_fEx1 (irt-up 3 'hAfs) 'anr) (list 'sem_eexd (list 'exp (list 'mpbid (list 'Lsyl 'fgc_cpyCong (list 'mEqTrd (list 'Lsyl 'fgc_cfgCs pS) (list 'mEqTrd (list 'Lsyl 'fgc_cfgCn pN) (list 'mEqTrd (list 'Lsyl 'fgc_cfgCq pQ) (list 'Lsyl 'fgc_cfgCk pK))))) (list 'Lmpd (irt-app 'fgc_cfgCSet '(La1i fgc_aCpSet) ws4 (u4 'wbt) wn4 rg4 '(La1i ws_setSet)) (list 'sem_eexd (list 'exp (list 'mpbid '(Lsyl fgc_cpyCong anr) (irt-app 'fgc_cpyI0 (irt-up 5 'hS2set) (irt-up 5 'hS2live) 'anr (irt-up 5 '(Lsyl anl hw)) (irt-up 1 rg4) (irt-up 1 ws4) (irt-up 5 'wbt) (irt-up 1 wn4) (list 'mpbird (list 'Lsyl 'fgc_w64Cong (list 'mEqTrd (list 'sylc 'pAddEq (irt-up 1 pS) (irt-up 1 pN)) (irt-up 5 'eSRC))) (irt-up 5 'wsp)) (list 'mpbird (list 'sylc 'ws_leCong '(La1i mEqId) (irt-up 1 pS)) (irt-up 5 'hleBS)) (list '!! 'iald 'e (list 'impd (list 'exp (list 'fgc_brBlkE (irt-up 6 'hH) (irt-up 6 'hfs) (irt-up 6 'hnx) (irt-up 6 'hF) (irt-up 6 'hL) (irt-up 6 'hX2) (irt-up 6 'l7) (irt-up 6 'l8) (irt-up 6 'l9) (irt-up 6 'l10) (irt-up 6 'htop) (irt-up 6 'hbtE) (irt-up 2 pS) (irt-up 2 pN) (irt-up 2 pQ) (irt-up 2 pK) (irt-up 6 'l3) (list 'iand '(Lsyl anl anr) (list 'sylc 'fg_hrMs '(Lsyl anr (Lsyl anr anr)) (irt-up 6 '(Lsyl anr hw)))) '(Lsyl anr anr) (irt-up 2 rg4)))))))))))))))))))))))))) mm1-refine-value) (lambda (%_) (tac-bind (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11) '(fgc_okGo hhas hrun hCset (Lsyl orl (Lsyl orr hcpy)))) mm1-refine-value))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
		# `br`: the root runs no `br`; split on a label on top, the depth, and the label kind
		(define (fgc-anl n) (if (= n 1) 'anl (list 'Lsyl 'anl (fgc-anl (- n 1)))))
		(define (fgc-ex i c1) (list 'Lsyl (irt-pj 3 i) (list 'Lsyl 'anr c1)))
		(define (fgc-pop i c3) (list 'Lsyl (irt-pj 6 i) (list 'Lsyl 'anr c3)))
		(define (fgc-exs c1) (map (lambda (i) (fgc-ex i c1)) '(1 2 3)))
		(define (fgc-pops c3 is) (map (lambda (i) (fgc-pop i c3)) is))
		(define fgc-brFrmP
			(fgc-cat '(fgc_brFrm) (fgc-bl (fgc-anl 2) '(0 1 2 3 4 5 6 7 8 11 12 13 14)) '(anr) (fgc-exs 'anl)))
		(define fgc-brUpP
			(fgc-cat '(fgc_brUp) (fgc-bl (fgc-anl 4) '(0 1 2 3 4 5 6 7 8 9 10 11 12 13 14))
				(list (list 'Lsyl 'anr (fgc-anl 2))) (fgc-pops 'anl '(3 4 2 5 6)) (fgc-exs (fgc-anl 3)) '(anr)))
		(define fgc-brLoopP
			(fgc-cat '(fgc_brLoop) (fgc-bl (fgc-anl 5) '(0 1 2 3 4 5 6 7 8 12 13 14))
				(list (list 'Lsyl 'anr (fgc-anl 3))) (fgc-pops (fgc-anl 2) '(3 4 2 5 6)) '((Lsyl anr anl) anr)))
		(define fgc-brBlkP
			(list 'Lmpd (list 'Lsyl (irt-pj 12 6) (fgc-pop 6 (fgc-anl 2)))
				(list 'eord '(exp (Lsyl anl anr))
					'(exp (sylc absurd (Lsyl anr anl) (Lsyl anl (Lsyl anl (Lsyl anl (Lsyl anl anr)))))))))
		(define fgc-brBlkC
			(fgc-cat '(fgc_brBlk) (fgc-bl (fgc-anl 5) '(0 1 2 3 4 5 6 7 8 11 12 13 14))
				(list (list 'Lsyl 'anr (fgc-anl 3))) (fgc-pops (fgc-anl 2) '(3 4 2 5 6)) (fgc-exs (fgc-anl 4))
				(list '(Lsyl anr anl) fgc-brBlkP)))
		(theorem F pub fg_sBr ((M B D S I R class) (d set))
			#"fg_hyp M B D -> fg_rel M B D S d -> ws_code S = ws_cons (ws_inst ws_tBr I) R -> fg_ok M B D S d"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28)
				(fgc-wrap (fgc-root (fgc-ne 14 16))
					(list 'Lmpd (list 'Lsyl 'fg_ctBr (list 'mpbid (list 'Lsyl 'fgc_ctC fgc-HC) (fgc-in8 4)))
						(list 'sem_eexd
							(list 'sem_eexd
								(list 'exp (list 'fgc_casesd fgc-brFrmP (list 'Lmpd (list 'sylc 'fg_lctxPop (list 'Lsyl (fgc-in8 3) (fgc-anl 2)) 'anr) (list 'sem_eexd (list 'sem_eexd (list 'sem_eexd (list 'sem_eexd (list 'sem_eexd (list 'sem_eexd (list 'sem_eexd (list 'sem_eexd (list 'exp (list 'fgc_casesd (list 'fgc_casesd fgc-brLoopP fgc-brBlkC) fgc-brUpP)))))))))))))))))))))
