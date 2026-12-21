# Transpiled once from R3.1.3/fg/sCallC.mm1 at 53d8059; this is the source
(define-library (frontend wasm module sCallC)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (frontend wasm module sCallB) F) frontend/wasm/module/sCallB:)
		(rename (only (frontend wasm tactic rules) call-cc call-cw) (call-cc ws-cc) (call-cw ws-cw))
		(only (frontend wasm module run2a) append)
		(only (frontend wasm module sCallA) fgk-intro)
		(only (model yair irTyping) irt-app irt-expn irt-iands irt-pj irt-up))
	(export F fgk-proj)
	(begin
		(define F (unit "frontend/wasm/module/sCallC"))
		(import-unit F frontend/wasm/module/sCallB:F)
		# Small facts
		(theorem F fgk_w64Le
			((G wff) (A B class) (na #"G -> pNat A") (h #"G -> ws_le A B") (hb #"G -> ws_w64 B"))
			#"G -> ws_w64 A"
			'(iand na (fgl_nLeLt na (Lsyl anl hb) h (Lsyl anr hb))))
		(theorem F fgk_liveCong ((S T class)) #"S = T -> (ws_live S <-> ws_live T)"
			(mm1-proof (ws-cw '(ws_live S) 'S)))
		(theorem F fgk_runSet ((C K V L F U Mm class))
			#"ws_isSet C -> ws_isSet K -> ws_isSet V -> ws_isSet L -> ws_isSet F -> ws_isSet U -> ws_isSet Mm -> ws_isSet (ws_run C K V L F U Mm)"
			(irt-expn 7
				(list 'sylc 'ws_prSet '(La1i (ws_natSet pZeroNat))
					(list 'sylc 'ws_prSet (irt-pj 7 1)
						(list 'sylc 'ws_prSet (irt-pj 7 2)
							(list 'sylc 'ws_prSet (irt-pj 7 3) (list 'sylc 'ws_prSet (irt-pj 7 4) (list 'sylc 'ws_prSet (irt-pj 7 5) (list 'sylc 'ws_prSet (irt-pj 7 6) (irt-pj 7 7))))))))))
		(theorem F fgk_cpyN ((bound j x set) (A A2 S T class) (w e set))
			#"A = A2 -> (A. j A. x (word_below A j -> fe_cl w fe_hOS (pAdd S j) x -> fe_cl e fe_hOS (pAdd T j) x) <-> A. j A. x (word_below A2 j -> fe_cl w fe_hOS (pAdd S j) x -> fe_cl e fe_hOS (pAdd T j) x))"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(ws-cw
						'(wal j
							(wal x
								(wi (word_below A j) (wi (fe_cl w fe_hOS (pAdd S j) x) (fe_cl e fe_hOS (pAdd T j) x)))))
						'A))))
		# The WASM return through the top frame
		(theorem F fgk_retNext
			((G wff) (M B S K Fs Mm class) (hnx #"G -> ws_next M B S = ws_return K Fs Mm")
				(hfs #"G -> ~ Fs = mz") (hle #"G -> ws_le (ws_fN (ws_fst Fs)) (ws_len K)"))
			#"G -> ws_next M B S = ws_run (ws_fResume (ws_fst Fs)) (ws_app (seq_take K (ws_fN (ws_fst Fs))) (ws_fOuter (ws_fst Fs))) (ws_fVars (ws_fst Fs)) (ws_fLabels (ws_fst Fs)) (ws_snd Fs) (ws_fUsed (ws_fst Fs)) Mm"
			'(mEqTrd hnx (mEqTrd (Lsyl ws_ifF hfs) (Lsyl ws_ifT hle))))
		# Operands of a returning activation: `N` results above `x`, the results copied down to `OB`
		(theorem F fgk_retNum
			((G wff) (w set) (R X K Sp Fp L N class) (hsg #"G -> fg_seg w (ws_app R X) K (pAdd Fp L)")
				(tR #"G -> ws_tys R") (tX #"G -> ws_tys X") (nfp #"G -> pNat Fp") (nL #"G -> pNat L")
				(hsp #"G -> Sp = pAdd (pAdd Fp L) (ws_len K)") (wsp #"G -> ws_w64 Sp")
				(hN #"G -> N = ws_len R"))
			#"G -> fg_seg w R (seq_take K (ws_len R)) (pAdd (pAdd Fp L) (ws_len X)) /\ pAdd (pAdd (pAdd Fp L) (ws_len X)) N = Sp /\ ws_w64 (pAdd (pAdd Fp L) (ws_len X)) /\ ws_w64 N /\ ws_le N (ws_len K) /\ pNat (pAdd (pAdd Fp L) (ws_len X))"
			(mm1-proof
				(mm1-focus
					(tac-bind (tac-bind (mm1-have 'nb0 '(sylc pAddNat nfp nL)) mm1-refine-value)
						(lambda (%_)
							(tac-bind (tac-bind (mm1-have 'nx '(La1i fgl_nLenNat)) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat (ws_len R)") (lambda (%v3) (mm1-have 'nR %v3 '(La1i fgl_nLenNat)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'spl (irt-app 'fg_segSplit 'hsg 'tR 'tX 'nb0)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_len K = pAdd (ws_len R) (ws_len X)") (lambda (%v4) (mm1-have 'lenk %v4 '(mEqTrd (Lsyl anr (Lsyl fg_segLen hsg)) (sylc fg_lenApp (Lsyl fg_tysIsSeq tR) (Lsyl fg_tysIsSeq tX)))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'nS '(sylc pAddNat nb0 nx)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat N") (lambda (%v5) (mm1-have 'nN %v5 '(mpbird (Lsyl bNatCong hN) nR)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pAdd (pAdd (pAdd Fp L) (ws_len X)) N = Sp") (lambda (%v6) (mm1-have 'hs %v6 '(mEqTrd (Taddeq2d hN) (mEqTrd (Daddass nb0 nx nR) (mEqTrd (Taddeq2d (Daddcom nx nR)) (mEqTrd (Taddeq2d (opsSym lenk)) (opsSym hsp)))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'l1 '(mpbid (sylc ws_leCong (La1i mEqId) hs) (fgl_leAdd nS nN))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'l2 '(mpbid (sylc ws_leCong (La1i mEqId) hs) (fgl_nLeAddL nS nN))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_le N (ws_len K)") (lambda (%v7) (mm1-have 'l3 %v7 '(mpbird (sylc ws_leCong hN lenk) (fgl_leAdd nR nx))))) mm1-refine-value) (lambda (%_) (tac-bind (mm1-refine (irt-iands '(Lsyl anr spl) 'hs '(fgk_w64Le nS l1 wsp) '(fgk_w64Le nN l2 wsp) 'l3 'nS)) mm1-refine-value))))))))))))))))))))))))))
		(theorem F fgk_resEq ((F F2 class)) #"F = F2 -> ws_results F = ws_results F2"
			(mm1-proof (ws-cc '(ws_results F) 'F)))
		(define (fgk-proj path p)
			(if (mm1-null? path) p
				(list 'Lsyl (if (mm1-equal? (car path) 'f) 'fgl_fFstSet 'fgl_fSndSet) (fgk-proj (cdr path) p))))
		# `fg_ar` with the root frame on top: the results go to the bottom of the stack table, the root ends
		(theorem F fgk_arRoot
			((bound k fs m sp fp cp u w fn x set) (G (wff k fs m sp fp cp u w fn x)) (M B D S class) (d set)
				(hy #"G -> fg_hyp M B D") (hd #"G -> d = fe_cfg fe_aRet sp fp cp u w")
				(hw #"G -> fe_world word_V (fe_prog M) B w /\ fg_hr M m w") (hrg #"G -> fe_regs sp fp cp u")
				(hfs #"G -> ~ fs = mz")
				(hsg #"G -> fg_seg w (ws_app (ws_results fn) x) k (pAdd fp (ws_len (fg_lt fn)))")
				(hx #"G -> ws_tys x") (hsp #"G -> sp = pAdd (pAdd fp (ws_len (fg_lt fn))) (ws_len k)")
				(hnx #"G -> ws_next M B S = ws_return k fs m") (hfn #"G -> fg_fnOf M fn")
				(hN #"G -> ws_fN (ws_fst fs) = ws_len (ws_results fn)") (hF2 #"G -> ws_snd fs = mz")
				(hfn0 #"G -> fn = fe_fn M mz") (hres #"G -> ws_fResume (ws_fst fs) = mz")
				(hout #"G -> ws_fOuter (ws_fst fs) = bytes_empty")
				(hvar #"G -> ws_fVars (ws_fst fs) = bytes_empty") (hlab #"G -> ws_fLabels (ws_fst fs) = mz")
				(hcp #"G -> cp = ms mz") (hfu #"G -> ws_fUsed (ws_fst fs) = mz")
				(hrec #"G -> fg_frec w mz (ws_fN (ws_fst fs)) mz mz mz mz"))
			#"G -> fg_ok M B D S d"
			(mm1-proof
				(let*
					((z '(La1i fgk_w64z)) (r '(La1i mEqId)) (sfs '(La1i ws_setSet))
						(s0 '(La1i (ws_natSet pZeroNat))))
					(let* ((vf `(sylc fg_validFn (Lsyl ,(irt-pj 5 1) hy) hfn)))
						(let*
							((rn (list 'fgk_retNum 'hsg (list 'Lsyl 'fg_tysSig (list 'Lsyl (irt-pj 5 3) vf)) 'hx (list 'Lsyl 'anl (list 'Lsyl (irt-pj 4 2) 'hrg)) '(La1i fgl_nLenNat) 'hsp (list 'Lsyl (irt-pj 4 1) 'hrg) 'hN)))
							(let* ((R (lambda (i) (list 'Lsyl (irt-pj 6 i) rn))))
								(let* ((stkT (list 'Lsyl 'anl (list 'Lsyl 'fg_segLen (R 1)))) (nN (list 'Lsyl 'anl (R 4)))) (let* ((Kq (list 'mEqTrd '(sylc ws_appEq (sylc ws_takeEq (La1i mEqId) hN) hout) (list 'Lsyl 'ws_appEmptyR (list 'Lsyl 'fg_stkSeq stkT)))) (lenT (list 'mEqTrd (list 'Lsyl 'fg_stkLen stkT) '(opsSym hN))) (NX (list 'fgk_retNext 'hnx 'hfs (R 5))) (nSP1 (list 'sylc 'pAddNat '(La1i pZeroNat) nN))) (let* ((PK (list 'mpbird (list 'Lsyl 'ws_isSetCong Kq) (list 'Lsyl 'fg_stkSet stkT))) (w1 (list 'fgk_w64Le nSP1 (list 'mpbid (list 'sylc 'ws_leCong r (R 2)) (list 'fgl_nLeAddR '(La1i pZeroNat) (R 6) nN (list 'fgc_le0 (R 6)))) (list 'Lsyl (irt-pj 4 1) 'hrg)))) (let* ((hX (list 'iand (list 'mpbird (list 'Lsyl 'ws_isSetCong NX) (irt-app 'fgk_runSet (fgk-proj '(f s f) sfs) PK (fgk-proj '(f s s s f) sfs) (fgk-proj '(f s s s s f) sfs) (fgk-proj '(s) sfs) (fgk-proj '(s s s s s f) sfs) '(La1i ws_setSet))) (list 'mpbird (list 'Lsyl 'fgk_liveCong NX) '(La1i ws_runLive)))) (A (lambda (p) (list 'anwl p)))) (let* ((segE (irt-app 'fg_segCopy (A (R 1)) (A (R 6)) '(La1i pZeroNat) (list 'mpbid (list 'Lsyl 'fgk_cpyN (A (list 'opsSym lenT))) '(Lsyl anr anr))))) (let* ((seg0 (list 'mpbid (list 'bitrd '(Lsyl fgb_segA (Lsyl fgk_resEq (anwl hfn0))) (list 'Lsyl 'fgc_segK (A (list 'opsSym Kq)))) segE)) (speq (list 'mEqTrd (list 'Dadd01 (A nN)) (list 'mEqTrd (A (list 'opsSym lenT)) (list 'Lsyl 'ws_lenEq (A (list 'opsSym Kq))))))) (let* ((post (list 'iald (list 'exp (irt-app 'fgk_relRoot s0 (A PK) '(La1i ws_setSet) (list 'Lsyl 'ws_natSet (A nSP1)) (list 'mEqTrd (A NX) '(ws_runEqd (anwl hres) (La1i mEqId) (anwl hvar) (anwl hlab) (anwl hF2) (anwl hfu) (La1i mEqId))) '(iand (Lsyl anll anr) (sylc fg_hrMs (Lsyl anr (Lsyl anlr anr)) (anwl (Lsyl anr hw)))) (irt-iands (A w1) z z z) (irt-iands r r r r r r (list 'Lsyl 'orr (list 'iand r seg0)) speq)))))) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (list 'fgk_okRet 'hy 'hd '(Lsyl anl hw) 'hrg '(mEqTrd (Dadd01 (La1i (pSuccNat pZeroNat))) (opsSym hcp)) z (list 'Lsyl (irt-pj 6 2) 'hrec) (R 4) (list 'Lsyl (irt-pj 6 3) 'hrec) z (list 'Lsyl (irt-pj 6 4) 'hrec) z (list 'Lsyl (irt-pj 6 5) 'hrec) z (list 'Lsyl (irt-pj 6 6) 'hrec) '(La1i (ax_mp fg_subEnd fg_hasSub)) s0 (R 2) (R 3) r w1 (list 'fgc_le0 (R 6)) hX post)))))))))))))))
		# Activation introduction with class components
		(theorem F fgk_actFs ((M B D C K V Ls Fs Fs2 U Sp Fp Cp class) (w set))
			#"Fs = Fs2 -> (fg_act M B D w C K V Ls Fs U Sp Fp Cp <-> fg_act M B D w C K V Ls Fs2 U Sp Fp Cp)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10) (ws-cw '(fg_act M B D w C K V Ls Fs U Sp Fp Cp) 'Fs))))
		(theorem F fgk_actU ((M B D C K V Ls Fs U U2 Sp Fp Cp class) (w set))
			#"U = U2 -> (fg_act M B D w C K V Ls Fs U Sp Fp Cp <-> fg_act M B D w C K V Ls Fs U2 Sp Fp Cp)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10) (ws-cw '(fg_act M B D w C K V Ls Fs U Sp Fp Cp) 'U))))
		(theorem F fgk_actFp ((M B D C K V Ls Fs U Sp Fp Fp2 Cp class) (w set))
			#"Fp = Fp2 -> (fg_act M B D w C K V Ls Fs U Sp Fp Cp <-> fg_act M B D w C K V Ls Fs U Sp Fp2 Cp)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30 aux31 aux32 aux33 aux34 aux35 aux36 aux37 aux38 aux39) (ws-cw '(fg_act M B D w C K V Ls Fs U Sp Fp Cp) 'Fp))))
		(theorem F fgk_actCp ((M B D C K V Ls Fs U Sp Fp Cp Cp2 class) (w set))
			#"Cp = Cp2 -> (fg_act M B D w C K V Ls Fs U Sp Fp Cp <-> fg_act M B D w C K V Ls Fs U Sp Fp Cp2)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10) (ws-cw '(fg_act M B D w C K V Ls Fs U Sp Fp Cp) 'Cp))))
		(theorem F fgk_actEq ((M B D C K V Ls Fs U Sp Fp Cp C2 K2 V2 Ls2 Fs2 U2 Sp2 Fp2 Cp2 class) (w set))
			#"C = C2 -> K = K2 -> V = V2 -> Ls = Ls2 -> Fs = Fs2 -> U = U2 -> Sp = Sp2 -> Fp = Fp2 -> Cp = Cp2 -> (fg_act M B D w C K V Ls Fs U Sp Fp Cp <-> fg_act M B D w C2 K2 V2 Ls2 Fs2 U2 Sp2 Fp2 Cp2)"
			(irt-expn 9
				(list 'bitrd (list 'Lsyl 'fgb_actC (irt-pj 9 1))
					(list 'bitrd (list 'Lsyl 'fgb_actK (irt-pj 9 2))
						(list 'bitrd (list 'Lsyl 'fgb_actV (irt-pj 9 3))
							(list 'bitrd (list 'Lsyl 'fgc_actLs (irt-pj 9 4)) (list 'bitrd (list 'Lsyl 'fgk_actFs (irt-pj 9 5)) (list 'bitrd (list 'Lsyl 'fgk_actU (irt-pj 9 6)) (list 'bitrd (list 'Lsyl 'fgb_actSp (irt-pj 9 7)) (list 'bitrd (list 'Lsyl 'fgk_actFp (irt-pj 9 8)) (list 'Lsyl 'fgk_actCp (irt-pj 9 9))))))))))))
		(theorem F fgk_relAct ((bound w set) (M B D S C K V Ls Fs Mm Sp Fp Cp U class))
			#"ws_isSet C -> ws_isSet K -> ws_isSet V -> ws_isSet Ls -> ws_isSet Fs -> ws_isSet Mm -> S = ws_run C K V Ls Fs U Mm -> fe_world word_V (fe_prog M) B w /\ fg_hr M Mm w -> fe_regs Sp Fp Cp U -> fg_act M B D w C K V Ls Fs U Sp Fp Cp -> fg_rel M B D S (fe_cfg C Sp Fp Cp U w)"
			(mm1-proof
				(let*
					((H (lambda (j) (irt-up 11 (irt-pj 10 j)))) (E (lambda (l) (irt-up (- 11 l) 'anr)))
						(rg (lambda (i) (list 'Lsyl 'fgc_w64Set (list 'Lsyl (irt-pj 4 i) (irt-pj 10 9))))))
					(let* ((Q (lambda (l) (list 'Lsyl 'Teqcom (E l)))))
						(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
							(irt-expn 10
								(fgk-intro (list (list 'sylc 'fgc_cfgSet (irt-pj 10 1) (irt-pj 10 9)) (irt-pj 10 1) (irt-pj 10 2) (irt-pj 10 3) (irt-pj 10 4) (irt-pj 10 5) (irt-pj 10 6) (rg 4) (rg 1) (rg 2) (rg 3)) (list 'mpbid (list 'Lsyl 'fgc_relCong (E 1)) (irt-app 'fgb_relI0 (list 'mEqTrd (H 7) (list 'ws_runEqd (Q 2) (Q 3) (Q 4) (Q 5) (Q 6) (Q 8) (Q 7))) (list 'mEqTrd (E 1) (irt-app 'fgk_cfgEq (Q 2) (Q 9) (Q 10) (Q 11) (Q 8))) (list 'iand (list 'Lsyl 'anl (H 8)) (list 'mpbid (list 'Lsyl 'fgk_hrEq (Q 7)) (list 'Lsyl 'anr (H 8)))) (list 'mpbid (irt-app 'fgk_regsEq (Q 9) (Q 10) (Q 11) (Q 8)) (H 9)) (list 'mpbid (irt-app 'fgk_actEq (Q 2) (Q 3) (Q 4) (Q 5) (Q 6) (Q 8) (Q 9) (Q 10) (Q 11)) (H 10)))) 1)))))))
		(theorem F fgk_stkK ((A K K2 class)) #"K = K2 -> (fg_stk A K <-> fg_stk A K2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (ws-cw '(fg_stk A K) 'K))))
		(theorem F fgk_isSeqC ((A A2 class)) #"A = A2 -> (fg_isSeq A <-> fg_isSeq A2)"
			(mm1-proof (mm1-with-dummies (aux1) (ws-cw '(fg_isSeq A) 'A))))
		# After the copy, the caller activation resumes in the new world `e`
		(theorem F fgk_frmPost
			((bound k fs m fp w fn fn2 fp2 cb2 u2 g z cp0 bt o q e j y set)
				(G (wff k fs m fp w fn fn2 fp2 cb2 u2 g z cp0 bt o q e j y)) (M B D S class)
				(Src N (class fs fp fn)) (hy #"G -> fg_hyp M B D")
				(he #"G -> fe_world word_V (fe_prog M) B e /\ fg_hr M m e") (hsm #"G -> fg_same w e fp N")
				(hcpy
					#"G -> A. j A. y (word_below N j -> fe_cl w fe_hOS (pAdd Src j) y -> fe_cl e fe_hOS (pAdd fp j) y)")
				(segR #"G -> fg_seg w (ws_results fn) (seq_take k (ws_len (ws_results fn))) Src")
				(nS #"G -> pNat Src") (lenT #"G -> ws_len (seq_take k (ws_len (ws_results fn))) = N")
				(hN #"G -> N = ws_len (ws_results fn)") (nfp #"G -> pNat fp")
				(tR #"G -> ws_tys (ws_results fn)") (hF2 #"G -> ~ ws_snd fs = mz")
				(hF #"G -> fg_fctx M B D w (ws_snd fs) fn2 fp2 cb2 u2")
				(hlo #"G -> fg_locs w (fg_lt fn2) (ws_fVars (ws_fst fs)) fp2")
				(hlc
					#"G -> fg_lctx M D fn2 (fg_tb fn2 fp2) (pAdd cb2 D) w cb2 (pAdd fp2 (ws_len (fg_lt fn2))) (ws_fLabels (ws_fst fs)) g z cp0 bt")
				(hso #"G -> fg_seg w o (ws_fOuter (ws_fst fs)) bt")
				(hder
					#"G -> fg_der (ws_funcs M) (fg_lt fn2) (ws_results fn2) D (ws_jdg g (ws_fResume (ws_fst fs)) (ws_app (ws_results fn) o) z q)")
				(hq #"G -> ws_le (pAdd bt q) (fg_tb fn2 fp2)")
				(hsub #"G -> ws_fResume (ws_fst fs) e. fe_sub M")
				(hfpq #"G -> fp = pAdd bt (ws_len (ws_fOuter (ws_fst fs)))")
				(hnx
					#"G -> ws_next M B S = ws_run (ws_fResume (ws_fst fs)) (ws_app (seq_take k N) (ws_fOuter (ws_fst fs))) (ws_fVars (ws_fst fs)) (ws_fLabels (ws_fst fs)) (ws_snd fs) u2 m")
				(hrg #"G -> fe_regs (pAdd fp N) fp2 cp0 u2"))
			#"G -> fg_rel M B D (ws_next M B S) (fe_cfg (ws_fResume (ws_fst fs)) (pAdd fp N) fp2 cp0 u2 e)"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind (mm1-formula #"G -> pNat N")
								(lambda (%v15) (mm1-have 'nN %v15 '(mpbird (Lsyl bNatCong hN) (La1i fgl_nLenNat)))))
							mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (mm1-have 'ln (irt-app 'fgc_num 'hy 'hF 'hF2 'hlc)) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (mm1-have 'nfp2 (list 'Lsyl (irt-pj 4 2) 'ln)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'ncb2 (list 'Lsyl (irt-pj 4 3) 'ln)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'nbt (list 'Lsyl (irt-pj 8 2) '(Lsyl anr ln))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'lB0 (list 'Lsyl (irt-pj 8 4) '(Lsyl anr ln))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat (ws_len (ws_fOuter (ws_fst fs)))") (lambda (%v16) (mm1-have 'nlo %v16 '(La1i fgl_nLenNat)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'nB0 '(sylc pAddNat nfp2 (La1i fgl_nLenNat))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'nbo '(sylc pAddNat nbt nlo)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_le (pAdd bt (ws_len (ws_fOuter (ws_fst fs)))) fp") (lambda (%v17) (mm1-have 'lbo %v17 '(mpbird (sylc ws_leCong (La1i mEqId) hfpq) (fgl_leId nbo))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'lbt '(fgl_leTr nbt nbo (fgl_leAdd nbt nlo) lbo)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'lB0fp '(fgl_leTr nB0 nbt lB0 lbt)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'lfp2 '(fgl_leTr nfp2 nB0 (fgl_leAdd nfp2 (La1i fgl_nLenNat)) lB0fp)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'fE (irt-app 'fg_fctxAgr 'hF (irt-app 'fg_agrSame 'hsm 'nfp 'nN '(La1i pZeroNat) 'nfp2 '(Lsyl orl lfp2)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_le (pAdd fp2 (ws_len (ws_fVars (ws_fst fs)))) fp") (lambda (%v18) (mm1-have 'lV %v18 '(mpbird (sylc ws_leCong (Taddeq2d (Lsyl anr (Lsyl fg_locsLen hlo))) (La1i mEqId)) lB0fp)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'loE (irt-app 'fg_locsAgr 'hlo 'nfp2 (irt-app 'fg_agrSame 'hsm 'nfp 'nN 'nfp2 '(sylc pAddNat nfp2 (La1i fgl_nLenNat)) '(Lsyl orl lV)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'lcE (irt-app 'fg_lctxAgr 'hlc (irt-app 'fg_agrSame 'hsm 'nfp 'nN 'nB0 'nbt '(Lsyl orl lbt)) 'ncb2 'nB0)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'soE (irt-app 'fg_segAgr 'hso 'nbt (irt-app 'fg_agrSame 'hsm 'nfp 'nN 'nbt 'nbo '(Lsyl orl lbo)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'sRE (irt-app 'fg_segCopy 'segR 'nS 'nfp '(mpbid (Lsyl fgk_cpyN (opsSym lenT)) hcpy))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> seq_take k N = seq_take k (ws_len (ws_results fn))") (lambda (%v19) (mm1-have 'tkq %v19 '(sylc ws_takeEq (La1i mEqId) hN)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'sJ (irt-app 'fg_segJoin 'soE '(mpbid (Lsyl fgc_segB hfpq) sRE) 'nbt)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'sJ2 '(mpbird (Lsyl fgc_segK (sylc ws_appEq tkq (La1i mEqId))) sJ)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'stkT '(Lsyl anl (Lsyl fg_segLen segR))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'stkO '(Lsyl anl (Lsyl fg_segLen hso))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'sqT '(mpbird (Lsyl fgk_isSeqC tkq) (Lsyl fgt_isSeqI (Lsyl fg_stkSeq stkT)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_len (ws_app (seq_take k N) (ws_fOuter (ws_fst fs))) = pAdd N (ws_len (ws_fOuter (ws_fst fs)))") (lambda (%v20) (mm1-have 'lenA %v20 '(mEqTrd (sylc fg_lenApp sqT (Lsyl fgt_isSeqI (Lsyl fg_stkSeq stkO))) (Lsyl fgc_addL (mEqTrd (Lsyl ws_lenEq tkq) lenT)))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pAdd fp N = pAdd bt (ws_len (ws_app (seq_take k N) (ws_fOuter (ws_fst fs))))") (lambda (%v21) (mm1-have 'spq %v21 '(mEqTrd (Lsyl fgc_addL hfpq) (mEqTrd (Daddass nbt nlo nN) (mEqTrd (Taddeq2d (Daddcom nlo nN)) (Taddeq2d (opsSym lenA)))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'act (irt-app 'fgc_actIX 'hF2 'fE 'loE 'lcE '(Lsyl fg_ctDer hder) 'hq 'sJ2 'spq 'hsub '(Lsyl fg_tysSet (sylc fg_tysApp tR (Lsyl fg_stkTys stkO))) '(La1i ws_setSet) '(La1i ws_setSet) '(La1i ws_setSet) '(La1i ws_setSet))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'stkK '(mpbird (Lsyl fgk_stkK (sylc ws_appEq tkq (La1i mEqId))) (sylc fg_stkApp stkT stkO))) mm1-refine-value) (lambda (%_) (tac-bind (mm1-refine (irt-app 'fgk_relAct (fgk-proj '(f s f) '(La1i ws_setSet)) '(Lsyl fg_stkSet stkK) (fgk-proj '(f s s s f) '(La1i ws_setSet)) (fgk-proj '(f s s s s f) '(La1i ws_setSet)) (fgk-proj '(s) '(La1i ws_setSet)) '(La1i ws_setSet) 'hnx 'he 'hrg 'act)) mm1-refine-value))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
		# `fg_ar` with a caller frame on top: the results are copied onto the caller operands, the caller resumes
		(theorem F fgk_arFrm
			((bound k fs m sp fp cp u w fn x fn2 fp2 cb2 u2 g z cp0 bt o q set)
				(G (wff k fs m sp fp cp u w fn x fn2 fp2 cb2 u2 g z cp0 bt o q)) (M B D S class) (d set)
				(hy #"G -> fg_hyp M B D") (hd #"G -> d = fe_cfg fe_aRet sp fp cp u w")
				(hw #"G -> fe_world word_V (fe_prog M) B w /\ fg_hr M m w") (hrg #"G -> fe_regs sp fp cp u")
				(hfs #"G -> ~ fs = mz")
				(hsg #"G -> fg_seg w (ws_app (ws_results fn) x) k (pAdd fp (ws_len (fg_lt fn)))")
				(hx #"G -> ws_tys x") (hsp #"G -> sp = pAdd (pAdd fp (ws_len (fg_lt fn))) (ws_len k)")
				(hnx #"G -> ws_next M B S = ws_return k fs m") (hfn #"G -> fg_fnOf M fn")
				(hN #"G -> ws_fN (ws_fst fs) = ws_len (ws_results fn)") (hu #"G -> u = pAdd u2 (ws_cost fn)")
				(hF2 #"G -> ~ ws_snd fs = mz") (hF #"G -> fg_fctx M B D w (ws_snd fs) fn2 fp2 cb2 u2")
				(hlo #"G -> fg_locs w (fg_lt fn2) (ws_fVars (ws_fst fs)) fp2")
				(hlc
					#"G -> fg_lctx M D fn2 (fg_tb fn2 fp2) (pAdd cb2 D) w cb2 (pAdd fp2 (ws_len (fg_lt fn2))) (ws_fLabels (ws_fst fs)) g z cp0 bt")
				(hso #"G -> fg_seg w o (ws_fOuter (ws_fst fs)) bt")
				(hder
					#"G -> fg_der (ws_funcs M) (fg_lt fn2) (ws_results fn2) D (ws_jdg g (ws_fResume (ws_fst fs)) (ws_app (ws_results fn) o) z q)")
				(hq #"G -> ws_le (pAdd bt q) (fg_tb fn2 fp2)")
				(hsub #"G -> ws_fResume (ws_fst fs) e. fe_sub M")
				(hfpq #"G -> fp = pAdd bt (ws_len (ws_fOuter (ws_fst fs)))") (hcp #"G -> cp = ms cp0")
				(hfu #"G -> ws_fUsed (ws_fst fs) = u2")
				(hrec #"G -> fg_frec w cp0 (ws_fN (ws_fst fs)) fp fp2 u2 (ws_fResume (ws_fst fs))"))
			#"G -> fg_ok M B D S d"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind (mm1-have 'vf `(sylc fg_validFn (Lsyl ,(irt-pj 5 1) hy) hfn))
							mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (mm1-have 'tR (list 'Lsyl 'fg_tysSig (list 'Lsyl (irt-pj 5 3) 'vf))) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (mm1-have 'nfp (list 'Lsyl 'anl (list 'Lsyl (irt-pj 4 2) 'hrg))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'rn (list 'fgk_retNum 'hsg 'tR 'hx 'nfp '(La1i fgl_nLenNat) 'hsp (list 'Lsyl (irt-pj 4 1) 'hrg) 'hN)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'segR (list 'Lsyl (irt-pj 6 1) 'rn)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hs (list 'Lsyl (irt-pj 6 2) 'rn)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'wS (list 'Lsyl (irt-pj 6 3) 'rn)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'wN (list 'Lsyl (irt-pj 6 4) 'rn)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'leN (list 'Lsyl (irt-pj 6 5) 'rn)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'nS (list 'Lsyl (irt-pj 6 6) 'rn)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'nN '(Lsyl anl wN)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'stkT '(Lsyl anl (Lsyl fg_segLen segR))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'stkO '(Lsyl anl (Lsyl fg_segLen hso))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> seq_take k (ws_fN (ws_fst fs)) = seq_take k (ws_len (ws_results fn))") (lambda (%v22) (mm1-have 'tkq %v22 '(sylc ws_takeEq (La1i mEqId) hN)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'stkK '(mpbird (Lsyl fgk_stkK (sylc ws_appEq tkq (La1i mEqId))) (sylc fg_stkApp stkT stkO))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'nx '(fgk_retNext hnx hfs leN)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'ln (irt-app 'fgc_num 'hy 'hF 'hF2 'hlc)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'nfp2 (list 'Lsyl (irt-pj 4 2) 'ln)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'ncp0 (list 'Lsyl (irt-pj 8 1) '(Lsyl anr ln))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'nbt (list 'Lsyl (irt-pj 8 2) '(Lsyl anr ln))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'lB0 (list 'Lsyl (irt-pj 8 4) '(Lsyl anr ln))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat (ws_len (ws_fOuter (ws_fst fs)))") (lambda (%v23) (mm1-have 'nlo %v23 '(La1i fgl_nLenNat)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'nB0 '(sylc pAddNat nfp2 (La1i fgl_nLenNat))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_le bt fp") (lambda (%v24) (mm1-have 'lbt %v24 '(mpbird (sylc ws_leCong (La1i mEqId) hfpq) (fgl_leAdd nbt nlo))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'lfp2 '(fgl_leTr nfp2 nB0 (fgl_leAdd nfp2 (La1i fgl_nLenNat)) (fgl_leTr nB0 nbt lB0 lbt))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'wfp (list 'Lsyl (irt-pj 4 2) 'hrg)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'wF '(fgk_w64Le nfp2 lfp2 wfp)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'wb (list 'fgk_w64Le 'ncp0 '(mpbird (sylc ws_leCong (La1i mEqId) hcp) (fgl_leSuc ncp0)) (list 'Lsyl (irt-pj 4 3) 'hrg))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'nu2 (list 'Lsyl (irt-pj 4 3) (list 'sylc 'fg_fctxNum 'hF (list 'Lsyl 'fgl_nRoomB (list 'Lsyl (irt-pj 5 4) 'hy))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'wU (list 'fgk_w64Le 'nu2 '(mpbird (sylc ws_leCong (La1i mEqId) hu) (fgl_leAdd nu2 (La1i fgl_nCostNat))) (list 'Lsyl (irt-pj 4 4) 'hrg))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'nfL '(sylc pAddNat nfp (La1i fgl_nLenNat))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hle '(fgl_leTr nfp nfL (fgl_leAdd nfp (La1i fgl_nLenNat)) (fgl_leAdd nfL (La1i fgl_nLenNat)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'w1 `(fgk_w64Le (sylc pAddNat nfp nN) (mpbid (sylc ws_leCong (La1i mEqId) hs) (fgl_nLeAddR nfp nS nN hle)) (Lsyl ,(irt-pj 4 1) hrg))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'nx2 '(mEqTrd nx (ws_runEqd (La1i mEqId) (La1i mEqId) (La1i mEqId) (La1i mEqId) (La1i mEqId) hfu (La1i mEqId)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hX (list 'iand (list 'mpbird '(Lsyl ws_isSetCong nx) (irt-app 'fgk_runSet (fgk-proj '(f s f) '(La1i ws_setSet)) '(Lsyl fg_stkSet stkK) (fgk-proj '(f s s s f) '(La1i ws_setSet)) (fgk-proj '(f s s s s f) '(La1i ws_setSet)) (fgk-proj '(s) '(La1i ws_setSet)) (fgk-proj '(s s s s s f) '(La1i ws_setSet)) '(La1i ws_setSet))) '(mpbird (Lsyl fgk_liveCong nx) (La1i ws_runLive)))) mm1-refine-value) (lambda (%_) (let ((post '(iald (exp (fgk_frmPost (anwl hy) (iand (Lsyl anll anr) (sylc fg_hrMs (Lsyl anr (Lsyl anlr anr)) (anwl (Lsyl anr hw)))) (Lsyl anlr anr) (Lsyl anr anr) (anwl segR) (anwl nS) (anwl (mEqTrd (Lsyl fg_stkLen stkT) (opsSym hN))) (anwl hN) (anwl nfp) (anwl tR) (anwl hF2) (anwl hF) (anwl hlo) (anwl hlc) (anwl hso) (anwl hder) (anwl hq) (anwl hsub) (anwl hfpq) (anwl nx2) (anwl (iand (iand (iand w1 wF) wb) wU))))))) (tac-bind (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (list 'fgk_okRet 'hy 'hd '(Lsyl anl hw) 'hrg '(mEqTrd (Lsyl fgd_succ1 ncp0) (opsSym hcp)) 'wb (list 'Lsyl (irt-pj 6 2) 'hrec) 'wN (list 'Lsyl (irt-pj 6 3) 'hrec) 'wfp (list 'Lsyl (irt-pj 6 4) 'hrec) 'wF (list 'Lsyl (irt-pj 6 5) 'hrec) 'wU (list 'Lsyl (irt-pj 6 6) 'hrec) '(Lsyl fg_hasSub hsub) (fgk-proj '(f s f) '(La1i ws_setSet)) 'hs 'wS '(La1i mEqId) 'w1 'hle 'hX post)) mm1-refine-value)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
		# The return helper on a label-free activation returns through its top frame
		(theorem F fgk_arR3
			((bound k fs m sp fp cp u w fn x u2 set) (G (wff k fs m sp fp cp u w fn x u2)) (M B D S class)
				(d set) (hy #"G -> fg_hyp M B D") (hd #"G -> d = fe_cfg fe_aRet sp fp cp u w")
				(hw #"G -> fe_world word_V (fe_prog M) B w /\ fg_hr M m w") (hrg #"G -> fe_regs sp fp cp u")
				(hfs #"G -> ~ fs = mz")
				(hsg #"G -> fg_seg w (ws_app (ws_results fn) x) k (pAdd fp (ws_len (fg_lt fn)))")
				(hx #"G -> ws_tys x") (hsp #"G -> sp = pAdd (pAdd fp (ws_len (fg_lt fn))) (ws_len k)")
				(hnx #"G -> ws_next M B S = ws_return k fs m") (hfn #"G -> fg_fnOf M fn")
				(hN #"G -> ws_fN (ws_fst fs) = ws_len (ws_results fn)")
				(hfu #"G -> ws_fUsed (ws_fst fs) = u2")
				(hr
					#"G -> ws_snd fs = mz /\ fn = fe_fn M mz /\ ws_fResume (ws_fst fs) = mz /\ ws_fOuter (ws_fst fs) = bytes_empty /\ ws_fVars (ws_fst fs) = bytes_empty /\ ws_fLabels (ws_fst fs) = mz /\ fp = mz /\ cp = ms mz /\ u2 = mz /\ fg_frec w mz (ws_fN (ws_fst fs)) mz mz mz mz"))
			#"G -> fg_ok M B D S d"
			(mm1-proof
				(let* ((r (lambda (i) (list 'Lsyl (irt-pj 10 i) 'hr))))
					(refine
						(list 'fgk_arRoot 'hy 'hd 'hw 'hrg 'hfs 'hsg 'hx 'hsp 'hnx 'hfn 'hN (r 1) (r 2) (r 3)
							(r 4) (r 5) (r 6) (r 8) (list 'mEqTrd 'hfu (r 9)) (r 10))))))
		(theorem F fgk_arF3
			((bound bt cp0 g o q z k fs m sp fp cp u w fn x fn2 fp2 cb2 u2 set)
				(G (wff k fs m sp fp cp u w fn x fn2 fp2 cb2 u2)) (M B D S class) (d set)
				(hy #"G -> fg_hyp M B D") (hd #"G -> d = fe_cfg fe_aRet sp fp cp u w")
				(hw #"G -> fe_world word_V (fe_prog M) B w /\ fg_hr M m w") (hrg #"G -> fe_regs sp fp cp u")
				(hfs #"G -> ~ fs = mz")
				(hsg #"G -> fg_seg w (ws_app (ws_results fn) x) k (pAdd fp (ws_len (fg_lt fn)))")
				(hx #"G -> ws_tys x") (hsp #"G -> sp = pAdd (pAdd fp (ws_len (fg_lt fn))) (ws_len k)")
				(hnx #"G -> ws_next M B S = ws_return k fs m") (hfn #"G -> fg_fnOf M fn")
				(hN #"G -> ws_fN (ws_fst fs) = ws_len (ws_results fn)")
				(hfu #"G -> ws_fUsed (ws_fst fs) = u2") (hu #"G -> u = pAdd u2 (ws_cost fn)")
				(hF #"G -> fg_fctx M B D w (ws_snd fs) fn2 fp2 cb2 u2"))
			#"G -> ~ ws_snd fs = mz /\ E. g E. z E. cp0 E. bt E. o E. q (fg_locs w (fg_lt fn2) (ws_fVars (ws_fst fs)) fp2 /\ fg_lctx M D fn2 (fg_tb fn2 fp2) (pAdd cb2 D) w cb2 (pAdd fp2 (ws_len (fg_lt fn2))) (ws_fLabels (ws_fst fs)) g z cp0 bt /\ fg_seg w o (ws_fOuter (ws_fst fs)) bt /\ fg_der (ws_funcs M) (fg_lt fn2) (ws_results fn2) D (ws_jdg g (ws_fResume (ws_fst fs)) (ws_app (ws_results fn) o) z q) /\ ws_le (pAdd bt q) (fg_tb fn2 fp2) /\ ws_fResume (ws_fst fs) e. fe_sub M /\ fp = pAdd bt (ws_len (ws_fOuter (ws_fst fs))) /\ cp = ms cp0 /\ fg_frec w cp0 (ws_fN (ws_fst fs)) fp fp2 u2 (ws_fResume (ws_fst fs))) -> fg_ok M B D S d"
			(mm1-proof
				(let* ((q (lambda (i) (list 'Lsyl (irt-pj 9 i) 'anr))))
					(refine
						(list 'impd
							(list 'exp
								(list 'sem_eexd (list 'sem_eexd (list 'sem_eexd (list 'sem_eexd (list 'sem_eexd (list 'sem_eexd (list 'exp (cons 'fgk_arFrm (append (map (lambda (h) (irt-up 2 h)) '(hy hd hw hrg hfs hsg hx hsp hnx hfn hN hu)) (list '(Lsyl anr anl) (irt-up 2 'hF) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) (q 8) (irt-up 2 'hfu) (q 9)))))))))))))))))
		(theorem F fgk_fok4 ((M B D class) (w set) (Fs Fn Fp Cpb U X Gn Gp Gc Gu class))
			#"fg_fok M B D w Fs Fn Fp Cpb U X Gn Gp Gc Gu -> fg_fnOf M Gn /\ ws_fN X = ws_len (ws_results Gn) /\ ws_fUsed X = U /\ Gu = pAdd U (ws_cost Gn)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24) (irt-iands (irt-pj 8 1) (irt-pj 8 2) (irt-pj 8 3) (irt-pj 8 4))))
		(theorem F fgk_arK2
			((bound k fs m sp fp cp u w fn x fn2 fp2 cb2 u2 set)
				(G (wff k fs m sp fp cp u w fn x fn2 fp2 cb2 u2)) (M B D S class) (d set)
				(hy #"G -> fg_hyp M B D") (hd #"G -> d = fe_cfg fe_aRet sp fp cp u w")
				(hw #"G -> fe_world word_V (fe_prog M) B w /\ fg_hr M m w") (hrg #"G -> fe_regs sp fp cp u")
				(hfs #"G -> ~ fs = mz")
				(hsg #"G -> fg_seg w (ws_app (ws_results fn) x) k (pAdd fp (ws_len (fg_lt fn)))")
				(hx #"G -> ws_tys x") (hsp #"G -> sp = pAdd (pAdd fp (ws_len (fg_lt fn))) (ws_len k)")
				(hnx #"G -> ws_next M B S = ws_return k fs m")
				(hF #"G -> fg_fctx M B D w (ws_snd fs) fn2 fp2 cb2 u2")
				(hfok #"G -> fg_fok M B D w (ws_snd fs) fn2 fp2 cb2 u2 (ws_fst fs) fn fp cp u"))
			#"G -> fg_ok M B D S d"
			(mm1-proof
				(let*
					((F% (lambda (i) (list 'Lsyl (irt-pj 4 i) '(Lsyl fgk_fok4 hfok))))
						(base (lambda (n) (map (lambda (h) (irt-up n h)) '(hy hd hw hrg hfs hsg hx hsp hnx)))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
						(list 'Lmpd (list 'Lsyl (irt-pj 8 8) 'hfok)
							(list 'eord
								(list 'exp (cons 'fgk_arR3 (append (base 1) (list (irt-up 1 (F% 1)) (irt-up 1 (F% 2)) (irt-up 1 (F% 3)) 'anr))))
								(cons 'fgk_arF3 (append (base 0) (list (F% 1) (F% 2) (F% 3) (F% 4) 'hF)))))))))
		(theorem F fgk_arK ((bound c k v fs u m sp fp cp w fn x set) (M B D S class) (d set))
			#"fg_hyp M B D /\ (S = ws_run c k v mz fs u m /\ d = fe_cfg fe_aRet sp fp cp u w /\ (fe_world word_V (fe_prog M) B w /\ fg_hr M m w) /\ fe_regs sp fp cp u /\ ~ fs = mz /\ fg_fctx M B D w fs fn fp cp u /\ fg_locs w (fg_lt fn) v fp /\ fg_seg w (ws_app (ws_results fn) x) k (pAdd fp (ws_len (fg_lt fn))) /\ ws_tys x /\ sp = pAdd (pAdd fp (ws_len (fg_lt fn))) (ws_len k) /\ ws_next M B S = ws_return k fs m) -> fg_ok M B D S d"
			(mm1-proof
				(let*
					((A (lambda (i) (list 'Lsyl (irt-pj 11 i) '(Lsyl anr anl))))
						(P (lambda (i) (list 'Lsyl (irt-pj 3 i) 'anr))))
					(refine
						(list 'Lmpd
							(list 'sylc '(!! fg_fctxPop aux1 aux2 aux3 aux4) (list 'Lsyl (irt-pj 11 6) 'anr)
								(list 'Lsyl (irt-pj 11 5) 'anr))
							(list 'sem_eexd
								(list 'sem_eexd (list 'sem_eexd (list 'sem_eexd (list 'exp (list 'fgk_arK2 '(Lsyl anl anl) (A 2) (A 3) (A 4) (A 5) (A 8) (A 9) (A 10) (A 11) (P 2) (P 3))))))))))))
		(theorem F pub fg_okAr ((M B D S class) (d set)) #"fg_hyp M B D -> fg_ar M B D S d -> fg_ok M B D S d"
			'(sem_eexd @ sem_eexd @ sem_eexd @ sem_eexd @ sem_eexd @ sem_eexd @ sem_eexd @ sem_eexd @
				sem_eexd @ sem_eexd @ sem_eexd @ sem_eexd @ exp (!! fgk_arK aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)))))
