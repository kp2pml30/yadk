# Copied from R3.4b/rangeA.scm for the byte backend; this is the source
(define-library (e2e forward rangeA)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (e2e forward rangeO) F) e2e/forward/rangeO:)
		(prefix (only (frontend wasm module sMemFacts) F) frontend/wasm/module/sMemFacts:)
		(prefix (only (frontend wasm module run2c) F) frontend/wasm/module/run2c:)
		(prefix (only (frontend wasm instr memFacts) F) frontend/wasm/instr/memFacts:)
		(prefix (only (frontend wasm instr valid) F) frontend/wasm/instr/valid:)
		(only (model wasm core cong) ws-cw)
		(only (model yair irTyping) irt-pj)
		(only (e2e forward rangeS) rgEexs)
		(only (e2e forward rangeW) rgApp))
	(export F rgoP rgoFin rgoSpN rgoCpN rgoRegs rgoNe rgoNbt rgoWsp rgoSpE rgoSt rgoSI rgoSR rgoRS rgoFT rgoNCp rgoPredCp rgoTW rgoTC rgoTN rgoL rgoLr rgoSpB rgoNz rgoNq rgoPop rgoCF rgoFinC)
	(begin
		(define F (unit "e2e/forward/rangeA"))
		(import-unit F e2e/forward/rangeO:F)
		(import-unit F frontend/wasm/module/sMemFacts:F)
		(import-unit F frontend/wasm/module/run2c:F)
		(import-unit F frontend/wasm/instr/memFacts:F)
		(import-unit F frontend/wasm/instr/valid:F)
		# Activations: operands within the budget, the control top within the control rows
		(theorem F rgo_tbLeU
			((G wff) (M B D Fs Fn Fp Cpb U X class) (w set) (hy #"G -> fg_hyp M B D") (nfs #"G -> ~ Fs = mz")
				(hfc #"G -> fg_fctx M B D w Fs Fn Fp Cpb U") (nX #"G -> pNat X")
				(hX #"G -> ws_le X (fg_tb Fn Fp)"))
			#"G -> ws_le X U"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind (mm1-formula #"G -> fg_room M B D")
								(lambda (%v1) (mm1-have 'room %v1 `(Lsyl ,(irt-pj 5 4) hy)))) mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (tac-bind (mm1-formula #"G -> fg_fnOf M Fn /\ ws_le (pAdd Fp (ws_cost Fn)) U /\ ws_le U B") (lambda (%v2) (mm1-have 'fr %v2 '(fgd_frame hfc nfs)))) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ~ Fn = mz /\ ws_sig (ws_params Fn) /\ ws_sig (ws_results Fn) /\ ws_tys (ws_locals Fn) /\ pNat (ws_peak Fn)") (lambda (%v3) (mm1-have 'vf %v3 `(sylc fg_validFn (Lsyl ,(irt-pj 5 1) hy) (Lsyl anll fr))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat Fp /\ pNat Cpb /\ pNat U /\ ws_le U B") (lambda (%v4) (mm1-have 'nfn %v4 `(sylc fg_fctxNum hfc (Lsyl ,(irt-pj 4 1) room))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat (fg_tb Fn Fp)") (lambda (%v5) (mm1-have 'ntb %v5 '(sylc fgl_leNatR nX hX)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pAdd (fg_tb Fn Fp) c2 = pAdd Fp (ws_cost Fn)") (lambda (%v6) (mm1-have 'te %v6 `(Lmpd (Lsyl ,(irt-pj 5 5) vf) (Lmpd (Lsyl fg_tysIsSeq (Lsyl ,(irt-pj 5 4) vf)) (Lmpd (Lsyl fg_tysIsSeq (Lsyl fg_tysSig (Lsyl ,(irt-pj 5 2) vf))) (Lsyl fg_tbCost (Lsyl an3l nfn)))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_le (fg_tb Fn Fp) (pAdd Fp (ws_cost Fn))") (lambda (%v7) (mm1-have 'l1 %v7 '(mpbid (sylc ws_leCong (La1i mEqId) te) (fgl_leAdd ntb (La1i fgl_nTwoNat)))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat (pAdd Fp (ws_cost Fn))") (lambda (%v8) (mm1-have 'nc %v8 '(sylc fgl_leNatR ntb l1)))) mm1-refine-value) (lambda (%_) (tac-bind (with-dummies (aux1 aux2) '(fgl_leTr nX nc (fgl_leTr nX ntb hX l1) (Lsyl anlr fr))) mm1-refine-value))))))))))))))))))))
		(theorem F rgo_tbLe
			((G wff) (M B D Fs Fn Fp Cpb U X class) (w set) (hy #"G -> fg_hyp M B D") (nfs #"G -> ~ Fs = mz")
				(hfc #"G -> fg_fctx M B D w Fs Fn Fp Cpb U") (nX #"G -> pNat X")
				(hX #"G -> ws_le X (fg_tb Fn Fp)"))
			#"G -> ws_le X B"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind (mm1-formula #"G -> fg_room M B D")
								(lambda (%v9) (mm1-have 'room %v9 `(Lsyl ,(irt-pj 5 4) hy)))) mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (tac-bind (mm1-formula #"G -> fg_fnOf M Fn /\ ws_le (pAdd Fp (ws_cost Fn)) U /\ ws_le U B") (lambda (%v10) (mm1-have 'fr %v10 '(fgd_frame hfc nfs)))) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat Fp /\ pNat Cpb /\ pNat U /\ ws_le U B") (lambda (%v11) (mm1-have 'nfn %v11 `(sylc fg_fctxNum hfc (Lsyl ,(irt-pj 4 1) room))))) mm1-refine-value) (lambda (%_) (tac-bind (with-dummies (aux1 aux2) '(fgl_leTr nX (Lsyl anlr nfn) (rgo_tbLeU hy nfs hfc nX hX) (Lsyl anr fr))) mm1-refine-value))))))))))
		# The operand top `Sp` of a running activation is at most the used top `U`
		(theorem F rgo_actSpU
			((G wff) (M B D Fs Fn Fp Cb U Gl C A Z P K Bt Sp class) (w set) (hy #"G -> fg_hyp M B D")
				(nfs #"G -> ~ Fs = mz") (hfc #"G -> fg_fctx M B D w Fs Fn Fp Cb U")
				(hct #"G -> fg_ct (ws_funcs M) (fg_lt Fn) (ws_results Fn) D Gl C A Z P")
				(hle #"G -> ws_le (pAdd Bt P) (fg_tb Fn Fp)") (hsg #"G -> fg_seg w A K Bt")
				(hsp #"G -> Sp = pAdd Bt (ws_len K)") (nbt #"G -> pNat Bt"))
			#"G -> ws_le Sp U"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind (mm1-formula #"G -> pNat P /\ ws_le (ws_len A) P")
								(lambda (%v12) (mm1-have 'pk %v12 '(Lsyl fg_ctPeak hct)))) mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (tac-bind (mm1-formula #"G -> ws_len K = ws_len A") (lambda (%v13) (mm1-have 'kA %v13 '(Lsyl fg_stkLen (Lsyl anl hsg))))) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat (ws_len A)") (lambda (%v14) (mm1-have 'nA %v14 '(La1i fgl_nLenNat)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_le Sp (pAdd Bt P)") (lambda (%v15) (mm1-have 'l1 %v15 '(mpbid (sylc ws_leCong (mEqTrd (Daddcom nA nbt) (mEqTrd (Taddeq2d (opsSym kA)) (opsSym hsp))) (Daddcom (Lsyl anl pk) nbt)) (fgl_nLeAddR nA (Lsyl anl pk) nbt (Lsyl anr pk)))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat Sp") (lambda (%v16) (mm1-have 'nS %v16 '(mpbird (Lsyl bNatCong hsp) (sylc pAddNat nbt (La1i fgl_nLenNat)))))) mm1-refine-value) (lambda (%_) (tac-bind (with-dummies (aux1 aux2) '(rgo_tbLeU hy nfs hfc nS (fgl_leTr nS (sylc pAddNat nbt (Lsyl anl pk)) l1 hle))) mm1-refine-value))))))))))))))
		(theorem F rgo_actSp
			((G wff) (M B D Fs Fn Fp Cb U Gl C A Z P K Bt Sp class) (w set) (hy #"G -> fg_hyp M B D")
				(nfs #"G -> ~ Fs = mz") (hfc #"G -> fg_fctx M B D w Fs Fn Fp Cb U")
				(hct #"G -> fg_ct (ws_funcs M) (fg_lt Fn) (ws_results Fn) D Gl C A Z P")
				(hle #"G -> ws_le (pAdd Bt P) (fg_tb Fn Fp)") (hsg #"G -> fg_seg w A K Bt")
				(hsp #"G -> Sp = pAdd Bt (ws_len K)") (nbt #"G -> pNat Bt"))
			#"G -> ws_le Sp B"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind (mm1-formula #"G -> fg_room M B D")
								(lambda (%v17) (mm1-have 'room %v17 `(Lsyl ,(irt-pj 5 4) hy))))
							mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (tac-bind (mm1-formula #"G -> fg_fnOf M Fn /\ ws_le (pAdd Fp (ws_cost Fn)) U /\ ws_le U B") (lambda (%v18) (mm1-have 'fr %v18 '(fgd_frame hfc nfs)))) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat Fp /\ pNat Cb /\ pNat U /\ ws_le U B") (lambda (%v19) (mm1-have 'nfn %v19 `(sylc fg_fctxNum hfc (Lsyl ,(irt-pj 4 1) room))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat Sp") (lambda (%v20) (mm1-have 'nS %v20 '(mpbird (Lsyl bNatCong hsp) (sylc pAddNat nbt (La1i fgl_nLenNat)))))) mm1-refine-value) (lambda (%_) (tac-bind (with-dummies (aux1 aux2) '(fgl_leTr nS (Lsyl anlr nfn) (rgo_actSpU hy nfs hfc hct hle hsg hsp nbt) (Lsyl anr fr))) mm1-refine-value))))))))))))
		(theorem F rgo_lctxLs ((M D Fn Tb Cm class) (w set) (Cpb B0 Ls G Z Cp Bt Ls2 class))
			#"Ls = Ls2 -> (fg_lctx M D Fn Tb Cm w Cpb B0 Ls G Z Cp Bt <-> fg_lctx M D Fn Tb Cm w Cpb B0 Ls2 G Z Cp Bt)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3) (ws-cw '(fg_lctx M D Fn Tb Cm w Cpb B0 Ls G Z Cp Bt) 'Ls))))
		# The control top `Cp` of a running activation: a natural at least the control base, below `N`
		(theorem F rgo_actCp
			((G wff) (M B D N Fs Fn Fp Cb U Ls Gl Z Cp Bt class) (w set) (hy #"G -> fg_hyp M B D")
				(hN #"G -> paLT (pMul (ms D) B) N") (nfs #"G -> ~ Fs = mz")
				(hfc #"G -> fg_fctx M B D w Fs Fn Fp Cb U")
				(hlc
					#"G -> fg_lctx M D Fn (fg_tb Fn Fp) (pAdd Cb D) w Cb (pAdd Fp (ws_len (fg_lt Fn))) Ls Gl Z Cp Bt"))
			#"G -> (pNat Cp /\ pNat Bt /\ ws_le Cb Cp) /\ paLT Cp N"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind (mm1-formula #"G -> fg_room M B D")
								(lambda (%v22) (mm1-have 'room %v22 `(Lsyl ,(irt-pj 5 4) hy))))
							mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (tac-bind (mm1-formula #"G -> fg_fnOf M Fn /\ ws_le (pAdd Fp (ws_cost Fn)) U /\ ws_le U B") (lambda (%v23) (mm1-have 'fr %v23 '(fgd_frame hfc nfs)))) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ~ Fn = mz /\ ws_sig (ws_params Fn) /\ ws_sig (ws_results Fn) /\ ws_tys (ws_locals Fn) /\ pNat (ws_peak Fn)") (lambda (%v24) (mm1-have 'vf %v24 `(sylc fg_validFn (Lsyl ,(irt-pj 5 1) hy) (Lsyl anll fr))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat Fp /\ pNat Cb /\ pNat U /\ ws_le U B") (lambda (%v25) (mm1-have 'nfn %v25 `(sylc fg_fctxNum hfc (Lsyl ,(irt-pj 4 1) room))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat D") (lambda (%v26) (mm1-have 'nD %v26 '(Lsyl fgl_nRoomD room)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat B") (lambda (%v27) (mm1-have 'nB %v27 '(Lsyl fgl_nRoomB room)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat Cb") (lambda (%v28) (mm1-have 'nCb %v28 '(Lsyl anlr (Lsyl anl nfn))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat U") (lambda (%v29) (mm1-have 'nU %v29 '(Lsyl anr (Lsyl anl nfn))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat Cp /\ pNat Bt /\ ws_le Cb Cp /\ ws_le (pAdd Fp (ws_len (fg_lt Fn))) Bt /\ fg_isSeq Gl /\ ws_tys Z /\ pAdd Cp (ms mz) = pAdd Cb (ws_len Gl) /\ (~ Ls = mz -> ws_le Cp (pAdd Cb D))") (lambda (%v30) (mm1-have 'ln %v30 `(Lmpd (Lsyl fg_tysSig (Lsyl ,(irt-pj 5 3) vf)) (Lmpd (sylc pAddNat (Lsyl an3l nfn) (La1i fgl_nLenNat)) (Lmpd nCb (Lsyl fg_lctxNum hlc))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat Cp") (lambda (%v31) (mm1-have 'nCp %v31 `(Lsyl ,(irt-pj 8 1) ln)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_le Cp (pAdd Cb D)") (lambda (%v32) (mm1-have 'cpD %v32 `(casesda (mpbid (sylc ws_leCong (opsSym (Lsyl ,(irt-pj 4 3) (Lsyl fg_lctxNil (mpbid (Lsyl rgo_lctxLs anr) (anwl hlc))))) (La1i mEqId)) (fgl_nLeAdd (anwl nCb) (anwl nD))) (Lmpd anr (Lsyl ,(irt-pj 8 8) (anwl ln))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_le (pAdd Cb D) (pMul (ms D) U)") (lambda (%v33) (mm1-have 'fd %v33 `(Lsyl ,(irt-pj 4 4) (Lmpd nfs (Lmpd hfc (Lsyl rgo_frRec hy))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_le (pMul (ms D) U) (pMul (ms D) B)") (lambda (%v34) (mm1-have 'ub %v34 '(fgl_nLeMul nU nB (Lsyl pSuccNat nD) (Lsyl anr fr))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_le Cp (pMul (ms D) B)") (lambda (%v35) (mm1-have 'cpB %v35 '(fgl_leTr nCp (sylc pMulNat (Lsyl pSuccNat nD) nU) (fgl_leTr nCp (sylc pAddNat nCb nD) cpD fd) ub)))) mm1-refine-value) (lambda (%_) (tac-bind (with-dummies (aux1 aux2) `(iand (iand (iand nCp (Lsyl ,(irt-pj 8 2) ln)) (Lsyl ,(irt-pj 8 3) ln)) (fgl_nLeLt nCp (sylc pMulNat (Lsyl pSuccNat nD) nB) cpB hN))) mm1-refine-value))))))))))))))))))))))))))))))))
		# A running activation at code `C` with operands `K` of types `A` from `Bt`, and the capacity facts
		(def F rgo_actC ((M B D N class) (w set) (Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K class)) wff
			#"fg_hyp M B D /\ paLT B N /\ paLT (pMul (ms D) B) N /\ fe_regs Sp Fp Cp U /\ fe_world word_V (fe_prog M) B w /\ ~ Fs = mz /\ fg_fctx M B D w Fs Fn Fp Cb U /\ fg_locs w (fg_lt Fn) V Fp /\ fg_lctx M D Fn (fg_tb Fn Fp) (pAdd Cb D) w Cb (pAdd Fp (ws_len (fg_lt Fn))) Ls Gl Z Cp Bt /\ fg_ct (ws_funcs M) (fg_lt Fn) (ws_results Fn) D Gl C A Z P /\ ws_le (pAdd Bt P) (fg_tb Fn Fp) /\ fg_seg w A K Bt /\ Sp = pAdd Bt (ws_len K) /\ C e. fe_sub M")
		# Facts of a running activation: `Sp` and `Cp` below `N`
		(theorem F rgo_actStd
			((G wff) (M B D N class) (w set) (Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K class)
				(hA #"G -> rgo_actC M B D N w Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K"))
			#"G -> (ws_le Sp B /\ paLT Sp N) /\ ((pNat Cp /\ pNat Bt /\ ws_le Cb Cp) /\ paLT Cp N)"
			(mm1-proof
				(letrec ((p (lambda (i) (list 'Lsyl (irt-pj 14 i) 'hA))))
					(mm1-focus
						(tac-bind
							(tac-bind
								(tac-bind (mm1-formula #"G -> (pNat Cp /\ pNat Bt /\ ws_le Cb Cp) /\ paLT Cp N") (lambda (%v36) (mm1-have 'cp %v36 (list 'rgo_actCp (p 1) (p 3) (p 6) (p 7) (p 9)))))
								mm1-refine-value)
							(lambda (%_)
								(tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_le Sp B") (lambda (%v37) (mm1-have 'sB %v37 (list 'rgo_actSp (p 1) (p 6) (p 7) (p 10) (p 11) (p 12) (p 13) '(Lsyl anlr (Lsyl anl cp)))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat B") (lambda (%v38) (mm1-have 'nB %v38 (list 'Lsyl 'fgl_nRoomB (list 'Lsyl (irt-pj 5 4) (p 1)))))) mm1-refine-value) (lambda (%_) (tac-bind (refine (list 'iand (list 'iand 'sB (list 'fgl_nLeLt (list 'Lsyl 'anl (list 'Lsyl 'an3l (p 4))) 'nB 'sB (p 2))) 'cp)) mm1-refine-value)))))))))))
		# One or two pops: the slots below `Sp = Bt + Lk + 1` (or `+ 2`)
		(theorem F rgo_pop1
			((G wff) (Sp Bt Lk N class) (nbt #"G -> pNat Bt") (nk #"G -> pNat Lk")
				(hsp #"G -> Sp = pAdd Bt (ms Lk)") (wsp #"G -> ws_w64 Sp") (spN #"G -> paLT Sp N"))
			#"G -> ws_w64 (pAdd Bt Lk) /\ pAdd (pAdd Bt Lk) c1 = Sp /\ paLT (pAdd Bt Lk) N"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind (mm1-formula #"G -> pNat (pAdd Bt Lk)")
								(lambda (%v39) (mm1-have 'nS %v39 '(sylc pAddNat nbt nk)))) mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (tac-bind (mm1-formula #"G -> pAdd (pAdd Bt Lk) c1 = Sp") (lambda (%v40) (mm1-have 'e1 %v40 '(mEqTrd (sylc pAddS nS (La1i pZeroNat)) (mEqTrd (Tsuceqd (Lsyl pAdd0 nS)) (opsSym (mEqTrd hsp (sylc pAddS nbt nk)))))))) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> paLT (pAdd Bt Lk) Sp") (lambda (%v41) (mm1-have 'lt %v41 '(mpbid (Lsyl ordLtCongR (mEqTrd (opsSym (mEqTrd (sylc pAddS nS (La1i pZeroNat)) (Tsuceqd (Lsyl pAdd0 nS)))) e1)) (Lsyl ordLtSuccSelf nS))))) mm1-refine-value) (lambda (%_) (tac-bind (refine '(iand (iand (Lmpd wsp (Lmpd (Lmpd (Lsyl ordLtSuccSelf (Lsyl anl wsp)) (Lmpd lt (Lsyl ordTrans nS))) (Lsyl fgc_w64Le nS))) e1) (Lmpd spN (Lmpd lt (Lsyl ordTrans nS))))) mm1-refine-value))))))))))
		(theorem F rgo_pop2
			((G wff) (Sp Bt Lk N class) (nbt #"G -> pNat Bt") (nk #"G -> pNat Lk")
				(hsp #"G -> Sp = pAdd Bt (ms (ms Lk))") (wsp #"G -> ws_w64 Sp") (spN #"G -> paLT Sp N"))
			#"G -> (ws_w64 (pAdd Bt (ms Lk)) /\ pAdd (pAdd Bt (ms Lk)) c1 = Sp /\ paLT (pAdd Bt (ms Lk)) N) /\ (ws_w64 (pAdd Bt Lk) /\ pAdd (pAdd Bt Lk) c1 = pAdd Bt (ms Lk) /\ paLT (pAdd Bt Lk) N)"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind
								(mm1-formula #"G -> ws_w64 (pAdd Bt (ms Lk)) /\ pAdd (pAdd Bt (ms Lk)) c1 = Sp /\ paLT (pAdd Bt (ms Lk)) N")
								(lambda (%v42) (mm1-have 'p1 %v42 '(rgo_pop1 nbt (Lsyl pSuccNat nk) hsp wsp spN))))
							mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(refine '(iand p1 (rgo_pop1 nbt nk (La1i mEqId) (Lsyl anll p1) (Lsyl anr p1))))
								mm1-refine-value))))))
		# Instruction cases of a running activation: the template of the first instruction, walked from the entry state
		# Projections of `hA`, and the final walk: rewrite the template by `te`, then the `rgt` lemma on lifted proofs
		(define (rgoP i) (list 'Lsyl (irt-pj 14 i) 'hA))
		(define rgoFin
			(mm1-fix-variadic
				(lambda (rgoFin %args)
					(let* ((th (list-ref %args 0)) (args (list-tail %args 1)))
						(list 'exp
							(list 'Lmpd '(mpbid (Lsyl rgo_fercC (Lsyl te anl)) anr)
								(mm1-apply-variadic rgApp th (map (lambda (x) (list 'Lsyl x 'anl)) args))))))))
		(define rgoSpN '(Lsyl anr (Lsyl anl st)))
		(define rgoCpN '(Lsyl anr (Lsyl anr st)))
		(define rgoRegs (rgoP 4))
		# `~ X = fe_aRet` from `X e. fe_sub M` given by `p`
		(define (rgoNe p) (rgApp 'rgo_neRet (rgoP 1) p))
		# The standard facts: `st` from `rgo_actStd`, `sub` the code reachable, `sr` its parts, `ct` its typing at `C2`
		(theorem F rgo_iC64
			((G wff) (M B D N class) (w s set) (Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K I R class)
				(hA #"G -> rgo_actC M B D N w Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K")
				(hc #"G -> C = ws_cons (ws_inst ws_tC64 I) R"))
			#"G -> fer_c (fe_tmpl M C) (ir_pair Sp (ir_pair Fp (ir_pair Cp (ir_pair U (ir_l1 w))))) w s -> rg_all word_V (fe_prog M) N B s"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind
								(mm1-formula #"G -> (ws_le Sp B /\ paLT Sp N) /\ ((pNat Cp /\ pNat Bt /\ ws_le Cb Cp) /\ paLT Cp N)")
								(lambda (%v43) (mm1-have 'st %v43 '(rgo_actStd hA)))) mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (tac-bind (mm1-formula #"G -> ws_cons (ws_inst ws_tC64 I) R e. fe_sub M") (lambda (%v44) (mm1-have 'sub %v44 (list 'mpbid '(Lsyl ir_elCong hc) (rgoP 14))))) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_isSet ws_tC64 /\ ws_isSet I /\ ws_isSet R /\ R e. fe_sub M") (lambda (%v45) (mm1-have 'sr %v45 '(Lsyl fg_subRest sub)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fg_ct (ws_funcs M) (fg_lt Fn) (ws_results Fn) D Gl (ws_cons (ws_inst ws_tC64 I) R) A Z P") (lambda (%v46) (mm1-have 'ct %v46 (list 'mpbid '(Lsyl fgd_ctC hc) (rgoP 10))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fe_tmpl M C = fe_tConst I R") (lambda (%v47) (mm1-have 'te %v47 '(mEqTrd (Lsyl fgr_tmplEq hc) (sylc fg_tmplC64 (Lsyl anlr (Lsyl anl sr)) (Lsyl anr (Lsyl anl sr))))))) mm1-refine-value) (lambda (%_) (tac-bind (with-dummies (aux1) (rgoFin 'rgt_const '(Lsyl anl (Lsyl fg_ctC64 ct)) '(Lsyl anr (Lsyl anl sr)) rgoRegs rgoSpN (rgoNe '(Lsyl anr sr)))) mm1-refine-value))))))))))))))
		(theorem F rgo_iC32
			((G wff) (M B D N class) (w s set) (Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K I R class)
				(hA #"G -> rgo_actC M B D N w Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K")
				(hc #"G -> C = ws_cons (ws_inst ws_tC32 I) R"))
			#"G -> fer_c (fe_tmpl M C) (ir_pair Sp (ir_pair Fp (ir_pair Cp (ir_pair U (ir_l1 w))))) w s -> rg_all word_V (fe_prog M) N B s"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind
								(mm1-formula #"G -> (ws_le Sp B /\ paLT Sp N) /\ ((pNat Cp /\ pNat Bt /\ ws_le Cb Cp) /\ paLT Cp N)")
								(lambda (%v48) (mm1-have 'st %v48 '(rgo_actStd hA)))) mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (tac-bind (mm1-formula #"G -> ws_cons (ws_inst ws_tC32 I) R e. fe_sub M") (lambda (%v49) (mm1-have 'sub %v49 (list 'mpbid '(Lsyl ir_elCong hc) (rgoP 14))))) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_isSet ws_tC32 /\ ws_isSet I /\ ws_isSet R /\ R e. fe_sub M") (lambda (%v50) (mm1-have 'sr %v50 '(Lsyl fg_subRest sub)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fg_ct (ws_funcs M) (fg_lt Fn) (ws_results Fn) D Gl (ws_cons (ws_inst ws_tC32 I) R) A Z P") (lambda (%v51) (mm1-have 'ct %v51 (list 'mpbid '(Lsyl fgd_ctC hc) (rgoP 10))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fe_tmpl M C = fe_tConst (fe_set (fe_l32 I)) R") (lambda (%v52) (mm1-have 'te %v52 '(mEqTrd (Lsyl fgr_tmplEq hc) (sylc fg_tmplC32 (Lsyl anlr (Lsyl anl sr)) (Lsyl anr (Lsyl anl sr))))))) mm1-refine-value) (lambda (%_) (tac-bind (with-dummies (aux1) (rgoFin 'rgt_const '(Lsyl fgd_l32W (Lsyl anl (Lsyl fg_ctC32 ct))) '(Lsyl anr (Lsyl anl sr)) rgoRegs rgoSpN (rgoNe '(Lsyl anr sr)))) mm1-refine-value))))))))))))))
		(theorem F rgo_iSize
			((G wff) (M B D N class) (w s set) (Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K I R class)
				(hA #"G -> rgo_actC M B D N w Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K")
				(hc #"G -> C = ws_cons (ws_inst ws_tSize I) R"))
			#"G -> fer_c (fe_tmpl M C) (ir_pair Sp (ir_pair Fp (ir_pair Cp (ir_pair U (ir_l1 w))))) w s -> rg_all word_V (fe_prog M) N B s"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind
								(mm1-formula #"G -> (ws_le Sp B /\ paLT Sp N) /\ ((pNat Cp /\ pNat Bt /\ ws_le Cb Cp) /\ paLT Cp N)")
								(lambda (%v53) (mm1-have 'st %v53 '(rgo_actStd hA)))) mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (tac-bind (mm1-formula #"G -> ws_cons (ws_inst ws_tSize I) R e. fe_sub M") (lambda (%v54) (mm1-have 'sub %v54 (list 'mpbid '(Lsyl ir_elCong hc) (rgoP 14))))) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_isSet ws_tSize /\ ws_isSet I /\ ws_isSet R /\ R e. fe_sub M") (lambda (%v55) (mm1-have 'sr %v55 '(Lsyl fg_subRest sub)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fe_tmpl M C = fe_tConst (fe_set (fe_l32 (ws_pages M))) R") (lambda (%v56) (mm1-have 'te %v56 '(mEqTrd (Lsyl fgr_tmplEq hc) (sylc fg_tmplSize (Lsyl anlr (Lsyl anl sr)) (Lsyl anr (Lsyl anl sr))))))) mm1-refine-value) (lambda (%_) (tac-bind (refine (rgoFin 'rgt_const (list 'Lsyl 'fgd_l32W (list 'Lsyl 'fg_validPages (list 'Lsyl (irt-pj 5 1) (rgoP 1)))) '(Lsyl anr (Lsyl anl sr)) rgoRegs rgoSpN (rgoNe '(Lsyl anr sr)))) mm1-refine-value))))))))))))
		# Operand lists with one or two types on top: the length of their values
		(theorem F rgo_lenP1 ((A K T X class))
			#"fg_stk A K -> A = seq_cons T X -> ws_isSet T -> fg_isSeq X -> ws_len K = ms (ws_pred (ws_len K)) /\ pNat (ws_pred (ws_len K))"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind
								(mm1-formula #"fg_stk A K /\ A = seq_cons T X /\ ws_isSet T /\ fg_isSeq X -> ws_len K = ms (ws_len X)")
								(lambda (%v57) (mm1-have 'lk %v57 '(mEqTrd (Lsyl fg_stkLen an3l) (mEqTrd (Lsyl ws_lenEq anllr) (sylc fg_lenCons anlr anr))))))
							mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (tac-bind (mm1-formula #"fg_stk A K /\ A = seq_cons T X /\ ws_isSet T /\ fg_isSeq X -> ws_pred (ws_len K) = ws_len X") (lambda (%v58) (mm1-have 'pe %v58 '(mEqTrd (Lsyl ws_predEq lk) (La1i (ws_predS fgl_nLenNat)))))) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-return '(exp (exp (exp (iand (mEqTrd lk (Tsuceqd (opsSym pe))) (mpbird (Lsyl bNatCong pe) (La1i fgl_nLenNat))))))) mm1-refine-value))))))))
		(theorem F rgo_lenP2 ((A K T T2 X class))
			#"fg_stk A K -> A = seq_cons T (seq_cons T2 X) -> ws_isSet T -> ws_isSet T2 -> fg_isSeq X -> ws_len K = ms (ms (ws_pred (ws_pred (ws_len K)))) /\ pNat (ws_pred (ws_pred (ws_len K)))"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind
								(mm1-formula #"fg_stk A K /\ A = seq_cons T (seq_cons T2 X) /\ ws_isSet T /\ ws_isSet T2 /\ fg_isSeq X -> ws_len K = ms (ms (ws_len X))")
								(lambda (%v59) (mm1-have 'lk %v59 '(mEqTrd (Lsyl fg_stkLen an4l) (mEqTrd (Lsyl ws_lenEq an3lr) (mEqTrd (sylc fg_lenCons anllr (sylc fgl_isSeqCons anlr anr)) (Tsuceqd (sylc fg_lenCons anlr anr))))))))
							mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (tac-bind (mm1-formula #"fg_stk A K /\ A = seq_cons T (seq_cons T2 X) /\ ws_isSet T /\ ws_isSet T2 /\ fg_isSeq X -> ws_pred (ws_pred (ws_len K)) = ws_len X") (lambda (%v60) (mm1-have 'pe %v60 '(mEqTrd (Lsyl ws_predEq (mEqTrd (Lsyl ws_predEq lk) (La1i (ws_predS (pSuccNat fgl_nLenNat))))) (La1i (ws_predS fgl_nLenNat)))))) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-return '(exp (exp (exp (exp (iand (mEqTrd lk (Tsuceqd (Tsuceqd (opsSym pe)))) (mpbird (Lsyl bNatCong pe) (La1i fgl_nLenNat)))))))) mm1-refine-value))))))))
		# A declared local `I` of the running function: its slot `Fp + I` is a word below `N`
		(theorem F rgo_locIdx
			((G wff) (M B D N Fs Fn Fp Cb U V I T class) (w set) (hy #"G -> fg_hyp M B D")
				(hB #"G -> paLT B N") (nfs #"G -> ~ Fs = mz") (hfc #"G -> fg_fctx M B D w Fs Fn Fp Cb U")
				(hlo #"G -> fg_locs w (fg_lt Fn) V Fp") (hn #"G -> ws_nth (fg_lt Fn) I T"))
			#"G -> ws_w64 I /\ ws_w64 (pAdd Fp I) /\ paLT (pAdd Fp I) N"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind (mm1-formula #"G -> ws_w64 I /\ ws_w64 (pAdd Fp I)")
								(lambda (%v61) (mm1-have 'gn %v61 '(fgd_getNum hy nfs hfc hlo hn))))
							mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (tac-bind (mm1-formula #"G -> fg_isSeq (fg_lt Fn)") (lambda (%v62) (mm1-have 'sL %v62 '(Lsyl fg_tysIsSeq (Lsyl fg_stkTys (Lsyl anl (Lsyl fg_locsLen hlo))))))) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat I /\ paLT I (ws_len (fg_lt Fn)) /\ ws_isSet T") (lambda (%v63) (mm1-have 'nt %v63 '(sylc fg_nthNat sL hn)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fg_room M B D") (lambda (%v64) (mm1-have 'room %v64 `(Lsyl ,(irt-pj 5 4) hy)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat Fp") (lambda (%v65) (mm1-have 'nfp %v65 '(Lsyl an3l (sylc fg_fctxNum hfc (Lsyl fgl_nRoomB room)))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fg_fnOf M Fn /\ ws_le (pAdd Fp (ws_cost Fn)) U /\ ws_le U B") (lambda (%v66) (mm1-have 'fr %v66 '(fgd_frame hfc nfs)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ~ Fn = mz /\ ws_sig (ws_params Fn) /\ ws_sig (ws_results Fn) /\ ws_tys (ws_locals Fn) /\ pNat (ws_peak Fn)") (lambda (%v67) (mm1-have 'vf %v67 `(sylc fg_validFn (Lsyl ,(irt-pj 5 1) hy) (Lsyl anll fr))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat I") (lambda (%v68) (mm1-have 'nI %v68 '(Lsyl anll nt)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat (pAdd Fp I)") (lambda (%v69) (mm1-have 'nFI %v69 '(sylc pAddNat nfp nI)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat (pAdd Fp (ws_len (fg_lt Fn)))") (lambda (%v70) (mm1-have 'nFL %v70 '(sylc pAddNat nfp (La1i fgl_nLenNat))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_le (pAdd Fp I) (pAdd Fp (ws_len (fg_lt Fn)))") (lambda (%v71) (mm1-have 'le1 %v71 '(Lmpd (Lsyl ordLtSuccSelf nFL) (Lmpd (fgl_nLtAdd nfp nI (Lsyl anlr nt)) (Lsyl ordTrans nFI)))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_le (pAdd Fp (ws_len (fg_lt Fn))) (fg_tb Fn Fp)") (lambda (%v72) (mm1-have 'le2 %v72 '(fgl_nLeAdd nFL (Lsyl anr vf))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_le (pAdd Fp I) B") (lambda (%v73) (mm1-have 'leB %v73 '(rgo_tbLe hy nfs hfc nFI (fgl_leTr nFI nFL le1 le2))))) mm1-refine-value) (lambda (%_) (tac-bind (refine '(iand gn (fgl_nLeLt nFI (Lsyl fgl_nRoomB room) leB hB))) mm1-refine-value))))))))))))))))))))))))))))))
		# The control top is not 0: it is at least the control base, a successor
		(theorem F rgo_cpNz ((Cb Cp X class)) #"ws_le Cb Cp -> Cb = ms X -> pNat Cb -> pNat X -> ~ Cp = mz"
			'(exp @ exp @ exp @ mtd (mtd (Lsyl pPeano1 anr) (exp @ mEqTrd (opsSym (Lsyl anllr anl)) anr))
				(exp @ Lmpd (mpbid (sylc ws_leCong (La1i mEqId) anr) (Lsyl an3l anl)) @ Lsyl fgc_lt1
					(Lsyl anlr anl))))
		(define rgoNbt '(Lsyl anlr (Lsyl anl (Lsyl anr st))))
		(define rgoWsp (list 'Lsyl 'an3l rgoRegs))
		# `Sp = Bt + ms Lk` from the operand length `lp` (`|K| = ms Lk /\ pNat Lk`)
		(define (rgoSpE lp) (list 'mEqTrd (rgoP 13) (list 'Taddeq2d (list 'Lsyl 'anl lp))))
		(theorem F rgo_iGet
			((G wff) (M B D N class) (w s set) (Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K I R class)
				(hA #"G -> rgo_actC M B D N w Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K")
				(hc #"G -> C = ws_cons (ws_inst ws_tGet I) R"))
			#"G -> fer_c (fe_tmpl M C) (ir_pair Sp (ir_pair Fp (ir_pair Cp (ir_pair U (ir_l1 w))))) w s -> rg_all word_V (fe_prog M) N B s"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind
								(mm1-formula #"G -> (ws_le Sp B /\ paLT Sp N) /\ ((pNat Cp /\ pNat Bt /\ ws_le Cb Cp) /\ paLT Cp N)")
								(lambda (%v74) (mm1-have 'st %v74 '(rgo_actStd hA)))) mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (tac-bind (mm1-formula #"G -> ws_cons (ws_inst ws_tGet I) R e. fe_sub M") (lambda (%v75) (mm1-have 'sub %v75 (list 'mpbid '(Lsyl ir_elCong hc) (rgoP 14))))) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_isSet ws_tGet /\ ws_isSet I /\ ws_isSet R /\ R e. fe_sub M") (lambda (%v76) (mm1-have 'sr %v76 '(Lsyl fg_subRest sub)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fg_ct (ws_funcs M) (fg_lt Fn) (ws_results Fn) D Gl (ws_cons (ws_inst ws_tGet I) R) A Z P") (lambda (%v77) (mm1-have 'ct %v77 (list 'mpbid '(Lsyl fgd_ctC hc) (rgoP 10))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_w64 I /\ ws_w64 (pAdd Fp I) /\ paLT (pAdd Fp I) N") (lambda (%v78) (mm1-have 'gi %v78 (list 'Lmpd '(Lsyl fg_ctGet ct) (list '!! 'sem_eexd 'gt (list 'exp (list 'rgo_locIdx (list 'anwl (rgoP 1)) (list 'anwl (rgoP 2)) (list 'anwl (rgoP 6)) (list 'anwl (rgoP 7)) (list 'anwl (rgoP 8)) '(Lsyl anl anr)))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fe_tmpl M C = fe_tGet I R") (lambda (%v79) (mm1-have 'te %v79 '(mEqTrd (Lsyl fgr_tmplEq hc) (sylc fg_tmplGet (Lsyl anlr (Lsyl anl sr)) (Lsyl anr (Lsyl anl sr))))))) mm1-refine-value) (lambda (%_) (tac-bind (with-dummies (aux1) (rgoFin 'rgt_get '(Lsyl anll gi) '(Lsyl anr (Lsyl anl sr)) rgoRegs '(La1i mEqId) '(Lsyl anlr gi) '(Lsyl anr gi) rgoSpN (rgoNe '(Lsyl anr sr)))) mm1-refine-value))))))))))))))))
		(theorem F rgo_iSet
			((G wff) (M B D N class) (w s set) (Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K I R class)
				(hA #"G -> rgo_actC M B D N w Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K")
				(hc #"G -> C = ws_cons (ws_inst ws_tSet I) R"))
			#"G -> fer_c (fe_tmpl M C) (ir_pair Sp (ir_pair Fp (ir_pair Cp (ir_pair U (ir_l1 w))))) w s -> rg_all word_V (fe_prog M) N B s"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind
								(mm1-formula #"G -> (ws_le Sp B /\ paLT Sp N) /\ ((pNat Cp /\ pNat Bt /\ ws_le Cb Cp) /\ paLT Cp N)")
								(lambda (%v80) (mm1-have 'st %v80 '(rgo_actStd hA)))) mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (tac-bind (mm1-formula #"G -> ws_cons (ws_inst ws_tSet I) R e. fe_sub M") (lambda (%v81) (mm1-have 'sub %v81 (list 'mpbid '(Lsyl ir_elCong hc) (rgoP 14))))) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_isSet ws_tSet /\ ws_isSet I /\ ws_isSet R /\ R e. fe_sub M") (lambda (%v82) (mm1-have 'sr %v82 '(Lsyl fg_subRest sub)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fg_ct (ws_funcs M) (fg_lt Fn) (ws_results Fn) D Gl (ws_cons (ws_inst ws_tSet I) R) A Z P") (lambda (%v83) (mm1-have 'ct %v83 (list 'mpbid '(Lsyl fgd_ctC hc) (rgoP 10))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_w64 I /\ ws_w64 (pAdd Fp I) /\ paLT (pAdd Fp I) N") (lambda (%v84) (mm1-have 'gi %v84 (list 'Lmpd '(Lsyl fg_ctSet ct) (list '!! 'sem_eexd 'gt (list '!! 'sem_eexd 'gk (list 'exp (list 'rgo_locIdx (list 'anwl (rgoP 1)) (list 'anwl (rgoP 2)) (list 'anwl (rgoP 6)) (list 'anwl (rgoP 7)) (list 'anwl (rgoP 8)) '(Lsyl an3l anr))))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_len K = ms (ws_pred (ws_len K)) /\ pNat (ws_pred (ws_len K))") (lambda (%v85) (mm1-have 'lp %v85 (list 'Lmpd '(Lsyl fg_ctSet ct) (list '!! 'sem_eexd 'gt (list '!! 'sem_eexd 'gk (list 'exp (rgApp 'rgo_lenP1 (list 'Lsyl 'anl (list 'anwl (rgoP 12))) '(Lsyl anllr anr) `(Lsyl anr (sylc fg_nthNat (Lsyl fg_tysIsSeq (Lsyl fg_stkTys (Lsyl anl (Lsyl fg_locsLen ,(list 'anwl (rgoP 8)))))) (Lsyl an3l anr))) '(Lsyl fg_tysIsSeq (Lsyl anlr anr)))))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_w64 (pAdd Bt (ws_pred (ws_len K))) /\ pAdd (pAdd Bt (ws_pred (ws_len K))) c1 = Sp /\ paLT (pAdd Bt (ws_pred (ws_len K))) N") (lambda (%v86) (mm1-have 'p1 %v86 (list 'rgo_pop1 rgoNbt '(Lsyl anr lp) (rgoSpE 'lp) rgoWsp rgoSpN)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fe_tmpl M C = fe_tSet I R") (lambda (%v87) (mm1-have 'te %v87 '(mEqTrd (Lsyl fgr_tmplEq hc) (sylc fg_tmplSet (Lsyl anlr (Lsyl anl sr)) (Lsyl anr (Lsyl anl sr))))))) mm1-refine-value) (lambda (%_) (tac-bind (with-dummies (aux1 aux2 aux3 aux4) (rgoFin 'rgt_set '(Lsyl anll gi) '(Lsyl anr (Lsyl anl sr)) rgoRegs '(Lsyl anll p1) '(Lsyl anlr p1) '(Lsyl anr p1) '(La1i mEqId) '(Lsyl anlr gi) '(Lsyl anr gi) (rgoNe '(Lsyl anr sr)))) mm1-refine-value))))))))))))))))))))
		# The standard `have`s of an instruction case with tag `O`, as Lisp values (statements quoted)
		(define (rgoSt)
			'(have 'st #"G -> (ws_le Sp B /\ paLT Sp N) /\ ((pNat Cp /\ pNat Bt /\ ws_le Cb Cp) /\ paLT Cp N)"
				'(rgo_actStd hA)))
		(define rgoSI '(Lsyl anlr (Lsyl anl sr)))
		(define rgoSR '(Lsyl anr (Lsyl anl sr)))
		(define rgoRS '(Lsyl anr sr))
		# `Cp = ms (ws_pred Cp) /\ pNat (ws_pred Cp)`: the control top is at least the frame base, a successor
		(define rgoFT (rgApp 'fgc_frameTop (rgoP 1) (rgoP 7) (rgoP 6)))
		(define rgoNCp '(Lsyl anll (Lsyl anl (Lsyl anr st))))
		(define (rgoPredCp)
			(rgApp 'fgc_predE rgoNCp
				(rgApp 'rgo_cpNz '(Lsyl anr (Lsyl anl (Lsyl anr st))) (list 'Lsyl 'anlr rgoFT)
					(list 'mpbird (list 'Lsyl 'bNatCong (list 'Lsyl 'anlr rgoFT))
						(list 'Lsyl 'pSuccNat (list 'Lsyl 'anll rgoFT))) (list 'Lsyl 'anll rgoFT))))
		# `T = ws_pred Cp` from `pT`: a word, `T + 1 = Cp`, below `N`
		(define (rgoTW pT)
			(list 'Lmpd (list 'Lsyl 'anlr rgoRegs)
				(list 'Lmpd
					(list 'mpbid (list 'sylc 'ws_leCong '(La1i mEqId) (list 'opsSym (list 'Lsyl 'anl pT)))
						(list 'fgl_leSuc (list 'Lsyl 'anr pT))) (list 'Lsyl 'fgc_w64Le (list 'Lsyl 'anr pT)))))
		(define (rgoTC pT)
			(list 'mEqTrd (list 'sylc 'pAddS (list 'Lsyl 'anr pT) '(La1i pZeroNat))
				(list 'mEqTrd (list 'Tsuceqd (list 'Lsyl 'pAdd0 (list 'Lsyl 'anr pT)))
					(list 'opsSym (list 'Lsyl 'anl pT)))))
		(define (rgoTN pT)
			(list 'Lmpd rgoCpN
				(list 'Lmpd
					(list 'mpbid (list 'Lsyl 'ordLtCongR (list 'opsSym (list 'Lsyl 'anl pT)))
						(list 'Lsyl 'ordLtSuccSelf (list 'Lsyl 'anr pT)))
					(list 'Lsyl 'ordTrans (list 'Lsyl 'anr pT)))))
		# Binary operators: two pops
		(theorem F rgo_binF
			((G wff) (M B D N class) (w set) (Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K O I R T T2 class)
				(hA #"G -> rgo_actC M B D N w Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K")
				(hc #"G -> C = ws_cons (ws_inst O I) R")
				(hd
					#"G -> (O = ws_tA32 \/ O = ws_tS32 \/ O = ws_tE32) /\ T = mz /\ T2 = mz \/ (O = ws_tA64 \/ O = ws_tS64) /\ T = ms mz /\ T2 = ms mz \/ O = ws_tE64 /\ T = ms mz /\ T2 = mz")
				(hT #"G -> ws_isSet T"))
			#"G -> (ws_w64 (pAdd Bt (ms (ws_pred (ws_pred (ws_len K))))) /\ pAdd (pAdd Bt (ms (ws_pred (ws_pred (ws_len K))))) c1 = Sp /\ paLT (pAdd Bt (ms (ws_pred (ws_pred (ws_len K))))) N) /\ (ws_w64 (pAdd Bt (ws_pred (ws_pred (ws_len K)))) /\ pAdd (pAdd Bt (ws_pred (ws_pred (ws_len K)))) c1 = pAdd Bt (ms (ws_pred (ws_pred (ws_len K)))) /\ paLT (pAdd Bt (ws_pred (ws_pred (ws_len K)))) N)"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind
								(mm1-formula #"G -> (ws_le Sp B /\ paLT Sp N) /\ ((pNat Cp /\ pNat Bt /\ ws_le Cb Cp) /\ paLT Cp N)")
								(lambda (%v88) (mm1-have 'st %v88 '(rgo_actStd hA)))) mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (tac-bind (mm1-formula #"G -> fg_ct (ws_funcs M) (fg_lt Fn) (ws_results Fn) D Gl (ws_cons (ws_inst O I) R) A Z P") (lambda (%v89) (mm1-have 'ct %v89 (list 'mpbid '(Lsyl fgd_ctC hc) (rgoP 10))))) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_len K = ms (ms (ws_pred (ws_pred (ws_len K)))) /\ pNat (ws_pred (ws_pred (ws_len K)))") (lambda (%v90) (mm1-have 'lp %v90 (list 'Lmpd '(sylc fg_ctBin ct hd) (list '!! 'sem_eexd 'bk (list 'exp (rgApp 'rgo_lenP2 (list 'Lsyl 'anl (list 'anwl (rgoP 12))) '(Lsyl anll anr) '(anwl hT) '(anwl hT) '(Lsyl fg_tysIsSeq (Lsyl anlr anr))))))))) mm1-refine-value) (lambda (%_) (tac-bind (with-dummies (aux1 aux2 aux3) (list 'rgo_pop2 rgoNbt '(Lsyl anr lp) (rgoSpE 'lp) rgoWsp rgoSpN)) mm1-refine-value))))))))))
		(theorem F rgo_iAdd
			((G wff) (M B D N class) (w s set) (Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K O I R T T2 class)
				(hA #"G -> rgo_actC M B D N w Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K")
				(hc #"G -> C = ws_cons (ws_inst O I) R") (hO #"G -> O = ws_tA32 \/ O = ws_tA64")
				(hd
					#"G -> (O = ws_tA32 \/ O = ws_tS32 \/ O = ws_tE32) /\ T = mz /\ T2 = mz \/ (O = ws_tA64 \/ O = ws_tS64) /\ T = ms mz /\ T2 = ms mz \/ O = ws_tE64 /\ T = ms mz /\ T2 = mz")
				(hT #"G -> ws_isSet T"))
			#"G -> fer_c (fe_tmpl M C) (ir_pair Sp (ir_pair Fp (ir_pair Cp (ir_pair U (ir_l1 w))))) w s -> rg_all word_V (fe_prog M) N B s"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind (mm1-formula #"G -> ws_cons (ws_inst O I) R e. fe_sub M")
								(lambda (%v91) (mm1-have 'sub %v91 (list 'mpbid '(Lsyl ir_elCong hc) (rgoP 14)))))
							mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (tac-bind (mm1-formula #"G -> ws_isSet O /\ ws_isSet I /\ ws_isSet R /\ R e. fe_sub M") (lambda (%v92) (mm1-have 'sr %v92 '(Lsyl fg_subRest sub)))) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> (ws_w64 (pAdd Bt (ms (ws_pred (ws_pred (ws_len K))))) /\ pAdd (pAdd Bt (ms (ws_pred (ws_pred (ws_len K))))) c1 = Sp /\ paLT (pAdd Bt (ms (ws_pred (ws_pred (ws_len K))))) N) /\ (ws_w64 (pAdd Bt (ws_pred (ws_pred (ws_len K)))) /\ pAdd (pAdd Bt (ws_pred (ws_pred (ws_len K)))) c1 = pAdd Bt (ms (ws_pred (ws_pred (ws_len K)))) /\ paLT (pAdd Bt (ws_pred (ws_pred (ws_len K)))) N)") (lambda (%v93) (mm1-have 'bf %v93 '(rgo_binF hA hc hd hT)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fe_tmpl M C = fe_tAdd R") (lambda (%v94) (mm1-have 'te %v94 (list 'mEqTrd '(Lsyl fgr_tmplEq hc) (rgApp 'fg_tmplAdd 'hO rgoSI rgoSR))))) mm1-refine-value) (lambda (%_) (tac-bind (refine (rgoFin 'rgt_add rgoSR rgoRegs '(Lsyl anll (Lsyl anl bf)) '(Lsyl anlr (Lsyl anl bf)) '(Lsyl anll (Lsyl anr bf)) '(Lsyl anlr (Lsyl anr bf)) '(Lsyl anr (Lsyl anl bf)) '(Lsyl anr (Lsyl anr bf)) (rgoNe rgoRS))) mm1-refine-value))))))))))))
		(theorem F rgo_iSub
			((G wff) (M B D N class) (w s set) (Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K O I R T T2 class)
				(hA #"G -> rgo_actC M B D N w Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K")
				(hc #"G -> C = ws_cons (ws_inst O I) R") (hO #"G -> O = ws_tS32 \/ O = ws_tS64")
				(hd
					#"G -> (O = ws_tA32 \/ O = ws_tS32 \/ O = ws_tE32) /\ T = mz /\ T2 = mz \/ (O = ws_tA64 \/ O = ws_tS64) /\ T = ms mz /\ T2 = ms mz \/ O = ws_tE64 /\ T = ms mz /\ T2 = mz")
				(hT #"G -> ws_isSet T"))
			#"G -> fer_c (fe_tmpl M C) (ir_pair Sp (ir_pair Fp (ir_pair Cp (ir_pair U (ir_l1 w))))) w s -> rg_all word_V (fe_prog M) N B s"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind (mm1-formula #"G -> ws_cons (ws_inst O I) R e. fe_sub M")
								(lambda (%v95) (mm1-have 'sub %v95 (list 'mpbid '(Lsyl ir_elCong hc) (rgoP 14)))))
							mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (tac-bind (mm1-formula #"G -> ws_isSet O /\ ws_isSet I /\ ws_isSet R /\ R e. fe_sub M") (lambda (%v96) (mm1-have 'sr %v96 '(Lsyl fg_subRest sub)))) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> (ws_w64 (pAdd Bt (ms (ws_pred (ws_pred (ws_len K))))) /\ pAdd (pAdd Bt (ms (ws_pred (ws_pred (ws_len K))))) c1 = Sp /\ paLT (pAdd Bt (ms (ws_pred (ws_pred (ws_len K))))) N) /\ (ws_w64 (pAdd Bt (ws_pred (ws_pred (ws_len K)))) /\ pAdd (pAdd Bt (ws_pred (ws_pred (ws_len K)))) c1 = pAdd Bt (ms (ws_pred (ws_pred (ws_len K)))) /\ paLT (pAdd Bt (ws_pred (ws_pred (ws_len K)))) N)") (lambda (%v97) (mm1-have 'bf %v97 '(rgo_binF hA hc hd hT)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fe_tmpl M C = fe_tSub R") (lambda (%v98) (mm1-have 'te %v98 (list 'mEqTrd '(Lsyl fgr_tmplEq hc) (rgApp 'fg_tmplSub 'hO rgoSI rgoSR))))) mm1-refine-value) (lambda (%_) (tac-bind (refine (rgoFin 'rgt_sub rgoSR rgoRegs '(Lsyl anll (Lsyl anl bf)) '(Lsyl anlr (Lsyl anl bf)) '(Lsyl anll (Lsyl anr bf)) '(Lsyl anlr (Lsyl anr bf)) '(Lsyl anr (Lsyl anl bf)) '(Lsyl anr (Lsyl anr bf)) (rgoNe rgoRS))) mm1-refine-value))))))))))))
		(theorem F rgo_iEq
			((G wff) (M B D N class) (w s set) (Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K O I R T T2 class)
				(hA #"G -> rgo_actC M B D N w Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K")
				(hc #"G -> C = ws_cons (ws_inst O I) R") (hO #"G -> O = ws_tE32 \/ O = ws_tE64")
				(hd
					#"G -> (O = ws_tA32 \/ O = ws_tS32 \/ O = ws_tE32) /\ T = mz /\ T2 = mz \/ (O = ws_tA64 \/ O = ws_tS64) /\ T = ms mz /\ T2 = ms mz \/ O = ws_tE64 /\ T = ms mz /\ T2 = mz")
				(hT #"G -> ws_isSet T"))
			#"G -> fer_c (fe_tmpl M C) (ir_pair Sp (ir_pair Fp (ir_pair Cp (ir_pair U (ir_l1 w))))) w s -> rg_all word_V (fe_prog M) N B s"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind (mm1-formula #"G -> ws_cons (ws_inst O I) R e. fe_sub M")
								(lambda (%v99) (mm1-have 'sub %v99 (list 'mpbid '(Lsyl ir_elCong hc) (rgoP 14)))))
							mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (tac-bind (mm1-formula #"G -> ws_isSet O /\ ws_isSet I /\ ws_isSet R /\ R e. fe_sub M") (lambda (%v100) (mm1-have 'sr %v100 '(Lsyl fg_subRest sub)))) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> (ws_w64 (pAdd Bt (ms (ws_pred (ws_pred (ws_len K))))) /\ pAdd (pAdd Bt (ms (ws_pred (ws_pred (ws_len K))))) c1 = Sp /\ paLT (pAdd Bt (ms (ws_pred (ws_pred (ws_len K))))) N) /\ (ws_w64 (pAdd Bt (ws_pred (ws_pred (ws_len K)))) /\ pAdd (pAdd Bt (ws_pred (ws_pred (ws_len K)))) c1 = pAdd Bt (ms (ws_pred (ws_pred (ws_len K)))) /\ paLT (pAdd Bt (ws_pred (ws_pred (ws_len K)))) N)") (lambda (%v101) (mm1-have 'bf %v101 '(rgo_binF hA hc hd hT)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fe_tmpl M C = fe_tEq u100000000 R") (lambda (%v102) (mm1-have 'te %v102 (list 'mEqTrd '(Lsyl fgr_tmplEq hc) (rgApp 'fg_tmplEq 'hO rgoSI rgoSR))))) mm1-refine-value) (lambda (%_) (tac-bind (refine (rgoFin 'rgt_eq rgoSR rgoRegs '(Lsyl anll (Lsyl anl bf)) '(Lsyl anlr (Lsyl anl bf)) '(Lsyl anll (Lsyl anr bf)) '(Lsyl anlr (Lsyl anr bf)) '(Lsyl anr (Lsyl anl bf)) '(Lsyl anr (Lsyl anr bf)) (rgoNe rgoRS) '(La1i (ws_natSet tu100000000)))) mm1-refine-value))))))))))))
		# `eqz`, `br_if`: one pop
		(theorem F rgo_iEqz
			((G wff) (M B D N class) (w s set) (Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K O I R T class)
				(hA #"G -> rgo_actC M B D N w Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K")
				(hc #"G -> C = ws_cons (ws_inst O I) R") (hO #"G -> O = ws_tZ32 \/ O = ws_tZ64")
				(hd #"G -> O = ws_tZ32 /\ T = mz \/ O = ws_tZ64 /\ T = ms mz") (hT #"G -> ws_isSet T"))
			#"G -> fer_c (fe_tmpl M C) (ir_pair Sp (ir_pair Fp (ir_pair Cp (ir_pair U (ir_l1 w))))) w s -> rg_all word_V (fe_prog M) N B s"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind
								(mm1-formula #"G -> (ws_le Sp B /\ paLT Sp N) /\ ((pNat Cp /\ pNat Bt /\ ws_le Cb Cp) /\ paLT Cp N)")
								(lambda (%v103) (mm1-have 'st %v103 '(rgo_actStd hA)))) mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (tac-bind (mm1-formula #"G -> ws_cons (ws_inst O I) R e. fe_sub M") (lambda (%v104) (mm1-have 'sub %v104 (list 'mpbid '(Lsyl ir_elCong hc) (rgoP 14))))) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_isSet O /\ ws_isSet I /\ ws_isSet R /\ R e. fe_sub M") (lambda (%v105) (mm1-have 'sr %v105 '(Lsyl fg_subRest sub)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fg_ct (ws_funcs M) (fg_lt Fn) (ws_results Fn) D Gl (ws_cons (ws_inst O I) R) A Z P") (lambda (%v106) (mm1-have 'ct %v106 (list 'mpbid '(Lsyl fgd_ctC hc) (rgoP 10))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_len K = ms (ws_pred (ws_len K)) /\ pNat (ws_pred (ws_len K))") (lambda (%v107) (mm1-have 'lp %v107 (list 'Lmpd '(sylc fg_ctEqz ct hd) (list '!! 'sem_eexd 'bk (list 'exp (rgApp 'rgo_lenP1 (list 'Lsyl 'anl (list 'anwl (rgoP 12))) '(Lsyl anll anr) '(anwl hT) '(Lsyl fg_tysIsSeq (Lsyl anlr anr))))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_w64 (pAdd Bt (ws_pred (ws_len K))) /\ pAdd (pAdd Bt (ws_pred (ws_len K))) c1 = Sp /\ paLT (pAdd Bt (ws_pred (ws_len K))) N") (lambda (%v108) (mm1-have 'p1 %v108 (list 'rgo_pop1 rgoNbt '(Lsyl anr lp) (rgoSpE 'lp) rgoWsp rgoSpN)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fe_tmpl M C = fe_tEqz u100000000 R") (lambda (%v109) (mm1-have 'te %v109 (list 'mEqTrd '(Lsyl fgr_tmplEq hc) (rgApp 'fg_tmplEqz 'hO rgoSI rgoSR))))) mm1-refine-value) (lambda (%_) (tac-bind (with-dummies (aux1 aux2 aux3) (rgoFin 'rgt_eqz rgoSR rgoRegs '(Lsyl anll p1) '(Lsyl anlr p1) '(Lsyl anr p1) '(La1i (ws_natSet tu100000000)) (rgoNe rgoRS))) mm1-refine-value))))))))))))))))))
		(theorem F rgo_iBrIf
			((G wff) (M B D N class) (w s set) (Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K I R class)
				(hA #"G -> rgo_actC M B D N w Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K")
				(hc #"G -> C = ws_cons (ws_inst ws_tBrIf I) R"))
			#"G -> fer_c (fe_tmpl M C) (ir_pair Sp (ir_pair Fp (ir_pair Cp (ir_pair U (ir_l1 w))))) w s -> rg_all word_V (fe_prog M) N B s"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind
								(mm1-formula #"G -> (ws_le Sp B /\ paLT Sp N) /\ ((pNat Cp /\ pNat Bt /\ ws_le Cb Cp) /\ paLT Cp N)")
								(lambda (%v110) (mm1-have 'st %v110 '(rgo_actStd hA)))) mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (tac-bind (mm1-formula #"G -> ws_cons (ws_inst ws_tBrIf I) R e. fe_sub M") (lambda (%v111) (mm1-have 'sub %v111 (list 'mpbid '(Lsyl ir_elCong hc) (rgoP 14))))) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_isSet ws_tBrIf /\ ws_isSet I /\ ws_isSet R /\ R e. fe_sub M") (lambda (%v112) (mm1-have 'sr %v112 '(Lsyl fg_subRest sub)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fe_brCode I R e. fe_sub M") (lambda (%v113) (mm1-have 'sb %v113 '(Lsyl fg_subBrIf sub)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fg_ct (ws_funcs M) (fg_lt Fn) (ws_results Fn) D Gl (ws_cons (ws_inst ws_tBrIf I) R) A Z P") (lambda (%v114) (mm1-have 'ct %v114 (list 'mpbid '(Lsyl fgd_ctC hc) (rgoP 10))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_tys (ws_results Fn)") (lambda (%v115) (mm1-have 'vr %v115 (list 'Lsyl 'fg_tysSig (list 'Lsyl (irt-pj 5 3) (list 'sylc 'fg_validFn (list 'Lsyl (irt-pj 5 1) (rgoP 1)) (list 'Lsyl 'anll (list 'fgd_frame (rgoP 7) (rgoP 6))))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fgc_ltys Gl") (lambda (%v116) (mm1-have 'lt %v116 (list 'sylc 'fgc_lctxTys (rgoP 9) 'vr)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_len K = ms (ws_pred (ws_len K)) /\ pNat (ws_pred (ws_len K))") (lambda (%v117) (mm1-have 'lp %v117 (list 'Lmpd '(Lsyl fg_ctBrIf ct) (list '!! 'sem_eexd 'bf (list '!! 'sem_eexd 'bk (list 'exp (rgApp 'rgo_lenP1 (list 'Lsyl 'anl (list 'anwl (rgoP 12))) '(Lsyl anllr anr) '(La1i (ws_natSet pZeroNat)) '(Lsyl fg_tysIsSeq (sylc fg_tysApp (sylc fgc_ltysNth (anwl lt) (Lsyl an3l anr)) (Lsyl anlr anr))))))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_w64 (pAdd Bt (ws_pred (ws_len K))) /\ pAdd (pAdd Bt (ws_pred (ws_len K))) c1 = Sp /\ paLT (pAdd Bt (ws_pred (ws_len K))) N") (lambda (%v118) (mm1-have 'p1 %v118 (list 'rgo_pop1 rgoNbt '(Lsyl anr lp) (rgoSpE 'lp) rgoWsp rgoSpN)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fe_tmpl M C = fe_tBrIf R (fe_brCode I R)") (lambda (%v119) (mm1-have 'te %v119 (list 'mEqTrd '(Lsyl fgr_tmplEq hc) (list 'sylc 'fg_tmplBrIf rgoSI rgoSR))))) mm1-refine-value) (lambda (%_) (tac-bind (with-dummies (aux1 aux2 aux3) (rgoFin 'rgt_brIf rgoSR '(Lsyl fgt_tySet sb) rgoRegs '(Lsyl anll p1) '(Lsyl anlr p1) '(Lsyl anr p1) (rgoNe rgoRS) (rgoNe 'sb))) mm1-refine-value))))))))))))))))))))))))
		# `block` / `loop`: a label record at `cp`
		(theorem F rgo_iBlock
			((G wff) (M B D N class) (w s set) (Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K O Kd I R class)
				(hA #"G -> rgo_actC M B D N w Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K")
				(hc #"G -> C = ws_cons (ws_inst O I) R")
				(hd #"G -> O = ws_tBlock /\ Kd = cz \/ O = ws_tLoop /\ Kd = c1") (hK #"G -> ws_isSet Kd"))
			#"G -> fer_c (fe_tmpl M C) (ir_pair Sp (ir_pair Fp (ir_pair Cp (ir_pair U (ir_l1 w))))) w s -> rg_all word_V (fe_prog M) N B s"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind
								(mm1-formula #"G -> (ws_le Sp B /\ paLT Sp N) /\ ((pNat Cp /\ pNat Bt /\ ws_le Cb Cp) /\ paLT Cp N)")
								(lambda (%v120) (mm1-have 'st %v120 '(rgo_actStd hA)))) mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (tac-bind (mm1-formula #"G -> ws_cons (ws_inst O I) R e. fe_sub M") (lambda (%v121) (mm1-have 'sub %v121 (list 'mpbid '(Lsyl ir_elCong hc) (rgoP 14))))) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_isSet O /\ ws_isSet I /\ ws_isSet R /\ R e. fe_sub M") (lambda (%v122) (mm1-have 'sr %v122 '(Lsyl fg_subRest sub)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_snd I e. fe_sub M") (lambda (%v123) (mm1-have 'si %v123 '(sylc fg_subInner sub (Lmpd hd (orimd (La1i anl) (La1i anl))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fe_tmpl M C = fe_tBlock Kd (fe_set (ws_len (ws_fst I))) (ws_snd I) R") (lambda (%v124) (mm1-have 'te %v124 (list 'mEqTrd '(Lsyl fgr_tmplEq hc) (rgApp 'fg_tmplBlock 'hd rgoSI rgoSR))))) mm1-refine-value) (lambda (%_) (tac-bind (refine (rgoFin 'rgt_block 'hK '(La1i fev_setS) '(Lsyl fgt_tySet si) rgoSR rgoRegs rgoCpN (rgoNe 'si))) mm1-refine-value))))))))))))))
		# `br (d + 1)`, `return`
		(theorem F rgo_iBrUp
			((G wff) (M B D N class) (w s set) (Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K I R class)
				(hA #"G -> rgo_actC M B D N w Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K")
				(hc #"G -> C = ws_cons (ws_inst ws_tBr I) R") (hne #"G -> ~ I = mz"))
			#"G -> fer_c (fe_tmpl M C) (ir_pair Sp (ir_pair Fp (ir_pair Cp (ir_pair U (ir_l1 w))))) w s -> rg_all word_V (fe_prog M) N B s"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind (mm1-formula #"G -> ws_cons (ws_inst ws_tBr I) R e. fe_sub M")
								(lambda (%v125) (mm1-have 'sub %v125 (list 'mpbid '(Lsyl ir_elCong hc) (rgoP 14)))))
							mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (tac-bind (mm1-formula #"G -> ws_isSet ws_tBr /\ ws_isSet I /\ ws_isSet R /\ R e. fe_sub M") (lambda (%v126) (mm1-have 'sr %v126 '(Lsyl fg_subRest sub)))) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fe_brCode (ws_pred I) mz e. fe_sub M") (lambda (%v127) (mm1-have 'sb %v127 '(sylc fg_subBrUp sub hne)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fe_tmpl M C = fe_tBrUp (fe_brCode (ws_pred I) mz)") (lambda (%v128) (mm1-have 'te %v128 (list 'mEqTrd '(Lsyl fgr_tmplEq hc) (rgApp 'fg_tmplBrUp 'hne rgoSI rgoSR))))) mm1-refine-value) (lambda (%_) (tac-bind (refine (rgoFin 'rgt_brUp '(Lsyl fgt_tySet sb) rgoRegs (rgoNe 'sb))) mm1-refine-value))))))))))))
		(theorem F rgo_iRet
			((G wff) (M B D N class) (w s set) (Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K I R class)
				(hA #"G -> rgo_actC M B D N w Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K")
				(hc #"G -> C = ws_cons (ws_inst ws_tRet I) R"))
			#"G -> fer_c (fe_tmpl M C) (ir_pair Sp (ir_pair Fp (ir_pair Cp (ir_pair U (ir_l1 w))))) w s -> rg_all word_V (fe_prog M) N B s"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind
								(mm1-formula #"G -> (ws_le Sp B /\ paLT Sp N) /\ ((pNat Cp /\ pNat Bt /\ ws_le Cb Cp) /\ paLT Cp N)")
								(lambda (%v129) (mm1-have 'st %v129 '(rgo_actStd hA)))) mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (tac-bind (mm1-formula #"G -> ws_cons (ws_inst ws_tRet I) R e. fe_sub M") (lambda (%v130) (mm1-have 'sub %v130 (list 'mpbid '(Lsyl ir_elCong hc) (rgoP 14))))) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_isSet ws_tRet /\ ws_isSet I /\ ws_isSet R /\ R e. fe_sub M") (lambda (%v131) (mm1-have 'sr %v131 '(Lsyl fg_subRest sub)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> Cp = ms (ws_pred Cp) /\ pNat (ws_pred Cp)") (lambda (%v132) (mm1-have 'pT %v132 (rgoPredCp)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fe_tmpl M C = fe_tRet") (lambda (%v133) (mm1-have 'te %v133 (list 'mEqTrd '(Lsyl fgr_tmplEq hc) (list 'sylc 'fg_tmplRet rgoSI rgoSR))))) mm1-refine-value) (lambda (%_) (tac-bind (refine (rgoFin 'rgt_ret rgoRegs (rgoTW 'pT) (rgoTC 'pT) (rgoTN 'pT) '(Lsyl anl (Lsyl anl st)) (rgApp 'rgo_neRet (rgoP 1) '(La1i fg_subRet)))) mm1-refine-value))))))))))))))
		# `br 0` and `end`: the top control record is the frame record (no labels) or the innermost label record
		(theorem F rgo_clV ((w set) (H J X X2 class)) #"X = X2 -> (fe_cl w H J X <-> fe_cl w H J X2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (ws-cw '(fe_cl w H J X) 'X))))
		(define (rgoL i) (list 'Lsyl (irt-pj 12 i) 'hlok))
		(define (rgoLr j) (list 'Lsyl (irt-pj 5 j) (rgoL 11)))
		(define rgoSpB '(Lsyl anl (Lsyl anl st)))
		# `~ Cp = cz` from `pT` (`Cp = ms T /\ pNat T`)
		(define (rgoNz pT)
			(list 'mtd (list 'Lsyl 'pPeano1 (list 'Lsyl 'anr pT))
				(list 'exp
					(list 'mEqTrd (list 'opsSym (list 'Lsyl 'anl (list 'anwl pT)))
						'(mEqTrd anr (La1i fe_czMz))))))
		(define rgoNq
			(list 'Lsyl (irt-pj 8 1) (list 'Lsyl 'anr (rgApp 'fgc_num (rgoP 1) (rgoP 7) (rgoP 6) 'hlc2))))
		(theorem F rgo_br0F
			((G wff) (M B D N class) (w s set) (Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K R class)
				(hA #"G -> rgo_actC M B D N w Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K")
				(hc #"G -> C = ws_cons (ws_inst ws_tBr mz) R") (hls #"G -> Ls = mz"))
			#"G -> fer_c (fe_tmpl M C) (ir_pair Sp (ir_pair Fp (ir_pair Cp (ir_pair U (ir_l1 w))))) w s -> rg_all word_V (fe_prog M) N B s"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind
								(mm1-formula #"G -> (ws_le Sp B /\ paLT Sp N) /\ ((pNat Cp /\ pNat Bt /\ ws_le Cb Cp) /\ paLT Cp N)")
								(lambda (%v135) (mm1-have 'st %v135 '(rgo_actStd hA)))) mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (tac-bind (mm1-formula #"G -> ws_cons (ws_inst ws_tBr mz) R e. fe_sub M") (lambda (%v136) (mm1-have 'sub %v136 (list 'mpbid '(Lsyl ir_elCong hc) (rgoP 14))))) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_isSet ws_tBr /\ ws_isSet mz /\ ws_isSet R /\ R e. fe_sub M") (lambda (%v137) (mm1-have 'sr %v137 '(Lsyl fg_subRest sub)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fe_tmpl M C = fe_tBr0") (lambda (%v138) (mm1-have 'te %v138 (list 'mEqTrd '(Lsyl fgr_tmplEq hc) (list 'Lsyl 'fg_tmplBr0 rgoSR))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> Gl = seq_cons (ws_results Fn) bytes_empty /\ Z = ws_results Fn /\ Cp = Cb /\ Bt = pAdd Fp (ws_len (fg_lt Fn))") (lambda (%v139) (mm1-have 'nil %v139 (list 'Lsyl 'fg_lctxNil (list 'mpbid '(Lsyl rgo_lctxLs hls) (rgoP 9)))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat (ws_pred Cb) /\ Cb = ms (ws_pred Cb) /\ fe_cl w fe_hK (ws_pred Cb) c2") (lambda (%v140) (mm1-have 'ft %v140 (rgApp 'fgc_frameTop (rgoP 1) (rgoP 7) (rgoP 6))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> Cp = ms (ws_pred Cb) /\ pNat (ws_pred Cb)") (lambda (%v141) (mm1-have 'pT %v141 `(iand (mEqTrd (Lsyl ,(irt-pj 4 3) nil) (Lsyl anr (Lsyl anl ft))) (Lsyl anl (Lsyl anl ft)))))) mm1-refine-value) (lambda (%_) (tac-bind (refine (rgoFin 'rgt_br0F rgoRegs (rgoTW 'pT) (rgoTC 'pT) (rgoTN 'pT) '(Lsyl anr ft) rgoSpB)) mm1-refine-value))))))))))))))))))
		(theorem F rgo_endF
			((G wff) (M B D N class) (w s set) (Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K class)
				(hA #"G -> rgo_actC M B D N w Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K") (hc #"G -> C = mz")
				(hls #"G -> Ls = mz"))
			#"G -> fer_c (fe_tmpl M C) (ir_pair Sp (ir_pair Fp (ir_pair Cp (ir_pair U (ir_l1 w))))) w s -> rg_all word_V (fe_prog M) N B s"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind
								(mm1-formula #"G -> (ws_le Sp B /\ paLT Sp N) /\ ((pNat Cp /\ pNat Bt /\ ws_le Cb Cp) /\ paLT Cp N)")
								(lambda (%v142) (mm1-have 'st %v142 '(rgo_actStd hA)))) mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (tac-bind (mm1-formula #"G -> fe_tmpl M C = fe_tEnd") (lambda (%v143) (mm1-have 'te %v143 '(mEqTrd (Lsyl fgr_tmplEq hc) (La1i fg_tmplEnd))))) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> Gl = seq_cons (ws_results Fn) bytes_empty /\ Z = ws_results Fn /\ Cp = Cb /\ Bt = pAdd Fp (ws_len (fg_lt Fn))") (lambda (%v144) (mm1-have 'nil %v144 (list 'Lsyl 'fg_lctxNil (list 'mpbid '(Lsyl rgo_lctxLs hls) (rgoP 9)))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat (ws_pred Cb) /\ Cb = ms (ws_pred Cb) /\ fe_cl w fe_hK (ws_pred Cb) c2") (lambda (%v145) (mm1-have 'ft %v145 (rgApp 'fgc_frameTop (rgoP 1) (rgoP 7) (rgoP 6))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> Cp = ms (ws_pred Cb) /\ pNat (ws_pred Cb)") (lambda (%v146) (mm1-have 'pT %v146 `(iand (mEqTrd (Lsyl ,(irt-pj 4 3) nil) (Lsyl anr (Lsyl anl ft))) (Lsyl anl (Lsyl anl ft)))))) mm1-refine-value) (lambda (%_) (tac-bind (refine (rgoFin 'rgt_endF rgoRegs (rgoNz 'pT) (rgoTW 'pT) (rgoTC 'pT) (rgoTN 'pT) '(Lsyl anr ft) rgoSpB)) mm1-refine-value))))))))))))))
		# `br 0` to a block label: the label's values are the top `lN` operands
		(theorem F rgo_br0B
			((G wff) (M B D N class) (w s set)
				(Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K R Cq Btq Gq Zq Tq Oq Hq Qq F Kk class)
				(hA #"G -> rgo_actC M B D N w Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K")
				(hc #"G -> C = ws_cons (ws_inst ws_tBr mz) R") (hcp #"G -> Cp = ms Cq")
				(hG #"G -> Gl = seq_cons Tq Gq")
				(hlc2
					#"G -> fg_lctx M D Fn (fg_tb Fn Fp) (pAdd Cb D) w Cb (pAdd Fp (ws_len (fg_lt Fn))) (ws_snd Ls) Gq Zq Cq Btq")
				(hlok #"G -> fg_lok M D Fn (fg_tb Fn Fp) (pAdd Cb D) w Gq Zq Cq Btq (ws_fst Ls) Tq Z Oq Hq Qq")
				(hf #"G -> ws_nth Gl mz F") (hA2 #"G -> A = ws_app F Kk") (hk #"G -> ws_tys Kk")
				(hkd #"G -> ws_lKind (ws_fst Ls) = mz /\ Tq = Z"))
			#"G -> fer_c (fe_tmpl M C) (ir_pair Sp (ir_pair Fp (ir_pair Cp (ir_pair U (ir_l1 w))))) w s -> rg_all word_V (fe_prog M) N B s"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind
								(mm1-formula #"G -> (ws_le Sp B /\ paLT Sp N) /\ ((pNat Cp /\ pNat Bt /\ ws_le Cb Cp) /\ paLT Cp N)")
								(lambda (%v147) (mm1-have 'st %v147 '(rgo_actStd hA)))) mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (tac-bind (mm1-formula #"G -> ws_cons (ws_inst ws_tBr mz) R e. fe_sub M") (lambda (%v148) (mm1-have 'sub %v148 (list 'mpbid '(Lsyl ir_elCong hc) (rgoP 14))))) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_isSet ws_tBr /\ ws_isSet mz /\ ws_isSet R /\ R e. fe_sub M") (lambda (%v149) (mm1-have 'sr %v149 '(Lsyl fg_subRest sub)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fe_tmpl M C = fe_tBr0") (lambda (%v150) (mm1-have 'te %v150 (list 'mEqTrd '(Lsyl fgr_tmplEq hc) (list 'Lsyl 'fg_tmplBr0 rgoSR))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat Cq") (lambda (%v151) (mm1-have 'nq %v151 rgoNq))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> Cp = ms Cq /\ pNat Cq") (lambda (%v152) (mm1-have 'pT %v152 '(iand hcp nq)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fg_isSeq Gl") (lambda (%v153) (mm1-have 'sG %v153 (list 'Lsyl (irt-pj 8 5) (list 'Lsyl 'anr (rgApp 'fgc_num (rgoP 1) (rgoP 7) (rgoP 6) (rgoP 9))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_isSet Tq") (lambda (%v154) (mm1-have 'tS %v154 (list 'Lsyl 'fg_tysSet (rgoL 2))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> F = Tq") (lambda (%v155) (mm1-have 'fT %v155 (list 'mEqTrd '(opsSym (sylc fg_nthAt sG hf)) (list 'mEqTrd '(sylc ws_atEq hG (La1i mEqId)) (list 'sylc 'fg_nthAt (list 'sylc 'fgl_isSeqCons 'tS (rgoL 1)) (list 'sylc 'fg_nthCons0 'tS (rgoL 1)))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> F = Z") (lambda (%v156) (mm1-have 'fZ %v156 '(mEqTrd fT (Lsyl anr hkd))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat (ws_len Kk)") (lambda (%v157) (mm1-have 'nK %v157 '(La1i fgl_nLenNat)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat Bt") (lambda (%v158) (mm1-have 'nbt %v158 rgoNbt))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat (pAdd Bt (ws_len Kk))") (lambda (%v159) (mm1-have 'nS %v159 '(sylc pAddNat nbt nK)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_lN (ws_fst Ls) = ws_len Z") (lambda (%v160) (mm1-have 'l5 %v160 (rgoL 5)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat (ws_lN (ws_fst Ls))") (lambda (%v161) (mm1-have 'nV %v161 '(mpbird (Lsyl bNatCong l5) (La1i fgl_nLenNat))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_len K = ws_len A") (lambda (%v162) (mm1-have 'kA %v162 (list 'Lsyl 'fg_stkLen (list 'Lsyl 'anl (rgoP 12)))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_tys F") (lambda (%v163) (mm1-have 'fty %v163 (list 'mpbird '(Lsyl fgc_tysC fZ) (rgoL 3))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_len A = pAdd (ws_len Z) (ws_len Kk)") (lambda (%v164) (mm1-have 'aL %v164 '(mEqTrd (Lsyl ws_lenEq hA2) (mEqTrd (sylc fg_lenApp (Lsyl fg_tysIsSeq fty) (Lsyl fg_tysIsSeq hk)) (Lsyl fgc_addL (Lsyl ws_lenEq fZ))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pAdd (pAdd Bt (ws_len Kk)) (ws_lN (ws_fst Ls)) = Sp") (lambda (%v165) (mm1-have 'eq %v165 `(mEqTrd (Taddeq2d l5) (mEqTrd (Daddass nbt nK (La1i fgl_nLenNat)) (mEqTrd (Taddeq2d (mEqTrd (Daddcom nK (La1i fgl_nLenNat)) (opsSym (mEqTrd kA aL)))) (opsSym ,(rgoP 13)))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_w64 Sp") (lambda (%v166) (mm1-have 'wS %v166 rgoWsp))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_le (pAdd Bt (ws_len Kk)) Sp") (lambda (%v167) (mm1-have 'leS %v167 '(mpbid (sylc ws_leCong (La1i mEqId) eq) (fgl_leAdd nS nV))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_le (ws_lN (ws_fst Ls)) Sp") (lambda (%v168) (mm1-have 'leV %v168 '(mpbid (sylc ws_leCong (La1i mEqId) (mEqTrd (Daddcom nV nS) eq)) (fgl_leAdd nV nS))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fe_cl w fe_hK Cq cz") (lambda (%v169) (mm1-have 'kz %v169 (list 'mpbid '(Lsyl rgo_clV (mEqTrd (Lsyl anl hkd) (opsSym (La1i fe_czMz)))) (rgoLr 1))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_lAfter (ws_fst Ls) e. fe_sub M") (lambda (%v170) (mm1-have 'aft %v170 (rgoL 10)))) mm1-refine-value) (lambda (%_) (tac-bind (with-dummies (aux1 aux2) (rgoFin 'rgt_br0B rgoRegs (rgoTW 'pT) (rgoTC 'pT) (rgoTN 'pT) 'kz (rgoLr 2) (rgApp 'fgc_w64Le 'nV 'leV 'wS) 'eq (rgApp 'fgc_w64Le 'nS 'leS 'wS) rgoSpB '(Lsyl fgt_tySet aft) '(Lsyl fg_hasSub aft) (rgoLr 5) (rgoNe 'aft))) mm1-refine-value))))))))))))))))))))))))))))))))))))))))))))))))))))
		# `br 0` to a loop label: re-enter its body
		(theorem F rgo_br0Lp
			((G wff) (M B D N class) (w s set)
				(Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K R Cq Btq Gq Zq Tq Oq Hq Qq class)
				(hA #"G -> rgo_actC M B D N w Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K")
				(hc #"G -> C = ws_cons (ws_inst ws_tBr mz) R") (hcp #"G -> Cp = ms Cq")
				(hlc2
					#"G -> fg_lctx M D Fn (fg_tb Fn Fp) (pAdd Cb D) w Cb (pAdd Fp (ws_len (fg_lt Fn))) (ws_snd Ls) Gq Zq Cq Btq")
				(hlok #"G -> fg_lok M D Fn (fg_tb Fn Fp) (pAdd Cb D) w Gq Zq Cq Btq (ws_fst Ls) Tq Z Oq Hq Qq")
				(hkd #"G -> ws_lKind (ws_fst Ls) = ms mz") (hb #"G -> ws_lBody (ws_fst Ls) e. fe_sub M"))
			#"G -> fer_c (fe_tmpl M C) (ir_pair Sp (ir_pair Fp (ir_pair Cp (ir_pair U (ir_l1 w))))) w s -> rg_all word_V (fe_prog M) N B s"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind
								(mm1-formula #"G -> (ws_le Sp B /\ paLT Sp N) /\ ((pNat Cp /\ pNat Bt /\ ws_le Cb Cp) /\ paLT Cp N)")
								(lambda (%v171) (mm1-have 'st %v171 '(rgo_actStd hA)))) mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (tac-bind (mm1-formula #"G -> ws_cons (ws_inst ws_tBr mz) R e. fe_sub M") (lambda (%v172) (mm1-have 'sub %v172 (list 'mpbid '(Lsyl ir_elCong hc) (rgoP 14))))) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_isSet ws_tBr /\ ws_isSet mz /\ ws_isSet R /\ R e. fe_sub M") (lambda (%v173) (mm1-have 'sr %v173 '(Lsyl fg_subRest sub)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fe_tmpl M C = fe_tBr0") (lambda (%v174) (mm1-have 'te %v174 (list 'mEqTrd '(Lsyl fgr_tmplEq hc) (list 'Lsyl 'fg_tmplBr0 rgoSR))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat Cq") (lambda (%v175) (mm1-have 'nq %v175 rgoNq))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> Cp = ms Cq /\ pNat Cq") (lambda (%v176) (mm1-have 'pT %v176 '(iand hcp nq)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fe_cl w fe_hK Cq c1") (lambda (%v177) (mm1-have 'k1 %v177 (list 'mpbid '(Lsyl rgo_clV (mEqTrd hkd (opsSym (La1i fe_c1Ms)))) (rgoLr 1))))) mm1-refine-value) (lambda (%_) (tac-bind (refine (rgoFin 'rgt_br0L rgoRegs (rgoTW 'pT) (rgoTC 'pT) (rgoTN 'pT) 'k1 '(Lsyl fgt_tySet hb) '(Lsyl fg_hasSub hb) (rgoLr 4) (rgoNe 'hb))) mm1-refine-value))))))))))))))))))
		(theorem F rgo_br0Lb
			((G wff) (M B D N class) (w s set)
				(Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K R Cq Btq Gq Zq Tq Oq Hq Qq F Kk class)
				(hA #"G -> rgo_actC M B D N w Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K")
				(hc #"G -> C = ws_cons (ws_inst ws_tBr mz) R") (hcp #"G -> Cp = ms Cq")
				(hG #"G -> Gl = seq_cons Tq Gq")
				(hlc2
					#"G -> fg_lctx M D Fn (fg_tb Fn Fp) (pAdd Cb D) w Cb (pAdd Fp (ws_len (fg_lt Fn))) (ws_snd Ls) Gq Zq Cq Btq")
				(hlok #"G -> fg_lok M D Fn (fg_tb Fn Fp) (pAdd Cb D) w Gq Zq Cq Btq (ws_fst Ls) Tq Z Oq Hq Qq")
				(hf #"G -> ws_nth Gl mz F") (hA2 #"G -> A = ws_app F Kk") (hk #"G -> ws_tys Kk"))
			#"G -> fer_c (fe_tmpl M C) (ir_pair Sp (ir_pair Fp (ir_pair Cp (ir_pair U (ir_l1 w))))) w s -> rg_all word_V (fe_prog M) N B s"
			(list 'Lmpd (rgoL 6)
				(list 'eord
					'(exp
						(rgo_br0B (anwl hA) (anwl hc) (anwl hcp) (anwl hG) (anwl hlc2) (anwl hlok)
							(anwl hf) (anwl hA2) (anwl hk) anr))
					(list 'exp
						(list 'rgo_br0Lp '(anwl hA) '(anwl hc) '(anwl hcp) '(anwl hlc2) '(anwl hlok)
							(list 'Lsyl (irt-pj 5 1) 'anr) (list 'Lsyl (irt-pj 5 5) 'anr))))))
		# `end` of a label: leave to its continuation
		(theorem F rgo_endLb
			((G wff) (M B D N class) (w s set)
				(Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K Cq Btq Gq Zq Tq Oq Hq Qq class)
				(hA #"G -> rgo_actC M B D N w Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K") (hc #"G -> C = mz")
				(hcp #"G -> Cp = ms Cq")
				(hlc2
					#"G -> fg_lctx M D Fn (fg_tb Fn Fp) (pAdd Cb D) w Cb (pAdd Fp (ws_len (fg_lt Fn))) (ws_snd Ls) Gq Zq Cq Btq")
				(hlok #"G -> fg_lok M D Fn (fg_tb Fn Fp) (pAdd Cb D) w Gq Zq Cq Btq (ws_fst Ls) Tq Z Oq Hq Qq"))
			#"G -> fer_c (fe_tmpl M C) (ir_pair Sp (ir_pair Fp (ir_pair Cp (ir_pair U (ir_l1 w))))) w s -> rg_all word_V (fe_prog M) N B s"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind
								(mm1-formula #"G -> (ws_le Sp B /\ paLT Sp N) /\ ((pNat Cp /\ pNat Bt /\ ws_le Cb Cp) /\ paLT Cp N)")
								(lambda (%v178) (mm1-have 'st %v178 '(rgo_actStd hA)))) mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (tac-bind (mm1-formula #"G -> fe_tmpl M C = fe_tEnd") (lambda (%v179) (mm1-have 'te %v179 '(mEqTrd (Lsyl fgr_tmplEq hc) (La1i fg_tmplEnd))))) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat Cq") (lambda (%v180) (mm1-have 'nq %v180 rgoNq))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> Cp = ms Cq /\ pNat Cq") (lambda (%v181) (mm1-have 'pT %v181 '(iand hcp nq)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_w64 (ws_lKind (ws_fst Ls)) /\ ~ ws_lKind (ws_fst Ls) = c2") (lambda (%v182) (mm1-have 'kO %v182 (list 'Lsyl 'fgc_kindOk (list 'Lmpd (rgoL 6) (list 'orimd '(La1i anl) (list 'La1i (irt-pj 5 1)))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_lAfter (ws_fst Ls) e. fe_sub M") (lambda (%v183) (mm1-have 'aft %v183 (rgoL 10)))) mm1-refine-value) (lambda (%_) (tac-bind (refine (rgoFin 'rgt_endB rgoRegs (rgoNz 'pT) (rgoTW 'pT) (rgoTC 'pT) (rgoTN 'pT) (rgoLr 1) '(Lsyl anl kO) '(Lsyl anr kO) '(Lsyl fgt_tySet aft) '(Lsyl fg_hasSub aft) (rgoLr 5) (rgoNe 'aft))) mm1-refine-value))))))))))))))))
		# Context `((G /\ ~ Ls = mz) /\ pop) /\ X`: projections of the label pop
		(define (rgoPop i) (list 'Lsyl (irt-pj 6 i) 'anlr))
		(theorem F rgo_iBr0
			((G wff) (M B D N class) (w s set) (Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K R class)
				(hA #"G -> rgo_actC M B D N w Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K")
				(hc #"G -> C = ws_cons (ws_inst ws_tBr mz) R"))
			#"G -> fer_c (fe_tmpl M C) (ir_pair Sp (ir_pair Fp (ir_pair Cp (ir_pair U (ir_l1 w))))) w s -> rg_all word_V (fe_prog M) N B s"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind
								(mm1-formula #"G -> fg_ct (ws_funcs M) (fg_lt Fn) (ws_results Fn) D Gl (ws_cons (ws_inst ws_tBr mz) R) A Z P")
								(lambda (%v184) (mm1-have 'ct %v184 (list 'mpbid '(Lsyl fgd_ctC hc) (rgoP 10)))))
							mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (tac-bind (mm1-formula #"G -> fg_lctx M D Fn (fg_tb Fn Fp) (pAdd Cb D) w Cb (pAdd Fp (ws_len (fg_lt Fn))) Ls Gl Z Cp Bt") (lambda (%v185) (mm1-have 'lc %v185 (rgoP 9)))) mm1-refine-value)
								(lambda (%_) (tac-bind (refine (list 'casesda '(rgo_br0F (anwl hA) (anwl hc) anr) (list 'Lmpd '(sylc fg_lctxPop (anwl lc) anr) (rgEexs '(g1 z1 cp1 bt1 t1 o1 h1 q1) (list 'exp (list 'Lmpd '(Lsyl fg_ctBr (Lsyl ct anll)) (rgEexs '(f1 k1) (list 'exp (list 'rgo_br0Lb '(Lsyl hA an3l) '(Lsyl hc an3l) (rgoPop 3) (rgoPop 2) (rgoPop 5) (rgoPop 6) (list 'Lsyl (irt-pj 3 1) 'anr) (list 'Lsyl (irt-pj 3 2) 'anr) (list 'Lsyl (irt-pj 3 3) 'anr)))))))))) mm1-refine-value))))))))
		(theorem F rgo_iEnd
			((G wff) (M B D N class) (w s set) (Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K class)
				(hA #"G -> rgo_actC M B D N w Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K") (hc #"G -> C = mz"))
			#"G -> fer_c (fe_tmpl M C) (ir_pair Sp (ir_pair Fp (ir_pair Cp (ir_pair U (ir_l1 w))))) w s -> rg_all word_V (fe_prog M) N B s"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind
								(mm1-formula #"G -> fg_lctx M D Fn (fg_tb Fn Fp) (pAdd Cb D) w Cb (pAdd Fp (ws_len (fg_lt Fn))) Ls Gl Z Cp Bt")
								(lambda (%v186) (mm1-have 'lc %v186 (rgoP 9)))) mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(refine (list 'casesda '(rgo_endF (anwl hA) (anwl hc) anr) (list 'Lmpd '(sylc fg_lctxPop (anwl lc) anr) (rgEexs '(g1 z1 cp1 bt1 t1 o1 h1 q1) (list 'exp (list 'rgo_endLb '(Lsyl hA anll) '(Lsyl hc anll) `(Lsyl ,(irt-pj 6 3) anr) `(Lsyl ,(irt-pj 6 5) anr) `(Lsyl ,(irt-pj 6 6) anr)))))))
								mm1-refine-value))))))
		# `load` / `store`: one or two pops, the heap access applies no table index
		(define (rgoAt x al)
			(cond ((symbol? x) (let ((v (assq x al))) (if v (cdr v) x)))
				((pair? x) (cons (rgoAt (car x) al) (rgoAt (cdr x) al)))
				(else x)))
		(define rgoMz '(La1i (ws_natSet pZeroNat)))
		(define rgoHzS '(Lsyl ws_natSet (Lsyl anl (La1i fe_hzW))))
		(define (rgoMemLp lenP n ctOf)
			(list 'Lmpd (list 'Lsyl 'anr (list 'Lsyl ctOf (list 'mpbid '(Lsyl fgd_ctC hc) (rgoP 10))))
				(list '!! 'sem_eexd 'bk
					(list 'exp
						(mm1-apply-variadic rgApp lenP
							(append (list (list 'Lsyl 'anl (list 'anwl (rgoP 12))) '(Lsyl anll anr))
								(if (= n 1) (list rgoMz) (list rgoMz rgoMz))
								(list '(Lsyl fg_tysIsSeq (Lsyl anlr anr)))))))))
		(theorem F rgo_lpLoad
			((G wff) (M B D N class) (w set) (Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K I R class)
				(hA #"G -> rgo_actC M B D N w Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K")
				(hc #"G -> C = ws_cons (ws_inst ws_tLoad I) R"))
			#"G -> ws_len K = ms (ws_pred (ws_len K)) /\ pNat (ws_pred (ws_len K))"
			(with-dummies (aux1 aux2 aux3) (rgoMemLp 'rgo_lenP1 1 'fg_ctLoad)))
		(theorem F rgo_lpStore
			((G wff) (M B D N class) (w set) (Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K I R class)
				(hA #"G -> rgo_actC M B D N w Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K")
				(hc #"G -> C = ws_cons (ws_inst ws_tStore I) R"))
			#"G -> ws_len K = ms (ms (ws_pred (ws_pred (ws_len K)))) /\ pNat (ws_pred (ws_pred (ws_len K)))"
			(with-dummies (aux1 aux2 aux3) (rgoMemLp 'rgo_lenP2 2 'fg_ctStore)))
		(define (rgoMem tag lpThm n tmpl)
			(let* ((ST '(rgo_actStd hA)) (SUB (list 'mpbid '(Lsyl ir_elCong hc) (rgoP 14)))
					(SR (list 'Lsyl 'fg_subRest SUB))
					(P (rgoAt (list tag rgoNbt '(Lsyl anr lp) (rgoSpE 'lp) rgoWsp rgoSpN)
						(list (cons 'st ST) (cons 'lp (list lpThm 'hA 'hc)))))
					(TE (rgoAt (list 'mEqTrd '(Lsyl fgr_tmplEq hc) (list 'sylc tmpl rgoSI rgoSR)) (list (cons 'sr SR))))
					(al (list (cons 'sr SR) (cons 'te TE) (cons 'p P))))
				(rgoAt
					(if (= n 1)
						(rgoFin 'rgt_load rgoSR rgoRegs '(Lsyl anll p) '(Lsyl anlr p) '(Lsyl anr p) '(La1i fev_litS) rgoHzS
							(rgoNe rgoRS))
						(rgoFin 'rgt_store rgoSR rgoRegs '(Lsyl anll (Lsyl anl p)) '(Lsyl anlr (Lsyl anl p))
							'(Lsyl anll (Lsyl anr p)) '(Lsyl anlr (Lsyl anr p)) '(Lsyl anr (Lsyl anl p)) '(Lsyl anr (Lsyl anr p))
							'(La1i fev_litS) rgoHzS (rgoNe rgoRS)))
					al)))
		(theorem F rgo_iLoad
			((G wff) (M B D N class) (w s set) (Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K I R class)
				(hA #"G -> rgo_actC M B D N w Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K")
				(hc #"G -> C = ws_cons (ws_inst ws_tLoad I) R"))
			#"G -> fer_c (fe_tmpl M C) (ir_pair Sp (ir_pair Fp (ir_pair Cp (ir_pair U (ir_l1 w))))) w s -> rg_all word_V (fe_prog M) N B s"
			(rgoMem 'rgo_pop1 'rgo_lpLoad 1 'fg_tmplLoad))
		(theorem F rgo_iStore
			((G wff) (M B D N class) (w s set) (Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K I R class)
				(hA #"G -> rgo_actC M B D N w Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K")
				(hc #"G -> C = ws_cons (ws_inst ws_tStore I) R"))
			#"G -> fer_c (fe_tmpl M C) (ir_pair Sp (ir_pair Fp (ir_pair Cp (ir_pair U (ir_l1 w))))) w s -> rg_all word_V (fe_prog M) N B s"
			(rgoMem 'rgo_pop2 'rgo_lpStore 2 'fg_tmplStore))
		# `call` of `F`: the budget check denies (a trap) or admits with the callee's locals below `B`
		(define (rgoCF i) (list 'Lsyl (irt-pj 14 i) 'CF))
		# `rgoFin` under a case split `G /\ p`
		(define rgoFinC
			(mm1-fix-variadic
				(lambda (rgoFinC %args)
					(let* ((th (list-ref %args 0)) (args (list-tail %args 1)))
						(list 'exp
							(list 'Lmpd '(mpbid (Lsyl rgo_fercC (Lsyl te anll)) anr)
								(mm1-apply-variadic rgApp th (map (lambda (x) (list 'Lsyl x 'anl)) args))))))))
		# The call template of callee `F` whose locals end at most at the callee's used top `U + cost`
		(theorem F rgo_callT
			((G wff) (M B D N class) (w s set) (Sp Fp Cp U C I R F class) (hy #"G -> fg_hyp M B D")
				(hB #"G -> paLT B N") (hr #"G -> fe_regs Sp Fp Cp U")
				(hw #"G -> fe_world word_V (fe_prog M) B w") (hcN #"G -> paLT Cp N")
				(hc #"G -> C = ws_cons (ws_inst ws_tCall I) R")
				(sub #"G -> ws_cons (ws_inst ws_tCall I) R e. fe_sub M")
				(nf #"G -> fg_fnOf M F /\ fe_fn M I = F") (uB #"G -> ws_le U B")
				(a3 #"G -> ws_le (pAdd Sp (ws_len (ws_locals F))) (pAdd U (ws_cost F))"))
			#"G -> fer_c (fe_tmpl M C) (ir_pair Sp (ir_pair Fp (ir_pair Cp (ir_pair U (ir_l1 w))))) w s -> rg_all word_V (fe_prog M) N B s"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind
								(mm1-formula #"G -> ws_isSet ws_tCall /\ ws_isSet I /\ ws_isSet R /\ R e. fe_sub M")
								(lambda (%v189) (mm1-have 'sr %v189 '(Lsyl fg_subRest sub)))) mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (tac-bind (mm1-formula #"G -> pNat U") (lambda (%v190) (mm1-have 'nU %v190 (list 'Lsyl 'anl (list 'Lsyl (irt-pj 4 4) 'hr))))) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (mm1-have 'CF '(fgk_callee hy (Lsyl anl nf) (Lsyl anr nf) sub nU uB)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ~ F = mz /\ ws_sig (ws_params F) /\ ws_sig (ws_results F) /\ ws_tys (ws_locals F) /\ pNat (ws_peak F)") (lambda (%v191) (mm1-have 'vf %v191 (list 'sylc 'fg_validFn (list 'Lsyl (irt-pj 5 1) 'hy) '(Lsyl anl nf))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fe_tmpl M C = fe_tCall (fe_set (ws_len (ws_params F))) (fe_set (ws_len (ws_locals F))) (fe_set (ws_len (ws_results F))) (fe_set (ws_cost F)) (fe_set (ws_body F)) R") (lambda (%v192) (mm1-have 'te %v192 (list 'mEqTrd '(Lsyl fgr_tmplEq hc) (rgApp 'fg_tmplCall rgoSI rgoSR '(Lsyl anr nf) (list 'Lsyl (irt-pj 5 1) 'vf)))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fe_cl w fe_hBT cz B /\ ws_w64 B") (lambda (%v193) (mm1-have 'bud %v193 '(Lsyl fe_budgetRead hw)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_w64 (fe_set (ws_cost F))") (lambda (%v194) (mm1-have 'wC %v194 (list 'mpbird (list 'Lsyl 'fgc_w64Cong (rgoCF 6)) (rgoCF 11))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_w64 (pAdd U (fe_set (ws_cost F)))") (lambda (%v195) (mm1-have 'wU1 %v195 (list 'mpbird (list 'Lsyl 'fgc_w64Cong (list 'Taddeq2d (rgoCF 6))) (rgoCF 12))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_w64 (fe_set (ws_len (ws_locals F)))") (lambda (%v196) (mm1-have 'wNl %v196 (list 'mpbird (list 'Lsyl 'fgc_w64Cong (rgoCF 4)) (rgoCF 9))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat B") (lambda (%v197) (mm1-have 'nB %v197 (list 'Lsyl 'fgl_nRoomB (list 'Lsyl (irt-pj 5 4) 'hy))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> paLT cz N") (lambda (%v198) (mm1-have 'cN %v198 '(mpbird (La1i (ax_mp fe_czMz fgc_ltCongL)) (fgl_nLeLt (La1i pZeroNat) nB (fgc_le0 nB) hB))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_body F e. fe_sub M") (lambda (%v199) (mm1-have 'bs %v199 (rgoCF 13)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ~ fe_set (ws_body F) = fe_aRet") (lambda (%v200) (mm1-have 'nBd %v200 (list 'mtd '(Lmpd bs (Lsyl rgo_neRet hy)) (list 'exp (list 'mEqTrd (list 'opsSym (list 'anwl (rgoCF 7))) 'anr)))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat (ws_cost F)") (lambda (%v201) (mm1-have 'nCo %v201 '(La1i fgl_nCostNat)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat (ws_len (ws_locals F))") (lambda (%v202) (mm1-have 'nNl %v202 '(La1i fgl_nLenNat)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat Sp") (lambda (%v203) (mm1-have 'nS %v203 '(Lsyl anl (Lsyl an3l hr))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat (pAdd Sp (ws_len (ws_locals F)))") (lambda (%v204) (mm1-have 'nSL %v204 '(sylc pAddNat nS nNl)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat (pAdd U (ws_cost F))") (lambda (%v205) (mm1-have 'nU1 %v205 '(sylc pAddNat nU nCo)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pAdd U (fe_set (ws_cost F)) = pAdd U (ws_cost F)") (lambda (%v206) (mm1-have 'eU1 %v206 (list 'Taddeq2d (rgoCF 6))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ~ paLT B (pAdd U (fe_set (ws_cost F))) -> ws_le (pAdd Sp (fe_set (ws_len (ws_locals F)))) B") (lambda (%v207) (mm1-have 'adm %v207 (list 'exp (list 'mpbird (list 'sylc 'ws_leCong (list 'anwl (list 'Taddeq2d (rgoCF 4))) '(La1i mEqId)) '(fgl_leTr (anwl nSL) (anwl nU1) (anwl a3) (mpbird (anwl (fgk_leNlt nU1 nB)) (mtd anr (exp (mpbird (Lsyl fgc_ltCongR (anwl (anwl eU1))) anr)))))))))) mm1-refine-value) (lambda (%_) (tac-bind (refine (list 'casesda (rgoFinC 'rgt_callD '(La1i fev_setS) '(La1i fev_setS) '(La1i fev_setS) '(anwl wC) '(La1i fev_setS) (list 'anwl rgoSR) '(anwl hr) '(anwl (Lsyl anl bud)) '(anwl (Lsyl anr bud)) '(La1i mEqId) '(anwl wU1) 'anr '(anwl cN)) (rgoFinC 'rgt_callA '(La1i fev_setS) '(anwl wNl) '(La1i fev_setS) '(anwl wC) '(La1i fev_setS) (list 'anwl rgoSR) '(anwl hr) '(anwl (Lsyl anl bud)) '(anwl (Lsyl anr bud)) '(La1i mEqId) '(anwl wU1) 'anr '(anwl cN) '(anwl hcN) '(Lmpd anr (anwl adm)) '(anwl nBd)))) mm1-refine-value))))))))))))))))))))))))))))))))))))))))))))
		# In an activation: the operands end below the caller's used top, which is the callee's frame base
		(theorem F rgo_iCallF
			((G wff) (M B D N class) (w s set) (Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K I R F class)
				(hA #"G -> rgo_actC M B D N w Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K")
				(hc #"G -> C = ws_cons (ws_inst ws_tCall I) R") (hnth #"G -> ws_nth (ws_funcs M) I F"))
			#"G -> fer_c (fe_tmpl M C) (ir_pair Sp (ir_pair Fp (ir_pair Cp (ir_pair U (ir_l1 w))))) w s -> rg_all word_V (fe_prog M) N B s"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind
								(mm1-formula #"G -> (ws_le Sp B /\ paLT Sp N) /\ ((pNat Cp /\ pNat Bt /\ ws_le Cb Cp) /\ paLT Cp N)")
								(lambda (%v208) (mm1-have 'st %v208 '(rgo_actStd hA)))) mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (tac-bind (mm1-formula #"G -> ws_cons (ws_inst ws_tCall I) R e. fe_sub M") (lambda (%v209) (mm1-have 'sub %v209 (list 'mpbid '(Lsyl ir_elCong hc) (rgoP 14))))) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fg_fnOf M F /\ fe_fn M I = F") (lambda (%v210) (mm1-have 'nf %v210 (list 'sylc 'fg_nthFn (list 'Lsyl (irt-pj 5 1) (rgoP 1)) 'hnth)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fg_fnOf M Fn /\ ws_le (pAdd Fp (ws_cost Fn)) U /\ ws_le U B") (lambda (%v211) (mm1-have 'fr %v211 (list 'fgd_frame (rgoP 7) (rgoP 6))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat U") (lambda (%v212) (mm1-have 'nU %v212 (list 'Lsyl 'anl (list 'Lsyl (irt-pj 4 4) rgoRegs))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ~ F = mz /\ ws_sig (ws_params F) /\ ws_sig (ws_results F) /\ ws_tys (ws_locals F) /\ pNat (ws_peak F)") (lambda (%v213) (mm1-have 'vf %v213 (list 'sylc 'fg_validFn (list 'Lsyl (irt-pj 5 1) (rgoP 1)) '(Lsyl anl nf))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_le Sp U") (lambda (%v214) (mm1-have 'spU %v214 (list 'rgo_actSpU (rgoP 1) (rgoP 6) (rgoP 7) (rgoP 10) (rgoP 11) (rgoP 12) (rgoP 13) rgoNbt)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat (ws_peak F)") (lambda (%v215) (mm1-have 'npk %v215 (list 'Lsyl (irt-pj 5 5) 'vf)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat (ws_len (ws_params F))") (lambda (%v216) (mm1-have 'nNp %v216 '(La1i fgl_nLenNat)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat (ws_len (ws_locals F))") (lambda (%v217) (mm1-have 'nNl %v217 '(La1i fgl_nLenNat)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat (pAdd (ws_len (ws_params F)) (ws_len (ws_locals F)))") (lambda (%v218) (mm1-have 'nPL %v218 '(sylc pAddNat nNp nNl)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat (pAdd (pAdd (ws_len (ws_params F)) (ws_len (ws_locals F))) (ws_peak F))") (lambda (%v219) (mm1-have 'nX %v219 '(sylc pAddNat nPL npk)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_le (pAdd (pAdd (ws_len (ws_params F)) (ws_len (ws_locals F))) (ws_peak F)) (ws_cost F)") (lambda (%v220) (mm1-have 'lX %v220 '(fgl_leAdd nX (La1i fgl_nTwoNat))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat (ws_cost F)") (lambda (%v221) (mm1-have 'nCo %v221 '(La1i fgl_nCostNat)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_le (ws_len (ws_locals F)) (ws_cost F)") (lambda (%v222) (mm1-have 'lL %v222 '(fgl_leTr nNl nPL (fgl_nLeAddL nNp nNl) (fgl_leTr nPL nX (fgl_leAdd nPL npk) lX))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat Sp") (lambda (%v223) (mm1-have 'nS %v223 (list 'Lsyl 'anl rgoWsp)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat (pAdd Sp (ws_len (ws_locals F)))") (lambda (%v224) (mm1-have 'nSL %v224 '(sylc pAddNat nS nNl)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat (pAdd U (ws_len (ws_locals F)))") (lambda (%v225) (mm1-have 'nUL %v225 '(sylc pAddNat nU nNl)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_le (pAdd Sp (ws_len (ws_locals F))) (pAdd U (ws_len (ws_locals F)))") (lambda (%v226) (mm1-have 'a1 %v226 '(fgl_nLeAddR nS nU nNl spU)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_le (pAdd U (ws_len (ws_locals F))) (pAdd U (ws_cost F))") (lambda (%v227) (mm1-have 'a2 %v227 '(mpbid (sylc ws_leCong (Daddcom nNl nU) (Daddcom nCo nU)) (fgl_nLeAddR nNl nCo nU lL))))) mm1-refine-value) (lambda (%_) (tac-bind (refine (list 'rgo_callT (rgoP 1) (rgoP 2) rgoRegs (rgoP 5) rgoCpN 'hc 'sub 'nf '(Lsyl anr fr) '(fgl_leTr nSL nUL a1 a2))) mm1-refine-value))))))))))))))))))))))))))))))))))))))))))))
		(theorem F rgo_iCall
			((G wff) (M B D N class) (w s set) (Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K I R class)
				(hA #"G -> rgo_actC M B D N w Sp Fp Cp U Fs Fn Cb V Ls Gl Z Bt C A P K")
				(hc #"G -> C = ws_cons (ws_inst ws_tCall I) R"))
			#"G -> fer_c (fe_tmpl M C) (ir_pair Sp (ir_pair Fp (ir_pair Cp (ir_pair U (ir_l1 w))))) w s -> rg_all word_V (fe_prog M) N B s"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind
								(mm1-formula #"G -> fg_ct (ws_funcs M) (fg_lt Fn) (ws_results Fn) D Gl (ws_cons (ws_inst ws_tCall I) R) A Z P")
								(lambda (%v228) (mm1-have 'ct %v228 (list 'mpbid '(Lsyl fgd_ctC hc) (rgoP 10)))))
							mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(refine (list 'Lmpd '(Lsyl (!! fg_ctCall _ _ aux1) ct) (rgEexs '(f1 k1) (list 'exp (list 'rgo_iCallF '(anwl hA) '(anwl hc) (list 'Lsyl (irt-pj 4 1) 'anr))))))
								mm1-refine-value))))))))
