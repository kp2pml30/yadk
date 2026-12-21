# Transpiled once from R3.1.3/stage/R3.1.2/fg/sCallH.mm1 at 53d8059; this is the source
(define-library (frontend wasm module sCallH)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (frontend wasm module sCallG) F) frontend/wasm/module/sCallG:)
		(rename (only (frontend wasm tactic rules) call-cw) (call-cw ws-cw))
		(only (model yair sumDen) nth)
		(only (frontend wasm module sCallB) fgk-cw-chain)
		(only (model yair irData) ir_numNe)
		(only (model yair irTyping) irt-app irt-expn irt-iands irt-iexs irt-pj))
	(export F fgk-tabn fgk-agrU fgk-agrT fgk-snd fgk-fst)
	(begin
		(define F (unit "frontend/wasm/module/sCallH"))
		(import-unit F frontend/wasm/module/sCallG:F)
		# The caller's layout below the new frame survives the frame record writes and the zero fill
		(define (fgk-tabn k) (nth (- k 1) '(1 2 3 4 5 6)))
		(define (fgk-agrU k)
			(irt-app 'fg_agrUp (irt-pj 15 k) (irt-pj 15 8) (irt-pj 15 11) (irt-pj 15 12) (irt-pj 15 13)
				(irt-pj 15 14) (list 'La1i (list 'ax_mp (ir_numNe (fgk-tabn k) 0) 'absurd))
				(list 'a1d (list 'Lsyl 'orr (list 'Lsyl 'anr (irt-pj 15 15))))))
		(define (fgk-agrT k acc) (if (> k 6) acc (fgk-agrT (+ k 1) (irt-app 'fg_agrTrans acc (fgk-agrU k)))))
		(theorem F fgk_agr6 ((w d1 d2 d3 d4 d5 d6 e set) (J X1 X2 X3 X4 X5 X6 P N Lo Hi Clo Chi class))
			#"fe_up w fe_hK J X1 d1 -> fe_up d1 fe_hN J X2 d2 -> fe_up d2 fe_hB J X3 d3 -> fe_up d3 fe_hF J X4 d4 -> fe_up d4 fe_hU J X5 d5 -> fe_up d5 fe_hC1 J X6 d6 -> fg_same d6 e P N -> pNat J -> pNat P -> pNat N -> pNat Lo -> pNat Hi -> pNat Clo -> pNat Chi -> ws_le Hi P /\ ws_le Chi J -> fg_agr w e Lo Hi Clo Chi"
			(irt-expn 15
				(irt-app 'fg_agrTrans (fgk-agrT 2 (fgk-agrU 1))
					(irt-app 'fg_agrSame (irt-pj 15 7) (irt-pj 15 9) (irt-pj 15 10) (irt-pj 15 11)
						(irt-pj 15 12) (list 'Lsyl 'orl (list 'Lsyl 'anl (irt-pj 15 15)))))))
		# Components of a caller frame
		(define (fgk-snd k) (if (= k 1) 'ws_sndPr (list 'mEqTr (list 'ws_sndEq (fgk-snd (- k 1))) 'ws_sndPr)))
		(define (fgk-fst k) (if (= k 0) 'ws_fstPr (list 'mEqTr (list 'ws_fstEq (fgk-snd k)) 'ws_fstPr)))
		(theorem F fgk_frP ((A1 A2 A3 A4 A5 A6 class))
			#"ws_fN (ws_frame A1 A2 A3 A4 A5 A6) = A1 /\ ws_fResume (ws_frame A1 A2 A3 A4 A5 A6) = A2 /\ ws_fOuter (ws_frame A1 A2 A3 A4 A5 A6) = A3 /\ ws_fVars (ws_frame A1 A2 A3 A4 A5 A6) = A4 /\ ws_fLabels (ws_frame A1 A2 A3 A4 A5 A6) = A5 /\ ws_fUsed (ws_frame A1 A2 A3 A4 A5 A6) = A6"
			(list 'iani
				(list 'iani
					(list 'iani (list 'iani (list 'iani (fgk-fst 0) (fgk-fst 1)) (fgk-fst 2)) (fgk-fst 3))
					(fgk-fst 4)) (fgk-snd 5)))
		(theorem F fgk_locsV ((w set) (L V V2 Fp class)) #"V = V2 -> (fg_locs w L V Fp <-> fg_locs w L V2 Fp)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) (ws-cw '(fg_locs w L V Fp) 'V))))
		(theorem F fgk_derC ((F L R D G C A Z P C2 class))
			#"C = C2 -> (fg_der F L R D (ws_jdg G C A Z P) <-> fg_der F L R D (ws_jdg G C2 A Z P))"
			(irt-app 'fgl_fDerCong '(La1i mEqId) '(La1i mEqId)
				(irt-app 'ws_jdgEq '(La1i mEqId) 'Lid '(La1i mEqId) '(La1i mEqId) '(La1i mEqId))))
		(theorem F fgk_frecNC ((w set) (J N Bs Fp U C N2 C2 class))
			#"N = N2 -> C = C2 -> (fg_frec w J N Bs Fp U C <-> fg_frec w J N2 Bs Fp U C2)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
					(tac-bind (fgk-cw-chain '(fg_frec w J N Bs Fp U C) '(N C) '(N2 C2) 2 1)
						(lambda (%v2) (tac-return (irt-expn 2 %v2)))))))
		# A call from a function activation: the caller is suspended in the pushed frame
		(theorem F fgk_pushA
			((bound fs fn fp cb u g z cp bt j q f ob cp1 d1 d2 d3 d4 d5 d6 e set)
				(G (wff fs fn fp cb u g z cp bt j q f ob cp1)) (M B D class) (w set) (k v ls R SP class)
				(Nl Nr (class f)) (U1 (class u f)) (hy #"G -> fg_hyp M B D")
				(hF #"G -> fg_fctx M B D w fs fn fp cb u") (hfs #"G -> ~ fs = mz")
				(hL #"G -> fg_locs w (fg_lt fn) v fp")
				(hX
					#"G -> fg_lctx M D fn (fg_tb fn fp) (pAdd cb D) w cb (pAdd fp (ws_len (fg_lt fn))) ls g z cp bt")
				(hsj #"G -> fg_seg w j (seq_drop k (ws_len (ws_params f))) bt")
				(hsP #"G -> fg_seg w (ws_params f) (seq_take k (ws_len (ws_params f))) ob")
				(hob #"G -> ob = pAdd bt (ws_len (seq_drop k (ws_len (ws_params f))))")
				(hcp1 #"G -> cp1 = ms cp")
				(hder
					#"G -> fg_der (ws_funcs M) (fg_lt fn) (ws_results fn) D (ws_jdg g R (ws_app (ws_results f) j) z q)")
				(hq #"G -> ws_le (pAdd bt q) (fg_tb fn fp)") (hR #"G -> R e. fe_sub M")
				(hfn #"G -> fg_fnOf M f") (hU1 #"G -> U1 = pAdd u (ws_cost f)") (hUB #"G -> ws_le U1 B")
				(hOBc #"G -> ws_le (pAdd ob (ws_cost f)) U1")
				(hCPc #"G -> ws_le (pAdd cp1 D) (pMul (ms D) U1)") (hNr #"G -> Nr = ws_len (ws_results f)")
				(hsX
					#"G -> ws_isSet (ws_frame (ws_len (ws_results f)) R (seq_drop k (ws_len (ws_params f))) v ls u)")
				(hsU1 #"G -> ws_isSet U1") (nSP #"G -> pNat SP") (nNl #"G -> pNat Nl")
				(hSPob #"G -> ws_le (pAdd ob (ws_len (ws_params f))) SP"))
			#"G -> (fe_up w fe_hK cp c2 d1 /\ fe_up d1 fe_hN cp Nr d2 /\ fe_up d2 fe_hB cp ob d3 /\ fe_up d3 fe_hF cp fp d4 /\ fe_up d4 fe_hU cp u d5 /\ fe_up d5 fe_hC1 cp R d6) /\ (fe_world word_V (fe_prog M) B e /\ fg_same d6 e SP Nl) -> fg_fctx M B D e (ws_cons (ws_frame (ws_len (ws_results f)) R (seq_drop k (ws_len (ws_params f))) v ls u) fs) f ob cp1 U1 /\ fg_seg e (ws_params f) (seq_take k (ws_len (ws_params f))) ob"
			(mm1-proof
				(mm1-focus
					(tac-bind (tac-bind (mm1-have 'ln (irt-app 'fgc_num 'hy 'hF 'hfs 'hX)) mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (mm1-have 'nfp (list 'Lsyl (irt-pj 4 2) 'ln)) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (mm1-have 'ncb (list 'Lsyl (irt-pj 4 3) 'ln)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'ncp (list 'Lsyl (irt-pj 8 1) '(Lsyl anr ln))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'nbt (list 'Lsyl (irt-pj 8 2) '(Lsyl anr ln))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'lcb (list 'Lsyl (irt-pj 8 3) '(Lsyl anr ln))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'lB0 (list 'Lsyl (irt-pj 8 4) '(Lsyl anr ln))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'nB0 '(sylc pAddNat nfp (La1i fgl_nLenNat))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'nob '(mpbird (Lsyl bNatCong hob) (sylc pAddNat nbt (La1i fgl_nLenNat)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'lbo '(mpbird (sylc ws_leCong (La1i mEqId) hob) (fgl_leAdd nbt (La1i fgl_nLenNat)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'lobSP '(fgl_leTr nob (sylc pAddNat nob (La1i fgl_nLenNat)) (fgl_leAdd nob (La1i fgl_nLenNat)) hSPob)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'lbtSP '(fgl_leTr nbt nob lbo lobSP)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'lB0SP '(fgl_leTr nB0 nbt lB0 lbtSP)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'lfpSP '(fgl_leTr nfp nB0 (fgl_leAdd nfp (La1i fgl_nLenNat)) lB0SP)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pAdd fp (ws_len v) = pAdd fp (ws_len (fg_lt fn))") (lambda (%v4) (mm1-have 'eV %v4 '(Taddeq2d (Lsyl anr (Lsyl fg_locsLen hL)))))) mm1-refine-value) (lambda (%_) (letrec ((P (lambda (i) (list 'Lsyl (irt-pj 6 i) '(La1i fgk_frP))))) (letrec ((A (lambda (p) (list 'anwl p)))) (let ((UP (lambda (i) (list 'Lsyl (irt-pj 6 i) '(Lsyl anl anr))))) (let ((SM '(Lsyl anr (Lsyl anr anr)))) (letrec ((AGR (lambda (lo hi clo chi nlo nhi nclo nchi lhi lchi) (irt-app 'fgk_agr6 (UP 1) (UP 2) (UP 3) (UP 4) (UP 5) (UP 6) SM (A 'ncp) (A 'nSP) (A 'nNl) nlo nhi nclo nchi (list 'iand lhi lchi))))) (let ((r '(La1i mEqId))) (let ((fE (irt-app 'fg_fctxAgr (A 'hF) (AGR 'mz 'fp 'mz 'cb '(La1i pZeroNat) (A 'nfp) '(La1i pZeroNat) (A 'ncb) (A 'lfpSP) (A 'lcb))))) (let ((lE (irt-app 'fg_locsAgr (A 'hL) (A 'nfp) (AGR 0 0 'mz 'mz (A 'nfp) (A '(sylc pAddNat nfp (La1i fgl_nLenNat))) '(La1i pZeroNat) '(La1i pZeroNat) (A '(mpbird (sylc ws_leCong eV (La1i mEqId)) lB0SP)) (A '(fgc_le0 ncp)))))) (let ((xE (irt-app 'fg_lctxAgr (A 'hX) (AGR 0 0 0 0 (A 'nB0) (A 'nbt) (A 'ncb) (A 'ncp) (A 'lbtSP) (A '(fgl_leId ncp))) (A 'ncb) (A 'nB0)))) (let ((jE (irt-app 'fg_segAgr (A 'hsj) (A 'nbt) (AGR 0 0 'mz 'mz (A 'nbt) (A '(sylc pAddNat nbt (La1i fgl_nLenNat))) '(La1i pZeroNat) '(La1i pZeroNat) (A '(mpbird (sylc ws_leCong (opsSym hob) (La1i mEqId)) lobSP)) (A '(fgc_le0 ncp)))))) (let ((pE (irt-app 'fg_segAgr (A 'hsP) (A 'nob) (AGR 0 0 'mz 'mz (A 'nob) (A '(sylc pAddNat nob (La1i fgl_nLenNat))) '(La1i pZeroNat) '(La1i pZeroNat) (A '(mpbird (sylc ws_leCong (Taddeq2d (Lsyl anr (Lsyl fg_segLen hsP))) (La1i mEqId)) hSPob)) (A '(fgc_le0 ncp)))))) (let ((frE (list 'mpbird (irt-app 'fgk_frecNC (P 1) (P 2)) (list 'mpbid (irt-app 'fgk_frecNC (A 'hNr) r) (irt-app 'fgk_frecE (UP 1) (UP 2) (UP 3) (UP 4) (UP 5) (UP 6) SM (A 'nSP) (A 'nNl) (A 'ncp)))))) (let ((NR (list 'iand (A 'hfs) (irt-iexs 6 (irt-iands (list 'mpbird (list 'Lsyl 'fgk_locsV (P 4)) lE) (list 'mpbird (irt-app 'fgl_fLctxCong r r r r r (P 5) r r r r) xE) (list 'mpbird (list 'Lsyl 'fgc_segK (P 3)) jE) (list 'mpbird (list 'Lsyl 'fgk_derC (P 2)) (A 'hder)) (A 'hq) (list 'mpbird (list 'Lsyl 'fek_elEq (P 2)) (A 'hR)) (list 'mEqTrd (A 'hob) (list 'Taddeq2d (list 'Lsyl 'ws_lenEq (list 'opsSym (P 3))))) (A 'hcp1) frE))))) (let ((FOK (irt-iands (A 'hfn) (P 1) (P 6) (A 'hU1) (A 'hUB) (A 'hOBc) (A 'hCPc) (list 'Lsyl 'orr NR)))) (tac-bind (refine (list 'exp (list 'iand (irt-app 'fg_fctxPush fE (A 'hsX) (A '(Lsyl fgk_fnSet hfn)) '(La1i ws_setSet) '(La1i ws_setSet) (A 'hsU1) FOK) pE))) mm1-refine-value))))))))))))))))))))))))))))))))))))))))))))))))
		# The call of the root: the first frame is pushed
		(theorem F fgk_pushR
			((bound f d1 d2 d3 d4 d5 d6 e set) (G (wff f)) (M B D class) (w set) (K SP class)
				(Nl Nr U1 Ka (class f)) (hfn #"G -> fg_fnOf M f") (hf0 #"G -> f = fe_fn M mz")
				(hsK #"G -> fg_seg w (ws_params f) Ka mz")
				(hdrop #"G -> seq_drop K (ws_len (ws_params f)) = bytes_empty")
				(hU1 #"G -> U1 = pAdd mz (ws_cost f)") (hUB #"G -> ws_le U1 B")
				(hOBc #"G -> ws_le (pAdd mz (ws_cost f)) U1")
				(hCPc #"G -> ws_le (pAdd (ms mz) D) (pMul (ms D) U1)")
				(hNr #"G -> Nr = ws_len (ws_results f)")
				(hsX
					#"G -> ws_isSet (ws_frame (ws_len (ws_results f)) mz (seq_drop K (ws_len (ws_params f))) bytes_empty mz mz)")
				(hsU1 #"G -> ws_isSet U1") (nSP #"G -> pNat SP") (nNl #"G -> pNat Nl")
				(hSPK #"G -> ws_le (pAdd mz (ws_len Ka)) SP"))
			#"G -> (fe_up w fe_hK mz c2 d1 /\ fe_up d1 fe_hN mz Nr d2 /\ fe_up d2 fe_hB mz mz d3 /\ fe_up d3 fe_hF mz mz d4 /\ fe_up d4 fe_hU mz mz d5 /\ fe_up d5 fe_hC1 mz mz d6) /\ (fe_world word_V (fe_prog M) B e /\ fg_same d6 e SP Nl) -> fg_fctx M B D e (ws_cons (ws_frame (ws_len (ws_results f)) mz (seq_drop K (ws_len (ws_params f))) bytes_empty mz mz) mz) f mz (ms mz) U1 /\ fg_seg e (ws_params f) Ka mz"
			(mm1-proof
				(mm1-focus
					(letrec ((P (lambda (i) (list 'Lsyl (irt-pj 6 i) '(La1i fgk_frP)))))
						(letrec ((A (lambda (p) (list 'anwl p))))
							(let ((UP (lambda (i) (list 'Lsyl (irt-pj 6 i) '(Lsyl anl anr)))))
								(let ((SM '(Lsyl anr (Lsyl anr anr)))) (let ((r '(La1i mEqId))) (let ((z0 '(La1i pZeroNat))) (let ((frE (list 'mpbird (irt-app 'fgk_frecNC (P 1) r) (list 'mpbid (irt-app 'fgk_frecNC (A 'hNr) r) (irt-app 'fgk_frecE (UP 1) (UP 2) (UP 3) (UP 4) (UP 5) (UP 6) SM (A 'nSP) (A 'nNl) z0))))) (let ((RT (irt-iands r (A 'hf0) (P 2) (list 'mEqTrd (P 3) (A 'hdrop)) (P 4) (P 5) r r r frE))) (let ((FOK (irt-iands (A 'hfn) (P 1) (P 6) (A 'hU1) (A 'hUB) (A 'hOBc) (A 'hCPc) (list 'Lsyl 'orl RT)))) (tac-bind (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (list 'exp (list 'iand (irt-app 'fg_fctxPush '(La1i fg_fctxBase) (A 'hsX) (A '(Lsyl fgk_fnSet hfn)) '(La1i (ws_natSet pZeroNat)) '(La1i (ws_natSet (pSuccNat pZeroNat))) (A 'hsU1) FOK) (irt-app 'fg_segAgr (A 'hsK) z0 (irt-app 'fgk_agr6 (UP 1) (UP 2) (UP 3) (UP 4) (UP 5) (UP 6) SM z0 (A 'nSP) (A 'nNl) z0 (A '(sylc pAddNat (La1i pZeroNat) (La1i fgl_nLenNat))) z0 z0 (list 'iand (A 'hSPK) (A '(fgc_le0 (La1i pZeroNat))))))))) mm1-refine-value)))))))))))))))
