# Transpiled once from R3.1.3/fg/sCtlD.mm1 at 53d8059; this is the source
(define-library (frontend wasm module sCtlD)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (frontend wasm module sCtlC) F) frontend/wasm/module/sCtlC:)
		(only (frontend wasm module sCtlA) fgc-HC fgc-cat fgc-in8 fgc-root fgc-wrap)
		(only (frontend wasm module sCtlB) fgc-ne)
		(only (frontend wasm module sCtlC) fgc-bl)
		(only (model yair irTyping) irt-app irt-expn irt-pj))
	(export F fgc-retCase)
	(begin
		(define F (unit "frontend/wasm/module/sCtlD"))
		(import-unit F frontend/wasm/module/sCtlC:F)
		# Append is associative on sequences
		(theorem F fgc_assLo
			((G wff) (A B C class) (i x set) (sA #"G -> fg_isSeq A") (sB #"G -> fg_isSeq B")
				(sC #"G -> fg_isSeq C") (fi #"G -> finiteNat i") (lt #"G -> paLT i (ws_len A)"))
			#"G -> (bytes_at (ws_app (ws_app A B) C) i x <-> bytes_at (ws_app A (ws_app B C)) i x)"
			(mm1-proof
				(mm1-focus
					(tac-bind (tac-bind (mm1-have 'qB '(Lsyl fgl_sSeqLen sB)) mm1-refine-value)
						(lambda (%_)
							(tac-bind (tac-bind (mm1-have 'qC '(Lsyl fgl_sSeqLen sC)) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (mm1-have 'qBC '(Lsyl fgl_sSeqLen (Lsyl fgl_sIsSeqI (sylc seq_catSeq qB qC)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'nA '(Lsyl fgl_isSeqLen sA)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'nB '(Lsyl fgl_isSeqLen sB)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'eAB '(sylc fg_lenApp sA sB)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'lt2 '(fgl_ltLe (Lsyl indNatCv fi) (sylc pAddNat nA nB) lt (fgl_leAdd nA nB))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'lt3 '(mpbid (Lsyl fgc_ltCongR (opsSym eAB)) lt2)) mm1-refine-value) (lambda (%_) (tac-bind (refine '(bitr4d (bitrd (sylc seq_catLeftAt qC (iand fi lt3)) (sylc seq_catLeftAt qB (iand fi lt))) (sylc seq_catLeftAt qBC (iand fi lt)))) mm1-refine-value))))))))))))))))))))
		(theorem F fgc_assMid
			((G wff) (A B C class) (i k x set) (sA #"G -> fg_isSeq A") (sB #"G -> fg_isSeq B")
				(sC #"G -> fg_isSeq C") (fk #"G -> finiteNat k") (e #"G -> pAdd (ws_len A) k = i")
				(lt #"G -> paLT k (ws_len B)"))
			#"G -> (bytes_at (ws_app (ws_app A B) C) i x <-> bytes_at (ws_app A (ws_app B C)) i x)"
			(mm1-proof
				(mm1-focus
					(tac-bind (tac-bind (mm1-have 'qA '(Lsyl fgl_sSeqLen sA)) mm1-refine-value)
						(lambda (%_)
							(tac-bind (tac-bind (mm1-have 'qB '(Lsyl fgl_sSeqLen sB)) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (mm1-have 'qC '(Lsyl fgl_sSeqLen sC)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'qBC '(Lsyl fgl_sSeqLen (Lsyl fgl_sIsSeqI (sylc seq_catSeq qB qC)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'nA '(Lsyl fgl_isSeqLen sA)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'nk '(Lsyl indNatCv fk)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'eAB '(sylc fg_lenApp sA sB)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'fi '(mpbird (Lsyl fer_finEq (opsSym e)) (sylc pAddNat nA nk))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'lt1 '(mpbid (bitrd (Lsyl fgc_ltCongL e) (Lsyl fgc_ltCongR (opsSym eAB))) (fgl_ltAdd nA nk lt))) mm1-refine-value) (lambda (%_) (tac-bind (refine '(bitr4d (bitrd (sylc seq_catLeftAt qC (iand fi lt1)) (Lmpd e (Lmpd fk (sylc seq_catRightAt qA qB)))) (bitrd (Lmpd e (Lmpd fk (sylc seq_catRightAt qA qBC))) (sylc seq_catLeftAt qC (iand fk lt))))) mm1-refine-value))))))))))))))))))))))
		(theorem F fgc_assHi
			((G wff) (A B C class) (i k l x set) (sA #"G -> fg_isSeq A") (sB #"G -> fg_isSeq B")
				(sC #"G -> fg_isSeq C") (fk #"G -> finiteNat k") (e #"G -> pAdd (ws_len A) k = i")
				(fl #"G -> finiteNat l") (e2 #"G -> pAdd (ws_len B) l = k"))
			#"G -> (bytes_at (ws_app (ws_app A B) C) i x <-> bytes_at (ws_app A (ws_app B C)) i x)"
			(mm1-proof
				(mm1-focus
					(tac-bind (tac-bind (mm1-have 'qA '(Lsyl fgl_sSeqLen sA)) mm1-refine-value)
						(lambda (%_)
							(tac-bind (tac-bind (mm1-have 'qB '(Lsyl fgl_sSeqLen sB)) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (mm1-have 'qC '(Lsyl fgl_sSeqLen sC)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'qAB '(Lsyl fgl_sSeqLen (Lsyl fgl_sIsSeqI (sylc seq_catSeq qA qB)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'qBC '(Lsyl fgl_sSeqLen (Lsyl fgl_sIsSeqI (sylc seq_catSeq qB qC)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'nA '(Lsyl fgl_isSeqLen sA)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'nB '(Lsyl fgl_isSeqLen sB)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'nl '(Lsyl indNatCv fl)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'e3 '(mEqTrd (Lsyl Taddeq1 (sylc fg_lenApp sA sB)) (mEqTrd (Daddass nA nB nl) (mEqTrd (Taddeq2d e2) e)))) mm1-refine-value) (lambda (%_) (tac-bind (refine '(bitr4d (Lmpd e3 (Lmpd fl (sylc seq_catRightAt qAB qC))) (bitrd (Lmpd e (Lmpd fk (sylc seq_catRightAt qA qBC))) (Lmpd e2 (Lmpd fl (sylc seq_catRightAt qB qC)))))) mm1-refine-value))))))))))))))))))))))
		(theorem F fgc_assAt
			((G wff) (A B C class) (i x set) (sA #"G -> fg_isSeq A") (sB #"G -> fg_isSeq B")
				(sC #"G -> fg_isSeq C") (fi #"G -> finiteNat i"))
			#"G -> (bytes_at (ws_app (ws_app A B) C) i x <-> bytes_at (ws_app A (ws_app B C)) i x)"
			'(Lmpd (sylc word_compare (Lsyl indNatCv fi) (Lsyl fgl_isSeqLen sA)) @ eord
				(exp @ !! opsUse k anr @ Lmpd
					(sylc word_compare (Lsyl indNatCv @ Lsyl anl anr) (Lsyl fgl_isSeqLen @ Lsyl sB anll))
					@ eord
					(exp @ !! opsUse l anr @ fgc_assHi (Lsyl sA @ Lsyl anll anll)
						(Lsyl sB @ Lsyl anll anll) (Lsyl sC @ Lsyl anll anll) (Lsyl anl @ Lsyl anr anll)
						(Lsyl anr @ Lsyl anr anll) (Lsyl anl anr) (Lsyl anr anr))
					(exp @ fgc_assMid (Lsyl sA @ Lsyl anll anl) (Lsyl sB @ Lsyl anll anl)
						(Lsyl sC @ Lsyl anll anl) (Lsyl anl @ Lsyl anr anl) (Lsyl anr @ Lsyl anr anl) anr))
				(exp @ fgc_assLo (anwl sA) (anwl sB) (anwl sC) (anwl fi) anr)))
		(theorem F fgc_appAss ((A B C class))
			#"fg_isSeq A -> fg_isSeq B -> fg_isSeq C -> ws_app (ws_app A B) C = ws_app A (ws_app B C)"
			(mm1-proof
				(let* ((sA (irt-pj 3 1)) (sB (irt-pj 3 2)) (sC (irt-pj 3 3)))
					(let*
						((qA (list 'Lsyl 'fgl_sSeqLen sA)) (qB (list 'Lsyl 'fgl_sSeqLen sB))
							(qC (list 'Lsyl 'fgl_sSeqLen sC)))
						(let*
							((qL (list 'sylc 'seq_catSeq (list 'Lsyl 'fgl_sSeqLen (list 'Lsyl 'fgl_sIsSeqI (list 'sylc 'seq_catSeq qA qB))) qC))
								(qR (list 'sylc 'seq_catSeq qA (list 'Lsyl 'fgl_sSeqLen (list 'Lsyl 'fgl_sIsSeqI (list 'sylc 'seq_catSeq qB qC))))))
							(refine
								(irt-expn 3 (list 'Lmpd (list '!! 'iald 'i (list '!! 'iald 'b (list 'ibid (list 'exp (list 'mpbid (list 'fgc_assAt (list 'anwl sA) (list 'anwl sB) (list 'anwl sC) (list 'Lsyl 'anl (list 'Lsyl 'anl (list 'sylc 'seq_bound (list 'anwl qL) 'anr)))) 'anr)) (list 'exp (list 'mpbird (list 'fgc_assAt (list 'anwl sA) (list 'anwl sB) (list 'anwl sC) (list 'Lsyl 'anl (list 'Lsyl 'anl (list 'sylc 'seq_bound (list 'anwl qR) 'anr)))) 'anr))))) (list 'sylc 'seq_ext qL qR)))))))))
		(theorem F fgc_neSym ((A B class)) #"~ A = B -> ~ B = A"
			'(con3 Teqcom))
		# `return` at a frame: return through it with the results on top of the operands
		(theorem F fgc_retFrm
			((bound c k v ls fs u m sp fp cp w fn cb g z bt a j set)
				(G (wff c k v ls fs u m sp fp cp w fn cb g z bt a j)) (M B D S I R class) (d set)
				(hH #"G -> fg_hyp M B D") (hS #"G -> S = ws_run c k v ls fs u m")
				(hd #"G -> d = fe_cfg c sp fp cp u w")
				(hw #"G -> fe_world word_V (fe_prog M) B w /\ fg_hr M m w") (hrg #"G -> fe_regs sp fp cp u")
				(hfs #"G -> ~ fs = mz") (hF #"G -> fg_fctx M B D w fs fn fp cb u")
				(hL #"G -> fg_locs w (fg_lt fn) v fp")
				(hX
					#"G -> fg_lctx M D fn (fg_tb fn fp) (pAdd cb D) w cb (pAdd fp (ws_len (fg_lt fn))) ls g z cp bt")
				(hsg #"G -> fg_seg w a k bt") (hsp #"G -> sp = pAdd bt (ws_len k)")
				(hsub #"G -> c e. fe_sub M") (hc #"G -> c = ws_cons (ws_inst ws_tRet I) R")
				(hls #"G -> ls = mz") (ha #"G -> a = ws_app (ws_results fn) j") (hj #"G -> ws_tys j"))
			#"G -> fg_ok M B D S d"
			(mm1-proof
				(let* ((r '(La1i mEqId)))
					(mm1-focus
						(tac-bind
							(tac-bind (mm1-have 'hsubc '(mpbid (Lsyl fek_elEq hc) hsub)) mm1-refine-value)
							(lambda (%_)
								(tac-bind (tac-bind (mm1-have 'hsr '(Lsyl fg_subRest hsubc)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hIs (list 'Lsyl (irt-pj 4 2) 'hsr)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hRs (list 'Lsyl (irt-pj 4 3) 'hsr)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hCs '(Lsyl anl (sylc fg_blkSub hH hsubc))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hblk '(mpbid (Lsyl fgc_blkCong (sylc fg_tmplRet hIs hRs)) (Lsyl anr (sylc fg_blkSub hH hsubc)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hd1 '(mEqTrd hd (Lsyl fgb_cfgC hc))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hnil (list 'Lsyl 'fg_lctxNil (list 'mpbid (irt-app 'fgl_fLctxCong r r r r r 'hls r r r r) 'hX))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hcp (list 'Lsyl (irt-pj 4 3) 'hnil)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hft (irt-app 'fgc_frameTop 'hH 'hF 'hfs)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'pj (list 'Lsyl (irt-pj 3 1) 'hft)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> cp = ms (ws_pred cb)") (lambda (%v1) (mm1-have 'hcpE %v1 (list 'mEqTrd 'hcp (list 'Lsyl (irt-pj 3 2) 'hft))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hcl (list 'Lsyl (irt-pj 3 3) 'hft)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hcp1 '(mEqTrd (DaddS2 pj (La1i pZeroNat)) (mEqTrd (Tsuceqd (Dadd02 pj)) (opsSym hcpE)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hjw (list 'iand 'pj (irt-app 'ordTrans 'pj '(mpbid (Lsyl fgc_ltCongR (opsSym hcpE)) (Lsyl ordLtSuccSelf pj)) (list 'Lsyl 'anr (list 'Lsyl (irt-pj 4 3) 'hrg))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hrun (irt-app 'fe_rRetFrm 'hblk 'hCs 'hd1 'hrg 'hcp1 'hjw 'hcl '(La1i fg_hasRet) '(La1i (ax_mp fg_subRet fg_hasSub)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hhas (irt-app 'fgc_hasCfg '(Lsyl fg_hasSub hsubc) 'hCs 'hrg 'hd1)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hnx0 '(mEqTrd (Lsyl fgc_nextCong (mEqTrd hS (Lsyl fgc_runC hc))) (La1i (ws_doRet ws_runLive ws_getCode)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_labels (ws_run (ws_cons (ws_inst ws_tRet I) R) k v ls fs u m) = mz") (lambda (%v2) (mm1-have 'hl0 %v2 '(mEqTrd (La1i ws_getLabels) hls)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_next M B S = ws_return k fs m") (lambda (%v3) (mm1-have 'hnx %v3 '(mEqTrd hnx0 (mEqTrd (Lsyl ws_ifT hl0) (La1i (ws_returnEq ws_getStack ws_getFrames ws_getMem))))))) mm1-refine-value) (lambda (%_) (tac-bind (refine '(!! fgc_okGoS aux1 hhas hrun (sylc fgc_cfgSet (La1i fgc_aRetSet) hrg) (Lmpd hrg (Lmpd hd (Lmpd hsub (Lsyl fgt_dnRet hH)))) (Lsyl orr (fgc_arI hS hls hw hrg hfs hF hL hX hsg hsp ha hj hnx)))) mm1-refine-value)))))))))))))))))))))))))))))))))))))))))))))
		# `return` at a label: pop it, `return` again with the operands above the outer ones
		(theorem F fgc_retLbl
			((bound c k v ls fs u m sp fp cp w fn cb g z bt a p g2 z2 cp2 bt2 t o h q j set)
				(G (wff c k v ls fs u m sp fp cp w fn cb g z bt a p g2 z2 cp2 bt2 t o h q j))
				(M B D S I R class) (d set) (hH #"G -> fg_hyp M B D") (hS #"G -> S = ws_run c k v ls fs u m")
				(hd #"G -> d = fe_cfg c sp fp cp u w")
				(hw #"G -> fe_world word_V (fe_prog M) B w /\ fg_hr M m w") (hrg #"G -> fe_regs sp fp cp u")
				(hfs #"G -> ~ fs = mz") (hF #"G -> fg_fctx M B D w fs fn fp cb u")
				(hL #"G -> fg_locs w (fg_lt fn) v fp")
				(hct #"G -> fg_ct (ws_funcs M) (fg_lt fn) (ws_results fn) D g c a z p")
				(hle #"G -> ws_le (pAdd bt p) (fg_tb fn fp)") (hsg #"G -> fg_seg w a k bt")
				(hsp #"G -> sp = pAdd bt (ws_len k)") (hsub #"G -> c e. fe_sub M")
				(hc #"G -> c = ws_cons (ws_inst ws_tRet I) R") (hls #"G -> ~ ls = mz")
				(hcpE #"G -> cp = ms cp2") (hbtE #"G -> bt = pAdd bt2 (ws_len (ws_lOuter (ws_fst ls)))")
				(hX2
					#"G -> fg_lctx M D fn (fg_tb fn fp) (pAdd cb D) w cb (pAdd fp (ws_len (fg_lt fn))) (ws_snd ls) g2 z2 cp2 bt2")
				(hlok #"G -> fg_lok M D fn (fg_tb fn fp) (pAdd cb D) w g2 z2 cp2 bt2 (ws_fst ls) t z o h q")
				(ha #"G -> a = ws_app (ws_results fn) j") (hj #"G -> ws_tys j"))
			#"G -> fg_ok M B D S d"
			(mm1-proof
				(mm1-focus
					(tac-bind (tac-bind (mm1-have 'hsubc '(mpbid (Lsyl fek_elEq hc) hsub)) mm1-refine-value)
						(lambda (%_)
							(tac-bind (tac-bind (mm1-have 'hsr '(Lsyl fg_subRest hsubc)) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (mm1-have 'hIs (list 'Lsyl (irt-pj 4 2) 'hsr)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hRs (list 'Lsyl (irt-pj 4 3) 'hsr)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hCs '(Lsyl anl (sylc fg_blkSub hH hsubc))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hblk '(mpbid (Lsyl fgc_blkCong (sylc fg_tmplRet hIs hRs)) (Lsyl anr (sylc fg_blkSub hH hsubc)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hd1 '(mEqTrd hd (Lsyl fgb_cfgC hc))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hn (irt-app 'fgc_num 'hH 'hF 'hfs 'hX2)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'pcp2 (list 'Lsyl (irt-pj 8 1) '(Lsyl anr hn))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'pbt2 (list 'Lsyl (irt-pj 8 2) '(Lsyl anr hn))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hval (list 'Lsyl (irt-pj 5 1) 'hH)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'htr (list 'Lsyl 'fg_tysSig (list 'Lsyl (irt-pj 5 3) (list 'sylc 'fg_validFn 'hval (list 'Lsyl (irt-pj 4 1) 'hn))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'l6 (list 'Lsyl (irt-pj 12 6) 'hlok)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'l7 (list 'Lsyl (irt-pj 12 7) 'hlok)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'l11 (list 'Lsyl (irt-pj 12 11) 'hlok)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hko (list 'Lsyl 'fgc_kindOk (list 'Lmpd 'l6 (list 'eord '(exp (Lsyl orl (Lsyl anl anr))) (list 'exp (list 'Lsyl 'orr (list 'Lsyl (irt-pj 5 1) 'anr))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hcp1 '(mEqTrd (DaddS2 pcp2 (La1i pZeroNat)) (mEqTrd (Tsuceqd (Dadd02 pcp2)) (opsSym hcpE)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hw2 (list 'iand 'pcp2 (irt-app 'ordTrans 'pcp2 '(mpbid (Lsyl fgc_ltCongR (opsSym hcpE)) (Lsyl ordLtSuccSelf pcp2)) (list 'Lsyl 'anr (list 'Lsyl (irt-pj 4 3) 'hrg))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fe_regs sp fp cp2 u") (lambda (%v4) (mm1-have 'hrg2 %v4 (list 'iand (list 'iand (list 'iand (list 'Lsyl (irt-pj 4 1) 'hrg) (list 'Lsyl (irt-pj 4 2) 'hrg)) 'hw2) (list 'Lsyl (irt-pj 4 4) 'hrg))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hrun (irt-app 'fe_rRetLbl 'hblk 'hCs 'hd1 'hrg 'hcp1 'hw2 (list 'Lsyl (irt-pj 5 1) 'l11) '(Lsyl anl hko) '(Lsyl anr hko) '(La1i fg_hasRet) '(La1i (ax_mp fg_subRet fg_hasSub)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hhas (irt-app 'fgc_hasCfg '(Lsyl fg_hasSub hsubc) 'hCs 'hrg 'hd1)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hnx0 '(mEqTrd (Lsyl fgc_nextCong (mEqTrd hS (Lsyl fgc_runC hc))) (La1i (ws_doRet ws_runLive ws_getCode)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ~ ws_labels (ws_run (ws_cons (ws_inst ws_tRet I) R) k v ls fs u m) = mz") (lambda (%v5) (mm1-have 'hlne %v5 '(mtd hls (exp (mEqTrd (La1i (ax_mp ws_getLabels Teqcom)) anr)))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_next M B S = ws_run fe_cRet (ws_app k (ws_lOuter (ws_fst ls))) v (ws_snd ls) fs u m") (lambda (%v6) (mm1-have 'hnx %v6 '(mEqTrd hnx0 (mEqTrd (Lsyl ws_ifF hlne) (La1i (ws_runEq mEqId (ws_appEq ws_getStack (ws_lOuterEq (ws_fstEq ws_getLabels))) ws_getVars (ws_sndEq ws_getLabels) ws_getFrames ws_getUsed ws_getMem))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hsga '(mpbid (Lsyl fgb_segA ha) hsg)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hjn (irt-app 'fg_segJoin 'l7 '(mpbid (Lsyl fgc_segB hbtE) hsga) 'pbt2)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'tyo '(Lsyl fg_stkTys (Lsyl anl (Lsyl fg_segLen l7)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hAss '(Lmpd (Lsyl fg_tysIsSeq tyo) (sylc fgc_appAss (Lsyl fg_tysIsSeq htr) (Lsyl fg_tysIsSeq hj)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hj2 '(mpbid (Lsyl fgb_segA hAss) hjn)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hsk '(Lsyl fgl_fSeqI (Lsyl fg_stkSeq (Lsyl anl (Lsyl fg_segLen hsg))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hso '(Lsyl fgl_fSeqI (Lsyl fg_stkSeq (Lsyl anl (Lsyl fg_segLen l7))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> sp = pAdd bt2 (ws_len (ws_app k (ws_lOuter (ws_fst ls))))") (lambda (%v7) (mm1-have 'hspE %v7 '(mEqTrd hsp (mEqTrd (Lsyl fgc_addL hbtE) (mEqTrd (Daddass pbt2 (La1i fgl_nLenNat) (La1i fgl_nLenNat)) (Taddeq2d (mEqTrd (Daddcom (La1i fgl_nLenNat) (La1i fgl_nLenNat)) (opsSym (sylc fg_lenApp hsk hso)))))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'pbt '(mpbird (Lsyl bNatCong hbtE) (Lsyl fgl_nAddNat pbt2))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'pp '(Lsyl anl (Lsyl fg_ctPeak hct))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hlkp '(mpbird (sylc ws_leCong (Lsyl anr (Lsyl fg_segLen hsg)) (La1i mEqId)) (Lsyl anr (Lsyl fg_ctPeak hct)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'e2 '(mpbird (sylc ws_leCong hsp (La1i mEqId)) (fgl_leTr (sylc pAddNat pbt (La1i fgl_nLenNat)) (sylc pAddNat pbt pp) (fgc_leAdd pbt (La1i fgl_nLenNat) pp hlkp) hle))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'e1 '(mEqTrd (Taddeq2d (opsSym (Lsyl anr (Lsyl fg_segLen hj2)))) (opsSym hspE))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hle2 '(mpbird (sylc ws_leCong e1 (La1i mEqId)) e2)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'tyK '(sylc fg_tysApp hj tyo)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'ct0 '(sylc fg_ctRetCode htr tyK)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hact (list 'Lmpd '(Lsyl fg_tysSet (sylc fg_tysApp htr tyK)) (list 'sem_eexd (list 'exp (irt-app 'fgc_actIX '(anwl hfs) '(anwl hF) '(anwl hL) '(anwl hX2) '(mpbird (bitrd (Lsyl fgb_ctA anr) (Lsyl fgc_ctP (Lsyl ws_lenEq anr))) (anwl ct0)) '(mpbird (Lsyl fgc_leP (Lsyl ws_lenEq anr)) (anwl hle2)) '(mpbird (Lsyl fgb_segA anr) (anwl hj2)) '(anwl hspE) '(La1i fg_subRet) '(La1i ws_setSet) '(La1i ws_setSet) '(La1i ws_setSet) '(La1i ws_setSet) '(La1i (ws_natSet fgl_nLenNat))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hCr '(Lsyl anl (sylc fg_blkSub hH (La1i fg_subRet)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'hrel (irt-app 'fgc_relIL 'hCr '(Lsyl fg_stkSet (Lsyl anl (Lsyl fg_segLen hj2))) '(La1i ws_setSet) '(Lsyl fgr_sndSet (La1i ws_setSet)) 'hnx 'hw 'hrg2 'hact)) mm1-refine-value) (lambda (%_) (tac-bind (with-dummies (aux1 aux2) '(fgc_okGo hhas hrun (sylc fgc_cfgSet hCr hrg2) (Lsyl orl (Lsyl orl (Lsyl orl hrel))))) mm1-refine-value))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
		# `return`: the root runs no `return`; split on a label on top
		(define (fgc-retCase ha hj)
			(list 'fgc_casesd
				(fgc-cat '(fgc_retFrm) (fgc-bl '(Lsyl anl anl) '(0 1 2 3 4 5 6 7 8 11 12 13 14))
					(list 'anr (list 'Lsyl ha 'anl) (list 'Lsyl hj 'anl)))
				(list 'Lmpd (list 'sylc 'fg_lctxPop (list 'Lsyl (fgc-in8 3) '(Lsyl anl anl)) 'anr)
					(list 'sem_eexd
						(list 'sem_eexd
							(list 'sem_eexd
								(list 'sem_eexd (list 'sem_eexd (list 'sem_eexd (list 'sem_eexd (list 'sem_eexd (list 'exp (fgc-cat '(fgc_retLbl) (fgc-bl '(Lsyl anl (Lsyl anl anl)) '(0 1 2 3 4 5 6 7 9 10 11 12 13 14)) (list '(Lsyl anr anl)) (map (lambda (i) (list 'Lsyl (irt-pj 6 i) 'anr)) '(3 4 5 6)) (list (list 'Lsyl ha '(Lsyl anl anl)) (list 'Lsyl hj '(Lsyl anl anl))))))))))))))))
		(theorem F pub fg_sRet ((M B D S I R class) (d set))
			#"fg_hyp M B D -> fg_rel M B D S d -> ws_code S = ws_cons (ws_inst ws_tRet I) R -> fg_ok M B D S d"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27)
				(fgc-wrap (fgc-root (list 'ax_mp (fgc-ne 16 17) 'fgc_neSym))
					(list 'Lmpd
						(list 'Lsyl 'anr
							(list 'Lsyl 'fg_ctRet (list 'mpbid (list 'Lsyl 'fgc_ctC fgc-HC) (fgc-in8 4))))
						(list 'sem_eexd (list 'exp (fgc-retCase '(Lsyl anl anr) '(Lsyl anr anr))))))))))
