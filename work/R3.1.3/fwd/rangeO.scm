# Copied from R3.4b/rangeO.scm for the byte backend; this is the source
(define-library (R3.1.3 fwd rangeO)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 fwd range) F) R3.1.3/fwd/range:)
		(only (R3.1.1 stage R2.2-zf.1b core cong) ws-cw)
		(only (R3.1.3 stage R2.3.2b yair irTyping) irt-app irt-expn irt-iands irt-pj)
		(only (R3.1.3 fwd rangeS) rgEexs)
		(only (R3.1.3 fwd rangeW) rgApp rgSetL))
	(export F rgLastL rgo-pj rgoSZf rgoSCp rgoS0 rgoL0 rgoSRet)
	(begin
		(define F (unit "R3.1.3/fwd/rangeO"))
		(import-unit F R3.1.3/fwd/range:F)
		# The per-configuration obligation, by the kind of tracked configuration
		# `fer_last` of a literal of `n` set variables ending in `cz`, the last one the world
		(define (rgLastL n)
			(if (= n 1) '(La1i fer_lastOne)
				(list 'fer_lastCons '(La1i ir_setIsSet) '(La1i ir_setIsSet)
					(list 'La1i (car (rgSetL (- n 2)))) (rgLastL (- n 1)))))
		(define (rgo-pj n i) (irt-pj n i))
		# Window facts of a tracked helper configuration
		(theorem F rg_winZfOf ((B V class) (a set) (bound p1 n1 x1 y1 z1 u1 k1 w1 set))
			#"ir_isSet V -> a = fe_cfgZ V p1 n1 x1 y1 z1 u1 k1 w1 -> rg_win B a -> ws_le (pAdd p1 n1) B /\ ~ k1 = fe_aRet"
			(with-dummies (aux1 aux2)
				'(exp @ exp @ !! ir_use v1 (Lsyl anl anl) @ Lmpd
					(sylc ir_eqtr (Lsyl anlr anl) (sylc ir_pairEq (Lsyl ir_eqcom anr) (La1i mEqId))) @ Lsyl
					(!! eal w1) @ Lsyl (!! eal k1) @ Lsyl (!! eal u1) @ Lsyl (!! eal z1) @ Lsyl (!! eal y1) @
					Lsyl (!! eal x1) @ Lsyl (!! eal n1) @ Lsyl (!! eal p1) @ Lsyl (!! eal v1) @ Lsyl anll @
					Lsyl anr anl)))
		(theorem F rg_winCpOf ((B V class) (a set) (bound s1 t1 n1 x1 y1 z1 u1 k1 w1 set))
			#"ir_isSet V -> a = fe_cfgC V s1 t1 n1 x1 y1 z1 u1 k1 w1 -> rg_win B a -> ws_le (pAdd s1 n1) B /\ ~ k1 = fe_aRet"
			(with-dummies (aux1)
				'(exp @ exp @ !! ir_use v1 (Lsyl anl anl) @ Lmpd
					(sylc ir_eqtr (Lsyl anlr anl) (sylc ir_pairEq (Lsyl ir_eqcom anr) (La1i mEqId))) @ Lsyl
					(!! eal w1) @ Lsyl (!! eal k1) @ Lsyl (!! eal u1) @ Lsyl (!! eal z1) @ Lsyl (!! eal y1) @
					Lsyl (!! eal x1) @ Lsyl (!! eal n1) @ Lsyl (!! eal t1) @ Lsyl (!! eal s1) @ Lsyl
					(!! eal v1) @ Lsyl anlr @ Lsyl anr anl)))
		(theorem F rg_winRetOf ((B class) (a set) (bound p1 x1 y1 z1 w1 set))
			#"a = fe_cfg fe_aRet p1 x1 y1 z1 w1 -> rg_win B a -> ws_le p1 B"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
				'(exp @ Lmpd anl @ Lsyl (!! eal w1) @ Lsyl (!! eal z1) @ Lsyl (!! eal y1) @ Lsyl (!! eal x1) @
					Lsyl (!! eal p1) @ Lsyl anr anr)))
		# One step of a helper loop: `p + 1`, `n - 1` keep `p + n`; `p` is below `M2`
		(theorem F rga_arith
			((G wff) (P Nn B M2 class) (nP #"G -> pNat P") (nN #"G -> pNat Nn") (ne #"G -> ~ Nn = mz")
				(le #"G -> ws_le (pAdd P Nn) B") (lt #"G -> paLT B M2") (wpn #"G -> ws_w64 (pAdd P Nn)"))
			#"G -> ws_w64 (pAdd P c1) /\ pAdd (ws_pred Nn) c1 = Nn /\ ws_w64 (ws_pred Nn) /\ paLT P M2 /\ ws_le (pAdd (pAdd P c1) (ws_pred Nn)) B"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind (mm1-formula #"G -> Nn = ms (ws_pred Nn) /\ pNat (ws_pred Nn)")
								(lambda (%v1) (mm1-have 'pe %v1 '(sylc fgc_predE nN ne)))) mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (tac-bind (mm1-formula #"G -> pNat (ws_pred Nn)") (lambda (%v2) (mm1-have 'nm %v2 '(Lsyl anr pe)))) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pAdd (ws_pred Nn) c1 = Nn") (lambda (%v3) (mm1-have 's1 %v3 '(mEqTrd (sylc pAddS nm (La1i pZeroNat)) (mEqTrd (Tsuceqd (Lsyl pAdd0 nm)) (opsSym (Lsyl anl pe))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pAdd P c1 = ms P") (lambda (%v4) (mm1-have 'p1 %v4 '(mEqTrd (sylc pAddS nP (La1i pZeroNat)) (Tsuceqd (Lsyl pAdd0 nP)))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ms (pAdd P (ws_pred Nn)) = pAdd P Nn") (lambda (%v5) (mm1-have 'sm %v5 '(opsSym (mEqTrd (Taddeq2d (Lsyl anl pe)) (sylc pAddS nP nm)))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pAdd (pAdd P c1) (ws_pred Nn) = pAdd P Nn") (lambda (%v6) (mm1-have 'eq %v6 '(mEqTrd (Lsyl Taddeq1 p1) (mEqTrd (DaddS1 nP nm) sm))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat (pAdd P Nn)") (lambda (%v7) (mm1-have 'nPN %v7 '(sylc pAddNat nP nN)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> paLT P (pAdd P Nn)") (lambda (%v8) (mm1-have 'ltP %v8 '(mpbid (Lsyl ordLtCongR sm) (fgl_nLeAdd nP nm))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_w64 (pAdd P c1)") (lambda (%v9) (mm1-have 'w1 %v9 '(mpbird (Lsyl fga_w64Cong p1) (Lmpd wpn (Lmpd (mpbird (sylc ordSucc nP nPN) ltP) (Lsyl fgc_w64Le (Lsyl pSuccNat nP)))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_w64 Nn") (lambda (%v10) (mm1-have 'wN %v10 '(Lmpd wpn (Lmpd (fgl_nLeAddL nP nN) (Lsyl fgc_w64Le nN)))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_w64 (ws_pred Nn)") (lambda (%v11) (mm1-have 'wm %v11 '(Lmpd wN (Lmpd (Lmpd (Lsyl ordLtSuccSelf nN) (Lmpd (mpbid (Lsyl ordLtCongR (opsSym (Lsyl anl pe))) (Lsyl ordLtSuccSelf nm)) (Lsyl ordTrans nm))) (Lsyl fgc_w64Le nm)))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> paLT P M2") (lambda (%v12) (mm1-have 'ltM %v12 '(Lmpd lt (Lmpd (fgl_nLtLe nP (sylc fgl_leNatR nPN le) ltP le) (Lsyl ordTrans nP)))))) mm1-refine-value) (lambda (%_) (tac-bind (refine '(iand (iand (iand (iand w1 s1) wm) ltM) (mpbird (Lsyl rg_leCong eq) le))) mm1-refine-value))))))))))))))))))))))))))))
		(define rgoSZf '(ir_pairIsSet ir_czIsSet ir_n1IsSet))
		(define rgoSCp '(ir_pairIsSet ir_czIsSet ir_n2IsSet))
		# Zero fill: from its registers and window
		(theorem F rgo_zfIn
			((G wff) (M B N class) (a p n sp fp cp u k w set)
				(hb #"G -> fe_blk (fe_prog M) fe_aZf fe_sZf fe_tZf") (hn #"G -> paLT B N")
				(he #"G -> a = fe_cfgZ fe_aZf p n sp fp cp u k w") (hr #"G -> fe_regs sp fp cp u")
				(hp #"G -> ws_w64 p") (hq #"G -> ws_w64 n") (hpn #"G -> ws_w64 (pAdd p n)")
				(hle #"G -> ws_le (pAdd p n) B") (hk #"G -> ~ k = fe_aRet"))
			#"G -> rgo_blk word_V (fe_prog M) N B a"
			(mm1-proof
				(letrec ((g (lambda (x) (list 'Lsyl x 'anll))))
					(let
						((AR
								(list 'rga_arith (list 'Lsyl 'anl (g 'hp)) (list 'Lsyl 'anl (g 'hq)) 'anr (g 'hle) (g 'hn) (g 'hpn))))
						(letrec ((ar (lambda (i) (list 'Lsyl (irt-pj 5 i) AR))))
							(let
								((C0 (rgApp 'rgt_zf0 (g 'hp) (g 'hq) 'anr (g 'hr) '(La1i ir_setIsSet) (g 'hk) 'anlr)))
								(let ((C1 (rgApp 'rgt_zf1 (g 'hp) (g 'hq) 'anr (g 'hr) '(La1i ir_setIsSet) '(La1i mEqId) (ar 1) (ar 2) (ar 3) (ar 4) (ar 5) (g 'hk) 'anlr))) (refine (list '!! 'rgo_blkOf 'aux1 'hb 'he (list 'La1i rgoSZf) (list 'La1i (car (rgSetL 8))) (rgLastL 8) (list 'exp (list 'casesda C0 C1)))))))))))
		(theorem F rgo_zf ((M B D N S class) (a set))
			#"fe_blk (fe_prog M) fe_aZf fe_sZf fe_tZf -> paLT B N -> fg_zf M B D S a -> rg_win B a -> rgo_blk word_V (fe_prog M) N B a"
			(mm1-proof
				(letrec ((b (lambda (i) (list 'Lsyl (irt-pj 7 i) 'anr))))
					(letrec ((c (lambda (x) (list 'Lsyl x 'anl))))
						(let ((ZW (rgApp 'rg_winZfOf (list 'La1i rgoSZf) (b 1) (c 'anr))))
							(with-dummies (aux1 aux2)
								(list 'exp (list 'exp (list 'exp (list 'Lmpd '(Lsyl anr anlr) (rgEexs '(zp zn zsp zfp zcp zu zk zw) (list 'exp (list 'rgo_zfIn (c 'an3l) (c 'anllr) (b 1) (b 3) (b 4) (b 5) (b 6) (list 'Lsyl 'anl ZW) (list 'Lsyl 'anr ZW))))))))))))))
		# Copy: from its registers and window
		(theorem F rgo_cpIn
			((G wff) (M B N class) (a s t n sp fp cp u k w set)
				(hb #"G -> fe_blk (fe_prog M) fe_aCp fe_sCp fe_tCp") (hn #"G -> paLT B N")
				(he #"G -> a = fe_cfgC fe_aCp s t n sp fp cp u k w") (hr #"G -> fe_regs sp fp cp u")
				(hs #"G -> ws_w64 s") (ht #"G -> ws_w64 t") (hq #"G -> ws_w64 n")
				(hsn #"G -> ws_w64 (pAdd s n)") (hts #"G -> ws_le t s") (hle #"G -> ws_le (pAdd s n) B")
				(hk #"G -> ~ k = fe_aRet"))
			#"G -> rgo_blk word_V (fe_prog M) N B a"
			(mm1-proof
				(letrec ((g (lambda (x) (list 'Lsyl x 'anll))))
					(let
						((AR
								(list 'rga_arith (list 'Lsyl 'anl (g 'hs)) (list 'Lsyl 'anl (g 'hq)) 'anr (g 'hle) (g 'hn) (g 'hsn))))
						(letrec ((ar (lambda (i) (list 'Lsyl (irt-pj 5 i) AR))))
							(let
								((TLT (list 'fgl_nLeLt (list 'Lsyl 'anl (g 'ht)) (list 'Lsyl 'anl (g 'hs)) (g 'hts) (ar 4))))
								(let ((C0 (rgApp 'rgt_cp0 (g 'hs) (g 'ht) (g 'hq) 'anr (g 'hr) '(La1i ir_setIsSet) (g 'hk) 'anlr))) (let ((C1 (rgApp 'rgt_cp1 (g 'hs) (g 'ht) (g 'hq) 'anr (g 'hr) '(La1i ir_setIsSet) '(La1i mEqId) (ar 1) (ar 2) (ar 3) (ar 4) TLT (ar 5) (g 'hk) 'anlr))) (refine (list '!! 'rgo_blkOf 'aux1 'hb 'he (list 'La1i rgoSCp) (list 'La1i (car (rgSetL 9))) (rgLastL 9) (list 'exp (list 'casesda C0 C1))))))))))))
		(theorem F rgo_cp ((M B D N S class) (a set))
			#"fe_blk (fe_prog M) fe_aCp fe_sCp fe_tCp -> paLT B N -> fg_cpy M B D S a -> rg_win B a -> rgo_blk word_V (fe_prog M) N B a"
			(mm1-proof
				(letrec ((b (lambda (i) (list 'Lsyl (irt-pj 9 i) 'anr))))
					(letrec ((c (lambda (x) (list 'Lsyl x 'anl))))
						(let ((ZW (rgApp 'rg_winCpOf (list 'La1i rgoSCp) (b 1) (c 'anr))))
							(with-dummies (aux1 aux2 aux3)
								(list 'exp (list 'exp (list 'exp (list 'Lmpd '(Lsyl anr anlr) (rgEexs '(cs ct cn csp cfp ccp cu ck cw) (list 'exp (list 'rgo_cpIn (c 'an3l) (c 'anllr) (b 1) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8) (list 'Lsyl 'anl ZW) (list 'Lsyl 'anr ZW))))))))))))))
		# A reachable code is not the return helper
		(theorem F rgo_neRet ((M B D C class)) #"fg_hyp M B D -> C e. fe_sub M -> ~ C = fe_aRet"
			'(exp @ mtd (Lsyl anr (Lsyl fg_helperOut anl)) (exp @ mpbid (Lsyl ir_elCong anr) (Lsyl anr anl))))
		(theorem F rgo_fercC ((B B2 G class) (w s set)) #"B = B2 -> (fer_c B G w s <-> fer_c B2 G w s)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (ws-cw '(fer_c B G w s) 'B))))
		(theorem F rgo_stackW ((T K class) (sp w set)) #"fe_stack T K sp w -> ws_w64 sp"
			'(eori (Lsyl (mpbird (Lsyl fga_w64Cong anr) (La1i fer_w64z)) Lid)
				(!! eex h @ !! eex z @ !! eex x @ mpbird (Lsyl fga_w64Cong anllr) (La1i fer_w64u))))
		(define rgoS0
			'(ir_pairIsSet ir_setIsSet
				(ir_pairIsSet ir_czIsSet
					(ir_pairIsSet ir_czIsSet (ir_pairIsSet ir_czIsSet (ir_pairIsSet ir_setIsSet ir_czIsSet))))))
		(define rgoL0
			(list 'fer_lastCons '(La1i ir_setIsSet) '(La1i ir_czIsSet)
				'(La1i
					(ir_pairIsSet ir_czIsSet (ir_pairIsSet ir_czIsSet (ir_pairIsSet ir_setIsSet ir_czIsSet))))
				(list 'fer_lastCons '(La1i ir_czIsSet) '(La1i ir_czIsSet)
					'(La1i (ir_pairIsSet ir_czIsSet (ir_pairIsSet ir_setIsSet ir_czIsSet)))
					(list 'fer_lastCons '(La1i ir_czIsSet) '(La1i ir_czIsSet)
						'(La1i (ir_pairIsSet ir_setIsSet ir_czIsSet))
						(list 'fer_lastCons '(La1i ir_czIsSet) '(La1i ir_setIsSet) '(La1i ir_czIsSet)
							'(La1i fer_lastOne))))))
		# The host entry: `invoke` or the trap
		(theorem F rgo_entry ((M B D Args N class) (a c w0 set))
			#"fg_hyp M B D -> a = c -> fe_entry M Args c w0 -> rgo_blk word_V (fe_prog M) N B a"
			(mm1-proof
				(let ((HYP 'an3l))
					(let ((Z '(La1i fer_w64z)))
						(let
							((REGS (list 'iand (list 'iand (list 'iand '(Lsyl rgo_stackW (Lsyl anr anr)) Z) Z) Z)))
							(letrec ((g (lambda (x) (list 'Lsyl x 'anll))))
								(letrec ((fc (lambda (th) (list 'mpbid (list 'Lsyl 'rgo_fercC (list 'Lsyl th 'anr)) '(Lsyl anr anl))))) (let ((C1 (list 'Lmpd (fc 'ws_ifT) (list 'Lmpd (rgApp 'rgo_neRet (g HYP) '(La1i fg_subInvoke)) (list 'Lsyl 'rgt_invoke (g REGS)))))) (let ((C2 (list 'Lmpd (fc 'ws_ifF) (list 'Lsyl 'rgt_trap (g REGS))))) (refine (list 'exp (list 'exp (list 'Lmpd 'anr (list '!! 'sem_eexd 'esp (list 'exp (list '!! 'rgo_blkOf 'aux1 (list 'Lsyl 'fg_blkEntry HYP) '(sylc Teqtr (Lsyl anlr anl) (Lsyl anl anr)) '(La1i (ir_pairIsSet ir_czIsSet ir_czIsSet)) (list 'La1i rgoS0) rgoL0 (list 'exp (list 'casesda C1 C2))))))))))))))))))
		# The frame record of the top frame: its result count and resume code, and the control room of its activation
		(theorem F rgo_frRec ((M B D class) (w set) (Fs Fn Fp Cb U class))
			#"fg_hyp M B D -> fg_fctx M B D w Fs Fn Fp Cb U -> ~ Fs = mz -> fe_cl w fe_hN (ws_pred Cb) (ws_fN (ws_fst Fs)) /\ fe_cl w fe_hC1 (ws_pred Cb) (ws_fResume (ws_fst Fs)) /\ ws_fResume (ws_fst Fs) e. fe_sub M /\ ws_le (pAdd Cb D) (pMul (ms D) U)"
			(mm1-proof
				(let* ((fok '(Lsyl anr anr)) (u3 '(Lsyl anl (Lsyl anl anl))) (pop '(Lsyl anr (Lsyl anl anl))))
					(let*
						((cb (list 'Lsyl (irt-pj 8 7) (list 'Lsyl fok 'anl)))
							(pe
								(lambda (ce np) (list 'mEqTrd (list 'Lsyl 'ws_predEq ce) (list 'Lsyl 'ws_predS np)))))
						(let*
							((rt (lambda (i) (list 'Lsyl (irt-pj 10 i) 'anr)))
								(rf (lambda (i) (list 'Lsyl (irt-pj 6 i) (list 'Lsyl (irt-pj 10 10) 'anr)))))
							(let*
								((nt (lambda (i) (list 'Lsyl (irt-pj 9 i) 'anr))) (nf (lambda (i) (list 'Lsyl (irt-pj 6 i) (list 'Lsyl (irt-pj 9 9) 'anr)))) (ncp (list 'Lsyl (irt-pj 8 1) (list 'Lsyl 'anr (irt-app 'fgc_num (list 'Lsyl (irt-pj 3 1) u3) (list 'Lsyl (irt-pj 3 2) pop) '(Lsyl anr anl) (list 'Lsyl (irt-pj 9 2) 'anr))))))
								(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22) (irt-expn 3 (list 'Lmpd (list 'sylc 'fg_fctxPop (irt-pj 3 2) (irt-pj 3 3)) (list 'sem_eexd (list 'sem_eexd (list 'sem_eexd (list 'sem_eexd (list 'exp (list 'Lmpd (list 'Lsyl (irt-pj 8 8) fok) (list 'eord (list 'exp (irt-iands (irt-app 'fgl_sClEq (rf 2) (pe (rt 8) '(La1i pZeroNat)) '(La1i mEqId)) (irt-app 'fgl_sClEq (rf 6) (pe (rt 8) '(La1i pZeroNat)) (rt 3)) (irt-app 'fgt_elEq (list 'Lsyl 'ir_eqcom (rt 3)) '(La1i fg_subEnd)) cb)) (list 'impd (list 'exp (list 'sem_eexd (list 'sem_eexd (list 'sem_eexd (list 'sem_eexd (list 'sem_eexd (list 'sem_eexd (list 'exp (irt-iands (irt-app 'fgl_sClEq (nf 2) (pe (nt 8) ncp) '(La1i mEqId)) (irt-app 'fgl_sClEq (nf 6) (pe (nt 8) ncp) '(La1i mEqId)) (nt 6) (list 'Lsyl cb 'anl)))))))))))))))))))))))))))
		# `(have-c name stmt pf)` with the proof as a Lisp value
		(define rgoSRet '(ir_pairIsSet ir_czIsSet ir_n3IsSet))
		# Return helper: the frame record below `cp` and the operands `sp` at most `B` (the window) give its accesses
		(theorem F rgo_arIn
			((G wff) (M B D N class) (a sp fp cp u w fs fn k xs set) (hH #"G -> fg_hyp M B D")
				(hN #"G -> paLT (pMul (ms D) B) N") (he #"G -> a = fe_cfg fe_aRet sp fp cp u w")
				(hr #"G -> fe_regs sp fp cp u") (hfs #"G -> ~ fs = mz")
				(hF #"G -> fg_fctx M B D w fs fn fp cp u")
				(hsg #"G -> fg_seg w (ws_app (ws_results fn) xs) k (pAdd fp (ws_len (fg_lt fn)))")
				(hx #"G -> ws_tys xs") (hsp #"G -> sp = pAdd (pAdd fp (ws_len (fg_lt fn))) (ws_len k)")
				(hle #"G -> ws_le sp B"))
			#"G -> rgo_blk word_V (fe_prog M) N B a"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind
								(mm1-formula #"G -> pNat (ws_pred cp) /\ cp = ms (ws_pred cp) /\ fe_cl w fe_hK (ws_pred cp) c2")
								(lambda (%v14) (mm1-have 'ft %v14 '(Lmpd hfs (Lmpd hF (Lsyl fgc_frameTop hH))))))
							mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (tac-bind (mm1-formula #"G -> fe_cl w fe_hN (ws_pred cp) (ws_fN (ws_fst fs)) /\ fe_cl w fe_hC1 (ws_pred cp) (ws_fResume (ws_fst fs)) /\ ws_fResume (ws_fst fs) e. fe_sub M /\ ws_le (pAdd cp D) (pMul (ms D) u)") (lambda (%v15) (mm1-have 'fr %v15 '(Lmpd hfs (Lmpd hF (Lsyl rgo_frRec hH)))))) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fg_fnOf M fn /\ ws_le (pAdd fp (ws_cost fn)) u /\ ws_le u B") (lambda (%v16) (mm1-have 'fm %v16 '(fgd_frame hF hfs)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fg_room M B D") (lambda (%v17) (mm1-have 'room %v17 (list 'Lsyl (irt-pj 5 4) 'hH)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ~ fn = mz /\ ws_sig (ws_params fn) /\ ws_sig (ws_results fn) /\ ws_tys (ws_locals fn) /\ pNat (ws_peak fn)") (lambda (%v18) (mm1-have 'vf %v18 (list 'sylc 'fg_validFn (list 'Lsyl (irt-pj 5 1) 'hH) '(Lsyl anll fm))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat (ws_pred cp)") (lambda (%v19) (mm1-have 'pT %v19 '(Lsyl anll ft)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> cp = ms (ws_pred cp)") (lambda (%v20) (mm1-have 'cpE %v20 '(Lsyl anlr ft)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_w64 cp") (lambda (%v21) (mm1-have 'wcp %v21 '(Lsyl anlr hr)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_w64 sp") (lambda (%v22) (mm1-have 'wsp %v22 '(Lsyl an3l hr)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat cp") (lambda (%v23) (mm1-have 'ncp %v23 '(Lsyl anl wcp)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat u") (lambda (%v24) (mm1-have 'nu %v24 '(Lsyl anl (Lsyl anr hr))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat B") (lambda (%v25) (mm1-have 'nB %v25 '(Lsyl fgl_nRoomB room)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat D") (lambda (%v26) (mm1-have 'nD %v26 '(Lsyl fgl_nRoomD room)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_w64 (ws_pred cp)") (lambda (%v27) (mm1-have 'tw %v27 '(Lmpd wcp (Lmpd (mpbid (sylc ws_leCong (La1i mEqId) (opsSym cpE)) (fgl_leSuc pT)) (Lsyl fgc_w64Le pT)))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pAdd (ws_pred cp) c1 = cp") (lambda (%v28) (mm1-have 'tc %v28 '(mEqTrd (sylc pAddS pT (La1i pZeroNat)) (mEqTrd (Tsuceqd (Lsyl pAdd0 pT)) (opsSym cpE)))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> paLT (ws_pred cp) N") (lambda (%v29) (mm1-have 'tN %v29 '(Lmpd hN (Lmpd (fgl_nLtLe pT (sylc pMulNat (Lsyl pSuccNat nD) nB) (fgl_nLtLe pT (sylc pMulNat (Lsyl pSuccNat nD) nu) (fgl_nLtLe pT (sylc pAddNat ncp nD) (mpbid (Lsyl ordLtCongR (opsSym cpE)) (Lsyl ordLtSuccSelf pT)) (fgl_nLeAdd ncp nD)) (Lsyl anr fr)) (fgl_nLeMul nu nB (Lsyl pSuccNat nD) (Lsyl anr fm))) (Lsyl ordTrans pT)))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fg_isSeq (ws_results fn)") (lambda (%v30) (mm1-have 'sR %v30 '(Lsyl fg_tysIsSeq (Lsyl fg_tysSig (Lsyl anllr vf)))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fg_isSeq xs") (lambda (%v31) (mm1-have 'sX %v31 '(Lsyl fg_tysIsSeq hx)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat (ws_len (ws_results fn))") (lambda (%v32) (mm1-have 'nR %v32 '(La1i fgl_nLenNat)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat (ws_len xs)") (lambda (%v33) (mm1-have 'nX %v33 '(La1i fgl_nLenNat)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pNat (pAdd fp (ws_len (fg_lt fn)))") (lambda (%v34) (mm1-have 'nL %v34 '(sylc pAddNat (Lsyl anl (Lsyl anllr hr)) (La1i fgl_nLenNat))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_len k = pAdd (ws_len (ws_results fn)) (ws_len xs)") (lambda (%v35) (mm1-have 'kL %v35 '(mEqTrd (Lsyl fg_stkLen (Lsyl anl hsg)) (sylc fgl_nLenApp sR sX))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> pAdd (pAdd (pAdd fp (ws_len (fg_lt fn))) (ws_len xs)) (ws_len (ws_results fn)) = sp") (lambda (%v36) (mm1-have 'srcE %v36 '(mEqTrd (Daddass nL nX nR) (mEqTrd (Taddeq2d (mEqTrd (Daddcom nX nR) (opsSym kL))) (opsSym hsp)))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_w64 (pAdd (pAdd fp (ws_len (fg_lt fn))) (ws_len xs))") (lambda (%v37) (mm1-have 'srcW %v37 '(Lmpd wsp (Lmpd (mpbid (sylc ws_leCong (La1i mEqId) srcE) (fgl_nLeAdd (sylc pAddNat nL nX) nR)) (Lsyl fgc_w64Le (sylc pAddNat nL nX))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_w64 (ws_len (ws_results fn))") (lambda (%v38) (mm1-have 'nvW %v38 '(Lmpd wsp (Lmpd (mpbid (sylc ws_leCong (La1i mEqId) srcE) (fgl_nLeAddL (sylc pAddNat nL nX) nR)) (Lsyl fgc_w64Le nR)))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_fN (ws_fst fs) = ws_len (ws_results fn)") (lambda (%v39) (mm1-have 'fN %v39 '(Lmpd hfs (Lsyl fgc_fNOf hF))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> fe_cl w fe_hN (ws_pred cp) (ws_len (ws_results fn))") (lambda (%v40) (mm1-have 'cN %v40 '(Lmpd (opsSym fN) (Lmpd (La1i mEqId) (Lsyl fgl_sClEq (Lsyl an3l fr))))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_fResume (ws_fst fs) e. fe_sub M") (lambda (%v41) (mm1-have 'rs %v41 '(Lsyl anlr fr)))) mm1-refine-value) (lambda (%_) (tac-bind (with-dummies (aux1 aux2 aux3) (list 'rgo_blkOf (list 'Lsyl 'fg_blkRet 'hH) 'he (list 'La1i rgoSRet) (list 'La1i (car (rgSetL 5))) (rgLastL 5) (list 'exp (rgApp 'rgt_hret '(Lsyl hr anl) '(Lsyl tw anl) '(Lsyl tc anl) '(Lsyl tN anl) '(Lsyl cN anl) '(Lsyl nvW anl) '(Lsyl srcE anl) '(Lsyl srcW anl) '(Lsyl hle anl) '(Lsyl fgt_tySet (Lsyl rs anl)) '(Lsyl fg_hasSub (Lsyl rs anl)) '(Lsyl anllr (Lsyl fr anl)) '(Lmpd (Lsyl rs anl) (Lsyl rgo_neRet (Lsyl hH anl))) 'anr)))) mm1-refine-value))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
		# Return helper: unpack the tracking, take `sp` from the window
		(theorem F rgo_ar ((M B D N S class) (a set))
			#"fg_hyp M B D -> paLT (pMul (ms D) B) N -> fg_ar M B D S a -> rg_win B a -> rgo_blk word_V (fe_prog M) N B a"
			(mm1-proof
				(letrec ((b (lambda (i) (list 'Lsyl (irt-pj 11 i) 'anr))))
					(letrec ((c (lambda (x) (list 'Lsyl x 'anl))))
						(refine
							(list 'exp
								(list 'exp (list 'exp (list 'Lmpd '(Lsyl anr anl) (rgEexs '(ac ak av afs au am asp afp acp aw afn axs) (list 'exp (list 'rgo_arIn (c 'an3l) (c 'anllr) (b 2) (b 4) (b 5) (b 6) (b 8) (b 9) (b 10) (rgApp 'rg_winRetOf (b 2) (c 'anr))))))))))))))))
