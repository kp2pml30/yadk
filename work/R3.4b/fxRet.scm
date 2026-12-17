# Transpiled once from R3.4b/fxRet.mm1 at d09142bf0df9; this is the source
(define-library (R3.4b fxRet)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.4b fxKit) F) R3.4b/fxKit:)
		(only (R0.2b library logic) foldl)
		(only (R3.1.1 stage R2.2-zf.1b core cong) ws-cw ws-unfold)
		(only (R3.1.1 stage R2.2-zf.1b example states) ws-natp ws-seqp)
		(only (R3.1.1 stage R2.3.2b yair sumDen) nth)
		(only (R3.1.2 fe xblocks) fex-inj)
		(only (R3.1.2 fe xcompile) fex-codes fex-noMem fex-or)
		(only (R3.2.2 stage R2.3.2b yair irSem) sem-unfold)
		(only (R3.2.2 stage R2.3.2b yair irTyping) irt-app)
		(only (R3.2.3 a64 sem) bkM-add bkM-mul bkM-suc)
		(only (R3.2.3 x xsLib) xs-atP xs-cnat xs-isNum xs-len xs-list xs-listP xs-mem xs-no xs-pf xs-range)
		(only (R3.4a dataD) r34d-by)
		(only (R3.4a fixB) r34f-name r34f-shape r34f-sum r34f-vec)
		(only (R3.4a fixT) r34f-diff r34f-zeroes))
	(export F r34x-is r34x-leaf r34x-spine r34x-tails r34x-at r34x-term r34x-nb r34x-total r34x-rEls r34x-setp r34x-path r34x-pathR)
	(begin
		(define F (unit "R3.4b/fxRet"))
		(import-unit F R3.4b/fxKit:F)
		# Fixture 1: the empty function alone, in a zero-page module without data
		(def F r34x_rMod () class #"ws_module r34f_fs mz bytes_empty")
		(def F r34x_rMem () class #"ws_image bytes_empty (ws_memSize r34x_rMod)")
		# The module's facts, as R3.4a proves them for `r34f_mod`
		(theorem F r34x_rF0 () #"fe_fn r34x_rMod mz = r34f_fn"
			'(mEqTr (ws_atEq ws_getFuncs mEqId) (ws_atCons0 r34f_fnS (! seq_emptySeq seq_univ))))
		(theorem F r34x_rFsSeq () #"seq_of (ws_funcs r34x_rMod) (ms mz) seq_univ"
			'(mpbir (seq_ofCong ws_getFuncs) (ws_xOneSeq r34f_fnS)))
		(theorem F r34x_rOne ((i f set)) #"bytes_at (ws_funcs r34x_rMod) i f -> f = r34f_fn"
			(mm1-proof
				(let* ((sq '(ws_xOneSeq r34f_fnS)) (at '(mpbid (La1i (ax_mp ws_getFuncs seq_edgeCong)) Lid)))
					(refine
						(list 'mpbid
							(list 'Lsyl (list 'ax_mp '(! seq_emptySeq seq_univ) 'seq_consHead)
								(list 'sylc 'fgc_lt1 (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (list 'Lsyl 'anl (list 'Lsyl (list 'seq_bound sq) at)))) (list 'Lsyl 'anr (list 'Lsyl 'anl (list 'Lsyl (list 'seq_bound sq) at)))))
							at)))))
		(theorem F pub r34x_rValid () #"ws_valid r34x_rMod"
			'(ws_validOne r34f_fnS (fgt_zeroLt tu10000) bytes_emptySeq (ws_funcOkI r34f_typed)))
		(theorem F r34x_rArgs () #"fg_stk (ws_params (fe_fn r34x_rMod mz)) bytes_empty"
			'(mpbir (fgx_stkA (mEqTr (ws_fstEq r34x_rF0) ws_getParams)) fg_stkEmpty))
		(theorem F r34x_rLow ((i set)) #"word_below (ws_len (ws_funcs r34x_rMod)) i -> i = mz"
			'(Lsyl lit_zeroIndex (mpbid (La1i (aneq2i (ordLtCongR (ws_lenOf r34x_rFsSeq)))) Lid)))
		(theorem F r34x_rBody ((i set)) #"fe_set (ws_body (fe_fn r34x_rMod i)) = mz"
			'(cases
				(mEqTrd (Lsyl r34t_setBodyEq (mEqTrd r34f_atI (La1i r34x_rF0)))
					(La1i (fex_set ws_getBody fex_sMz))) (Lsyl (r34t_rootI r34x_rValid) (con3 r34x_rLow))))
		(theorem F r34x_rRootK ((d set)) #"fe_root r34x_rMod d -> fex_isK d"
			`(eori (eori (eori ,(fex-inj 1 10) ,(fex-inj 2 10)) ,(fex-inj 3 10)) @ !! eex i @ Lsyl
				,(fex-inj 2 10) (mEqTrd Lid (La1i r34x_rBody))))
		(theorem F r34x_rClosed ((s set)) #"s = fex_KC -> fe_closed r34x_rMod s"
			'(iand (!! iald d @ exp @ mpbird (Lsyl fex_memS anl) (Lsyl r34x_rRootK anr))
				(!! iald c @ !! iald d @ exp @ exp @ mpbird (Lsyl fex_memS anll)
					(sylc fex_succK (mpbid (Lsyl fex_memS anll) anlr) anr))))
		(theorem F r34x_rSubK ((t set) (bound x set)) #"A. x (fe_closed r34x_rMod x -> t es. x) -> fex_isK t"
			'(ax_mp fex_kcSet
				(!! eex s @ exp @ mpbid (Lsyl fex_memS anl)
					(Lmpd (Lsyl r34x_rClosed anl) (Lsyl fex_inst anr)))))
		(theorem F r34x_rNoMem () #"fe_noMem r34x_rMod"
			(list '!! 'ax_gen 'c
				(list 'Lsyl (fex-or (map fex-noMem fex-codes)) '(Lsyl r34x_rSubK (bi1i (!! fev_subAt aux1))))))
		# Label depth 0: the one-row certificate of the empty body
		(theorem F r34x_cap0 () #"fg_capped mz r34f_cert"
			'(!! ax_gen i @ !! ax_gen r @ Lmpd (Lsyl anl (seq_bound r34f_seq)) @ ws_caseStep pZeroNat
				(exp @ mpbird
					(Lsyl fgx_capC (Lmpd anr (Lmpd anl (La1i (ax_mp r34f_seq (ax_mp r34f_nth ws_nthAt))))))
					(La1i
						(mpbir
							(ws_leCong (mEqTr (ws_lenEq (mEqTr (ws_fstEq ws_fstPr) ws_fstPr)) (ws_lenOf (ws_xOneSeq (ws_natSet pZeroNat)))) mEqId)
							(ordLtSuccSelf (pSuccNat pZeroNat))))) (La1i (absurd bytes_noZeroIndex))))
		# The empty body types under any function table `F`
		(theorem F r34x_row0 ((F L R D I class)) #"ws_rowOk F L R D I r34f_row"
			'(ws_rowOkI @ ian (ian (ian fg_tysEmpty fg_tysEmpty) fg_tysEmpty) @ orl @ orl @ orl @ orl @ orl @
				ian (ian mEqId mEqId) (Teqcom ws_lenEmpty)))
		(theorem F r34x_eRows ((F class) (i r set))
			#"bytes_at r34f_cert i r -> ws_rowOk F (ws_app bytes_empty bytes_empty) bytes_empty r34f_cert i r"
			'(Lmpd (Lsyl anl (seq_bound r34f_seq))
				(ws_caseStep pZeroNat (ws_rowOkAt r34f_seq r34f_nth r34x_row0)
					(La1i (absurd bytes_noZeroIndex)))))
		(theorem F r34x_eCert ((F class)) #"ws_cert F (ws_app bytes_empty bytes_empty) bytes_empty r34f_cert"
			'(ian (!! ws_seqEx aux1 r34f_seq) (!! ax_gen i @ !! ax_gen r r34x_eRows)))
		(theorem F r34x_eTyped ((F class)) #"ws_typed F bytes_empty bytes_empty bytes_empty mz mz"
			'(ws_typedI (orl (orl mEqId)) (orl (orl mEqId)) fg_tysEmpty r34f_seq r34x_eCert r34f_nth ws_fstPr))
		(theorem F r34x_eDer ((F class))
			#"fg_der F (ws_app bytes_empty bytes_empty) bytes_empty mz (ws_jdg (seq_cons bytes_empty bytes_empty) mz bytes_empty bytes_empty mz)"
			'(ax_mp
				(iani (iani r34x_eCert r34x_cap0)
					(ax_mp r34f_nth
						(!! eximi aux1 @ !! eximi aux2 @ iand (Lsyl anr anl) (mEqTrd (Lsyl ws_fstEq anr) (La1i ws_fstPr)))))
				(!! fgl_fEx1 aux3 (La1i (ws_seqSet r34f_seq)) (mpbird (Lsyl fgx_derB anr) anl))))
		(theorem F r34x_rDeep () #"fg_deep r34x_rMod mz"
			(mm1-proof
				(let* ((e '(Lsyl r34x_rOne Lid)))
					(refine
						(list '!! 'ax_gen 'i
							(list '!! 'ax_gen 'f
								(list 'mpbird (list 'bitrd (irt-app 'fgl_fDerCong (list 'mEqTrd (list 'Lsyl 'fgx_ltC e) '(La1i (ax_mp ws_getLocals (ax_mp ws_getParams ws_appEq)))) (list 'mEqTrd (list 'Lsyl 'fgk_resEq e) '(La1i ws_getResults)) (list 'mEqTrd (list 'Lsyl 'fgx_jC e) '(La1i (ax_mp ws_getPeak (ax_mp ws_getResults (ax_mp mEqId (ax_mp ws_getBody (ax_mp (ax_mp ws_getResults seq_consCongX) ws_jdgEq)))))))) '(La1i (ax_mp ws_getFuncs fgx_derF))) '(La1i r34x_eDer))))))))
		(theorem F r34x_rDepth () #"r34_depth r34x_rMod = mz"
			'(r34x_depth0 r34x_rValid r34x_rDeep))
		# Budget 2 covers the entry call (cost 2) with room in 64 bits
		(theorem F r34x_rRoom0 () #"fg_room r34x_rMod u2 mz"
			# xs-pf refines the goal itself
			(mm1-proof
				(xs-pf
					'(iani
						(iani (iani (CNAT (u2)) pZeroNat) (CLT (pMul (ms (mz)) (u2)) 18446744073709551616))
						(!! ax_gen i
							(!! ax_gen f (mpbird (Lsyl fes_ltCongL (Taddeq2d (mEqTrd (Lsyl ws_costEq r34x_rOne) (La1i r34f_cost)))) (La1i (CLT (pAdd (u2) (ms (ms (mz)))) 18446744073709551616)))))))))
		# The block list: entry (invoke), `return`, empty code, the call of function 0, the 3 other helpers
		(def F r34x_rb1 () class #"ir_pair (r34_blk r34x_rMod fe_cInvoke) r34f_b0")
		(def F r34x_rb2 () class #"ir_pair (r34_blk r34x_rMod mz) r34x_rb1")
		(def F r34x_rb3 () class #"ir_pair (r34_blk r34x_rMod fe_cRet) r34x_rb2")
		(theorem F r34x_rb1S () #"ir_isSet r34x_rb1"
			'(ir_pairIsSet (r34t_blkS fev_cInvS) r34f_b0S))
		(theorem F r34x_rb2S () #"ir_isSet r34x_rb2"
			'(ir_pairIsSet (r34t_blkS fev_mzS) r34x_rb1S))
		(theorem F r34x_rb3S () #"ir_isSet r34x_rb3"
			'(ir_pairIsSet (r34t_blkS fev_cRetS) r34x_rb2S))
		(theorem F r34x_rNewEmpty () #"~ r34_seen r34x_rb1 mz"
			`(r34f_notSeenCons r34f_b0S fev_mzS fev_cInvS (ir_pairIsSet r34t_S0S r34t_tmplS)
				,(r34f-diff 'fex_opMz 'fex_op 0 16) (r34f_noHelper fev_mzS (orl mEqId))))
		(theorem F r34x_rNewRet () #"~ r34_seen r34x_rb2 fe_cRet"
			`(r34f_notSeenCons r34x_rb1S fev_cRetS fev_mzS (ir_pairIsSet r34t_S0S r34t_tmplS)
				,(r34f-diff 'fex_op 'fex_opMz 17 0) @ r34f_notSeenCons r34f_b0S fev_cRetS fev_cInvS
				(ir_pairIsSet r34t_S0S r34t_tmplS) ,(r34f-diff 'fex_op 'fex_op 17 16)
				(r34f_noHelper fev_cRetS (orr (r34c_prSurj mEqId)))))
		(theorem F r34x_rFirst ()
			#"r34f_reach r34x_rMod (r34_st r34x_rb1 (r34f_push0 (ir_pair mz r34f_wr)) mz)"
			'(r34f_visit r34f_b0S fev_cInvS r34t_wb1S fev_mzS r34f_init r34f_newInvoke r34f_pushInvoke))
		(theorem F r34x_rSecond ()
			#"r34f_reach r34x_rMod (r34_st r34x_rb2 (r34f_push0 (r34f_push0 r34f_wr)) mz)"
			`(r34f_visit r34x_rb1S fev_mzS ,(r34f-zeroes 4 'r34f_wrS) fev_mzS r34x_rFirst r34x_rNewEmpty
				r34f_pushEmpty))
		(theorem F r34x_rSeen2 () #"r34_seen r34x_rb2 mz"
			'(r34_seenNew fev_mzS r34x_rb1S))
		(theorem F r34x_rSeen3 () #"r34_seen r34x_rb3 mz"
			'(r34_seenMono (r34t_blkS fev_cRetS) r34x_rb2S r34x_rSeen2))
		(theorem F r34x_rThird () #"r34f_reach r34x_rMod (r34_st r34x_rb3 (r34f_push0 cz) mz)"
			`(r34f_visit r34x_rb2S fev_cRetS ir_czIsSet fev_mzS
				(r34f_skip4 r34x_rb2S r34f_wrS fev_mzS
					(r34f_skip4 r34x_rb2S ,(r34f-zeroes 4 'r34f_wrS) fev_mzS r34x_rSecond r34x_rSeen2)
					r34x_rSeen2) r34x_rNewRet r34f_pushRet))
		(theorem F r34x_rWorkEmpty () #"r34f_reach r34x_rMod (r34_st r34x_rb3 cz mz)"
			'(r34f_skip4 r34x_rb3S ir_czIsSet fev_mzS r34x_rThird r34x_rSeen3))
		(theorem F r34x_rScan ()
			#"r34_next r34x_rMod (r34_st r34x_rb3 cz mz) = r34_st r34x_rb3 (ir_pair mz cz) (ms mz)"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind (mm1-formula #"r34_I (r34_st r34x_rb3 cz mz) = mz")
								(lambda (%v2) (mm1-have 'i %v2 '(r34_stI r34x_rb3S ir_czIsSet fev_mzS))))
							mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (tac-bind (mm1-formula #"paLT (r34_I (r34_st r34x_rb3 cz mz)) (ws_len (ws_funcs r34x_rMod))") (lambda (%v3) (mm1-have 'lt %v3 '(mpbir (word_ltCongL i) (mpbir (ordLtCongR (ws_lenOf r34x_rFsSeq)) (fgt_zeroLt pZeroNat)))))) mm1-refine-value)
								(lambda (%_) (tac-bind (mm1-refine '(Teqtr (r34_nextP (r34_stW r34x_rb3S ir_czIsSet fev_mzS) lt) (ir_pairEq (r34_stB r34x_rb3S ir_czIsSet fev_mzS) (ir_pairEq (ir_pairEq (mEqTr (r34t_setBodyEq (mEqTr (r34t_fnEq i) r34x_rF0)) (fex_set ws_getBody fex_sMz)) mEqId) (Tsuceq i))))) mm1-refine-value))))))))
		(theorem F r34x_rEndReach () #"r34f_reach r34x_rMod (r34_st r34x_rb3 cz (ms mz))"
			'(r34f_skip r34x_rb3S ir_czIsSet (r34t_msS fev_mzS)
				(r34f_advance r34x_rWorkEmpty
					(r34t_stS r34x_rb3S (ir_pairIsSet fev_mzS ir_czIsSet) (r34t_msS fev_mzS)) r34x_rScan)
				r34x_rSeen3))
		(theorem F r34x_rStopped () #"r34_fin r34x_rMod = r34_st r34x_rb3 cz (ms mz)"
			'(r34f_stop r34x_rEndReach
				(iani (r34_stW r34x_rb3S ir_czIsSet (r34t_msS fev_mzS))
					(mtbir (word_ltCongL (r34_stI r34x_rb3S ir_czIsSet (r34t_msS fev_mzS)))
						(mtbir (ordLtCongR (ws_lenOf r34x_rFsSeq)) (ordIrrefl (pSuccNat pZeroNat)))))))
		(theorem F pub r34x_rListing () #"r34_blocks r34x_rMod = ir_pair (r34_entry r34x_rMod) r34x_rb3"
			'(ir_pairEq mEqId
				(mEqTr (bkS_ffstCong r34x_rStopped) (r34_stB r34x_rb3S ir_czIsSet (r34t_msS fev_mzS)))))
		# Zero pages and no data: the memory is empty, the data fits, and boot invokes function 0
		(theorem F r34x_size ((Fs class)) #"pNat (ws_memSize (ws_module Fs mz bytes_empty))"
			'(pMulNat (mpbir (bNatCong ws_getPages) pZeroNat) tu10000))
		(theorem F r34x_memS ((Fs class))
			#"ws_isSet (ws_image bytes_empty (ws_memSize (ws_module Fs mz bytes_empty)))"
			'(mpbir
				(ws_isSetCong
					(mEqTr
						(ws_appEq mEqId
							(ws_repEq
								(mEqTr (ws_minusEqN ws_lenEmpty) (ws_minusOf pZeroNat r34x_size (Dadd01 (La1i r34x_size) tru)))))
						(ws_appEmptyL (ws_repSeqZ r34x_size)))) (ws_seqSet (ws_repSeqZ r34x_size))))
		(theorem F r34x_fitsE ((Fs class)) #"ws_fits (ws_module Fs mz bytes_empty)"
			'(mpbir (ws_leCong (mEqTr (ws_lenEq ws_getData) ws_lenEmpty) mEqId) (fgt_zeroLt r34x_size)))
		(theorem F r34x_bootE ((Fs Args class))
			#"ws_boot (ws_module Fs mz bytes_empty) Args = ws_run fe_cInvoke Args bytes_empty mz mz mz (ws_image bytes_empty (ws_memSize (ws_module Fs mz bytes_empty)))"
			'(mEqTr (ws_bootAccept r34x_fitsE)
				(ws_runEq mEqId mEqId mEqId mEqId mEqId mEqId (ws_imageEqD ws_getData))))
		# Slot total 20 + 72 + 101 + 168 + 86 + 103 + 105 = 655. R3.4a's `r34f-spine` for the invoke template: `tm-par`
		# (`tm-is`'s leaf table) arrives empty in this file, so the leaves `tm-is` cannot unfold are given here
		(define (r34x-is e)
			(mm1-lazy
				(let* ((e (if (mm1-atom? e) (list e) e)))
					(let* ((f (car e)))
						(if (mm1-equal? f 'fe_cInvoke) (tac-return 'fev_cInvS)
							(if (mm1-equal? f 'tmInvoke_n1_0) (tac-return 'tmInvoke_s1_0)
								(if (mm1-equal? f 'ir_pair) (tac-bind (r34x-is (nth 1 e)) (lambda (%v8) (tac-bind (r34x-is (nth 2 e)) (lambda (%v9) (tac-return (list 'ir_pairIsSet %v8 %v9)))))) (if (mm1-truthy (xs-mem f xs-isNum)) (tac-bind (xs-cnat e) (lambda (%v10) (tac-return (list 'xi_natSet %v10)))) (tac-bind (sem-unfold f (cdr e)) (lambda (%v11) (r34x-is %v11)))))))))))
		(define (r34x-leaf shape d)
			(mm1-lazy
				(let ((%m22 shape))
					(cond
						((and (mm1-pair? %m22) (mm1-equal? (car %m22) 'ir_op) (mm1-pair? (cdr %m22))
								(mm1-pair? (car (cdr %m22))) (mm1-equal? (car (car (cdr %m22))) 'ir_fAddr)
								(mm1-pair? (cdr (car (cdr %m22)))) (mm1-pair? (cdr (cdr (car (cdr %m22)))))
								(mm1-null? (cdr (cdr (cdr (car (cdr %m22)))))) (mm1-pair? (cdr (cdr %m22)))
								(mm1-pair? (cdr (cdr (cdr %m22)))) (mm1-null? (cdr (cdr (cdr (cdr %m22))))))
							(let*
								((v (car (cdr (car (cdr %m22))))) (s (car (cdr (cdr (car (cdr %m22)))))) (a (car (cdr (cdr %m22)))) (k (car (cdr (cdr (cdr %m22))))))
								(tac-bind (tac-bind (r34x-is v) (lambda (%v24) (tac-bind (r34x-is s) (lambda (%v25) (tac-bind (r34x-is k) (lambda (%v26) (tac-return (list 'r34f_szAd %v24 %v25 %v26 d)))))))) (lambda (%v27) (tac-return (list 2 %v27))))))
						((and (mm1-pair? %m22) (mm1-equal? (car %m22) 'ir_jmp) (mm1-pair? (cdr %m22))
								(mm1-pair? (cdr (cdr %m22))) (mm1-null? (cdr (cdr (cdr %m22)))))
							(let* ((x (car (cdr %m22))) (a (car (cdr (cdr %m22)))))
								(let ((v (r34f-vec a))) (let ((n (xs-len v))) (tac-bind (tac-bind (tac-bind (r34x-is x) (lambda (%v29) (tac-bind (r34x-is a) (lambda (%v30) (tac-bind (tac-bind (xs-list xs-no v) (lambda (%v28) (tac-return (list 'xi_listLen %v28)))) (lambda (%v31) (tac-return (list 'r34f_szJmp %v29 %v30 %v31 d)))))))) (lambda (%v32) (tac-return (list 'Teqtr %v32 (list 'Teqtr (list 'Taddeq1 (bkM-mul 4 n)) (bkM-add (* 4 n) 2)))))) (lambda (%v33) (tac-return (list (+ (* 4 n) 2) %v33))))))))
						(else (mm1-error "match: no arm matches" %m22))))))
		(define (r34x-spine tag hs i acc)
			(mm1-lazy
				(tac-bind (r34f-shape tag i 0)
					(lambda (e)
						(let ((d (cons (r34f-name tag "d" i 0) hs)))
							(tac-bind
								(tac-bind (r34x-leaf e d) (lambda (%v40) (tac-return (r34f-sum 0 'xi_gSz '(0 xi_sumZero) %v40))))
								(lambda (r) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (mm1-map (mm1-efn r34x-is) (cdr e)) (lambda (%v42) (tac-return (cons (let ((%m40 (car e))) (cond ((mm1-equal? %m40 'ir_op) 'xi_nBrO) ((mm1-equal? %m40 'ir_jmp) 'xi_nBrJ) (else (error "match: no arm matches" %m40)))) %v42)))) (lambda (%v43) (tac-return (list 'mt (list 'bi1i (list 'xi_k_bk_isBr_0 d)) %v43)))) (lambda (%v44) (tac-return (list 'iani %v44 'mEqId)))) (lambda (%v45) (tac-return (list 'orl %v45)))) (lambda (gl) (let ((s (r34f-sum i 'xi_gGsz acc (list (car r) (list 'Teqtr (list 'xi_k_bk_ns_3 (list 'xi_glUniq gl)) (nth 1 r)))))) (if (mm1-equal? (car e) 'ir_jmp) (tac-return (list 'Teqtr (list 'xi_k_bk_gs_2 (list 'Teqtr (list 'Tsuceq (cons (string->symbol (string-append "tm" tag "_nsp")) hs)) (bkM-suc i))) (nth 1 s))) (r34x-spine tag hs (+ i 1) s))))))))))))
		(theorem F r34x_bszInvoke
			((L J V class) (sV #"ir_isSet V") (ha #"bk_at L J = ir_block V fe_S0 fe_tInvoke"))
			#"bk_bsz L J = Tb0 (Tb0 (Tb1 (Tb0 u1)))"
			(mm1-proof
				(tac-bind (r34x-spine "Invoke" '(sV ha) 0 '(0 xi_sumZero)) (lambda (%v46) (r34d-by %v46)))))
		(define (r34x-tails es)
			(if (mm1-null? es) '(ir_czIsSet)
				(let* ((t (r34x-tails (cdr es)))) (cons (list 'ir_pairIsSet (car es) (car t)) t))))
		(define (r34x-at lst es j) (list 'Teqtr (list 'xi_k_bk_at_0 lst) (xs-atP (list es (r34x-tails es)) j)))
		(define (r34x-term lst es j eq)
			(list 'Teqtr (r34x-at lst es j) (list 'ir_pairEq 'mEqId (list 'ir_pairEq 'mEqId eq))))
		(define (r34x-nb lst es n)
			(list 'Teqtr (list 'xi_k_bk_len_0 lst) (list 'xi_listLen (xs-listP (list es (r34x-tails es)) n))))
		(define (r34x-total nb sizes names)
			(mm1-lazy
				(r34d-by
					(list 'Teqtr (list 'xi_k_bk_bs_1 nb)
						(nth 1
							(foldl (xs-range 0 (xs-len sizes)) '(0 xi_sumZero)
								(lambda (p j) (r34f-sum j 'xi_gBsz p (list (nth j sizes) (nth j names))))))))))
		(define r34x-rEls
			'(r34t_entS (r34t_blkS fev_cRetS) (r34t_blkS fev_mzS) (r34t_blkS fev_cInvS) r34t_hzS r34t_hcS
				r34t_hrS))
		(theorem F r34x_rNb () #"bk_nb (r34_blocks r34x_rMod) = Tb1 (Tb1 u1)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (r34x-nb 'r34x_rListing r34x-rEls 7)))
		(theorem F r34x_rS0 () #"bk_bsz (r34_blocks r34x_rMod) mz = Tb0 (Tb0 (Tb1 (Tb0 u1)))"
			(with-dummies (aux1)
				(list 'r34x_bszInvoke 'r34t_aEntS (r34x-term 'r34x_rListing r34x-rEls 0 '(ws_ifT r34x_fitsE)))))
		(theorem F r34x_rS1 () #"bk_bsz (r34_blocks r34x_rMod) u1 = Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 u1)))))"
			(with-dummies (aux1 aux2)
				(list 'r34f_bszRet 'fev_cRetS
					(r34x-term 'r34x_rListing r34x-rEls 1 '(fg_tmplRet fev_mzS fev_mzS)))))
		(theorem F r34x_rS2 () #"bk_bsz (r34_blocks r34x_rMod) u2 = Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 u1)))))"
			(with-dummies (aux1 aux2 aux3) (list 'r34f_bszEnd 'fev_mzS (r34x-term 'r34x_rListing r34x-rEls 2 'fg_tmplEnd))))
		(theorem F r34x_rS3 ()
			#"bk_bsz (r34_blocks r34x_rMod) (Tb1 u1) = Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb0 u1))))))"
			(with-dummies (aux1 aux2 aux3 aux4)
				(list 'r34f_bszCall 'fev_cInvS 'fev_setS 'fev_setS 'fev_setS 'fev_setS 'fev_setS 'fev_mzS
					(r34x-term 'r34x_rListing r34x-rEls 3 '(fg_tmplCall fev_mzS fev_mzS r34x_rF0 ws_prNe)))))
		(theorem F r34x_rS4 () #"bk_bsz (r34_blocks r34x_rMod) u4 = Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 u1)))))"
			(with-dummies (aux1 aux2 aux3 aux4 aux5) (list 'r34f_bszZf 'r34t_aZfS (r34x-at 'r34x_rListing r34x-rEls 4))))
		(theorem F r34x_rS5 ()
			#"bk_bsz (r34_blocks r34x_rMod) (Tb1 u2) = Tb1 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 u1)))))"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (list 'r34f_bszCp 'r34t_aCpS (r34x-at 'r34x_rListing r34x-rEls 5))))
		(theorem F r34x_rS6 ()
			#"bk_bsz (r34_blocks r34x_rMod) (Tb0 (Tb1 u1)) = Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 u1)))))"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (list 'r34f_bszHRet 'r34t_aRetS (r34x-at 'r34x_rListing r34x-rEls 6))))
		(theorem F r34x_rTotal ()
			#"bk_total (r34_blocks r34x_rMod) = Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))))))"
			(mm1-proof
				(r34x-total 'r34x_rNb '(20 72 101 168 86 103 105)
					'(r34x_rS0 r34x_rS1 r34x_rS2 r34x_rS3 r34x_rS4 r34x_rS5 r34x_rS6))))
		(theorem F r34x_rLayout ()
			#"paLT (bk_ca (r34_blocks r34x_rMod) (bk_ncells (r34_data r34x_rMod bytes_empty u2 (Tb1 u1)))) u80000000"
			(mm1-proof
				(xs-pf
					'(r34x_fits r34x_rTotal r34x_cellCount
						(CLT
							(pAdd
								(pAdd (pAdd (x_entry) (x_lenMov)) (pMul (bk_ten) (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (mz)))))))))))))
								(pMul (u8) (r34x_cells))) 2147483648)))))
		(theorem F pub r34x_rInput () #"r34b_input r34x_rMod bytes_empty u2 (Tb1 u1)"
			'(iani
				(iani
					(iani (iani (iani r34x_rValid r34x_rNoMem) (r34_room r34x_rValid r34x_rDeep r34x_rRoom0))
						r34x_rArgs) r34x_k3) r34x_rLayout))
		(theorem F pub r34x_rCap () #"r34b_cap r34x_rMod u2 (Tb1 u1)"
			(mm1-proof (xs-pf '(r34x_capOf r34x_rDepth r34x_pw3 (CLT (u2) 8) (CLT (pMul (ms (mz)) (u2)) 8)))))
		# The WASM run: call function 0 (cost 2, within budget 2), its body ends, the host frame ends
		(define (r34x-setp mem e)
			(mm1-lazy
				(let ((%m53 e))
					(cond
						((and (mm1-pair? %m53) (mm1-equal? (car %m53) 'mz) (mm1-null? (cdr %m53)))
							(tac-return '(ws_natSet pZeroNat)))
						((and (mm1-pair? %m53) (mm1-equal? (car %m53) 'bytes_empty) (mm1-null? (cdr %m53)))
							(tac-return '(ws_natSet pZeroNat)))
						((and (mm1-pair? %m53) (mm1-equal? (car %m53) 'ms) (mm1-pair? (cdr %m53))
								(mm1-null? (cdr (cdr %m53))))
							(tac-bind (ws-natp e) (lambda (%v55) (tac-return (list 'ws_natSet %v55)))))
						((and (mm1-pair? %m53) (mm1-equal? (car %m53) 'ws_pr) (mm1-pair? (cdr %m53))
								(mm1-pair? (cdr (cdr %m53))) (mm1-null? (cdr (cdr (cdr %m53)))))
							(let* ((a (car (cdr %m53))) (b (car (cdr (cdr %m53)))))
								(tac-bind (r34x-setp mem a) (lambda (%v56) (tac-bind (r34x-setp mem b) (lambda (%v57) (tac-return (list 'ws_prSet %v56 %v57))))))))
						((and (mm1-pair? %m53) (mm1-equal? (car %m53) 'seq_cons) (mm1-pair? (cdr %m53))
								(mm1-pair? (cdr (cdr %m53))) (mm1-null? (cdr (cdr (cdr %m53)))))
							(tac-bind (ws-seqp e) (lambda (%v58) (tac-return (list 'ws_seqSet %v58)))))
						((and (mm1-pair? %m53) (mm1-null? (cdr %m53)))
							(let* ((f (car %m53)))
								(if (mm1-equal? f (car mem)) (tac-return (nth 1 mem)) (tac-bind (ws-unfold e) (lambda (%v59) (r34x-setp mem %v59))))))
						(#true (tac-bind (ws-unfold e) (lambda (%v60) (r34x-setp mem %v60))))
						(else (mm1-error "match: no arm matches" %m53))))))
		(define-values (r34x-path r34x-pathR)
			(letrec
				((r34x-path
						(lambda (mem start es ts)
							(mm1-lazy
								(tac-bind (tac-bind (r34x-setp mem start) (lambda (%v63) (tac-return (list 'ws_stepsRefl %v63)))) (lambda (%v64) (r34x-pathR mem %v64 es ts))))))
					(r34x-pathR
						(lambda (mem acc es ts)
							(mm1-lazy
								(if (mm1-null? es) (tac-return acc) (tac-bind (tac-bind (r34x-setp mem (car ts)) (lambda (%v67) (tac-return (list 'ws_stepsNext acc (list 'ws_runEdge (car es)) %v67)))) (lambda (%v68) (r34x-pathR mem %v68 (cdr es) (cdr ts)))))))))
				(values r34x-path r34x-pathR)))
		(def F r34x_frame () class #"ws_cons (ws_frame mz mz bytes_empty bytes_empty mz mz) mz")
		(def F r34x_r0 () class #"ws_run fe_cInvoke bytes_empty bytes_empty mz mz mz r34x_rMem")
		(def F r34x_r1 () class #"ws_run mz bytes_empty bytes_empty mz r34x_frame (ms (ms mz)) r34x_rMem")
		(def F r34x_r2 () class #"ws_run mz bytes_empty bytes_empty mz mz mz r34x_rMem")
		# A function without parameters or locals and with peak 0 costs 2 slots
		(theorem F r34x_cost ((Bd class))
			#"ws_cost (ws_func bytes_empty bytes_empty bytes_empty Bd mz) = ms (ms mz)"
			'(mEqTr ws_costFunc @ mEqTr
				(pAddEq
					(mEqTr (pAddEq (mEqTr (pAddEq ws_lenEmpty ws_lenEmpty) (Tadd02 pZeroNat)) mEqId)
						(Tadd02 pZeroNat)) mEqId) (Tadd01 (pSuccNat (pSuccNat pZeroNat)))))
		(theorem F r34x_callFree ((B U Bd class) (hb #"ws_le (pAdd U (ms (ms mz))) B"))
			#"ws_le (pAdd U (ws_cost (ws_func bytes_empty bytes_empty bytes_empty Bd mz))) B"
			'(mpbir (ws_leCong (pAddEq mEqId r34x_cost) mEqId) hb))
		# Entering such a function from a state with no operands
		(theorem F r34x_enter
			((M B I R V L F U Mem Bd class)
				(hf #"ws_at (ws_funcs M) I = ws_func bytes_empty bytes_empty bytes_empty Bd mz")
				(hb #"ws_le (pAdd U (ms (ms mz))) B"))
			#"ws_next M B (ws_run (ws_cons (ws_inst ws_tCall I) R) bytes_empty V L F U Mem) = ws_run Bd bytes_empty bytes_empty mz (ws_cons (ws_frame mz R bytes_empty V L U) F) (pAdd U (ms (ms mz))) Mem"
			'(mEqTr (ws_doCall ws_runLive ws_getCode) @ mEqTr
				(ws_ruleCall hf (mpbir (ws_leCong ws_lenEmpty ws_lenEmpty) (ordLtSuccSelf pZeroNat))
					(r34x_callFree hb)) @ ws_runEq mEqId mEqId
				(mEqTr
					(ws_appEq
						(mEqTr (ws_revEq (mEqTr (ws_takeEq mEqId ws_lenEmpty) ws_takeZero)) fgt_revEmpty)
						(mEqTr (ws_repEq ws_lenEmpty) ws_repZero)) (ws_appEmptyR (! seq_emptySeq seq_univ)))
				mEqId
				(ws_prEq
					(ws_frameEq ws_lenEmpty mEqId
						(mEqTr (ws_dropEq mEqId ws_lenEmpty) (ws_dropAll (! seq_emptySeq seq_univ))) mEqId
						mEqId mEqId) mEqId) (pAddEq mEqId r34x_cost) mEqId))
		# The end of the empty body returns to the caller's frame with no results
		(theorem F r34x_leave ((M B R V L F U U2 Mem class))
			#"ws_next M B (ws_run mz bytes_empty bytes_empty mz (ws_cons (ws_frame mz R bytes_empty V L U) F) U2 Mem) = ws_run R bytes_empty V L F U Mem"
			'(mEqTr (ws_doEnd ws_runLive ws_getCode) @ mEqTr (ws_ruleEndFrame ws_lenEmpty) @ mEqTr
				(ws_ruleReturnFrame (mpbir (ws_leCong mEqId ws_lenEmpty) (ordLtSuccSelf pZeroNat))) @ ws_runEq
				mEqId (mEqTr (ws_appEq ws_takeZero mEqId) (ws_appEmptyR (! seq_emptySeq seq_univ))) mEqId
				mEqId mEqId mEqId mEqId))
		(theorem F r34x_done ((M B K V U Mem class)) #"ws_next M B (ws_run mz K V mz mz U Mem) = ws_ok K Mem"
			'(mEqTr (ws_doEnd ws_runLive ws_getCode) ws_ruleEndRoot))
		(theorem F r34x_stepsK ((M B K K2 S T class))
			#"K = K2 -> (ws_steps M B K S T <-> ws_steps M B K2 S T)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (ws-cw '(ws_steps M B K S T) 'K))))
		(theorem F r34x_stepsT ((M B K S T T2 class))
			#"T = T2 -> (ws_steps M B K S T <-> ws_steps M B K S T2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (ws-cw '(ws_steps M B K S T) 'T))))
		# A run of `N` steps from boot to a return with results `K` and memory `Mem`
		(theorem F r34x_retOf
			((M B Args K S Mem N class) (bound k set) (hb #"ws_boot M Args = S") (sk #"ws_isSet K")
				(sm #"ws_isSet Mem") (sn #"pNat N") (h #"ws_steps M B N S (ws_ok K Mem)"))
			#"E. k fe_wRet M B Args k"
			'(ax_mp sk @ !! eximi k @ mpi (xi_natSet sn) @ !! eximd n @ exp @ mpi sm @ !! eximd m @ exp @
				mpbird
				(bitrd (Lsyl r34x_stepsK anlr)
					(Lsyl r34x_stepsT (sylc ws_prEq (La1i mEqId) (sylc ws_prEq anll anr))))
				(La1i (mpbir (ws_stepsCongS hb) h))))
		(theorem F r34x_rE1 () #"ws_next r34x_rMod u2 r34x_r0 = r34x_r1"
			(mm1-proof
				(xs-pf
					'(mEqTr (r34x_enter r34x_rF0 (CLT (pAdd (mz) (ms (ms (mz)))) 3))
						(ws_runEq mEqId mEqId mEqId mEqId mEqId
							(Dadd01 (La1i (pSuccNat (pSuccNat pZeroNat))) tru) mEqId)))))
		(theorem F r34x_rE2 () #"ws_next r34x_rMod u2 r34x_r1 = r34x_r2"
			'r34x_leave)
		(theorem F r34x_rE3 () #"ws_next r34x_rMod u2 r34x_r2 = ws_ok bytes_empty r34x_rMem"
			'r34x_done)
		(theorem F r34x_rSteps ()
			#"ws_steps r34x_rMod u2 (ms (ms (ms mz))) r34x_r0 (ws_ok bytes_empty r34x_rMem)"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(r34x-path '(r34x_rMem r34x_memS) '(r34x_r0) '(r34x_rE1 r34x_rE2 r34x_rE3)
								'((r34x_r1) (r34x_r2) (ws_ok (bytes_empty) (r34x_rMem))))
							(lambda (%v71) (mm1-refine %v71))) mm1-refine-value))))
		# WASM returns with no results under budget 2
		(theorem F pub r34x_rRet ((bound k set)) #"E. k fe_wRet r34x_rMod u2 bytes_empty k"
			'(r34x_retOf r34x_bootE (ws_natSet pZeroNat) r34x_memS (pSuccNat (pSuccNat (pSuccNat pZeroNat)))
				r34x_rSteps))
		(theorem F r34x_retG ((p r bit set))
			#"p = x_entry /\ r = mz /\ bit = mz -> bkB_nativeExit (r34b_y r34x_rMod bytes_empty u2 (Tb1 u1)) p r bit"
			'(Lmpd anl
				(Lmpd (Lsyl orl (iand anr (La1i (!! r34x_rRet aux1)))) (La1i (r34x_exitOf r34x_rInput r34x_rCap)))))
		# Fixture 1 (exit-0 return): from the loaded start the image of the returning module exits with status 0 and no
		# event
		(theorem F pub r34x_ret ((bound p r bit set))
			#"E. p E. r E. bit ((p = x_entry /\ r = mz /\ bit = mz) /\ bkB_nativeExit (r34b_y r34x_rMod bytes_empty u2 (Tb1 u1)) p r bit)"
			'(r34x_closedOf fev_mzS r34x_retG))))
