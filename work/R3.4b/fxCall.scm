# Transpiled once from R3.4b/fxCall.mm1 at d09142bf0df9; this is the source
(define-library (R3.4b fxCall)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.4b fxRet) F) R3.4b/fxRet:)
		(only (R3.1.1 stage R2.2-zf.1b validation example) ws-xnth ws-xseq ws-xset)
		(only (R3.1.2 fe xblocks) fex-inj)
		(only (R3.1.2 fe xcompile) fex-cc fex-cw fex-negX fex-noMem fex-or)
		(only (R3.2.2 stage R2.3.2b yair irTyping) irt-app)
		(only (R3.2.3 x xsLib) xs-pf xs-pf-2)
		(only (R3.4a fixP) r34f-push)
		(only (R3.4a fixT) r34f-diff r34f-zeroes)
		(only (R3.4b fxRet) r34x-at r34x-nb r34x-path r34x-term r34x-total))
	(export F r34x-sc r34x-cEls)
	(begin
		(define F (unit "R3.4b/fxCall"))
		(import-unit F R3.4b/fxRet:F)
		# Fixtures 3 and 4: function 0 calls function 1 (the empty function) and returns; zero pages, no data
		(def F r34x_cC () class #"ws_cons (ws_inst ws_tCall (ms mz)) mz")
		(def F r34x_g () class #"ws_func bytes_empty bytes_empty bytes_empty r34x_cC mz")
		(def F r34x_cFs () class #"seq_cons r34x_g (seq_cons r34f_fn bytes_empty)")
		(def F r34x_cMod () class #"ws_module r34x_cFs mz bytes_empty")
		(def F r34x_cMem () class #"ws_image bytes_empty (ws_memSize r34x_cMod)")
		# Validation: the certificate of `r34x_g` is the empty rest, then `call 1`
		(def F r34x_cR1 () class
			#"ws_pr (ws_jdg (seq_cons bytes_empty bytes_empty) r34x_cC bytes_empty bytes_empty mz) (ws_aux ws_tCall (ms mz) mz bytes_empty bytes_empty mz mz r34f_fn)")
		(def F r34x_cD () class #"seq_cons r34f_row (seq_cons r34x_cR1 bytes_empty)")
		(theorem F r34x_cCS () #"ws_isSet r34x_cC"
			(mm1-proof (ws-xset 'r34x_cC)))
		(theorem F r34x_gS () #"ws_isSet r34x_g"
			(mm1-proof (ws-xset 'r34x_g)))
		(theorem F r34x_cFsSeq () #"seq_of r34x_cFs (ms (ms mz)) seq_univ"
			(mm1-proof (ws-xseq 'r34x_cFs)))
		(theorem F r34x_cFsSeqM () #"seq_of (ws_funcs r34x_cMod) (ms (ms mz)) seq_univ"
			'(mpbir (seq_ofCong ws_getFuncs) r34x_cFsSeq))
		(theorem F r34x_cDSeq () #"seq_of r34x_cD (ms (ms mz)) seq_univ"
			(mm1-proof (ws-xseq 'r34x_cD)))
		(theorem F r34x_cN0 () #"ws_nth r34x_cFs mz r34x_g"
			(mm1-proof (ws-xnth 'r34x_cFs 0)))
		(theorem F r34x_cN1 () #"ws_nth r34x_cFs (ms mz) r34f_fn"
			(mm1-proof (ws-xnth 'r34x_cFs 1)))
		(theorem F r34x_cD0 () #"ws_nth r34x_cD mz r34f_row"
			(mm1-proof (ws-xnth 'r34x_cD 0)))
		(theorem F r34x_cD1 () #"ws_nth r34x_cD (ms mz) r34x_cR1"
			(mm1-proof (ws-xnth 'r34x_cD 1)))
		(theorem F r34x_cOk1 ()
			#"ws_rowOk r34x_cFs (ws_app bytes_empty bytes_empty) bytes_empty r34x_cD (ms mz) r34x_cR1"
			'(ws_rowOkI @ ws_ruleSimpleI fg_tysEmpty fg_tysEmpty fg_tysEmpty
				(orl @ orl @ orl @ orr @ ian
					(ian (ian mEqId r34x_cN1) (Teqcom (mEqTr (ws_appEq ws_getParams mEqId) ws_xAppE)))
					(Teqcom (mEqTr (ws_appEq ws_getResults mEqId) ws_xAppE)))
				(ws_beforeI r34x_cD0 (ordLtSuccSelf pZeroNat) ws_fstPr)
				(Teqcom (mEqTr (ws_maxEq ws_lenEmpty mEqId) (ws_ifF (ordIrrefl pZeroNat))))))
		(theorem F r34x_cRows ((i r set))
			#"bytes_at r34x_cD i r -> ws_rowOk r34x_cFs (ws_app bytes_empty bytes_empty) bytes_empty r34x_cD i r"
			'(Lmpd (Lsyl anl (seq_bound r34x_cDSeq))
				(ws_caseStep (pSuccNat pZeroNat) (ws_rowOkAt r34x_cDSeq r34x_cD1 r34x_cOk1)
					(ws_caseStep pZeroNat (ws_rowOkAt r34x_cDSeq r34x_cD0 r34x_row0)
						(La1i (absurd bytes_noZeroIndex))))))
		(theorem F r34x_cCert () #"ws_cert r34x_cFs (ws_app bytes_empty bytes_empty) bytes_empty r34x_cD"
			'(ian (!! ws_seqEx aux1 r34x_cDSeq) (!! ax_gen i @ !! ax_gen r r34x_cRows)))
		(theorem F r34x_gTyped () #"ws_typed r34x_cFs bytes_empty bytes_empty bytes_empty r34x_cC mz"
			'(ws_typedI (orl (orl mEqId)) (orl (orl mEqId)) fg_tysEmpty r34x_cDSeq r34x_cCert r34x_cD1
				ws_fstPr))
		# Every function of the module is `r34x_g` or the empty function
		(theorem F r34x_cWhich ((i f set)) #"bytes_at (ws_funcs r34x_cMod) i f -> f = r34x_g \/ f = r34f_fn"
			(let* ((nth (lambda (n) (list 'mpbir '(ws_nthCongL ws_getFuncs) n))))
				(list 'Lmpd '(Lsyl anl (seq_bound r34x_cFsSeqM))
					(list 'ws_caseStep '(pSuccNat pZeroNat)
						(list 'exp
							(list 'Lsyl 'orr
								(list 'sylc (list 'ws_nthAt (nth 'r34x_cN1) 'r34x_cFsSeqM) 'anl 'anr)))
						(list 'ws_caseStep 'pZeroNat
							(list 'exp
								(list 'Lsyl 'orl (list 'sylc (list 'ws_nthAt (nth 'r34x_cN0) 'r34x_cFsSeqM) 'anl 'anr)))
							'(La1i (absurd bytes_noZeroIndex)))))))
		(theorem F pub r34x_cValid () #"ws_valid r34x_cMod"
			(mm1-proof
				(let*
					((ok
							(lambda (t)
								(list 'mpbird '(Lsyl ws_funcOkEq (iand (La1i ws_getFuncs) Lid)) (list 'La1i (list 'ws_funcOkI t))))))
					(refine
						(list 'iani
							'(iani
								(iani (iani (mtbir (Teqeq1 ws_getFuncs) (ws_consNe r34x_gS)) (mpbir (ws_leCong ws_getPages mEqId) (fgt_zeroLt tu10000))) (!! ws_bytesEx aux1 ws_getData bytes_emptySeq))
								(ws_seqEx r34x_cFsSeqM))
							(list '!! 'ax_gen 'i
								(list '!! 'ax_gen 'f (list 'Lsyl (list 'eori (ok 'r34x_gTyped) (ok 'r34x_eTyped)) 'r34x_cWhich))))))))
		(theorem F r34x_cF0 () #"fe_fn r34x_cMod mz = r34x_g"
			'(mEqTr (ws_atEq ws_getFuncs mEqId) (ws_atCons0 r34x_gS (ws_xOneSeq r34f_fnS))))
		(theorem F r34x_cF1 () #"fe_fn r34x_cMod (ms mz) = r34f_fn"
			'(mEqTr (ws_atEq ws_getFuncs mEqId)
				(mEqTr (ws_atConsS pZeroNat (ws_xOneSeq r34f_fnS))
					(ws_atCons0 r34f_fnS (! seq_emptySeq seq_univ)))))
		(theorem F r34x_cArgs () #"fg_stk (ws_params (fe_fn r34x_cMod mz)) bytes_empty"
			'(mpbir (fgx_stkA (mEqTr (ws_fstEq r34x_cF0) ws_getParams)) fg_stkEmpty))
		# No memory opcode: the reachable codes are among `invoke`, empty, `return`, `call 1`
		(def F r34x_isK ((A class)) wff #"A = fe_cInvoke \/ A = mz \/ A = fe_cRet \/ A = r34x_cC")
		(def F r34x_KC ((dummy t set)) class #"{t | r34x_isK t}")
		(theorem F r34x_isKCong ((A B class)) #"A = B -> (r34x_isK A <-> r34x_isK B)"
			(mm1-proof (fex-cw '(r34x_isK A) '((A Lid)))))
		(theorem F r34x_inKC ((d set)) #"d ec. r34x_KC <-> r34x_isK d"
			'(!! clabE aux1 (Lsyl r34x_isKCong (bi2i mSetEq))))
		(theorem F r34x_memK ((s d set)) #"s = r34x_KC -> (d es. s <-> r34x_isK d)"
			'(syl5bbr mMember (bitrd bCEval (La1i r34x_inKC))))
		(theorem F r34x_kcSet ((bound s set)) #"E. s s = r34x_KC"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(tac-bind (ws-xset 'fe_cRet)
						(lambda (%u2)
							(tac-return
								`(!! eex U (Lsyl (! bsSep r34x_KC U s t) (!! alimi t (imim1i (bi1i r34x_inKC)))) (fex_hGrow (fex_hGrow (fex_hGrow (fex_hBase fex_sInvoke) fex_sMz) ,%u2) r34x_cCS))))))))
		(theorem F r34x_cLow ((i set)) #"word_below (ws_len (ws_funcs r34x_cMod)) i -> i = mz \/ i = ms mz"
			'(Lsyl (eori orr (Lsyl orl lit_zeroIndex))
				(Lsyl (ws_belowSucc (pSuccNat pZeroNat))
					(mpbid (La1i (aneq2i (ordLtCongR (ws_lenOf r34x_cFsSeqM)))) Lid))))
		(theorem F r34x_cBody ((i set))
			#"fe_set (ws_body (fe_fn r34x_cMod i)) = r34x_cC \/ fe_set (ws_body (fe_fn r34x_cMod i)) = mz"
			'(cases
				(Lsyl
					(eori
						(Lsyl orl
							(mEqTrd (Lsyl r34t_setBodyEq (mEqTrd r34f_atI (La1i r34x_cF0)))
								(La1i (fex_set ws_getBody r34x_cCS))))
						(Lsyl orr
							(mEqTrd (Lsyl r34t_setBodyEq (mEqTrd r34f_atI (La1i r34x_cF1)))
								(La1i (fex_set ws_getBody fex_sMz))))) r34x_cLow)
				(Lsyl orr (r34t_rootI r34x_cValid))))
		(theorem F r34x_cRootK ((d set)) #"fe_root r34x_cMod d -> r34x_isK d"
			`(eori (eori (eori ,(fex-inj 1 4) ,(fex-inj 2 4)) ,(fex-inj 3 4)) @ !! eex i @ Lmpd
				(La1i r34x_cBody) @ eord (exp @ Lsyl ,(fex-inj 4 4) (sylc Teqtr anl anr))
				(exp @ Lsyl ,(fex-inj 2 4) (sylc Teqtr anl anr))))
		(define (r34x-sc op k rest)
			(list 'eori
				(list 'eori
					(list 'eori (list 'Lsyl (fex-inj 2 4) (list 'mEqTrd 'Lid (list 'La1i rest)))
						(list 'Lsyl (list 'absurd (fex-negX op k '(12 13))) 'anl))
					(list 'Lsyl (list 'absurd (fex-negX op k '(15))) 'anl))
				(list 'Lsyl (list 'absurd (fex-negX op k '(14))) 'anll)))
		(theorem F r34x_scInvoke ((d set)) #"fe_succ fe_cInvoke d -> r34x_isK d"
			(r34x-sc 'fex_op 16 '(fex_set fex_rest fex_sMz)))
		(theorem F r34x_scMz ((d set)) #"fe_succ mz d -> r34x_isK d"
			(r34x-sc 'fex_opMz 0 '(fex_set fex_sndMz fex_sMz)))
		(theorem F r34x_scRet ((d set)) #"fe_succ fe_cRet d -> r34x_isK d"
			(r34x-sc 'fex_op 17 '(fex_set fex_rest fex_sMz)))
		(theorem F r34x_scC ((d set)) #"fe_succ r34x_cC d -> r34x_isK d"
			(r34x-sc 'fex_op 16 '(fex_set fex_rest fex_sMz)))
		(theorem F r34x_succK ((c d set)) #"r34x_isK c -> fe_succ c d -> r34x_isK d"
			(fex-or
				(map (lambda (s) (list 'exp (list 'Lsyl s '(mpbid (Lsyl fex_succCong anl) anr))))
					'(r34x_scInvoke r34x_scMz r34x_scRet r34x_scC))))
		(theorem F r34x_cClosed ((s set)) #"s = r34x_KC -> fe_closed r34x_cMod s"
			'(iand (!! iald d @ exp @ mpbird (Lsyl r34x_memK anl) (Lsyl r34x_cRootK anr))
				(!! iald c @ !! iald d @ exp @ exp @ mpbird (Lsyl r34x_memK anll)
					(sylc r34x_succK (mpbid (Lsyl r34x_memK anll) anlr) anr))))
		(theorem F r34x_cSubK ((t set) (bound x set)) #"A. x (fe_closed r34x_cMod x -> t es. x) -> r34x_isK t"
			'(ax_mp r34x_kcSet
				(!! eex s @ exp @ mpbid (Lsyl r34x_memK anl)
					(Lmpd (Lsyl r34x_cClosed anl) (Lsyl fex_inst anr)))))
		(theorem F r34x_cNoMem () #"fe_noMem r34x_cMod"
			(list '!! 'ax_gen 'c
				(list 'Lsyl (fex-or (map fex-noMem '((1 _ _ 16) (2 _ _ #false) (3 _ _ 17) (4 _ _ 16))))
					'(Lsyl r34x_cSubK (bi1i (!! fev_subAt aux1))))))
		# Label depth 0
		(theorem F r34x_derFn
			((F Ps Rs Vs Bd Pk D class) (f set)
				(hd #"fg_der F (ws_app Ps Vs) Rs D (ws_jdg (seq_cons Rs bytes_empty) Bd bytes_empty Rs Pk)"))
			#"f = ws_func Ps Rs Vs Bd Pk -> fg_der F (fg_lt f) (ws_results f) D (ws_jdg (seq_cons (ws_results f) bytes_empty) (ws_body f) bytes_empty (ws_results f) (ws_peak f))"
			(list 'mpbird
				(irt-app 'fgl_fDerCong
					'(mEqTrd (Lsyl fgx_ltC Lid) (La1i (ax_mp ws_getLocals (ax_mp ws_getParams ws_appEq))))
					'(mEqTrd (Lsyl fgk_resEq Lid) (La1i ws_getResults))
					'(mEqTrd (Lsyl fgx_jC Lid)
						(La1i
							(ax_mp ws_getPeak (ax_mp ws_getResults (ax_mp mEqId (ax_mp ws_getBody (ax_mp (ax_mp ws_getResults seq_consCongX) ws_jdgEq))))))))
				'(La1i hd)))
		(theorem F r34x_cCap () #"fg_capped mz r34x_cD"
			(mm1-proof
				(let*
					((len1
							'(La1i
								(mpbir (ws_leCong (mEqTr (ws_lenEq (mEqTr (ws_fstEq ws_fstPr) ws_fstPr)) (ws_lenOf (ws_xOneSeq (ws_natSet pZeroNat)))) mEqId) (ordLtSuccSelf (pSuccNat pZeroNat)))))
						(row
							(lambda (n)
								(list 'Lsyl 'fgx_capC (list 'Lmpd 'anr (list 'Lmpd 'anl (list 'La1i (list 'ax_mp 'r34x_cDSeq (list 'ax_mp n 'ws_nthAt)))))))))
					(refine
						(list '!! 'ax_gen 'i
							(list '!! 'ax_gen 'r
								(list 'Lmpd '(Lsyl anl (seq_bound r34x_cDSeq)) (list 'ws_caseStep '(pSuccNat pZeroNat) (list 'exp (list 'mpbird (row 'r34x_cD1) len1)) (list 'ws_caseStep 'pZeroNat (list 'exp (list 'mpbird (row 'r34x_cD0) len1)) '(La1i (absurd bytes_noZeroIndex)))))))))))
		(theorem F r34x_gDer ()
			#"fg_der r34x_cFs (ws_app bytes_empty bytes_empty) bytes_empty mz (ws_jdg (seq_cons bytes_empty bytes_empty) r34x_cC bytes_empty bytes_empty mz)"
			'(ax_mp
				(iani (iani r34x_cCert r34x_cCap)
					(ax_mp r34x_cD1
						(!! eximi aux1 @ !! eximi aux2 @ iand (Lsyl anr anl) (mEqTrd (Lsyl ws_fstEq anr) (La1i ws_fstPr)))))
				(!! fgl_fEx1 aux3 (La1i (ws_seqSet r34x_cDSeq)) (mpbird (Lsyl fgx_derB anr) anl))))
		(theorem F r34x_cDeep () #"fg_deep r34x_cMod mz"
			'(!! ax_gen i @ !! ax_gen f @ Lsyl
				(eori (r34x_derFn (mpbir (fgx_derF ws_getFuncs) r34x_gDer))
					(r34x_derFn (mpbir (fgx_derF ws_getFuncs) r34x_eDer))) r34x_cWhich))
		(theorem F r34x_cDepth () #"r34_depth r34x_cMod = mz"
			'(r34x_depth0 r34x_cValid r34x_cDeep))
		# Budget room: both functions cost 2
		(theorem F r34x_cRoom
			((B class) (n #"pNat B") (h1 #"paLT (pMul (ms mz) B) word_mod64")
				(h2 #"paLT (pAdd B (ms (ms mz))) word_mod64"))
			#"fg_room r34x_cMod B mz"
			'(iani (iani (iani n pZeroNat) h1) @ !! ax_gen i @ !! ax_gen f @ mpbird
				(Lsyl fes_ltCongL
					(Taddeq2d
						(Lsyl
							(eori (mEqTrd (Lsyl ws_costEq Lid) (La1i r34x_cost)) (mEqTrd (Lsyl ws_costEq Lid) (La1i r34x_cost)))
							r34x_cWhich))) (La1i h2)))
		# The block list: entry, `call 1`, `return`, empty code, the call of function 0, the 3 other helpers
		(def F r34x_cb1 () class #"ir_pair (r34_blk r34x_cMod fe_cInvoke) r34f_b0")
		(def F r34x_cb2 () class #"ir_pair (r34_blk r34x_cMod mz) r34x_cb1")
		(def F r34x_cb3 () class #"ir_pair (r34_blk r34x_cMod fe_cRet) r34x_cb2")
		(def F r34x_cb4 () class #"ir_pair (r34_blk r34x_cMod r34x_cC) r34x_cb3")
		(theorem F r34x_cCI () #"ir_isSet r34x_cC"
			'r34x_cCS)
		(theorem F r34x_cb1S () #"ir_isSet r34x_cb1"
			'(ir_pairIsSet (r34t_blkS fev_cInvS) r34f_b0S))
		(theorem F r34x_cb2S () #"ir_isSet r34x_cb2"
			'(ir_pairIsSet (r34t_blkS fev_mzS) r34x_cb1S))
		(theorem F r34x_cb3S () #"ir_isSet r34x_cb3"
			'(ir_pairIsSet (r34t_blkS fev_cRetS) r34x_cb2S))
		(theorem F r34x_cb4S () #"ir_isSet r34x_cb4"
			'(ir_pairIsSet (r34t_blkS r34x_cCI) r34x_cb3S))
		(theorem F r34x_cNewEmpty () #"~ r34_seen r34x_cb1 mz"
			`(r34f_notSeenCons r34f_b0S fev_mzS fev_cInvS (ir_pairIsSet r34t_S0S r34t_tmplS)
				,(r34f-diff 'fex_opMz 'fex_op 0 16) (r34f_noHelper fev_mzS (orl mEqId))))
		(theorem F r34x_cNewRet () #"~ r34_seen r34x_cb2 fe_cRet"
			`(r34f_notSeenCons r34x_cb1S fev_cRetS fev_mzS (ir_pairIsSet r34t_S0S r34t_tmplS)
				,(r34f-diff 'fex_op 'fex_opMz 17 0) @ r34f_notSeenCons r34f_b0S fev_cRetS fev_cInvS
				(ir_pairIsSet r34t_S0S r34t_tmplS) ,(r34f-diff 'fex_op 'fex_op 17 16)
				(r34f_noHelper fev_cRetS (orr (r34c_prSurj mEqId)))))
		(theorem F r34x_immEq ((A B class)) #"A = B -> fe_imm A = fe_imm B"
			(mm1-proof (fex-cc '(fe_imm A) '((A Lid)))))
		# `call 1` differs from the invocation `call 0` in its immediate
		(theorem F r34x_cNeInv () #"~ r34x_cC = fe_cInvoke"
			'(mt r34x_immEq (mtbir (bitr (Teqeq1 fex_imm) (Teqeq2 fex_imm)) (pPeano1 pZeroNat))))
		(theorem F r34x_cNewC () #"~ r34_seen r34x_cb3 r34x_cC"
			`(r34f_notSeenCons r34x_cb2S r34x_cCI fev_cRetS (ir_pairIsSet r34t_S0S r34t_tmplS)
				,(r34f-diff 'fex_op 'fex_op 16 17) @ r34f_notSeenCons r34x_cb1S r34x_cCI fev_mzS
				(ir_pairIsSet r34t_S0S r34t_tmplS) ,(r34f-diff 'fex_op 'fex_opMz 16 0) @ r34f_notSeenCons
				r34f_b0S r34x_cCI fev_cInvS (ir_pairIsSet r34t_S0S r34t_tmplS) r34x_cNeInv
				(r34f_noHelper r34x_cCI (orr (r34c_prSurj mEqId)))))
		(theorem F r34x_pushC ((W class)) #"r34_push r34x_cC W = r34f_push0 W"
			(r34f-push 'fex_op 16 'fex_rest))
		(theorem F r34x_cFirst ()
			#"r34f_reach r34x_cMod (r34_st r34x_cb1 (r34f_push0 (ir_pair mz r34f_wr)) mz)"
			'(r34f_visit r34f_b0S fev_cInvS r34t_wb1S fev_mzS r34f_init r34f_newInvoke r34f_pushInvoke))
		(theorem F r34x_cSecond ()
			#"r34f_reach r34x_cMod (r34_st r34x_cb2 (r34f_push0 (r34f_push0 r34f_wr)) mz)"
			`(r34f_visit r34x_cb1S fev_mzS ,(r34f-zeroes 4 'r34f_wrS) fev_mzS r34x_cFirst r34x_cNewEmpty
				r34f_pushEmpty))
		(theorem F r34x_cSeen2 () #"r34_seen r34x_cb2 mz"
			'(r34_seenNew fev_mzS r34x_cb1S))
		(theorem F r34x_cSeen3 () #"r34_seen r34x_cb3 mz"
			'(r34_seenMono (r34t_blkS fev_cRetS) r34x_cb2S r34x_cSeen2))
		(theorem F r34x_cSeen4 () #"r34_seen r34x_cb4 mz"
			'(r34_seenMono (r34t_blkS r34x_cCI) r34x_cb3S r34x_cSeen3))
		(theorem F r34x_cThird () #"r34f_reach r34x_cMod (r34_st r34x_cb3 (r34f_push0 cz) mz)"
			`(r34f_visit r34x_cb2S fev_cRetS ir_czIsSet fev_mzS
				(r34f_skip4 r34x_cb2S r34f_wrS fev_mzS
					(r34f_skip4 r34x_cb2S ,(r34f-zeroes 4 'r34f_wrS) fev_mzS r34x_cSecond r34x_cSeen2)
					r34x_cSeen2) r34x_cNewRet r34f_pushRet))
		(theorem F r34x_cWork3 () #"r34f_reach r34x_cMod (r34_st r34x_cb3 cz mz)"
			'(r34f_skip4 r34x_cb3S ir_czIsSet fev_mzS r34x_cThird r34x_cSeen3))
		(theorem F r34x_cLen2 () #"ws_len (ws_funcs r34x_cMod) = ms (ms mz)"
			'(ws_lenOf r34x_cFsSeqM))
		(theorem F r34x_cScan0 ()
			#"r34_next r34x_cMod (r34_st r34x_cb3 cz mz) = r34_st r34x_cb3 (ir_pair r34x_cC cz) (ms mz)"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind (mm1-formula #"r34_I (r34_st r34x_cb3 cz mz) = mz")
								(lambda (%v5) (mm1-have 'i %v5 '(r34_stI r34x_cb3S ir_czIsSet fev_mzS))))
							mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (tac-bind (mm1-formula #"paLT (r34_I (r34_st r34x_cb3 cz mz)) (ws_len (ws_funcs r34x_cMod))") (lambda (%v6) (mm1-have 'lt %v6 '(mpbir (word_ltCongL i) (mpbir (ordLtCongR r34x_cLen2) (fgt_zeroLt (pSuccNat pZeroNat))))))) mm1-refine-value)
								(lambda (%_) (tac-bind (mm1-refine '(Teqtr (r34_nextP (r34_stW r34x_cb3S ir_czIsSet fev_mzS) lt) (ir_pairEq (r34_stB r34x_cb3S ir_czIsSet fev_mzS) (ir_pairEq (ir_pairEq (mEqTr (r34t_setBodyEq (mEqTr (r34t_fnEq i) r34x_cF0)) (fex_set ws_getBody r34x_cCS)) mEqId) (Tsuceq i))))) mm1-refine-value))))))))
		(theorem F r34x_cVisitC () #"r34f_reach r34x_cMod (r34_st r34x_cb4 (r34f_push0 cz) (ms mz))"
			'(r34f_visit r34x_cb3S r34x_cCI ir_czIsSet (r34t_msS fev_mzS)
				(r34f_advance r34x_cWork3
					(r34t_stS r34x_cb3S (ir_pairIsSet r34x_cCI ir_czIsSet) (r34t_msS fev_mzS)) r34x_cScan0)
				r34x_cNewC r34x_pushC))
		(theorem F r34x_cWork4 () #"r34f_reach r34x_cMod (r34_st r34x_cb4 cz (ms mz))"
			'(r34f_skip4 r34x_cb4S ir_czIsSet (r34t_msS fev_mzS) r34x_cVisitC r34x_cSeen4))
		(theorem F r34x_cScan1 ()
			#"r34_next r34x_cMod (r34_st r34x_cb4 cz (ms mz)) = r34_st r34x_cb4 (ir_pair mz cz) (ms (ms mz))"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind (mm1-formula #"r34_I (r34_st r34x_cb4 cz (ms mz)) = ms mz")
								(lambda (%v7) (mm1-have 'i %v7 '(r34_stI r34x_cb4S ir_czIsSet (r34t_msS fev_mzS)))))
							mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (tac-bind (mm1-formula #"paLT (r34_I (r34_st r34x_cb4 cz (ms mz))) (ws_len (ws_funcs r34x_cMod))") (lambda (%v8) (mm1-have 'lt %v8 '(mpbir (word_ltCongL i) (mpbir (ordLtCongR r34x_cLen2) (ordLtSuccSelf (pSuccNat pZeroNat))))))) mm1-refine-value)
								(lambda (%_) (tac-bind (mm1-refine '(Teqtr (r34_nextP (r34_stW r34x_cb4S ir_czIsSet (r34t_msS fev_mzS)) lt) (ir_pairEq (r34_stB r34x_cb4S ir_czIsSet (r34t_msS fev_mzS)) (ir_pairEq (ir_pairEq (mEqTr (r34t_setBodyEq (mEqTr (r34t_fnEq i) r34x_cF1)) (fex_set ws_getBody fex_sMz)) mEqId) (Tsuceq i))))) mm1-refine-value))))))))
		(theorem F r34x_cEndReach () #"r34f_reach r34x_cMod (r34_st r34x_cb4 cz (ms (ms mz)))"
			'(r34f_skip r34x_cb4S ir_czIsSet (r34t_msS (r34t_msS fev_mzS))
				(r34f_advance r34x_cWork4
					(r34t_stS r34x_cb4S (ir_pairIsSet fev_mzS ir_czIsSet) (r34t_msS (r34t_msS fev_mzS)))
					r34x_cScan1) r34x_cSeen4))
		(theorem F r34x_cStopped () #"r34_fin r34x_cMod = r34_st r34x_cb4 cz (ms (ms mz))"
			'(r34f_stop r34x_cEndReach
				(iani (r34_stW r34x_cb4S ir_czIsSet (r34t_msS (r34t_msS fev_mzS)))
					(mtbir (word_ltCongL (r34_stI r34x_cb4S ir_czIsSet (r34t_msS (r34t_msS fev_mzS))))
						(mtbir (ordLtCongR r34x_cLen2) (ordIrrefl (pSuccNat (pSuccNat pZeroNat))))))))
		(theorem F pub r34x_cListing () #"r34_blocks r34x_cMod = ir_pair (r34_entry r34x_cMod) r34x_cb4"
			'(ir_pairEq mEqId
				(mEqTr (bkS_ffstCong r34x_cStopped)
					(r34_stB r34x_cb4S ir_czIsSet (r34t_msS (r34t_msS fev_mzS))))))
		# Slot total 20 + 168 + 72 + 101 + 168 + 86 + 103 + 105 = 823
		(define r34x-cEls
			'(r34t_entS (r34t_blkS r34x_cCI) (r34t_blkS fev_cRetS) (r34t_blkS fev_mzS) (r34t_blkS fev_cInvS)
				r34t_hzS r34t_hcS r34t_hrS))
		(theorem F r34x_cNb () #"bk_nb (r34_blocks r34x_cMod) = Tb0 (Tb0 (Tb0 u1))"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) (r34x-nb 'r34x_cListing r34x-cEls 8)))
		(theorem F r34x_cS0 () #"bk_bsz (r34_blocks r34x_cMod) mz = Tb0 (Tb0 (Tb1 (Tb0 u1)))"
			(with-dummies (aux1)
				(list 'r34x_bszInvoke 'r34t_aEntS (r34x-term 'r34x_cListing r34x-cEls 0 '(ws_ifT r34x_fitsE)))))
		(theorem F r34x_cS1 ()
			#"bk_bsz (r34_blocks r34x_cMod) u1 = Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb0 u1))))))"
			(with-dummies (aux1 aux2)
				(list 'r34f_bszCall 'r34x_cCI 'fev_setS 'fev_setS 'fev_setS 'fev_setS 'fev_setS 'fev_mzS
					(r34x-term 'r34x_cListing r34x-cEls 1
						'(fg_tmplCall (ws_natSet (pSuccNat pZeroNat)) fev_mzS r34x_cF1 ws_prNe)))))
		(theorem F r34x_cS2 () #"bk_bsz (r34_blocks r34x_cMod) u2 = Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 u1)))))"
			(with-dummies (aux1 aux2 aux3)
				(list 'r34f_bszRet 'fev_cRetS
					(r34x-term 'r34x_cListing r34x-cEls 2 '(fg_tmplRet fev_mzS fev_mzS)))))
		(theorem F r34x_cS3 ()
			#"bk_bsz (r34_blocks r34x_cMod) (Tb1 u1) = Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 u1)))))"
			(with-dummies (aux1 aux2 aux3 aux4) (list 'r34f_bszEnd 'fev_mzS (r34x-term 'r34x_cListing r34x-cEls 3 'fg_tmplEnd))))
		(theorem F r34x_cS4 ()
			#"bk_bsz (r34_blocks r34x_cMod) u4 = Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb0 u1))))))"
			(with-dummies (aux1 aux2 aux3 aux4 aux5)
				(list 'r34f_bszCall 'fev_cInvS 'fev_setS 'fev_setS 'fev_setS 'fev_setS 'fev_setS 'fev_mzS
					(r34x-term 'r34x_cListing r34x-cEls 4 '(fg_tmplCall fev_mzS fev_mzS r34x_cF0 ws_prNe)))))
		(theorem F r34x_cS5 ()
			#"bk_bsz (r34_blocks r34x_cMod) (Tb1 u2) = Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 u1)))))"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (list 'r34f_bszZf 'r34t_aZfS (r34x-at 'r34x_cListing r34x-cEls 5))))
		(theorem F r34x_cS6 ()
			#"bk_bsz (r34_blocks r34x_cMod) (Tb0 (Tb1 u1)) = Tb1 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 u1)))))"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (list 'r34f_bszCp 'r34t_aCpS (r34x-at 'r34x_cListing r34x-cEls 6))))
		(theorem F r34x_cS7 ()
			#"bk_bsz (r34_blocks r34x_cMod) (Tb1 (Tb1 u1)) = Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 u1)))))"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (list 'r34f_bszHRet 'r34t_aRetS (r34x-at 'r34x_cListing r34x-cEls 7))))
		(theorem F r34x_cTotal ()
			#"bk_total (r34_blocks r34x_cMod) = Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))))"
			(mm1-proof
				(r34x-total 'r34x_cNb '(20 168 72 101 168 86 103 105)
					'(r34x_cS0 r34x_cS1 r34x_cS2 r34x_cS3 r34x_cS4 r34x_cS5 r34x_cS6 r34x_cS7))))
		(theorem F r34x_cLayout ((B class))
			#"paLT (bk_ca (r34_blocks r34x_cMod) (bk_ncells (r34_data r34x_cMod bytes_empty B (Tb1 u1)))) u80000000"
			(mm1-proof
				(xs-pf
					'(r34x_fits r34x_cTotal r34x_cellCount
						(CLT
							(pAdd
								(pAdd (pAdd (x_entry) (x_lenMov)) (pMul (bk_ten) (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (mz)))))))))))))
								(pMul (u8) (r34x_cells))) 2147483648)))))
		# The input facts at any budget `B` whose frames fit in 64 bits
		(theorem F pub r34x_cInput
			((B class) (n #"pNat B") (h1 #"paLT (pMul (ms mz) B) word_mod64")
				(h2 #"paLT (pAdd B (ms (ms mz))) word_mod64"))
			#"r34b_input r34x_cMod bytes_empty B (Tb1 u1)"
			'(iani
				(iani
					(iani
						(iani (iani r34x_cValid r34x_cNoMem)
							(r34_room r34x_cValid r34x_cDeep (r34x_cRoom n h1 h2))) r34x_cArgs) r34x_k3)
				r34x_cLayout))
		# The WASM run under budget 4: call function 0 (2 used), it calls function 1 (4 used), both bodies end, the host
		# frame ends
		(def F r34x_cFr2 () class
			#"ws_cons (ws_frame mz mz bytes_empty bytes_empty mz (ms (ms mz))) r34x_frame")
		(def F r34x_c0 () class #"ws_run fe_cInvoke bytes_empty bytes_empty mz mz mz r34x_cMem")
		(def F r34x_c1 () class
			#"ws_run r34x_cC bytes_empty bytes_empty mz r34x_frame (ms (ms mz)) r34x_cMem")
		(def F r34x_c2 () class
			#"ws_run mz bytes_empty bytes_empty mz r34x_cFr2 (ms (ms (ms (ms mz)))) r34x_cMem")
		(def F r34x_c3 () class #"ws_run mz bytes_empty bytes_empty mz r34x_frame (ms (ms mz)) r34x_cMem")
		(def F r34x_c4 () class #"ws_run mz bytes_empty bytes_empty mz mz mz r34x_cMem")
		(theorem F r34x_cE1 ((B class) (hb #"ws_le (pAdd mz (ms (ms mz))) B"))
			#"ws_next r34x_cMod B r34x_c0 = r34x_c1"
			'(mEqTr (r34x_enter r34x_cF0 hb)
				(ws_runEq mEqId mEqId mEqId mEqId mEqId (Dadd01 (La1i (pSuccNat (pSuccNat pZeroNat))) tru)
					mEqId)))
		(theorem F r34x_cE2 () #"ws_next r34x_cMod u4 r34x_c1 = r34x_c2"
			(mm1-proof
				(xs-pf
					'(mEqTr (r34x_enter r34x_cF1 (CLT (pAdd (ms (ms (mz))) (ms (ms (mz)))) 5))
						(ws_runEq mEqId mEqId mEqId mEqId mEqId
							(mEqTr (pAddS (pSuccNat (pSuccNat pZeroNat)) (pSuccNat pZeroNat))
								(Tsuceq (mEqTr (pAddS (pSuccNat (pSuccNat pZeroNat)) pZeroNat) (Tsuceq (pAdd0 (pSuccNat (pSuccNat pZeroNat)))))))
							mEqId)))))
		(theorem F r34x_cE3 () #"ws_next r34x_cMod u4 r34x_c2 = r34x_c3"
			'r34x_leave)
		(theorem F r34x_cE4 () #"ws_next r34x_cMod u4 r34x_c3 = r34x_c4"
			'r34x_leave)
		(theorem F r34x_cE5 () #"ws_next r34x_cMod u4 r34x_c4 = ws_ok bytes_empty r34x_cMem"
			'r34x_done)
		(theorem F r34x_cSteps ()
			#"ws_steps r34x_cMod u4 (ms (ms (ms (ms (ms mz))))) r34x_c0 (ws_ok bytes_empty r34x_cMem)"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind
								(tac-bind (xs-pf-2 '(CLT (pAdd (mz) (ms (ms (mz)))) 5)) (lambda (%u9) (tac-return `((r34x_cE1 ,%u9) r34x_cE2 r34x_cE3 r34x_cE4 r34x_cE5))))
								(lambda (%v10) (r34x-path '(r34x_cMem r34x_memS) '(r34x_c0) %v10 '((r34x_c1) (r34x_c2) (r34x_c3) (r34x_c4) (ws_ok (bytes_empty) (r34x_cMem))))))
							(lambda (%v11) (mm1-refine %v11))) mm1-refine-value))))
		# WASM returns with no results under budget 4
		(theorem F pub r34x_cRet ((bound k set)) #"E. k fe_wRet r34x_cMod u4 bytes_empty k"
			'(r34x_retOf r34x_bootE (ws_natSet pZeroNat) r34x_memS
				(pSuccNat (pSuccNat (pSuccNat (pSuccNat (pSuccNat pZeroNat))))) r34x_cSteps))
		(theorem F pub r34x_callInput () #"r34b_input r34x_cMod bytes_empty u4 (Tb1 u1)"
			(mm1-proof
				(xs-pf
					'(r34x_cInput (CNAT (u4)) (CLT (pMul (ms (mz)) (u4)) 18446744073709551616)
						(CLT (pAdd (u4) (ms (ms (mz)))) 18446744073709551616)))))
		(theorem F pub r34x_callCap () #"r34b_cap r34x_cMod u4 (Tb1 u1)"
			(mm1-proof (xs-pf '(r34x_capOf r34x_cDepth r34x_pw3 (CLT (u4) 8) (CLT (pMul (ms (mz)) (u4)) 8)))))
		(theorem F r34x_callG ((p r bit set))
			#"p = x_entry /\ r = mz /\ bit = mz -> bkB_nativeExit (r34b_y r34x_cMod bytes_empty u4 (Tb1 u1)) p r bit"
			'(Lmpd anl
				(Lmpd (Lsyl orl (iand anr (La1i (!! r34x_cRet aux1))))
					(La1i (r34x_exitOf r34x_callInput r34x_callCap)))))
		# Fixture 3 (successful call): from the loaded start the image of the calling module exits with status 0 and no
		# event
		(theorem F pub r34x_call ((bound p r bit set))
			#"E. p E. r E. bit ((p = x_entry /\ r = mz /\ bit = mz) /\ bkB_nativeExit (r34b_y r34x_cMod bytes_empty u4 (Tb1 u1)) p r bit)"
			'(r34x_closedOf fev_mzS r34x_callG))))
