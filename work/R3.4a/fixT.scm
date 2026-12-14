# Transpiled once from R3.4a/fixT.mm1 at d09142bf0df9; this is the source
(define-library (R3.4a fixT)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.4a fixP) F) R3.4a/fixP:)
		(prefix (only (R3.4a fixF) F) R3.4a/fixF:)
		(only (R0.2b library logic) foldl)
		(only (R3.1.2 fe xblocks) fex-ne))
	(export F r34f-diff r34f-zeroes)
	(begin
		(define F (unit "R3.4a/fixT"))
		(import-unit F R3.4a/fixP:F)
		(import-unit F R3.4a/fixF:F)
		(def F r34f_b0 () class #"ir_pair r34t_hz (ir_pair r34t_hc (ir_pair r34t_hr cz))")
		(def F r34f_b1 () class #"ir_pair (r34_blk r34f_mod fe_cInvoke) r34f_b0")
		(def F r34f_b2 () class #"ir_pair (r34_blk r34f_mod mz) r34f_b1")
		(def F r34f_b3 () class #"ir_pair (r34_blk r34f_mod fe_cRet) r34f_b2")
		(theorem F r34f_b0S () #"ir_isSet r34f_b0"
			'(ir_pairIsSet r34t_hzS r34t_hb1S))
		(theorem F r34f_b1S () #"ir_isSet r34f_b1"
			'(ir_pairIsSet (r34t_blkS fev_cInvS) r34f_b0S))
		(theorem F r34f_b2S () #"ir_isSet r34f_b2"
			'(ir_pairIsSet (r34t_blkS fev_mzS) r34f_b1S))
		(theorem F r34f_b3S () #"ir_isSet r34f_b3"
			'(ir_pairIsSet (r34t_blkS fev_cRetS) r34f_b2S))
		(theorem F r34f_noHelper
			((C class) (sC #"ir_isSet C") (h #"C = mz \/ C = ws_pr (ws_fst C) (ws_snd C)"))
			#"~ r34_seen r34f_b0 C"
			'(r34f_notSeenCons r34t_hb1S sC r34t_aZfS r34t_sZfTS (r34c_notPair h) @ r34f_notSeenCons
				(ir_pairIsSet r34t_hrS ir_czIsSet) sC r34t_aCpS r34t_sCpTS (r34c_notPair h) @ r34f_notSeenCons
				ir_czIsSet sC r34t_aRetS r34t_sRetTS (r34c_notPair h) r34f_notSeen0))
		(theorem F r34f_newInvoke () #"~ r34_seen r34f_b0 fe_cInvoke"
			'(r34f_noHelper fev_cInvS (orr (r34c_prSurj mEqId))))
		(define (r34f-diff op op2 k j)
			(list 'mt 'fex_opEq (list 'mtbir (list 'bitr (list 'Teqeq1 op) (list 'Teqeq2 op2)) (fex-ne k j))))
		(theorem F r34f_newEmpty () #"~ r34_seen r34f_b1 mz"
			`(r34f_notSeenCons r34f_b0S fev_mzS fev_cInvS (ir_pairIsSet r34t_S0S r34t_tmplS)
				,(r34f-diff 'fex_opMz 'fex_op 0 16) (r34f_noHelper fev_mzS (orl mEqId))))
		(theorem F r34f_newRet () #"~ r34_seen r34f_b2 fe_cRet"
			`(r34f_notSeenCons r34f_b1S fev_cRetS fev_mzS (ir_pairIsSet r34t_S0S r34t_tmplS)
				,(r34f-diff 'fex_op 'fex_opMz 17 0) @ r34f_notSeenCons r34f_b0S fev_cRetS fev_cInvS
				(ir_pairIsSet r34t_S0S r34t_tmplS) ,(r34f-diff 'fex_op 'fex_op 17 16)
				(r34f_noHelper fev_cRetS (orr (r34c_prSurj mEqId)))))
		(define (r34f-zeroes n s) (if (= n 0) s (list 'ir_pairIsSet 'fev_mzS (r34f-zeroes (- n 1) s))))
		(theorem F r34f_visit
			((M B C W I class) (sB #"ir_isSet B") (sC #"ir_isSet C") (sW #"ir_isSet W") (sI #"ir_isSet I")
				(q #"r34f_reach M (r34_st B (ir_pair C W) I)") (v #"~ r34_seen B C")
				(p #"r34_push C W = r34f_push0 W"))
			#"r34f_reach M (r34_st (ir_pair (r34_blk M C) B) (r34f_push0 W) I)"
			`(r34f_advance q (r34t_stS (ir_pairIsSet (r34t_blkS sC) sB) ,(r34f-zeroes 4 'sW) sI)
				(r34f_emit sB sC sW sI v p)))
		(theorem F r34f_skip
			((M B W I class) (sB #"ir_isSet B") (sW #"ir_isSet W") (sI #"ir_isSet I")
				(q #"r34f_reach M (r34_st B (ir_pair mz W) I)") (v #"r34_seen B mz"))
			#"r34f_reach M (r34_st B W I)"
			'(r34f_advance q (r34t_stS sB sW sI) (r34f_drop sB fev_mzS sW sI v)))
		(theorem F r34f_skip4
			((M B W I class) (sB #"ir_isSet B") (sW #"ir_isSet W") (sI #"ir_isSet I")
				(q #"r34f_reach M (r34_st B (r34f_push0 W) I)") (v #"r34_seen B mz"))
			#"r34f_reach M (r34_st B W I)"
			(foldl '(3 2 1 0) 'q (lambda (p k) (list 'r34f_skip 'sB (r34f-zeroes k 'sW) 'sI p 'v))))
		(def F r34f_wr () class #"ir_pair fe_cRet cz")
		(theorem F r34f_wrS () #"ir_isSet r34f_wr"
			'(ir_pairIsSet fev_cRetS ir_czIsSet))
		(theorem F r34f_first () #"r34f_reach r34f_mod (r34_st r34f_b1 (r34f_push0 (ir_pair mz r34f_wr)) mz)"
			'(r34f_visit r34f_b0S fev_cInvS r34t_wb1S fev_mzS r34f_init r34f_newInvoke r34f_pushInvoke))
		(theorem F r34f_second () #"r34f_reach r34f_mod (r34_st r34f_b2 (r34f_push0 (r34f_push0 r34f_wr)) mz)"
			`(r34f_visit r34f_b1S fev_mzS ,(r34f-zeroes 4 'r34f_wrS) fev_mzS r34f_first r34f_newEmpty
				r34f_pushEmpty))
		(theorem F r34f_seen2 () #"r34_seen r34f_b2 mz"
			'(r34_seenNew fev_mzS r34f_b1S))
		(theorem F r34f_seen3 () #"r34_seen r34f_b3 mz"
			'(r34_seenMono (r34t_blkS fev_cRetS) r34f_b2S r34f_seen2))
		(theorem F r34f_third () #"r34f_reach r34f_mod (r34_st r34f_b3 (r34f_push0 cz) mz)"
			`(r34f_visit r34f_b2S fev_cRetS ir_czIsSet fev_mzS
				(r34f_skip4 r34f_b2S r34f_wrS fev_mzS
					(r34f_skip4 r34f_b2S ,(r34f-zeroes 4 'r34f_wrS) fev_mzS r34f_second r34f_seen2) r34f_seen2)
				r34f_newRet r34f_pushRet))
		(theorem F r34f_workEmpty () #"r34f_reach r34f_mod (r34_st r34f_b3 cz mz)"
			'(r34f_skip4 r34f_b3S ir_czIsSet fev_mzS r34f_third r34f_seen3))
		(theorem F r34f_scan ()
			#"r34_next r34f_mod (r34_st r34f_b3 cz mz) = r34_st r34f_b3 (ir_pair mz cz) (ms mz)"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind (mm1-formula #"r34_I (r34_st r34f_b3 cz mz) = mz")
								(lambda (%v1) (mm1-have 'i %v1 '(r34_stI r34f_b3S ir_czIsSet fev_mzS))))
							mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (tac-bind (mm1-formula #"paLT (r34_I (r34_st r34f_b3 cz mz)) (ws_len (ws_funcs r34f_mod))") (lambda (%v2) (mm1-have 'lt %v2 '(mpbir (word_ltCongL i) (mpbir (ordLtCongR (ws_lenOf r34f_fsSeq)) (fgt_zeroLt pZeroNat)))))) mm1-refine-value)
								(lambda (%_) (tac-bind (mm1-refine '(Teqtr (r34_nextP (r34_stW r34f_b3S ir_czIsSet fev_mzS) lt) (ir_pairEq (r34_stB r34f_b3S ir_czIsSet fev_mzS) (ir_pairEq (ir_pairEq (mEqTr (r34t_setBodyEq (mEqTr (r34t_fnEq i) r34f_f0)) (fex_set ws_getBody fex_sMz)) mEqId) (Tsuceq i))))) mm1-refine-value))))))))
		(theorem F r34f_endReach () #"r34f_reach r34f_mod (r34_st r34f_b3 cz (ms mz))"
			'(r34f_skip r34f_b3S ir_czIsSet (r34t_msS fev_mzS)
				(r34f_advance r34f_workEmpty
					(r34t_stS r34f_b3S (ir_pairIsSet fev_mzS ir_czIsSet) (r34t_msS fev_mzS)) r34f_scan)
				r34f_seen3))
		(theorem F r34f_stopped () #"r34_fin r34f_mod = r34_st r34f_b3 cz (ms mz)"
			'(r34f_stop r34f_endReach
				(iani (r34_stW r34f_b3S ir_czIsSet (r34t_msS fev_mzS))
					(mtbir (word_ltCongL (r34_stI r34f_b3S ir_czIsSet (r34t_msS fev_mzS)))
						(mtbir (ordLtCongR (ws_lenOf r34f_fsSeq)) (ordIrrefl (pSuccNat pZeroNat)))))))
		(theorem F pub r34f_listing () #"r34_blocks r34f_mod = ir_pair (r34_entry r34f_mod) r34f_b3"
			'(ir_pairEq mEqId
				(mEqTr (bkS_ffstCong r34f_stopped) (r34_stB r34f_b3S ir_czIsSet (r34t_msS fev_mzS)))))))
