# The bridge of `seq-len` on function sequences: `r34-fuel`'s count of functions
(define-library (SX top flen)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (SX top len) F) SX/top/len:))
	(export F)
	(begin
		(define F (unit "SX/top/flen"))
		(import-unit F SX/top/len:F)
		(def F local sxtop_lenOkF ((X class)) wff
			#"sx_isNat (c_seq_len X) /\ seq_of (sxb_funs X) (natv (c_seq_len X)) seq_univ")
		(theorem F sxtop_lenOkFCong ((X Y class)) #"X = Y -> (sxtop_lenOkF X <-> sxtop_lenOkF Y)"
			'(aneqd (Lsyl sx_indCong c_seq_lenEq)
				(bitrd (Lsyl seq_ofCong sxb_spEq) (Lsyl sxb_seqN (Lsyl natvEq c_seq_lenEq)))))
		(theorem F sxtop_flen0 () #"c_seq_len sx_SNil = sx_Z"
			'(mEqTr (ax_mp sx_SNil_set c_seq_len_eq)
				(mEqTr (ax_mp (ax_mp sx_isc_Seq_SNil sxtop_funsSized) ws_ifT) (ax_mp sx_headNode ws_ifT))))
		(theorem F sxtop_okF0 () #"sxtop_lenOkF sx_SNil"
			'(iani (mpbir (ax_mp sxtop_flen0 sx_indCong) sx_isNat_Z)
				(mpbir (ax_mp sxb_funsNil seq_ofCong)
					(mpbir (ax_mp (mEqTr (ax_mp sxtop_flen0 natvEq) natv_Z) sxb_seqN) seq_emptySeq))))
		(theorem F sxtop_okFS ((A B class))
			#"sx_isc_Func A -> sx_isc_Seq sxt_c_Func B -> sxtop_lenOkF B -> sxtop_lenOkF (sx_SCons A B)"
			(let* ((hA '(Lsyl anl anl)) (hB '(Lsyl anr anl)) (okN '(Lsyl anl anr)) (okS '(Lsyl anr anr))
					(setX `(sylc sx_SCons_set (Lsyl sx_indSet ,hA) (Lsyl sx_indSet ,hB)))
					(tyX `(sylc sx_isc_Seq_SCons (Lsyl sx_isc_Func_el ,hA) ,hB))
					(notH '(mpbir (ax_mp (ax_mp sx_headNode Teqeq1) noteq) sym_SCons_ne_SNil))
					(e4 '(ax_mp (mEqTr c_seq_len__rc_app (ax_mp sx_arg2Node c_seq_len__rcEq)) nat_incEq))
					(lenS `(mEqTrd (Lsyl c_seq_len_eq ,setX)
						(mEqTrd (Lsyl ws_ifT (Lsyl sxtop_funsSized ,tyX)) (La1i (mEqTr (ax_mp ,notH ws_ifF) ,e4)))))
					(natS `(mpbird (Lsyl sx_indCong ,lenS) (Lsyl nat_incTy ,okN)))
					(nvS `(mEqTrd (Lsyl natvEq ,lenS) (Lsyl sxa_incV ,okN)))
					(cs `(sylc ws_consSeq (Lsyl ws_univ (Lsyl sxb_funSet ,hA)) ,okS))
					(seqS `(mpbird (bitrd (Lsyl seq_ofCong (sylc sxb_funsCons ,hA ,hB)) (Lsyl sxb_seqN ,nvS)) ,cs)))
				`(exp (exp (iand ,natS ,seqS)))))
		(theorem F sxtop_funsLenB ((X class) (bound p q x v set))
			#"sx_isc_Seq sxt_c_Func X -> sx_isNat (c_seq_len X) /\ natv (c_seq_len X) = ws_len (sxb_funs X)"
			(let* ((h0 '(ax_mp sx_SNil_set (sylc (!! sx_abI x v sxtop_lenOkFCong) Lid (La1i sxtop_okF0))))
					(okq '(Lsyl (bi1i (!! mBeta x @ Lsyl sxtop_lenOkFCong (bi2i mSetEq))) anr))
					(h1 `(exp @ exp @ sylc (!! sx_abI x v sxtop_lenOkFCong) (La1i (ax_mp ws_setSet (ax_mp ws_setSet sx_SCons_set)))
						(Lmpd ,okq (Lmpd anlr (Lsyl sxtop_okFS (Lsyl sx_isc_Func_elE (Lsyl sx_elOf anll)))))))
					(ok `(Lsyl (!! sx_abE x v sxtop_lenOkFCong) (!! sx_isc_SeqInd p q ,h0 ,h1))))
				`(iand (Lsyl anl ,ok) (Lsyl Teqcom (Lsyl ws_lenOf (Lsyl anr ,ok))))))
		# `seq-len` of a function sequence: a Nat, the length of the decoded sequence
		(theorem F pub sxtop_funsLen ((X class))
			#"sx_isc_Seq sxt_c_Func X -> sx_isNat (c_seq_len X) /\ natv (c_seq_len X) = ws_len (sxb_funs X)"
			(with-dummies (p1 q1 x1 v1) 'sxtop_funsLenB))
		# The number of functions of a typed module is `seq-len` of its function sequence
		(theorem F pub sxtop_nFuncs ((X class))
			#"sx_isc_Module X -> sx_isNat (c_seq_len (sx_arg1 X)) /\ natv (c_seq_len (sx_arg1 X)) = ws_len (ws_funcs (sxb_mod X))"
			(let ((q '(Lsyl sxtop_funsLen (Lsyl anl (Lsyl anr sx_isc_ModuleInv)))))
				`(iand (Lsyl anl ,q) (mEqTrd (Lsyl anr ,q) (La1i (ax_mp (ax_mp ws_fstPr ws_lenEq) Teqcom))))))))
