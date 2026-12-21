# Bridges of `seq-len` on Nat sequences and of `fits`, the frontend's test that the data fits the memory
(define-library (bootstrap sx-compiler top len)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx rec sized) rec-sized)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(prefix (only (bootstrap sx-compiler bridge walk) F) bootstrap/sx-compiler/bridge/walk:)
		(prefix (only (bootstrap sx-compiler decode bytes) F) bootstrap/sx-compiler/decode/bytes:)
		(prefix (only (bootstrap sx-compiler decode nat arith) F) bootstrap/sx-compiler/decode/nat/arith:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/top/len"))
		(import-unit F bootstrap/sx-compiler/bridge/walk:F)
		(import-unit F bootstrap/sx-compiler/decode/bytes:F)
		(import-unit F bootstrap/sx-compiler/decode/nat/arith:F)
		(theorem F sxtop_seqAt ((T class) (i y set) (bound a b set))
			#"iterEdge i y (sxr_c_Seq T) <-> y = sx_SNil \/ E. a E. b (a ec. T /\ (b es. i /\ y = sx_SCons a b))"
			'(!! relationAt p q @ exp @ oreqd (Lsyl (Lsyl Teqeq1 (bi2i mSetEq)) anr)
				(!! exeqd a @ !! exeqd b @ aneq2d @ aneqd (Lsyl (ibid ax_9 (Lsyl ax_9 eqcom)) anl)
					(Lsyl (Lsyl Teqeq1 (bi2i mSetEq)) anr))))
		(generate F (λ (env m) (rec-sized env 'sxtop_seqSized 'sxtop_seqAt '())))
		(theorem F sxtop_natAll ((bound x set)) #"A. x (x ec. sxt_Nat -> sx_sized x)"
			'(!! ax_gen x (Lsyl sx_natSized (Lsyl sx_isNat_elE sx_elOf))))
		(theorem F sxtop_natsSized ((X class)) #"sx_isc_Seq sxt_Nat X -> sx_sized X"
			(with-dummies (i1 y1 z1 w1 v1 x1 a1 b1) '(ax_mp sxtop_natAll sxtop_seqSized)))
		(generate F (λ (env m) (rec-sized env 'sxtop_vtSized 'sxr_c_ValTyAt '())))
		(theorem F sxtop_vtAll ((bound x set)) #"A. x (x ec. sxt_c_ValTy -> sx_sized x)"
			(with-dummies (i1 y1 z1 w1 v1 x1) '(!! ax_gen x (Lsyl sxtop_vtSized (Lsyl sx_isc_ValTy_elE sx_elOf)))))
		(theorem F sxtop_vtsSized ((X class)) #"sx_isc_Seq sxt_c_ValTy X -> sx_sized X"
			(with-dummies (i1 y1 z1 w1 v1 x1 a1 b1) '(ax_mp sxtop_vtAll sxtop_seqSized)))
		(generate F (λ (env m) (rec-sized env 'sxtop_instrSized 'sxr_c_InstrAt
			'((sx_isNat . sx_natSized) (sx_isc_Seq . sxtop_vtsSized)))))
		(theorem F sxtop_codeSized ((X class)) #"sx_isc_Code X -> sx_sized X"
			(with-dummies (i1 y1 z1 w1 v1 x1 a1 b1) '(Lsyl sxtop_instrSized anl)))
		(generate F (λ (env m) (rec-sized env 'sxtop_funSized 'sxr_c_FuncAt
			'((sx_isNat . sx_natSized) (sx_isc_Seq . sxtop_vtsSized) (sx_isc_Code . sxtop_codeSized)))))
		(theorem F sxtop_funAll ((bound x set)) #"A. x (x ec. sxt_c_Func -> sx_sized x)"
			(with-dummies (i1 y1 z1 w1 v1 x1 a1 b1 c1 d1 e1)
				'(!! ax_gen x (Lsyl sxtop_funSized (Lsyl sx_isc_Func_elE sx_elOf)))))
		# Every typed sequence of functions is sized
		(theorem F pub sxtop_funsSized ((X class)) #"sx_isc_Seq sxt_c_Func X -> sx_sized X"
			(with-dummies (i1 y1 z1 w1 v1 x1 a1 b1) '(ax_mp sxtop_funAll sxtop_seqSized)))
		(def F local sxtop_lenOk ((X class)) wff
			#"sx_isNat (c_seq_len X) /\ seq_of (sxb_nats X) (natv (c_seq_len X)) seq_univ")
		(theorem F sxtop_lenOkCong ((X Y class)) #"X = Y -> (sxtop_lenOk X <-> sxtop_lenOk Y)"
			'(aneqd (Lsyl sx_indCong c_seq_lenEq)
				(bitrd (Lsyl seq_ofCong sxb_spEq) (Lsyl sxb_seqN (Lsyl natvEq c_seq_lenEq)))))
		(theorem F sxtop_len0 () #"c_seq_len sx_SNil = sx_Z"
			'(mEqTr (ax_mp sx_SNil_set c_seq_len_eq)
				(mEqTr (ax_mp (ax_mp sx_isc_Seq_SNil sxtop_natsSized) ws_ifT) (ax_mp sx_headNode ws_ifT))))
		(theorem F sxtop_ok0 () #"sxtop_lenOk sx_SNil"
			'(iani (mpbir (ax_mp sxtop_len0 sx_indCong) sx_isNat_Z)
				(mpbir (ax_mp sxb_natsNil seq_ofCong)
					(mpbir (ax_mp (mEqTr (ax_mp sxtop_len0 natvEq) natv_Z) sxb_seqN) seq_emptySeq))))
		(theorem F sxtop_okS ((A B class))
			#"sx_isNat A -> sx_isc_Seq sxt_Nat B -> sxtop_lenOk B -> sxtop_lenOk (sx_SCons A B)"
			(let* ((hA '(Lsyl anl anl)) (hB '(Lsyl anr anl)) (okN '(Lsyl anl anr)) (okS '(Lsyl anr anr))
					(setX `(sylc sx_SCons_set (Lsyl sx_indSet ,hA) (Lsyl sx_indSet ,hB)))
					(tyX `(sylc sx_isc_Seq_SCons (Lsyl sx_isNat_el ,hA) ,hB))
					(notH '(mpbir (ax_mp (ax_mp sx_headNode Teqeq1) noteq) sym_SCons_ne_SNil))
					(e4 '(ax_mp (mEqTr c_seq_len__rc_app (ax_mp sx_arg2Node c_seq_len__rcEq)) nat_incEq))
					(lenS `(mEqTrd (Lsyl c_seq_len_eq ,setX)
						(mEqTrd (Lsyl ws_ifT (Lsyl sxtop_natsSized ,tyX)) (La1i (mEqTr (ax_mp ,notH ws_ifF) ,e4)))))
					(natS `(mpbird (Lsyl sx_indCong ,lenS) (Lsyl nat_incTy ,okN)))
					(nvS `(mEqTrd (Lsyl natvEq ,lenS) (Lsyl sxa_incV ,okN)))
					(cs `(sylc ws_consSeq (Lsyl ws_univ (Lsyl ws_natSet (Lsyl natvNat ,hA))) ,okS))
					(seqS `(mpbird (bitrd (Lsyl seq_ofCong (sylc sxb_natsCons ,hA ,hB)) (Lsyl sxb_seqN ,nvS)) ,cs)))
				`(exp (exp (iand ,natS ,seqS)))))
		# `seq-len` of a Nat sequence: a Nat, the length of the decoded sequence
		(theorem F sxtop_natsLenB ((X class) (bound p q x v set))
			#"sx_isc_Seq sxt_Nat X -> sx_isNat (c_seq_len X) /\ natv (c_seq_len X) = ws_len (sxb_nats X)"
			(let* ((h0 '(ax_mp sx_SNil_set (sylc (!! sx_abI x v sxtop_lenOkCong) Lid (La1i sxtop_ok0))))
					(okq '(Lsyl (bi1i (!! mBeta x @ Lsyl sxtop_lenOkCong (bi2i mSetEq))) anr))
					(h1 `(exp @ exp @ sylc (!! sx_abI x v sxtop_lenOkCong) (La1i (ax_mp ws_setSet (ax_mp ws_setSet sx_SCons_set)))
						(Lmpd ,okq (Lmpd anlr (Lsyl sxtop_okS (Lsyl sx_isNat_elE (Lsyl sx_elOf anll)))))))
					(ok `(Lsyl (!! sx_abE x v sxtop_lenOkCong) (!! sx_isc_SeqInd p q ,h0 ,h1))))
				`(iand (Lsyl anl ,ok) (Lsyl Teqcom (Lsyl ws_lenOf (Lsyl anr ,ok))))))
		(theorem F pub sxtop_natsLen ((X class))
			#"sx_isc_Seq sxt_Nat X -> sx_isNat (c_seq_len X) /\ natv (c_seq_len X) = ws_len (sxb_nats X)"
			(with-dummies (p1 q1 x1 v1) 'sxtop_natsLenB))
		(theorem F sxtop_ltL ((A B C class)) #"A = B -> (paLT A C <-> paLT B C)"
			'(!! exeqd k @ aneq2d (Lsyl Teqeq1 (Lsyl Taddeq1 Tsuceq))))
		# `fits`: the data no longer than the memory
		(theorem F pub sxtop_fits ((X class)) #"sx_isc_Module X -> (c_fits X = sx_True <-> ws_fits (sxb_mod X))"
			(let* ((inv 'sx_isc_ModuleInv)
					(h2 `(Lsyl anl (Lsyl anr (Lsyl anr ,inv)))) (h3 `(Lsyl anr (Lsyl anr (Lsyl anr ,inv))))
					(lenI `(Lsyl sxtop_natsLen ,h3))
					(litN (sxb-isnat 65536)) (litV `(ax_mp sx_isNat_Z ,(sxb-natv 65536)))
					(msN `(sylc nat_mulTy ,h2 (La1i ,litN))) (pN `(Lsyl nat_incTy ,msN))
					(lt `(sylc sxa_ltV (Lsyl anl ,lenI) ,pN))
					(nvP `(mEqTrd (Lsyl sxa_incV ,msN) (Lsyl Tsuceq (mEqTrd (sylc sxa_mulV ,h2 (La1i ,litN)) (La1i (ax_mp ,litV Tmuleq2))))))
					(pEq '(mEqTr (ax_mp ws_sndPr ws_fstEq) ws_fstPr))
					(dEq '(mEqTr (ax_mp ws_sndPr ws_sndEq) ws_sndPr))
					(nvP2 `(mEqTrd ,nvP (La1i (ax_mp (ax_mp (ax_mp ,pEq Teqcom) Tmuleq1) Tsuceq)))))
				`(bitrd ,lt (bitrd (Lsyl sxtop_ltL (Lsyl anr ,lenI))
					(bitrd (La1i (ax_mp (ax_mp (ax_mp ,dEq ws_lenEq) Teqcom) sxtop_ltL)) (Lsyl ordLtCongR ,nvP2))))))))
