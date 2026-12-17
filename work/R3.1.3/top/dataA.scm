(define-library (R3.1.3 top dataA)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 top dataDefs) F) R3.1.3/top/dataDefs:)
		(prefix (only (R3.1.3 stage R3.1.2 fg layS) F) R3.1.3/stage/R3.1.2/fg/layS:)
		(prefix (only (R3.1.3 stagebe R3.2.3 bk sSrc) F) R3.1.3/stagebe/R3.2.3/bk/sSrc:))
	(export F)
	(begin
		(define F (unit "R3.1.3/top/dataA"))
		(import-unit F R3.1.3/top/dataDefs:F)
		(import-unit F R3.1.3/stage/R3.1.2/fg/layS:F)
		(import-unit F R3.1.3/stagebe/R3.2.3/bk/sSrc:F)
		(theorem F r34v_lt2 ((N class)) #"pNat N -> paLT N (ms (ms mz)) -> N = mz \/ N = ms mz"
			'(exp @ Lmpd (Lmpd anr (sylc bkS_LltSucc anl (La1i (pSuccNat pZeroNat)))) @ eord (La1i orr) @ exp
				@ Lmpd (Lmpd anr (sylc bkS_LltSucc anll (La1i pZeroNat))) @ eord (La1i orl) @ exp @ sylc
				absurd (Lsyl ordZeroLeast an3l) anr))
		(theorem F r34v_nil ((S V class)) #"seq_of S mz V -> S = bytes_empty"
			'(mEqTrd (opsSym ws_takeAll) (La1i ws_takeZero)))
		(theorem F r34v_one ((S V class))
			#"seq_of S (ms mz) V -> S = seq_cons (ws_at S mz) bytes_empty /\ ws_nth S mz (ws_at S mz)"
			(mm1-proof
				(let* ((AT '(Lmpd (Lsyl mZeroBridge anlr) (sylc ws_atVal anll anr))))
					(refine
						`(!! opsUse e (La1i emptySet)
							(!! opsUse x
								(sylc seq_total anl (lit_belowRep (La1i pZeroNat) (La1i (fgt_zeroLt pZeroNat)) (Lsyl mZeroBridge anr)))
								(iand (mEqTrd (Lmpd anr (Lmpd (Lsyl mZeroBridge anlr) (sylc seq_split (La1i pZeroNat) anll))) (mEqTrd (Lsyl seq_consCong (Lsyl ws_dropAll anll)) (Lsyl seq_consCongX (opsSym ,AT)))) (Lsyl (!! iex e) (Lsyl (!! iex x) (iand (iand (Lsyl mZeroBridge anlr) anr) (opsSym ,AT)))))))))))
		(theorem F r34v_one2 ((M Args class))
			#"fg_stk (ws_params (fe_fn M mz)) Args -> ws_len Args = ms mz -> (ws_params (fe_fn M mz) = seq_cons (ws_at (ws_params (fe_fn M mz)) mz) bytes_empty /\ Args = seq_cons (ws_at Args mz) bytes_empty) /\ fg_vt (ws_at (ws_params (fe_fn M mz)) mz) (ws_at Args mz)"
			(mm1-proof
				(let*
					((OA '(Lsyl r34v_one (mpbid (Lsyl seq_lenCong anr) (Lsyl fgl_sStkSeqK anl))))
						(OP
							'(Lsyl r34v_one
								(mpbid (Lsyl seq_lenCong (mEqTrd (opsSym (Lsyl fg_stkLen anl)) anr)) (Lsyl fgl_sStkSeqA anl)))))
					(refine
						`(exp (iand (iand (Lsyl anl ,OP) (Lsyl anl ,OA)) (sylc fg_stkAt anl (Lsyl anr ,OP))))))))
		(theorem F r34v_word ((T X class)) #"fg_vt T X -> fe_set (fg_word T X) = fg_word T X"
			'(Lsyl ws_ifT (Lsyl ws_natSet (Lsyl anl fg_wordVt))))
		(theorem F r34v_w64Eq ((X Y class)) #"X = Y -> (ws_w64 X <-> ws_w64 Y)"
			'(aneqd bNatCong word_ltCongL))
		(theorem F r34v_argW1 ((T X class)) #"fg_vt T X -> ws_w64 (fe_set (fg_word T X))"
			'(mpbird (Lsyl r34v_w64Eq r34v_word) fg_wordVt))
		(theorem F r34v_rep ((T K X class)) #"fg_vt T K -> X = fe_set (fg_word T K) -> fe_rep T K X"
			(let* ((XW '(mEqTrd (Lsyl anr anl) (Lsyl r34v_word anll))))
				`(exp
					(Lmpd (Lsyl fg_vtTy anl)
						(eord (exp (Lsyl orl (iand anr (mEqTrd ,XW (fga_w32Of anr)))))
							(exp (Lsyl orr (iand anr (mEqTrd ,XW (fga_w64Of anr))))))))))
		# The argument count of a host invocation is a natural number
		(theorem F pub r34_spNat ((M Args class))
			#"fg_stk (ws_params (fe_fn M mz)) Args -> pNat (ws_len Args)"
			'(Lsyl seq_nat fgl_sStkSeqK))
		# At most one parameter: no argument or one
		(theorem F pub r34_spCases ((M Args class))
			#"fg_stk (ws_params (fe_fn M mz)) Args -> ws_le (ws_len (ws_params (fe_fn M mz))) (ms mz) -> ws_len Args = mz \/ ws_len Args = ms mz"
			'(exp @ sylc r34v_lt2 (Lsyl r34_spNat anl) (mpbird (Lsyl word_ltCongL (Lsyl fg_stkLen anl)) anr)))
		# The sole argument is a 64-bit word in the stack table
		(theorem F pub r34_argW ((M Args class))
			#"fg_stk (ws_params (fe_fn M mz)) Args -> ws_le (ws_len (ws_params (fe_fn M mz))) (ms mz) -> ws_len Args = ms mz -> ws_w64 (r34_arg M Args)"
			'(exp @ exp @ Lsyl r34v_argW1 @ Lsyl anr @ sylc r34v_one2 anll anr))
		# The operand stack of the host entry from its argument cell
		(theorem F pub r34_stack ((M Args class) (sp w set))
			#"fg_stk (ws_params (fe_fn M mz)) Args -> ws_le (ws_len (ws_params (fe_fn M mz))) (ms mz) -> sp = ws_len Args -> (paLT mz sp -> fe_cl w fe_hOS mz (r34_arg M Args)) -> fe_stack (ws_params (fe_fn M mz)) Args sp w"
			(mm1-proof
				(let* ((SP '(Lsyl anlr anl)))
					(let*
						((CASE0
								`(exp (Lsyl orl (iand (iand (Lsyl r34v_nil (mpbid (Lsyl seq_lenCong (mEqTrd (opsSym (Lsyl fg_stkLen an4l)) anr)) (Lsyl fgl_sStkSeqA an4l))) (Lsyl r34v_nil (mpbid (Lsyl seq_lenCong anr) (Lsyl fgl_sStkSeqK an4l)))) (mEqTrd ,SP anr)))))
							(SP1 `(mEqTrd ,SP anr)))
						(let*
							((O2 '(Lsyl (sylc r34v_one2 an4l anr) anl))
								(CL `(Lmpd (mpbird (Lsyl ordLtCongR ,SP1) (La1i (ordLtSuccSelf pZeroNat))) (Lsyl anr anl))))
							(let*
								((CASE1 `(exp (Lsyl orr (Lmpd ,CL (!! eximd h (!! eximd z (!! eximd x (exp (iand (iand (iand (iand (iand (Lsyl anll anr) (Lsyl anll ,O2)) (Lsyl anlr ,O2)) (Lsyl ,SP1 anl)) (Lsyl anr anr)) (sylc r34v_rep (Lsyl anr ,O2) (Lsyl anlr anr))))))))))))
								(with-dummies (aux1 aux2 aux3) `(exp (exp (exp (Lmpd (sylc r34_spCases an3l anllr) (eord ,CASE0 ,CASE1))))))))))))))
