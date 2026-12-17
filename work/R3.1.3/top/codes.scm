(define-library (R3.1.3 top codes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 top count) F) R3.1.3/top/count:)
		(prefix (only (R3.1.3 fg xmem2) F) R3.1.3/fg/xmem2:)
		(only (R3.1.3 fe xcompile) fex-cw fex-inj fex-or fex-ord fex-negX))
	(export F)
	(begin
		(define F (unit "R3.1.3/top/codes"))
		(import-unit F R3.1.3/top/count:F)
		(import-unit F R3.1.3/fg/xmem2:F)
		# The code lists reachable in `fg2_mod`
		(def F local tw_code ((A class)) wff
			#"A = fe_cInvoke \/ A = mz \/ A = fe_cRet \/ A = fgxm_addr \/ A = fgxm_call \/ A = fgxm_load \/ A = fgxm_check \/ A = fg2_body \/ A = fg2_val \/ A = fg2_store \/ A = fg2_ret")
		(theorem F tw_codeCong ((A B class)) #"A = B -> (tw_code A <-> tw_code B)"
			(mm1-proof (fex-cw '(tw_code A) '((A Lid)))))
		(theorem F tw_codeSet ((T I R class) (t #"pNat T") (i #"ws_isSet I") (r #"ws_isSet R")) #"ws_isSet (ws_cons (ws_inst T I) R)"
			'(ax_mp r (ax_mp (ax_mp i (ax_mp (ws_natSet t) ws_prSet)) ws_prSet)))
		(define zero 'pZeroNat)
		(define (tag n) (if (= n 0) zero `(pSuccNat ,(tag (- n 1)))))
		(define one '(ws_natSet (pSuccNat pZeroNat)))
		(theorem F tw_checkS () #"ws_isSet fgxm_check" `(tw_codeSet ,(tag 18) (ax_mp (ws_natSet (pSuccNat ws_fillNat)) (ax_mp fex_sMz ws_prSet)) fex_sMz))
		(theorem F tw_loadS () #"ws_isSet fgxm_load" `(tw_codeSet ,(tag 18) (ax_mp fex_sMz (ax_mp fex_sMz ws_prSet)) tw_checkS))
		(theorem F tw_callS () #"ws_isSet fgxm_call" `(tw_codeSet ,(tag 16) ,one tw_loadS))
		(theorem F tw_addrS () #"ws_isSet fgxm_addr" `(tw_codeSet ,zero ,one tw_callS))
		(theorem F tw_retS () #"ws_isSet fg2_ret" `(tw_codeSet ,zero fex_sMz fex_sMz))
		(theorem F tw_storeS () #"ws_isSet fg2_store" `(tw_codeSet ,(tag 19) (ax_mp fex_sMz (ax_mp fex_sMz ws_prSet)) tw_retS))
		(theorem F tw_valS () #"ws_isSet fg2_val" `(tw_codeSet ,zero (ws_natSet tu1) tw_storeS))
		(theorem F tw_bodyS () #"ws_isSet fg2_body" `(tw_codeSet ,zero fex_sMz tw_valS))
		# The only successor of code `k` with opcode `op` is its rest, code `r`
		(define (succ op k r rest)
			(define (off group at) `(Lsyl (absurd ,(fex-negX op k group)) ,at))
			`(eori (eori (eori (Lsyl ,(fex-inj r 11) (mEqTrd Lid (La1i ,rest))) ,(off '(12 13) 'anl)) ,(off '(15) 'anl)) ,(off '(14) 'anll)))
		(define (next k r set) (succ 'fex_op k r `(fex_set fex_rest ,set)))
		(theorem F tw_succInvoke ((d set)) #"fe_succ fe_cInvoke d -> tw_code d" (next 16 2 'fex_sMz))
		(theorem F tw_succMz ((d set)) #"fe_succ mz d -> tw_code d" (succ 'fex_opMz 0 2 '(fex_set fex_sndMz fex_sMz)))
		(theorem F tw_succRet ((d set)) #"fe_succ fe_cRet d -> tw_code d" (next 17 2 'fex_sMz))
		(theorem F tw_succAddr ((d set)) #"fe_succ fgxm_addr d -> tw_code d" (next 0 5 'tw_callS))
		(theorem F tw_succCall ((d set)) #"fe_succ fgxm_call d -> tw_code d" (next 16 6 'tw_loadS))
		(theorem F tw_succLoad ((d set)) #"fe_succ fgxm_load d -> tw_code d" (next 18 7 'tw_checkS))
		(theorem F tw_succCheck ((d set)) #"fe_succ fgxm_check d -> tw_code d" (next 18 2 'fex_sMz))
		(theorem F tw_succBody ((d set)) #"fe_succ fg2_body d -> tw_code d" (next 0 9 'tw_valS))
		(theorem F tw_succVal ((d set)) #"fe_succ fg2_val d -> tw_code d" (next 0 10 'tw_storeS))
		(theorem F tw_succStore ((d set)) #"fe_succ fg2_store d -> tw_code d" (next 19 11 'tw_retS))
		(theorem F tw_succHelpRet ((d set)) #"fe_succ fg2_ret d -> tw_code d" (next 0 2 'fex_sMz))
		(theorem F tw_codeSucc ((c d set)) #"tw_code c -> fe_succ c d -> tw_code d"
			(fex-or (map (λ (s) `(exp (Lsyl ,s (mpbid (Lsyl fex_succCong anl) anr))))
				'(tw_succInvoke tw_succMz tw_succRet tw_succAddr tw_succCall tw_succLoad tw_succCheck tw_succBody tw_succVal tw_succStore tw_succHelpRet))))
		# A function body is that of a function of the module, or empty
		(theorem F tw_bodyCode ((i set)) #"tw_code (fe_set (ws_body (fe_fn fg2_mod i)))"
			(let
				((fn (λ (k set) `(Lsyl ,(fex-inj k 11) (mEqTrd (Lsyl r34c_bodyCong (mEqTrd (mEqTrd (La1i (ws_atEq ws_getFuncs mEqId)) (bkS_Tsyl3 ws_atVal (La1i fg2_seqFs) (mpbid (La1i (seq_edgeCong ws_getFuncs)) anl) (La1i mEqId))) anr)) (La1i (fex_set ws_getBody ,set)))))))
				(with-dummies () `(cases
					(!! eex f @ Lmpd fg2_fCases @ eord (exp ,(fn 4 'tw_addrS)) (exp ,(fn 8 'tw_bodyS)))
					(Lsyl ,(fex-inj 2 11) (mEqTrd (Lsyl r34c_bodyCong r34c_atNone) (La1i (fex_set fex_bodyMz fex_sMz))))))))
		(theorem F tw_codeRoot ((d set)) #"fe_root fg2_mod d -> tw_code d"
			(with-dummies () `(eori (eori (eori ,(fex-inj 1 11) ,(fex-inj 2 11)) ,(fex-inj 3 11)) (!! eex i @ mpbird tw_codeCong (La1i tw_bodyCode)))))
		# The part of a closed set that the predicate separates is closed
		(theorem F tw_subCode ((c set)) #"c ec. fe_sub fg2_mod -> tw_code c"
			(let*
				((at (λ (v sep) `(Lsyl (! get w ,v _ _ (bi1d (bieqd elemEq (aneqd elemEq (Lsyl tw_codeCong (bi2i mSetEq)))))) ,sep)))
					(elem `(mpbid ,(at 'e '(Lsyl (Lsyl anr anl) anll)) anlr)))
				(with-dummies () `(ax_mp (ax_mp fg2_valid fg_bndAll) @ !! eex y @ Lmpd (La1i (! separate y s w (tw_code w))) @ !! opsElim s @ exp @ exp @
					Lsyl anr @ mpbid ,(at 'c '(Lsyl anr anl)) @ Lmpd
						(iand
							(!! iald d @ exp @ mpbird ,(at 'd '(Lsyl (Lsyl anr anl) anl)) (iand (sylc r34c_rootIn (Lsyl (Lsyl anl anl) anl) anr) (Lsyl tw_codeRoot anr)))
							(!! iald e @ !! iald d @ exp @ exp @ mpbird ,(at 'd '(Lsyl (Lsyl anr anl) anll))
								(iand (bkS_Tsyl3 r34c_succIn (Lsyl (Lsyl anl anl) anll) (Lsyl anl ,elem) anr) (sylc tw_codeSucc (Lsyl anr ,elem) anr))))
						(Lsyl (!! r34c_inst x) (Lsyl (bi1i r34c_subAt) anr))))))))
