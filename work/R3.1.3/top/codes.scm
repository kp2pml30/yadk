(define-library (R3.1.3 top codes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 top count) F) R3.1.3/top/count:)
		(prefix (only (frontend wasm module xmem2) F) frontend/wasm/module/xmem2:)
		(only (model amd64 mem sem) bkM-add bkM-nat)
		(only (frontend wasm instr xcompile) fex-inj fex-or fex-negX))
	(export F)
	(begin
		(define F (unit "R3.1.3/top/codes"))
		(import-unit F R3.1.3/top/count:F)
		(import-unit F frontend/wasm/module/xmem2:F)
		# The code lists reachable in `fg2_mod`
		(def F local tw_code ((A class)) wff
			#"A = fe_cInvoke \/ A = mz \/ A = fe_cRet \/ A = fgxm_addr \/ A = fgxm_call \/ A = fgxm_load \/ A = fgxm_check \/ A = fg2_body \/ A = fg2_val \/ A = fg2_store \/ A = fg2_ret")
		(theorem F tw_codeCong ((A B class)) #"A = B -> (tw_code A <-> tw_code B)"
			(proof (by cong)))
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
						(Lsyl (!! r34c_inst x) (Lsyl (bi1i r34c_subAt) anr))))))
		(def F local tw_listed ((A class)) wff #"tw_code A \/ A = fe_aEntry \/ A = fe_aZf \/ A = fe_aCp \/ A = fe_aRet")
		(theorem F tw_listedCong ((A B class)) #"A = B -> (tw_listed A <-> tw_listed B)" (proof (by cong)))
		(theorem F tw_blockCode ((j set)) #"word_below (bk_nb (r34_blocks fg2_mod)) j -> tw_listed (bk_bv (r34_blocks fg2_mod) j)"
			(let*
				((code (λ (at s r t) `(Lsyl tw_listedCong (mEqTrd (Lsyl bkS_ffstCong ,at) (La1i (ax_mp (ax_mp ,t (ax_mp ,r ir_pairIsSet)) (ax_mp ,s r34t_ffst)))))))
					(helper (λ (k s r t) `(mpbird ,(code 'Lid s r t) (La1i (ax_mp mEqId ,(fex-inj k 5))))))
					(cases (fex-or (list
						`(!! eex c (mpbird ,(code 'anr 'ir_setIsSet 'r34t_S0S 'r34t_tmplS) (Lsyl ,(fex-inj 1 5) (Lsyl tw_subCode anl))))
						(helper 2 'r34t_aEntS 'r34t_S0S 'fgr_bEntry) (helper 3 'r34t_aZfS 'r34t_sZfS 'r34t_tZfS)
						(helper 4 'r34t_aCpS 'r34t_sCpS 'r34t_tCpS) (helper 5 'r34t_aRetS 'r34t_S0S 'r34t_tHRetS)))))
				(with-dummies () `(Lsyl (!! eex y @ mpbid (Lsyl tw_listedCong (Lsyl bkS_ffstCong anl)) @ Lsyl (Lsyl ,cases (bi1i (!! fev_progAt c))) anr)
					(Lsyl (ax_mp fg2_deep (ax_mp fg2_valid r34_atProg)) Lid)))))
		(def F local tw_sum ((L N class)) class
			#"pAdd (pAdd (pAdd (pAdd (pAdd (pAdd (pAdd (pAdd (pAdd (pAdd (pAdd (pAdd (pAdd (pAdd (tw_one L N fe_cInvoke) (tw_one L N mz)) (tw_one L N fe_cRet)) (tw_one L N fgxm_addr)) (tw_one L N fgxm_call)) (tw_one L N fgxm_load)) (tw_one L N fgxm_check)) (tw_one L N fg2_body)) (tw_one L N fg2_val)) (tw_one L N fg2_store)) (tw_one L N fg2_ret)) (tw_one L N fe_aEntry)) (tw_one L N fe_aZf)) (tw_one L N fe_aCp)) (tw_one L N fe_aRet)")
		(theorem F tw_sumGrow ((L class) (bound n set)) #"tw_inj L /\ word_below (bk_nb L) n -> tw_grow (tw_listed (bk_bv L n)) (tw_sum L n) (tw_sum L (ms n))"
			(let loop ((k 14)) (if (= k 0) 'tw_oneGrow `(tw_growAdd ,(loop (- k 1)) tw_oneGrow))))
		(theorem F tw_sumNat ((L N class)) #"pNat (tw_sum L N)"
			(let loop ((k 14)) (if (= k 0) 'tw_oneNat `(ax_mp tw_oneNat (ax_mp ,(loop (- k 1)) pAddNat)))))
		(theorem F tw_sumCap ((G wff) (L N class)) #"G -> ws_le (tw_sum L N) uf"
			(let loop ((k 15))
				(if (= k 1) '(La1i tw_oneLe)
					(let ((nat (let sum ((i (- k 1))) (if (= i 1) 'tw_oneNat `(ax_mp tw_oneNat (ax_mp ,(sum (- i 1)) pAddNat))))))
						`(mpbid (La1i (ordLtCongR (Tsuceq ,(bkM-add (- k 1) 1))))
							(tm_addLe (La1i ,nat) (La1i tw_oneNat) (La1i ,(bkM-nat (- k 1))) (La1i ,(bkM-nat 1)) ,(loop (- k 1)) (La1i tw_oneLe)))))))
		# With all codes listed and no code twice, `n` blocks have `n` codes
		(def F local tw_all ((L class) (dummy j set)) wff #"A. j (word_below (bk_nb L) j -> tw_listed (bk_bv L j))")
		(def F local tw_count ((L X class)) wff #"ws_le X (bk_nb L) -> ws_le X (tw_sum L X)")
		(theorem F tw_oneCong ((L M N X class)) #"M = N -> tw_one L M X = tw_one L N X" (proof (by cong)))
		(theorem F tw_countCong((L X Y class)) #"X = Y -> (tw_count L X <-> tw_count L Y)"
			`(imeqd word_ltCongL (sylc ws_leCong Lid ,(let loop ((k 14)) (if (= k 0) 'tw_oneCong `(Taddeqd ,(loop (- k 1)) tw_oneCong))))))
		(theorem F tw_allAt ((L class) (bound n set)) #"tw_all L -> word_below (bk_nb L) n -> tw_listed (bk_bv L n)" (with-dummies () '(!! eal n)))
		(theorem F tw_countStep ((L class) (bound y set)) #"(tw_inj L /\ tw_all L) /\ pNat y -> tw_count L y -> tw_count L (ms y)"
			(let*
				((ny '(Lsyl anr anll)) (nN '(La1i bkL_lenNat)) (nS '(La1i tw_sumNat)) (lt `(mpbid (sylc ordSucc ,ny ,nN) anr)) (below `(iand (Lsyl bkS_Tfin ,ny) ,lt)))
				`(exp @ exp @ fgl_nLeTr (Lsyl pSuccNat ,ny) (La1i (pSuccNat tw_sumNat))
					(mpbird (sylc ordSucc ,ny (Lsyl pSuccNat ,nS)) (Lmpd (bkS_Tsyl3 tm_ltWs ,ny ,nN ,lt) anlr))
					(Lmpd (sylc tw_allAt (Lsyl anr (Lsyl anl anll)) ,below) (Lsyl (Lsyl anr anr) (Lsyl tw_sumGrow (iand (Lsyl anl (Lsyl anl anll)) ,below)))))))
		(theorem F tw_nbLe ((L class)) #"tw_inj L /\ tw_all L -> ws_le (bk_nb L) uf"
			(with-dummies () '(fgl_nLeTr (La1i bkL_lenNat) (La1i tw_sumNat)
				(Lmpd (fgl_leId (La1i bkL_lenNat)) (Lmpd (La1i bkL_lenNat) (!! interpIndD x y tw_countCong tw_countCong tw_countCong tw_countCong (a1d (fgc_le0 (La1i tw_sumNat))) tw_countStep)))
				tw_sumCap)))
		(theorem F tw_blocks () #"ws_le (bk_nb (r34_blocks fg2_mod)) uf"
			(with-dummies () '(ax_mp (iani (ax_mp fg2_deep (ax_mp fg2_valid (!! r34_distinct i j))) (!! ax_gen j tw_blockCode)) tw_nbLe)))))
