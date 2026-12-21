(define-library (example octet top)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (e2e forward witness) F) e2e/forward/witness:)
		(prefix (only (example octet run) F) example/octet/run:)
		(prefix (only (example octet codes) F) example/octet/codes:)
		(only (model wasm validation example) ws-xlt ws-xnk)
		(only (model amd64 mem sem) bkM-add bkM-lt bkM-mul bkM-nat bkM-suc)
		(only (backend amd64 block xsLib) xs-pw))
	(export F)
	(begin
		(define F (unit "example/octet/top"))
		(import-unit F e2e/forward/witness:F)
		(import-unit F example/octet/run:F)
		(import-unit F example/octet/codes:F)
		(def F ex_data () class #"r34_data ex_mod ws_xArgs fgxm_nine (Tb1 u2)")
		(def F ex_image () class #"p4c_image (r34_blocks ex_mod) ex_data")
		(theorem F ex_params () #"ws_params (fe_fn ex_mod mz) = ws_params (fe_fn ws_xMod mz)"
			'(mEqTr (mEqTr (ws_fstEq ex_at0) ws_getParams) (Teqcom few_params)))
		(theorem F ex_stk () #"fg_stk (ws_params (fe_fn ex_mod mz)) ws_xArgs" '(mpbir (fgx_stkA ex_params) fgx_stk))
		(theorem F ex_hz () #"fe_hz ex_mod = u10000"
			(let ((eq '(pMulEq (mEqTr ws_getPages (Teqcom ws_getPages)) mEqId)))
				`(mEqTr (fgxm_lit ,eq) (mEqTr fem_xHz (mEqTr (Teqcom ,eq) ex_size)))))
		(theorem F ex_room () #"fg_room ex_mod fgxm_nine (ms mz)"
			(let ((n9 (ws-xnk 9)))
				`(iani
					(iani (iani ,n9 (pSuccNat pZeroNat)) (mpbir (fes_ltCongL (Tb0mul21 ,n9)) fgxm_cap9))
					(!! ax_gen i (!! ax_gen f (Lmpd ex_fCases
						(exp (mpbird (Lsyl fes_ltCongL (Taddeq2d (mEqTrd (Lsyl ws_costEq anr) (La1i ex_cost))))
							(La1i (ordTrans (pAddNat ,n9 ,(ws-xnk 5)) (ax_mp tru (fgl_ltAdd (La1i ,n9) (La1i ,(ws-xnk 5)) (La1i ,(ws-xlt 5 9)))) fgxm_cap9))))))))))
		(define nb 19)
		(define slots (+ 21 (* nb 2097152)))
		(define cells 2816)
		(define page 65536)
		(define imms '(ax_mp ex_room (ax_mp ex_valid r34_immsValid)))
		(theorem F ex_argsLen () #"ws_len ws_xArgs = ms mz" '(ws_lenOf (ws_xOneSeq (ws_natSet (pSuccNat pZeroNat)))))
		(theorem F ex_argsNat () #"pNat (ws_len ws_xArgs)" '(mpbir (bNatCong ex_argsLen) (pSuccNat pZeroNat)))
		(theorem F ex_srcOk () #"p4c_src (r34_blocks ex_mod) ex_data"
			`(ax_mp fgxm_b9 (ax_mp ,(bkM-lt 5 32) (ax_mp ,(bkM-nat 5) (ax_mp ex_stk (ax_mp ,imms (ax_mp ex_deep (ax_mp ex_valid r34_src))))))))
		(theorem F ex_declared () #"tm_declared ex_data" `(ax_mp ex_argsNat (ax_mp ,(bkM-nat 5) (ax_mp ex_valid r34_declsOk))))
		(theorem F ex_small ((bound j set)) #"A. j (word_below (bk_nb (r34_blocks ex_mod)) j -> tm_small (r34_blocks ex_mod) j)"
			`(ax_mp (ax_mp ex_declared (ax_mp ,imms (ax_mp ex_deep (ax_mp ex_valid (!! r34_templateOk j))))) (!! alimi j (imim2i anr))))
		(theorem F ex_slotsLe () #"ws_le (p4c_total (r34_blocks ex_mod)) (pAdd p4_k0 (pMul (Tb1 (Tb1 (Tb0 (Tb0 u1)))) u200000))"
			(let ((k0 `(La1i ,(bkM-nat 21))))
				(with-dummies () `(ax_mp tru (fgl_nLeTr (La1i p4cL_totalNat) (La1i (ax_mp ,(bkM-nat 21) bkS_TaddNat))
					(La1i (ax_mp (!! ex_small j) (ax_mp ex_srcOk tm_totalLe)))
					(tm_addLe ,k0 (La1i (ax_mp ,(bkM-nat 2097152) (ax_mp bkL_lenNat pMulNat))) ,k0
						(La1i (ax_mp ,(bkM-nat 2097152) (ax_mp ,(bkM-nat nb) pMulNat))) (fgl_leId ,k0)
						(mpbird (sylc ws_leCong (Dmulcom (La1i bkL_lenNat) (La1i ,(bkM-nat 2097152))) (Dmulcom (La1i ,(bkM-nat nb)) (La1i ,(bkM-nat 2097152))))
							(fgl_nLeMul (La1i bkL_lenNat) (La1i ,(bkM-nat nb)) (La1i ,(bkM-nat 2097152)) (La1i ex_blocks)))))))))
		# The data: 9 tables of 32 cells after 64 cells of the frame, and 1 page
		(theorem F ex_parts () #"p4_old ex_data = r34_tabs ex_mod ws_xArgs fgxm_nine (Tb1 u2) /\ (p4_nh ex_data = ms mz /\ p4_hlen ex_data mz = u10000)"
			`(ax_mp (ax_mp (iani (iani ex_valid ,(bkM-nat 5)) ex_argsNat) r34m_D)
				(iand anl (iand (Lsyl anl (Lsyl anl anr)) (mEqTrd (Lsyl anl (Lsyl anr (Lsyl anr (Lsyl anl anr)))) (La1i ex_hz))))))
		(theorem F ex_cellsLen () #"p4_cellsLen ex_data = Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 u1))))))))))"
			(let ((nine (let loop ((k 9)) (if (= k 0) 'mEqId `(mEqTr (Tsuceq ,(loop (- k 1))) ,(bkM-suc (- k 1)))))))
				`(mEqTr (Tmuleq2 (mEqTr (tw_ncellsCong (ax_mp ex_parts anl)) (mEqTr (Taddeq2 (mEqTr
					(Tmuleq1 (mEqTr (ax_mp ex_argsNat (ax_mp ,(bkM-nat 5) r34_nt)) ,nine))
					(mEqTr (Tmuleq2 (mEqTr (tw_pow2Cong (ax_mp ex_argsNat (ax_mp ,(bkM-nat 5) r34_dk))) (xs_pwV ,(bkM-nat 32) ,(xs-pw 5)))) ,(bkM-mul 9 32))))
					,(bkM-add 64 288)))) ,(bkM-mul 8 352))))
		(theorem F ex_heapLen () #"p4_prefix ex_data (p4_nh ex_data) = u10000"
			(with-dummies () '(ax_mp ex_parts (mEqTrd (Lsyl (ax_mp (ws_natSet pZeroNat) (!! eex i tw_prefix1)) (iand (Lsyl anl anr) (mpbird (Lsyl bNatCong (Lsyl anr anr)) (La1i tu10000)))) (Lsyl anr anr)))))
		(theorem F ex_fits () #"paLT (x_addr (p4_extent (p4c_total (r34_blocks ex_mod)) ex_data)) u80000000"
			(let*
				# `(nat le n)`: a term is a natural of at most `n`
				((is (λ (e n) (list `(mpbir (bNatCong ,e) ,(bkM-nat n)) `(La1i (mpbir (word_ltCongL ,e) (ordLtSuccSelf ,(bkM-nat n)))) n)))
					(sum (λ (a b)
						(list `(ax_mp ,(car b) (ax_mp ,(car a) pAddNat))
							`(mpbid (La1i (ordLtCongR (Tsuceq ,(bkM-add (caddr a) (caddr b)))))
								(tm_addLe (La1i ,(car a)) (La1i ,(car b)) (La1i ,(bkM-nat (caddr a))) (La1i ,(bkM-nat (caddr b))) ,(cadr a) ,(cadr b)))
							(+ (caddr a) (caddr b)))))
					(code (list `(ax_mp p4cL_totalNat (ax_mp ,(bkM-nat 10) pMulNat))
						`(mpbid (La1i (ordLtCongR (Tsuceq (mEqTr (Tmuleq2 (mEqTr (Taddeq2 ,(bkM-mul nb 2097152)) ,(bkM-add 21 (* nb 2097152)))) ,(bkM-mul 10 slots)))))
							(fgl_nLeMul (La1i p4cL_totalNat) (La1i (ax_mp ,(bkM-nat 21) bkS_TaddNat)) (La1i ,(bkM-nat 10)) (La1i ex_slotsLe)))
						(* 10 slots)))
					(end (sum (is 'mEqId 4194304) (sum (is (bkM-add 120 10) 130) (sum (sum code (is 'ex_cellsLen cells)) (is 'ex_heapLen page)))))
					(n (caddr end)) (top 2147483648))
				`(ax_mp tru (fgl_nLtLe (La1i ,(car end)) (La1i ,(bkM-nat top)) ,(cadr end)
					(La1i (mpbir (ax_mp ,(bkM-nat top) (ax_mp ,(bkM-nat n) ordSucc)) ,(bkM-lt n top)))))))
		(theorem F pub ex_premises () #"(ws_valid ex_mod /\ fg_room ex_mod fgxm_nine (r34_depth ex_mod)) /\ (fg_stk (ws_params (fe_fn ex_mod mz)) ws_xArgs /\ (paLT (Tb1 u2) u20 /\ paLT (x_addr (p4_extent (p4c_total (r34_blocks ex_mod)) ex_data)) u80000000))"
			`(iani (iani ex_valid (ax_mp ex_room (ax_mp ex_deep (ax_mp ex_valid r34_room)))) (iani ex_stk (iani ,(bkM-lt 5 32) ex_fits))))
		(define (run f) `(ax_mp ex_fits (ax_mp ,(bkM-lt 5 32) (ax_mp ex_stk (ax_mp (ax_mp ex_premises (Lsyl anr anl)) (ax_mp ex_valid ,f))))))
		(theorem F pub ex_accept () #"p4c_compile (r34_blocks ex_mod) ex_data = bk_okv ex_image /\ (a64_elf ex_image /\ a64_start ex_image x_entry)"
			(run 'r34_acceptR))
		# WASM returns, and its runs are deterministic
		(define (ends not) `(Lsyl Teqcom (Lmpd (La1i ws_okNotLive) (Lmpd (La1i ex_trace) (Lmpd (La1i ,not) fgx_det)))))
		(theorem F pub ex_noTrap () #"~ fe_wTrap ex_mod fgxm_nine ws_xArgs"
			(with-dummies ()
				`(mt (!! eex n (!! eximi m (eori (Lsyl orl ,(ends 'ws_budgetNotLive)) (Lsyl orr ,(ends 'ws_boundsNotLive)))))
					(fgt_okTrap mEqId))))
		(theorem F pub ex_returns ((p r tr bit set)) #"a64_start ex_image p -> x_state ex_image p r -> p4c_run ex_image p r tr bit -> zEmpty tr /\ bit = mz"
			`(exp @ exp @ Lsyl (anim2 (eori anl (Lsyl (absurd ex_noTrap) anr))) (bkS_Tsyl3 ,(run '(!! r34_e2e k)) anll anlr anr)))
		(theorem F pub ex_input () #"r34b_input ex_mod ws_xArgs fgxm_nine (Tb1 u2)"
			'(ax_mp ex_premises (iand (iand (iand anl anrl) (Lsyl anrl anr)) (Lsyl anrr anr))))
		# `ex_mod` validates at depth 1, so its least depth is 0 or 1
		(theorem F ex_depth () #"r34_depth ex_mod = mz \/ r34_depth ex_mod = ms mz"
			(let ((nat '(ax_mp (ax_mp ex_valid r34_deep) anl)))
				`(ax_mp (ax_mp ex_deep (ax_mp (pSuccNat pZeroNat) (ax_mp ex_valid r34_depthLe)))
					(eori orr (Lsyl (eori orl (absurd (ax_mp ,nat ordZeroLeast))) (ax_mp pZeroNat (ax_mp ,nat bkS_LltSucc)))))))
		(define pow `(xs_pwV ,(bkM-nat 32) ,(xs-pw 5)))
		(define nine (let loop ((k 9)) (if (= k 0) 'mEqId `(mEqTr (Tsuceq ,(loop (- k 1))) ,(bkM-suc (- k 1))))))
		(theorem F pub ex_cap () #"r34b_cap ex_mod fgxm_nine (Tb1 u2)"
			`(iani (mpbir (ordLtCongR ,pow) (mpbir (word_ltCongL ,nine) ,(bkM-lt 9 32)))
				(mpbir (ordLtCongR ,pow) (ax_mp ex_depth twn_highAt))))
		(theorem F ex_retCong ((M B Args K L class)) #"K = L -> (fe_wRet M B Args K <-> fe_wRet M B Args L)" (proof (by cong)))
		(theorem F ex_zeroS () #"ws_isSet ws_xZero" (proof (by wset)))
		(theorem F ex_retEx ((bound k set)) #"E. k fe_wRet ex_mod fgxm_nine ws_xArgs k"
			'(ax_mp ex_zeroS (!! eximi k (mpbird ex_retCong (La1i ex_ret)))))
		(theorem F ex_src ((bit set)) #"bit = mz -> r34b_srcExit ex_mod fgxm_nine ws_xArgs bit"
			'(Lsyl orl (iand Lid (La1i (!! ex_retEx k)))))
		(theorem F pub ex_must ((p r bit set))
			#"a64_start ex_image p -> x_state ex_image p r -> bit = mz -> r34b_must ex_image p r bit"
			'(exp (exp (Lmpd (Lsyl ex_src anr) (Lsyl (imp (ax_mp ex_cap (ax_mp ex_input r34b_noNewLoop))) anl)))))
		(theorem F pub ex_exits ((p r bit set))
			#"a64_start ex_image p -> x_state ex_image p r -> bit = mz -> p4t_nativeExit ex_image p r bit"
			'(exp (exp (Lsyl r34b_mustRun (imp (imp ex_must))))))))
