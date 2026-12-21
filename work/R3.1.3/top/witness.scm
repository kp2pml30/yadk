(define-library (R3.1.3 top witness)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 top r34) F) R3.1.3/top/r34:)
		(prefix (only (R3.1.3 top codes) F) R3.1.3/top/codes:)
		(only (model amd64 mem sem) bkM-add bkM-lt bkM-mul bkM-nat bkM-suc)
		(only (R3.1.3 stagebe R3.2.3 x xsLib) xs-pw))
	(export F)
	(begin
		(define F (unit "R3.1.3/top/witness"))
		(import-unit F R3.1.3/top/r34:F)
		(import-unit F R3.1.3/top/codes:F)
		(def F tw_data () class #"r34_data fg2_mod ws_xArgs fgxm_nine (Tb1 u2)")
		(def F tw_image () class #"p4c_image (r34_blocks fg2_mod) tw_data")
		(define slots (+ 21 (* 15 2097152)))
		(define cells 2816)
		(define page 65536)
		(define imms '(ax_mp fg2_room (ax_mp fg2_valid r34_immsValid)))
		(theorem F tw_argsLen () #"ws_len ws_xArgs = ms mz" '(ws_lenOf (ws_xOneSeq (ws_natSet (pSuccNat pZeroNat)))))
		(theorem F tw_argsNat () #"pNat (ws_len ws_xArgs)" '(mpbir (bNatCong tw_argsLen) (pSuccNat pZeroNat)))
		(theorem F tw_srcOk () #"p4c_src (r34_blocks fg2_mod) tw_data"
			`(ax_mp fgxm_b9 (ax_mp ,(bkM-lt 5 32) (ax_mp ,(bkM-nat 5) (ax_mp fg2_stk (ax_mp ,imms (ax_mp fg2_deep (ax_mp fg2_valid r34_src))))))))
		(theorem F tw_declared () #"tm_declared tw_data" `(ax_mp tw_argsNat (ax_mp ,(bkM-nat 5) (ax_mp fg2_valid r34_declsOk))))
		(theorem F tw_small ((bound j set)) #"A. j (word_below (bk_nb (r34_blocks fg2_mod)) j -> tm_small (r34_blocks fg2_mod) j)"
			`(ax_mp (ax_mp tw_declared (ax_mp ,imms (ax_mp fg2_deep (ax_mp fg2_valid (!! r34_templateOk j))))) (!! alimi j (imim2i anr))))
		(theorem F tw_slotsLe () #"ws_le (p4c_total (r34_blocks fg2_mod)) (pAdd p4_k0 (pMul uf u200000))"
			(let ((k0 `(La1i ,(bkM-nat 21))))
				(with-dummies () `(ax_mp tru (fgl_nLeTr (La1i p4cL_totalNat) (La1i (ax_mp ,(bkM-nat 21) bkS_TaddNat))
					(La1i (ax_mp (!! tw_small j) (ax_mp tw_srcOk tm_totalLe)))
					(tm_addLe ,k0 (La1i (ax_mp ,(bkM-nat 2097152) (ax_mp bkL_lenNat pMulNat))) ,k0
						(La1i (ax_mp ,(bkM-nat 2097152) (ax_mp ,(bkM-nat 15) pMulNat))) (fgl_leId ,k0)
						(mpbird (sylc ws_leCong (Dmulcom (La1i bkL_lenNat) (La1i ,(bkM-nat 2097152))) (Dmulcom (La1i ,(bkM-nat 15)) (La1i ,(bkM-nat 2097152))))
							(fgl_nLeMul (La1i bkL_lenNat) (La1i ,(bkM-nat 15)) (La1i ,(bkM-nat 2097152)) (La1i tw_blocks)))))))))
		# The data: 9 tables of 32 cells after 64 cells of the frame, and 1 page
		(theorem F tw_parts () #"p4_old tw_data = r34_tabs fg2_mod ws_xArgs fgxm_nine (Tb1 u2) /\ (p4_nh tw_data = ms mz /\ p4_hlen tw_data mz = u10000)"
			`(ax_mp (ax_mp (iani (iani fg2_valid ,(bkM-nat 5)) tw_argsNat) r34m_D)
				(iand anl (iand (Lsyl anl (Lsyl anl anr)) (mEqTrd (Lsyl anl (Lsyl anr (Lsyl anr (Lsyl anl anr)))) (La1i fg2_hz))))))
		(theorem F tw_ncellsCong ((C D class)) #"C = D -> bk_ncells C = bk_ncells D" (proof (by cong)))
		(theorem F tw_pow2Cong ((I K class)) #"I = K -> a64_pow2 I = a64_pow2 K" (proof (by cong)))
		(theorem F tw_atCong ((S I K class)) #"I = K -> x_at S I = x_at S K" (proof (by cong)))
		(theorem F tw_cellsLen () #"p4_cellsLen tw_data = Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 u1))))))))))"
			(let ((nine (let loop ((k 9)) (if (= k 0) 'mEqId `(mEqTr (Tsuceq ,(loop (- k 1))) ,(bkM-suc (- k 1)))))))
				`(mEqTr (Tmuleq2 (mEqTr (tw_ncellsCong (ax_mp tw_parts anl)) (mEqTr (Taddeq2 (mEqTr
					(Tmuleq1 (mEqTr (ax_mp tw_argsNat (ax_mp ,(bkM-nat 5) r34_nt)) ,nine))
					(mEqTr (Tmuleq2 (mEqTr (tw_pow2Cong (ax_mp tw_argsNat (ax_mp ,(bkM-nat 5) r34_dk))) (xs_pwV ,(bkM-nat 32) ,(xs-pw 5)))) ,(bkM-mul 9 32))))
					,(bkM-add 64 288)))) ,(bkM-mul 8 352))))
		(theorem F tw_prefix1 ((D class) (i set)) #"i = mz -> p4_nh D = ms mz /\ pNat (p4_hlen D mz) -> p4_prefix D (p4_nh D) = p4_hlen D mz"
			'(exp @ mEqTrd (Lsyl p4_prefixCong (Lsyl anl anr)) @ mEqTrd (La1i (ax_mp pZeroNat bkS_sumSucc)) @
				mEqTrd (Taddeqd (La1i bkS_sumZero) (mEqTrd (Lsyl tw_atCong (Lsyl ir_eqcom anl)) (mEqTrd (p4_lenAtD (mpbird (Lsyl bNatCong (Lsyl p4_hlenCong anl)) (Lsyl anr anr))) (Lsyl p4_hlenCong anl))))
					(Dadd01 (Lsyl anr anr))))
		(theorem F tw_heapLen () #"p4_prefix tw_data (p4_nh tw_data) = u10000"
			(with-dummies () '(ax_mp tw_parts (mEqTrd (Lsyl (ax_mp (ws_natSet pZeroNat) (!! eex i tw_prefix1)) (iand (Lsyl anl anr) (mpbird (Lsyl bNatCong (Lsyl anr anr)) (La1i tu10000)))) (Lsyl anr anr)))))
		(theorem F tw_fits () #"paLT (x_addr (p4_extent (p4c_total (r34_blocks fg2_mod)) tw_data)) u80000000"
			(let*
				# `(nat le n)`: a term is a natural of at most `n`
				((is (λ (e n) (list `(mpbir (bNatCong ,e) ,(bkM-nat n)) `(La1i (mpbir (word_ltCongL ,e) (ordLtSuccSelf ,(bkM-nat n)))) n)))
					(sum (λ (a b)
						(list `(ax_mp ,(car b) (ax_mp ,(car a) pAddNat))
							`(mpbid (La1i (ordLtCongR (Tsuceq ,(bkM-add (caddr a) (caddr b)))))
								(tm_addLe (La1i ,(car a)) (La1i ,(car b)) (La1i ,(bkM-nat (caddr a))) (La1i ,(bkM-nat (caddr b))) ,(cadr a) ,(cadr b)))
							(+ (caddr a) (caddr b)))))
					(code (list `(ax_mp p4cL_totalNat (ax_mp ,(bkM-nat 10) pMulNat))
						`(mpbid (La1i (ordLtCongR (Tsuceq (mEqTr (Tmuleq2 (mEqTr (Taddeq2 ,(bkM-mul 15 2097152)) ,(bkM-add 21 (* 15 2097152)))) ,(bkM-mul 10 slots)))))
							(fgl_nLeMul (La1i p4cL_totalNat) (La1i (ax_mp ,(bkM-nat 21) bkS_TaddNat)) (La1i ,(bkM-nat 10)) (La1i tw_slotsLe)))
						(* 10 slots)))
					(end (sum (is 'mEqId 4194304) (sum (is (bkM-add 120 10) 130) (sum (sum code (is 'tw_cellsLen cells)) (is 'tw_heapLen page)))))
					(n (caddr end)) (top 2147483648))
				`(ax_mp tru (fgl_nLtLe (La1i ,(car end)) (La1i ,(bkM-nat top)) ,(cadr end)
					(La1i (mpbir (ax_mp ,(bkM-nat top) (ax_mp ,(bkM-nat n) ordSucc)) ,(bkM-lt n top)))))))
		(theorem F pub tw_premises () #"(ws_valid fg2_mod /\ fg_room fg2_mod fgxm_nine (r34_depth fg2_mod)) /\ (fg_stk (ws_params (fe_fn fg2_mod mz)) ws_xArgs /\ (paLT (Tb1 u2) u20 /\ paLT (x_addr (p4_extent (p4c_total (r34_blocks fg2_mod)) tw_data)) u80000000))"
			`(iani (iani fg2_valid (ax_mp fg2_room (ax_mp fg2_deep (ax_mp fg2_valid r34_room)))) (iani fg2_stk (iani ,(bkM-lt 5 32) tw_fits))))
		(define (run f) `(ax_mp tw_fits (ax_mp ,(bkM-lt 5 32) (ax_mp fg2_stk (ax_mp (ax_mp tw_premises (Lsyl anr anl)) (ax_mp fg2_valid ,f))))))
		(theorem F pub tw_accept () #"p4c_compile (r34_blocks fg2_mod) tw_data = bk_okv tw_image /\ (a64_elf tw_image /\ a64_start tw_image x_entry)"
			(run 'r34_acceptR))
		# WASM traps, and its runs are deterministic
		(theorem F tw_noRet ((k set)) #"~ fe_wRet fg2_mod fgxm_nine ws_xArgs k"
			(with-dummies () '(!! nexi n @ !! nexi m @ mt (Lmpd (La1i ws_boundsNotLive) (Lmpd (La1i fg2_trace) (Lmpd (La1i ws_okNotLive) fgx_det))) fgt_okBounds)))
		(theorem F pub tw_traps ((p r tr bit set)) #"a64_start tw_image p -> x_state tw_image p r -> p4c_run tw_image p r tr bit -> zEmpty tr /\ bit = u1"
			(with-dummies () `(exp @ exp @ Lsyl (anim2 (eori (Lsyl (absurd (!! nexi k tw_noRet)) anr) anl)) (bkS_Tsyl3 ,(run 'r34_e2e) anll anlr anr))))))
