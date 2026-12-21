# The SX compiler's result decoded is the old compile, from the bridges of the defs it is built of: the per-def
# bridges enter as hypotheses (`sxtop_from`) until they are proved; then the main theorem for its ELF (`sxtop_main`)
(define-library (bootstrap sx-compiler top from)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend wasm instr valid) fev-by fev-code)
		(prefix (only (bootstrap sx-compiler top fuel) F) bootstrap/sx-compiler/top/fuel:)
		(prefix (only (bootstrap sx-compiler decode ap) F) bootstrap/sx-compiler/decode/ap:)
		(prefix (only (bootstrap sx-compiler top e2e) F) bootstrap/sx-compiler/top/e2e:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/top/from"))
		(import-unit F bootstrap/sx-compiler/top/fuel:F)
		(import-unit F bootstrap/sx-compiler/decode/ap:F)
		(import-unit F bootstrap/sx-compiler/top/e2e:F)
		(define (app f h . hs) (fold (λ (acc h) (list 'Lmpd h acc)) (list 'Lsyl f h) hs))
		(define (hyp n i) (if (= i n) (if (= n 1) 'Lid 'anr) (list 'Lsyl (hyp (- n 1) i) 'anl)))
		(define (curry n pf) (if (<= n 1) pf (list 'exp (curry (- n 1) pf))))
		(define (up d p) (if (= d 0) p (list 'Lsyl (up (- d 1) p) 'anl)))
		(define (ap-eq e) `(sylc sxb_apEq (La1i mEqId) ,e))
		(define (s . l) (apply string-append l))
		# A universal over a type at a class of it
		(theorem F sxtop_inst ((T U class) (bound u w set) (P (wff u)) (Q wff) (h #"u = U -> (P <-> Q)"))
			#"A. u (u ec. T -> P) -> U e. T -> Q"
			(let* ((uw '(Lsyl anl anl))
					(uT `(sylc ax_8b (Lsyl eqcom ,uw) (Lsyl anr anr)))
					(uU `(mEqTrd (Lsyl (bi2i mSetEq) ,uw) (Lsyl anl anr))))
				`(!! opsElim w @ exp @ Lmpd anr @ Lsyl (!! get u @ exp @ exp @ mpbid (Lsyl h ,uU) (Lmpd ,uT (Lsyl anr anl)))
					anl)))
		# The initial worklist has the 3 roots
		(theorem F sxtop_cRetS () #"ir_isSet fe_cRet" (fev-code 17))
		(theorem F sxtop_cInvS () #"ir_isSet fe_cInvoke" (fev-code 16))
		(theorem F sxtop_w1S () #"ir_isSet (ir_pair fe_cRet cz)" (mm1-proof (fev-by '(ir_pairIsSet _ _))))
		(theorem F sxtop_w2S () #"ir_isSet (ir_pair mz (ir_pair fe_cRet cz))" (mm1-proof (fev-by '(ir_pairIsSet _ _))))
		(theorem F sxtop_w3S () #"ir_isSet (ir_pair fe_cInvoke (ir_pair mz (ir_pair fe_cRet cz)))"
			(mm1-proof (fev-by '(ir_pairIsSet _ _))))
		(theorem F sxtop_b0S ()
			#"ir_isSet (ir_pair (ir_block fe_aZf fe_sZf fe_tZf) (ir_pair (ir_block fe_aCp fe_sCp fe_tCp) (ir_pair (ir_block fe_aRet fe_S0 fe_tHRet) cz)))"
			(mm1-proof (fev-by '(ir_pairIsSet _ _))))
		# The start worklist has length 3, the constant of `sxtop_fuel`'s bound
		(theorem F pub sxtop_z0W () #"bk_len (r34_W r34_z0) = ms (ms (ms mz))"
			(let* ((l1 '(ax_mp r34t_listCz (ax_mp ir_czIsSet (ax_mp sxtop_cRetS r34t_listCons))))
					(l2 `(ax_mp ,l1 (ax_mp sxtop_w1S (ax_mp fev_mzS r34t_listCons))))
					(l3 `(ax_mp ,l2 (ax_mp sxtop_w2S (ax_mp sxtop_cInvS r34t_listCons))))
					(eW '(ax_mp fev_mzS (ax_mp sxtop_w3S (ax_mp sxtop_b0S (ax_mp mEqId r34h_eW))))))
				`(ax_mp (ax_mp ,l3 bkS_listLen) (ax_mp (ax_mp ,eW bkLc_k_bk_len_0) Teqtr))))
		# The guard of the old compile under the main theorem's premises
		(theorem F sxtop_src ((M Args B K class))
			#"ws_valid M -> fg_room M B (r34_depth M) -> fg_stk (ws_params (fe_fn M mz)) Args -> paLT K u20 -> p4c_src (r34_blocks M) (r34_data M Args B K)"
			(let ((p (λ (i) (hyp 4 i))))
				(curry 4 (app 'r34_src (p 1) `(Lsyl anr (Lsyl r34_deep ,(p 1))) `(sylc r34_immsValid ,(p 1) ,(p 2)) (p 3)
					`(Lsyl r34_expNat ,(p 4)) (p 4) `(Lsyl fg_roomB64 ,(p 2))))))
		# The shape of the `r34-fin` bridge (`sxb_r34Fin` of track C): `Some V` with `V` a state decoding to `r34_fin`
		(def F sxtop_hFin ((M T St Fin V class)) wff
			#"Fin = sx_Some V /\ (V e. T /\ sxb_ap St V = r34_fin M)")
		# Some list of length `N` holds every reachable code
		(def F sxtop_covN ((M N class) (dummy p set)) wff #"E. p (sxtop_cov M p /\ bk_len p = N)")
		(define L "(sx_pair En (sxb_ap Bf V))")
		(define old "(r34_blocks M) (r34_data M Args B K)")
		(define bridges
			(s "sxtop_hFin M T St Fin V -> (Fin = sx_Some V -> Bl = sx_Some " L ") -> sxb_ap Bd En = r34_entry M -> "
				"sxb_ap Lb " L " = ir_pair (sxb_ap Bd En) (sxb_ap Lb (sxb_ap Bf V)) -> "
				"A. u (u ec. T -> sxb_ap Lb (sxb_ap Bf u) = r34_B (sxb_ap St u)) -> "
				"sxb_ap Dd Dt = r34_data M Args B K -> (Bl = sx_Some " L " -> sxb_ap Lb " L " = r34_blocks M -> "
				"sxb_ap Dd Dt = r34_data M Args B K -> p4c_src " old " -> sxb_ap Od Res = p4c_compile " old ") -> "))
		(define prem
			"ws_valid M -> fg_room M B (r34_depth M) -> fg_stk (ws_params (fe_fn M mz)) Args -> paLT K u20 -> ")
		# The composite bridge: the decoded result is the old compile
		(theorem F pub sxtop_from ((M Args B K T St Bf V Fin En Bl Bd Lb Dt Dd Od Res class) (bound u set))
			(s bridges prem "sxb_ap Od Res = p4c_compile " old)
			(let* ((q (λ (i) (hyp 11 i)))
					(finS `(Lsyl anl ,(q 1))) (tV `(Lsyl anl (Lsyl anr ,(q 1)))) (stV `(Lsyl anr (Lsyl anr ,(q 1))))
					(bl `(Lmpd ,finS ,(q 2)))
					(h5 `(Teqeqd ,(ap-eq (ap-eq 'Lid)) (Lsyl bkS_ffstCong ,(ap-eq 'Lid))))
					(lbB `(Lmpd ,tV (Lsyl (!! sxtop_inst u w ,h5) ,(q 5))))
					(lbL `(mEqTrd ,(q 4) (sylc ir_pairEq ,(q 3) (mEqTrd ,lbB (Lsyl bkS_ffstCong ,stV)))))
					(src (app 'sxtop_src (q 8) (q 9) (q 10) (q 11))))
				(curry 11 `(Lmpd ,src (Lmpd ,(q 6) (Lmpd ,lbL (Lmpd ,bl ,(q 7))))))))
		# The main theorem for the SX compiler: with its result decoding to `ws_if H (bk_okv El) bk_error` (`H` it
		# accepted, `El` its ELF), every exiting run of the ELF behaves as `r34_e2e` says
		(theorem F pub sxtop_main ((M Args B K T St Bf V Fin En Bl Bd Lb Dt Dd Od Res class) (H wff) (El class)
				(p r tr bit set) (bound u k set))
			(s bridges prem "sxb_ap Od Res = ws_if H (bk_okv El) bk_error -> H -> a64_start El p -> x_state El p r -> "
				"p4c_run El p r tr bit -> zEmpty tr /\\ ((bit = mz /\\ E. k fe_wRet M B Args k) \\/ (bit = u1 /\\ fe_wTrap M B Args))")
			(let* ((p (λ (i) (hyp 16 i)))
					(cmp (apply app (cons 'sxtop_from (map p (iota 1 1 12)))))
					(out `(mEqTrd (opsSym ,(p 12)) ,cmp)))
				(curry 16 (app 'sxtop_e2e out (p 8) (p 9) (p 10) (p 11) (p 13) (p 14) (p 15) (p 16)))))))
