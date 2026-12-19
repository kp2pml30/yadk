# The SX compiler's result decoded is the old compile, from the bridges of the defs it is built of: the per-def
# bridges enter as hypotheses (`sxtop_from`) until they are proved; then the main theorem for its ELF (`sxtop_main`)
(define-library (SX top from)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (R3.1.3 fe valid) fev-by fev-code)
		(prefix (only (SX top iter) F) SX/top/iter:)
		(prefix (only (SX top e2e) F) SX/top/e2e:))
	(export F)
	(begin
		(define F (unit "SX/top/from"))
		(import-unit F SX/top/iter:F)
		(import-unit F SX/top/e2e:F)
		(define (app f h . hs) (fold (λ (acc h) (list 'Lmpd h acc)) (list 'Lsyl f h) hs))
		(define (hyp n i) (if (= i n) (if (= n 1) 'Lid 'anr) (list 'Lsyl (hyp (- n 1) i) 'anl)))
		(define (curry n pf) (if (<= n 1) pf (list 'exp (curry (- n 1) pf))))
		(define (up d p) (if (= d 0) p (list 'Lsyl (up (- d 1) p) 'anl)))
		(define (ap-eq e) `(sylc sxb_apEq (La1i mEqId) ,e))
		(define (s . l) (apply string-append l))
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
		(theorem F sxtop_z0W () #"bk_len (r34_W r34_z0) = ms (ms (ms mz))"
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
		(define U "(sxb_ap It (ws_pr Fu Z0))")
		(define u3 "(ms (ms (ms mz)))")
		(define nF "(ws_len (ws_funcs M))")
		# The `r34-fin` bridge for the current binary `r34-iter`, from the bridges of `r34-next`, `r34-done`, `r34-z0`,
		# `r34-fuel`, the `r34-iter` equations and the cover by `code-size`
		(theorem F pub sxtop_finIter ((M T St Nx Dn It Z0 Fu Fs Fin class))
			(s "sxtop_hNx M T St Nx -> sxtop_hDn M T St Dn -> sxtop_hIt T Nx Dn It -> "
				"Z0 e. T -> sxb_ap St Z0 = r34_z0 -> sx_isNat Fu -> "
				"natv Fu = pAdd (pAdd (Tb0 " nF ") " u3 ") (pMul sxtop_k4 (pAdd " u3 " (natv Fs))) -> "
				"sxtop_covN M (pAdd " u3 " (natv Fs)) -> "
				"Fin = ws_if (sxb_ap Dn " U " = sx_True) (sx_Some " U ") sx_None -> sxtop_hFin M T St Fin " U)
			(let* ((q (λ (i) (up 1 (hyp 9 i))))
					(cov '(Lsyl anl anr)) (lenP '(Lsyl anr anr))
					(pF '(La1i fgt_lenNat)) (pa `(sylc pAddNat ,pF ,pF))
					(p3 '(La1i (ax_mp (ax_mp (ax_mp pZeroNat pSuccNat) pSuccNat) pSuccNat)))
					(pc '(sylc pMulNat (La1i sxtop_k4Nat) (La1i r34h_lenNat)))
					(R `(mEqTrd (Lsyl Taddeq1 (Daddcom ,pa ,p3)) (mEqTrd (Daddass ,p3 ,pa ,pc)
						(mEqTrd (Taddeq2d (Daddcom ,pa ,pc)) (mEqTrd (opsSym (Daddass ,p3 ,pc ,pa))
							(Lsyl Taddeq1 (Lsyl Taddeq1 (La1i (ax_mp sxtop_z0W Teqcom)))))))))
					(E `(mEqTrd ,(q 7) (mEqTrd (Taddeq2d (Tmuleq2d (opsSym ,lenP))) ,R)))
					(pFu `(Lsyl natvNat ,(q 6)))
					(leBF `(r34h_leEq (r34h_leRefl ,pFu) ,E (La1i mEqId)))
					(nlt `(mtd (Lsyl r34h_leNo ,pFu) (exp (r34h_leTr (Lsyl pSuccNat ,(up 1 pFu)) anr ,(up 1 leBF)))))
					(it (app 'sxtop_iter (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) cov nlt))
					(tU (app 'sxtop_itT (q 3) (q 4) (q 6)))
					(dn `(mpbird ,(app 'sxtop_dn (q 2) tU) (Lsyl anl ,it))))
				(curry 9 `(Lmpd ,(hyp 9 8) @ !! opsElim p @ exp @
					iand (mEqTrd ,(q 9) (Lsyl ws_ifT ,dn)) (iand ,tU (opsSym (Lsyl anr ,it)))))))
		(define L "(sx_pair En (sxb_ap Bf V))")
		(define old "(r34_blocks M) (r34_data M Args B K)")
		(define bridges
			(s "sxtop_hFin M T St Fin V -> (Fin = sx_Some V -> Bl = sx_Some " L ") -> sxb_ap Bd En = r34_entry M -> "
				"sxb_ap Lb " L " = ir_pair (sxb_ap Bd En) (sxb_ap Lb (sxb_ap Bf V)) -> "
				"A. u (u ec. T -> sxb_ap Lb (sxb_ap Bf u) = r34_B (sxb_ap St u)) -> "
				"sxb_ap Dd Dt = r34_data M Args B K -> (Bl = sx_Some " L " -> Res = sxb_ap Cc (ws_pr " L " Dt)) -> "
				"(sxb_ap Lb " L " = r34_blocks M -> sxb_ap Dd Dt = r34_data M Args B K -> p4c_src " old " -> "
				"sxb_ap Od (sxb_ap Cc (ws_pr " L " Dt)) = p4c_compile " old ") -> "))
		(define prem
			"ws_valid M -> fg_room M B (r34_depth M) -> fg_stk (ws_params (fe_fn M mz)) Args -> paLT K u20 -> ")
		# The composite bridge: the decoded result is the old compile
		(theorem F pub sxtop_from ((M Args B K T St Bf V Fin En Bl Bd Lb Dt Dd Cc Od Res class) (bound u set))
			(s bridges prem "sxb_ap Od Res = p4c_compile " old)
			(let* ((q (λ (i) (hyp 12 i)))
					(finS `(Lsyl anl ,(q 1))) (tV `(Lsyl anl (Lsyl anr ,(q 1)))) (stV `(Lsyl anr (Lsyl anr ,(q 1))))
					(res `(Lmpd (Lmpd ,finS ,(q 2)) ,(q 7)))
					(h5 `(Teqeqd ,(ap-eq (ap-eq 'Lid)) (Lsyl bkS_ffstCong ,(ap-eq 'Lid))))
					(lbB `(Lmpd ,tV (Lsyl (!! sxtop_inst u w ,h5) ,(q 5))))
					(lbL `(mEqTrd ,(q 4) (sylc ir_pairEq ,(q 3) (mEqTrd ,lbB (Lsyl bkS_ffstCong ,stV)))))
					(src (app 'sxtop_src (q 9) (q 10) (q 11) (q 12)))
					(cmp `(Lmpd ,src (Lmpd ,(q 6) (Lmpd ,lbL ,(q 8))))))
				(curry 12 `(mEqTrd ,(ap-eq res) ,cmp))))
		# The main theorem for the SX compiler: with its result decoding to `ws_if H (bk_okv El) bk_error` (`H` it
		# accepted, `El` its ELF), every exiting run of the ELF behaves as `r34_e2e` says
		(theorem F pub sxtop_main ((M Args B K T St Bf V Fin En Bl Bd Lb Dt Dd Cc Od Res class) (H wff) (El class)
				(p r tr bit set) (bound u k set))
			(s bridges prem "sxb_ap Od Res = ws_if H (bk_okv El) bk_error -> H -> a64_start El p -> x_state El p r -> "
				"p4c_run El p r tr bit -> zEmpty tr /\\ ((bit = mz /\\ E. k fe_wRet M B Args k) \\/ (bit = u1 /\\ fe_wTrap M B Args))")
			(let* ((p (λ (i) (hyp 17 i)))
					(cmp (apply app (cons 'sxtop_from (map p (iota 1 1 13)))))
					(out `(mEqTrd (opsSym ,(p 13)) ,cmp)))
				(curry 17 (app 'sxtop_e2e out (p 9) (p 10) (p 11) (p 12) (p 14) (p 15) (p 16) (p 17)))))))
