# The headline: the main theorem for the generated compiler `c_r34_compile` itself, its result decoded by wave 3's
# `sxc_out`
(define-library (bootstrap sx-compiler top final)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (bootstrap sx-compiler top mod) F) bootstrap/sx-compiler/top/mod:)
		(prefix (only (bootstrap sx-compiler bridge pimage) F) bootstrap/sx-compiler/bridge/pimage:)
		(prefix (only (bootstrap sx-compiler bridge blocks) F) bootstrap/sx-compiler/bridge/blocks:)
		(prefix (only (bootstrap sx-compiler bridge rdata) F) bootstrap/sx-compiler/bridge/rdata:)
		(prefix (only (bootstrap sx-compiler bridge pcong) F) bootstrap/sx-compiler/bridge/pcong:)
		(prefix (only (bootstrap sx-compiler bridge pej3) F) bootstrap/sx-compiler/bridge/pej3:)
		(prefix (only (bootstrap sx-compiler bridge bun) F) bootstrap/sx-compiler/bridge/bun:)
		(prefix (only (bootstrap sx-compiler bridge stn) F) bootstrap/sx-compiler/bridge/stn:)
		(prefix (only (bootstrap sx-compiler export top compile) F) bootstrap/sx-compiler/export/top/compile:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/top/final"))
		(import-unit F bootstrap/sx-compiler/top/mod:F)
		(import-unit F bootstrap/sx-compiler/bridge/pimage:F)
		(import-unit F bootstrap/sx-compiler/bridge/blocks:F)
		(import-unit F bootstrap/sx-compiler/bridge/rdata:F)
		(import-unit F bootstrap/sx-compiler/bridge/pcong:F)
		(import-unit F bootstrap/sx-compiler/bridge/pej3:F)
		(import-unit F bootstrap/sx-compiler/bridge/bun:F)
		(import-unit F bootstrap/sx-compiler/bridge/stn:F)
		(import-unit F bootstrap/sx-compiler/export/top/compile:F)
		(define (app f h . hs) (fold (λ (acc h) (list 'Lmpd h acc)) (list 'Lsyl f h) hs))
		(define (hyp n i) (if (= i n) (if (= n 1) 'Lid 'anr) (list 'Lsyl (hyp (- n 1) i) 'anl)))
		(define (curry n pf) (if (<= n 1) pf (list 'exp (curry (- n 1) pf))))
		(define (s . l) (apply string-append l))
		(define (pre . l) (apply s (map (λ (x) (s x " -> ")) l)))
		(theorem F sxtop_outEq ((X Y class)) #"X = Y -> sxc_out X = sxc_out Y" '(:steps (by cong)))
		(theorem F sxtop_arg1Eq ((X Y class)) #"X = Y -> sx_arg1 X = sx_arg1 Y" '(:steps (by cong)))
		(theorem F sxtop_okL ((X class)) #"sx_head X = sym_ok -> sx_isc_Out X -> sx_isList sxt_Nat (sx_arg1 X)"
			(let* ((eq '(mEqTrd (Lsyl Teqcom anl) (mEqTrd (Lsyl sx_headEq anr) (La1i sx_headNode))))
					(h1 `(exp (Lsyl (ax_mp sym_ok_ne_err absurd) ,eq)))
					(e `(eord ,h1 (La1i anr))))
				`(exp (Lmpd (Lsyl sx_isc_OutInv anr) (Lsyl ,e anl)))))
		(theorem F sxtop_bySet ((Y class)) #"sx_isList sxt_Nat Y -> ws_isSet (sxb_bytes Y)"
			(with-dummies (i1 y1 z1 b1 a1 c1 d1 x1 l1 w1 v1) '(sxb_bytesSet sxb_natTE)))
		# A typed result decodes to a set
		(theorem F sxtop_outSet ((X class)) #"sx_isc_Out X -> ws_isSet (sxc_out X)"
			(with-dummies (a1)
				'(casesd
					(exp (sylc sxb_setEq (Lsyl Teqcom (Lsyl ws_ifT anr))
						(Lsyl sxc_okvSet (Lsyl sxtop_bySet (sylc sxtop_okL anr anl)))))
					(exp (sylc sxb_setEq (Lsyl Teqcom (Lsyl ws_ifF anr)) (La1i sxc_errSet))))))
		(def F pub sxtop_outG ((dummy x set)) class #"sxb_fn x (sxc_out x)")
		(theorem F pub sxtop_outAt ((X class)) #"sx_isc_Out X -> sxb_ap sxtop_outG X = sxc_out X"
			(with-dummies (x1) '(sylc (sxb_apFn sxtop_outEq) sx_indSet sxtop_outSet)))
		# `r34-compile`: when `r34-blocks` gives blocks, the backend's instance at them and the data
		(theorem F pub sxtop_compileAt ((M A B K L class))
			#"c_r34_blocks M = sx_Some L -> c_r34_compile M A B K = c_p4c_compile__at_cv_eq L (c_r34_data M A B K)"
			'(mEqTrd (Lsyl ws_ifT (mEqTrd (Lsyl sx_headEq Lid) (La1i sx_headNode)))
				(sylc c_p4c_compile__at_cv_eqEq (mEqTrd (Lsyl sxtop_arg1Eq Lid) (La1i sx_arg1Node)) (La1i mEqId))))
		# `ok` from `r34-compile` means `r34-blocks`, so `r34-fin`, returned `Some`
		(theorem F sxtop_finOk ((M A B K class))
			#"sx_head (c_r34_compile M A B K) = sym_ok -> c_r34_fin M = sx_Some (c_r34_fin_u M)"
			(let* ((ne (λ (n eq) `(sylc absurd (La1i ,n) ,eq)))
					(hd (λ (h x) `(mEqTrd (Lsyl Teqcom ,h) (mEqTrd (Lsyl sx_headEq ,x) (La1i sx_headNode)))))
					(fN '(Lsyl ws_ifF (Lsyl anr anl)))
					(bN '(Lsyl ws_ifF (Lsyl anr anl)))
					(err (ne 'sym_ok_ne_err (hd '(Lsyl anl (Lsyl anl anl)) '(Lsyl ws_ifF anr)))))
				`(casesd (exp (Lsyl ws_ifT anr))
					(exp (casesd (exp ,(ne 'sym_Some_ne_None (hd 'anr fN)))
						(exp (casesd (exp ,(ne 'sym_Some_ne_None (hd 'anr bN))) (exp ,err))))))))
		(define M "(sxb_mod m)")
		(define L "(sx_pair (c_r34_entry m) (sxb_ap sxc_bfG (c_r34_fin_u m)))")
		(define R "(c_r34_compile m args bb kk)")
		(define D "(c_r34_data m args bb kk)")
		(define dat (s "r34_data " M " (sxb_nats args) (natv bb) (natv kk)"))
		(define old (s "(r34_blocks " M ") (" dat ")"))
		(define El (s "(sxb_bytes (sx_arg1 " R "))"))
		# The blocks and data when both are typed, else the typed defaults: the slot table's bundles at them are
		# hypothesis-free
		(define ty "(sx_isc_IrList (sxt_c_Block sxt_c_CodeVal) L /\\ sx_isc_Data sxt_c_CodeVal D)")
		(def F pub sxtop_M0 () class #"sx_Module sx_SNil sx_Z sx_SNil")
		(def F pub sxtop_wL ((L D class)) class (s "ws_if " ty " L sx_nil"))
		(def F pub sxtop_wD ((L D class)) class (s "ws_if " ty " D (c_r34_data sxtop_M0 sx_SNil sx_Z sx_Z)"))
		(theorem F sxtop_wL0 ((L D class))
			#"sx_isc_IrList (sxt_c_Block sxt_c_CodeVal) sx_nil -> sx_isc_IrList (sxt_c_Block sxt_c_CodeVal) (sxtop_wL L D)"
			'(casesd (exp (mpbird (Lsyl sx_indCong (Lsyl ws_ifT anr)) (Lsyl anl anr)))
				(exp (mpbird (Lsyl sx_indCong (Lsyl ws_ifF anr)) anl))))
		(theorem F sxtop_wD0 ((L D class))
			(s "sx_isc_Data sxt_c_CodeVal (c_r34_data sxtop_M0 sx_SNil sx_Z sx_Z) -> "
				"sx_isc_Data sxt_c_CodeVal (sxtop_wD L D)")
			'(casesd (exp (mpbird (Lsyl sx_indCong (Lsyl ws_ifT anr)) (Lsyl anr anr)))
				(exp (mpbird (Lsyl sx_indCong (Lsyl ws_ifF anr)) anl))))
		(theorem F sxtop_wLTy ((L D class)) #"sx_isc_IrList (sxt_c_Block sxt_c_CodeVal) (sxtop_wL L D)"
			'(ax_mp sx_isc_IrList_nil sxtop_wL0))
		(theorem F sxtop_wDTy ((L D class)) #"sx_isc_Data sxt_c_CodeVal (sxtop_wD L D)"
			'(ax_mp (ax_mp sx_isNat_Z (ax_mp sx_isNat_Z (ax_mp sx_isc_Seq_SNil
				(ax_mp (ax_mp sx_isc_Seq_SNil (ax_mp sx_isNat_Z (ax_mp sx_isc_Seq_SNil sx_isc_Module_Module)))
					c_r34_dataTy)))) sxtop_wD0))
		(theorem F sxtop_wLEq ((L D class)) (s ty " -> sxtop_wL L D = L") 'ws_ifT)
		(theorem F sxtop_wDEq ((L D class)) (s ty " -> sxtop_wD L D = D") 'ws_ifT)
		(theorem F sxtop_someEq ((X Y class)) #"X = Y -> sx_Some X = sx_Some Y" '(:steps (by cong)))
		(theorem F sxtop_glEq ((G X Y class)) #"X = Y -> sxb_gl G X = sxb_gl G Y" '(:steps (by cong)))
		(theorem F sxtop_dataEq ((G X Y class)) #"X = Y -> sxb_data G X = sxb_data G Y" '(:steps (by cong)))
		(theorem F sxtop_hOkEq ((X Y class)) #"X = Y -> (sxpb_hOk X <-> sxpb_hOk Y)"
			(let ((nh '(Lsyl natvEq (Lsyl c_p4_nhEq Lid))))
				`(aneqd (Lsyl word_ltCongL ,nh)
					(!! aleqd k (imeq2d (imeqd (Lsyl ordLtCongR ,nh)
						(noteqd (bitrd (Lsyl word_ltCongL (Lsyl natvEq (sylc c_p4_hlenEq Lid (La1i mEqId))))
							(Lsyl ordLtCongR (Lsyl natvEq (Lsyl list_lenEq (sylc c_p4_hbytesEq Lid (La1i mEqId)))))))))))))
		(define (sxtop-stmt El . eq)
			(s (apply pre (append (list "sx_isc_Module m" "sx_isc_Seq sxt_Nat args" "sx_isNat bb" "sx_isNat kk"
						(s "ws_valid " M) (s "fg_room " M " (natv bb) (r34_depth " M ")")
						(s "fg_stk (ws_params (fe_fn " M " mz)) (sxb_nats args)") "paLT (natv kk) u20"
						(s "sx_head " R " = sym_ok"))
					eq (list (s "a64_start " El " p") (s "x_state " El " p r") (s "p4c_run " El " p r tr bit"))))
				"zEmpty tr /\\ ((bit = mz /\\ E. k fe_wRet " M " (natv bb) (sxb_nats args) k) \\/ (bit = u1 /\\ fe_wTrap "
				M " (natv bb) (sxb_nats args)))"))
		(theorem F sxtop_bkEq ((X Y class)) #"X = Y -> bk_okv X = bk_okv Y" '(:steps (by cong)))
		(theorem F sxtop_okvEq ((ph wff) (X Y class)) #"X = Y -> ws_if ph (bk_okv X) bk_error = ws_if ph (bk_okv Y) bk_error"
			(app 'ws_ifEq '(La1i biid) 'sxtop_bkEq '(La1i mEqId)))
		# `sxtop_final` at any name `Elf` of its ELF
		(theorem F pub sxtop_finalAt ((m args bb kk Elf class) (p r tr bit set) (bound k set))
			(sxtop-stmt "Elf" (s El " = Elf"))
			# the old premise 5, `r34-fin` returning, from `ok` (premise 9); premise 10 names the ELF
			(let* ((q (λ (i) (cond ((<= i 4) (hyp 13 i)) ((= i 5) `(Lsyl sxtop_finOk ,(hyp 13 9)))
						((<= i 10) (hyp 13 (- i 1))) (else (hyp 13 i)))))
					(finG (app 'sxc_r34_finG (q 1) (q 5)))
					(stV `(Lsyl sx_isc_State_elE (Lsyl anl ,finG)))
					(lbC (app 'sxc_lbConsE (q 1) stV `(Lsyl sxc_r34_entryB ,(q 1))))
					(d4 (λ (t q) (app t (q 1) (q 2) (q 3) (q 4))))
					(dd `(mEqTrd (Lsyl sxc_ddGAt ,(d4 'c_r34_dataTy q)) ,(d4 'sxc_r34_data q)))
					# under the 3 antecedents of the `cv-eq` premise, the last `p4c_src` of the old blocks and data
					(cvI (let* ((w (λ (i) `(Lsyl ,(q i) (Lsyl anl (Lsyl anl anl)))))
							(bl (app 'sxc_r34_blocksD (w 1) (w 5)))
							(glE (app 'sxc_r34_blocksG (w 1) (w 5) bl))
							(dE (d4 'sxc_r34_data w))
							# the guard holds, so the guarded blocks and data are the real ones
							(cnd `(iand ,(app 'sxbv_blkTy (w 1) bl) ,(d4 'c_r34_dataTy w)))
							(eL `(Lsyl sxtop_wLEq ,cnd)) (eD `(Lsyl sxtop_wDEq ,cnd))
							(glW `(mEqTrd (Lsyl sxtop_glEq ,eL) ,glE)) (dW `(mEqTrd (Lsyl sxtop_dataEq ,eD) ,dE))
							(src `(mpbird (Lsyl sxc_pc_p4c_src_0 ,glW) (mpbird (Lsyl sxc_pc_p4c_src_1 ,dW) anr)))
							(hBc '(ax_mp sxtop_wDTy (ax_mp sxtop_wLTy
								(!! sxc_bunTy n3 u3 s3 g3 j3 m3 t3 ga3 gb3 q3 o3 r3 x3 y3 z3 a3 b3 c3 v3))))
							(st (app 'sxc_stEqs '(La1i sxtop_wLTy) '(La1i sxtop_wDTy) src))
							(slot `(!! iald k ,(app `(!! sxbt_E k a2 j2 m2 t2 q2 (!! sxc_bytesGSet a2)
									(Lsyl sxc_bytesGAt (Lsyl sx_isList_elE sx_elOf)) ,hBc p4c_EAt)
								'(La1i sxtop_wLTy) '(La1i sxtop_wDTy) `(Lsyl anl (Lsyl anl ,st)) `(Lsyl anr (Lsyl anl ,st))
								`(Lsyl anr ,st) src)))
							(blW `(mEqTrd ,bl (Lsyl sxtop_someEq (Lsyl Teqcom ,eL))))
							(ok `(mpbird (Lsyl sxtop_hOkEq ,eD) (sylc sxpb_hOkData ,(w 1) ,(w 6))))
							(top (app 'sxc_p4c_compileTop (w 1) (w 2) (w 3) (w 4) eD blW slot ok src))
							(cvE `(Lsyl sxtop_outEq (sylc c_p4c_compile__at_cv_eqEq (Lsyl Teqcom ,eL) (Lsyl Teqcom ,eD)))))
						`(exp (exp (exp (mEqTrd ,cvE (mEqTrd ,top
							(mEqTrd (Lsyl sxc_pc_p4c_compile_0 ,glW) (Lsyl sxc_pc_p4c_compile_1 ,dW)))))))))
					(o (λ (i) (cond
						((<= i 4) (q i)) ((= i 5) `(iand ,(q 5) ,finG)) ((= i 6) `(Lsyl sxc_r34_blocksD ,(q 1)))
						((= i 7) lbC) ((= i 8) '(La1i sxc_r34_BG)) ((= i 9) dd) ((= i 10) cvI) (else (q (- i 5))))))
					(c (λ (i) `(Lsyl ,(o i) (Lsyl anl (Lsyl anl (Lsyl anl anl))))))
					(tyR (λ (q) (app 'c_r34_compileTy (q 1) (q 2) (q 3) (q 4))))
					(od (λ (q) `(Lsyl sxtop_outAt ,(tyR q))))
					(hBl '(Lsyl anr (Lsyl anl (Lsyl anl anl)))) (hLb '(Lsyl anr (Lsyl anl anl))) (hDd '(Lsyl anr anl))
					(cv `(Lmpd anr (Lmpd ,hDd (Lmpd ,hLb ,(c 10)))))
					(p7 (curry 5 `(mEqTrd ,(od c) (mEqTrd (Lsyl sxtop_outEq (Lsyl sxtop_compileAt ,hBl)) ,cv))))
					(hs (append (list (o 1) (o 5) (o 6) (o 7) (o 8) (o 9) p7) (map o (iota 11 1 15))
						(list `(mEqTrd ,(od o) (Lsyl sxtop_okvEq ,(hyp 13 10)))) (map o (iota 15 1 19)))))
				(with-dummies (a1 c1 u1) (curry 13 (apply app (cons 'sxtop_modI hs))))))
		# The main theorem for the SX compiler: at typed `m`, `args`, `bb`, `kk`, when `c_r34_compile` returns `ok`,
		# every exiting run of the ELF of its octets emits no event and exits 0 only when WASM returns, 1 only when it
		# traps
		(theorem F pub sxtop_final ((m args bb kk class) (p r tr bit set) (bound k set)) (sxtop-stmt El)
			(curry 12 (apply app (cons '(!! sxtop_finalAt k)
				(append (map (λ (i) (hyp 12 i)) (iota 1 1 10)) (list '(La1i mEqId)) (map (λ (i) (hyp 12 i)) (iota 10 1 13)))))))))
