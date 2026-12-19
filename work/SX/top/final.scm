# The headline: the main theorem for the generated compiler `c_r34_compile` itself, its result decoded by wave 3's
# `sxc_out`; the bridges not proved yet are premises over the real defs
(define-library (SX top final)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (SX top mod) F) SX/top/mod:)
		(prefix (only (SX bridge cc pimage) F) SX/bridge/cc/pimage:)
		(prefix (only (SX bridge cc blocks) F) SX/bridge/cc/blocks:)
		(prefix (only (SX bridge cc rdata) F) SX/bridge/cc/rdata:)
		(prefix (only (SX bridge cc pcong) F) SX/bridge/cc/pcong:)
		(prefix (only (SX bridge cc pej3) F) SX/bridge/cc/pej3:)
		(prefix (only (SX cc full top compile) F) SX/cc/full/top/compile:))
	(export F)
	(begin
		(define F (unit "SX/top/final"))
		(import-unit F SX/top/mod:F)
		(import-unit F SX/bridge/cc/pimage:F)
		(import-unit F SX/bridge/cc/blocks:F)
		(import-unit F SX/bridge/cc/rdata:F)
		(import-unit F SX/bridge/cc/pcong:F)
		(import-unit F SX/bridge/cc/pej3:F)
		(import-unit F SX/cc/full/top/compile:F)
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
		(define M "(sxb_mod m)")
		(define L "(sx_pair (c_r34_entry m) (sxb_ap sxc_bfG V))")
		(define R "(c_r34_compile m args bb kk)")
		(define D "(c_r34_data m args bb kk)")
		(define dat (s "r34_data " M " (sxb_nats args) (natv bb) (natv kk)"))
		(define old (s "(r34_blocks " M ") (" dat ")"))
		(define El (s "(sxb_bytes (sx_arg1 " R "))"))
		# The main theorem for the SX compiler: at typed `m`, `args`, `bb`, `kk`, when `c_r34_compile` returns `ok`,
		# every exiting run of the ELF of its octets emits no event and exits 0 only when WASM returns, 1 only when it
		# traps. Partial: `r34-fin` returns a state `V` (premise 5). The hypothesis `hB` is the one bridge not yet
		# proved: the bundles `sxbt_bun` of the slot table at the invocation's blocks and data
		(theorem F pub sxtop_final ((m args bb kk V class) (p r tr bit set) (bound k set)
				(hB #"sxbt_bun sxb_bytesG (sxb_data (sxb_cvG sxb_codeG) (c_r34_data m args bb kk)) (sx_pair (c_r34_entry m) (sxb_ap sxc_bfG V)) (c_r34_data m args bb kk)"))
			(s (pre "sx_isc_Module m" "sx_isc_Seq sxt_Nat args" "sx_isNat bb" "sx_isNat kk" "c_r34_fin m = sx_Some V"
					(s "ws_valid " M) (s "fg_room " M " (natv bb) (r34_depth " M ")")
					(s "fg_stk (ws_params (fe_fn " M " mz)) (sxb_nats args)") "paLT (natv kk) u20"
					(s "sx_head " R " = sym_ok") (s "a64_start " El " p") (s "x_state " El " p r")
					(s "p4c_run " El " p r tr bit"))
				"zEmpty tr /\\ ((bit = mz /\\ E. k fe_wRet " M " (natv bb) (sxb_nats args) k) \\/ (bit = u1 /\\ fe_wTrap "
				M " (natv bb) (sxb_nats args)))")
			(let* ((q (λ (i) (hyp 13 i)))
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
							(src `(mpbird (Lsyl sxc_pc_p4c_src_0 ,glE) (mpbird (Lsyl sxc_pc_p4c_src_1 ,dE) anr)))
							(slot `(!! iald k ,(app '(!! sxbt_E k a2 j2 m2 t2 q2 (!! sxc_bytesGSet a2) hB p4c_EAt)
								(app 'sxbv_blkTy (w 1) bl) (d4 'c_r34_dataTy w) src)))
							(top (app 'sxc_p4c_compileTop (w 1) (w 2) (w 3) (w 4) '(La1i mEqId) bl slot
								`(Lsyl sxpb_hOkData ,(w 1)) src)))
						`(exp (exp (exp (mEqTrd ,top (mEqTrd (Lsyl sxc_pc_p4c_compile_0 ,glE) (Lsyl sxc_pc_p4c_compile_1 ,dE))))))))
					(o (λ (i) (cond
						((<= i 4) (q i)) ((= i 5) `(iand ,(q 5) ,finG)) ((= i 6) `(Lsyl sxc_r34_blocksD ,(q 1)))
						((= i 7) lbC) ((= i 8) '(La1i sxc_r34_BG)) ((= i 9) dd) ((= i 10) cvI) (else (q (- i 5))))))
					(c (λ (i) `(Lsyl ,(o i) (Lsyl anl (Lsyl anl (Lsyl anl anl))))))
					(tyR (λ (q) (app 'c_r34_compileTy (q 1) (q 2) (q 3) (q 4))))
					(od (λ (q) `(Lsyl sxtop_outAt ,(tyR q))))
					(hBl '(Lsyl anr (Lsyl anl (Lsyl anl anl)))) (hLb '(Lsyl anr (Lsyl anl anl))) (hDd '(Lsyl anr anl))
					(cv `(Lmpd anr (Lmpd ,hDd (Lmpd ,hLb ,(c 10)))))
					(p7 (curry 5 `(mEqTrd ,(od c) (mEqTrd (Lsyl sxtop_outEq (Lsyl sxtop_compileAt ,hBl)) ,cv))))
					(hs (append (list (o 1) (o 5) (o 6) (o 7) (o 8) (o 9) p7) (map o (iota 11 1 15)) (list (od o))
						(map o (iota 15 1 19)))))
				(with-dummies (a1 c1 u1) (curry 13 (apply app (cons 'sxtop_modI hs))))))))
