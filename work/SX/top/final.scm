# The headline: the main theorem for the generated compiler `c_r34_compile` itself, its result decoded by wave 3's
# `sxc_out`; the bridges not proved yet are premises over the real defs
(define-library (SX top final)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (SX top mod) F) SX/top/mod:)
		(prefix (only (SX bridge cc image) F) SX/bridge/cc/image:)
		(prefix (only (SX cc full top compile) F) SX/cc/full/top/compile:))
	(export F)
	(begin
		(define F (unit "SX/top/final"))
		(import-unit F SX/top/mod:F)
		(import-unit F SX/bridge/cc/image:F)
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
		(define L "(sx_pair (c_r34_entry m) (sxb_ap Bf V))")
		(define R "(c_r34_compile m args bb kk)")
		(define D "(c_r34_data m args bb kk)")
		(define dat (s "r34_data " M " (sxb_nats args) (natv bb) (natv kk)"))
		(define old (s "(r34_blocks " M ") (" dat ")"))
		(define El (s "(sxb_bytes (sx_arg1 " R "))"))
		# The main theorem for the SX compiler: at typed `m`, `args`, `bb`, `kk`, when `c_r34_compile` returns `ok`,
		# every exiting run of the ELF of its octets emits no event and exits 0 only when WASM returns, 1 only when it
		# traps. Premises 5 to 10 are the bridges not yet proved: `r34-fin` (`T`, `St` the state type and decoder),
		# `r34-blocks` (`Bf` the graph of `r34-B`), the block list decoder `Lb` at a cons, `r34-B`, `r34-data` (`Dd`
		# the data decoder), the backend's `c-p4c-compile__cv-eq`
		(theorem F pub sxtop_final ((m args bb kk T St Bf V Lb Dd class) (p r tr bit set) (bound u k set))
			(s (pre "sx_isc_Module m" "sx_isc_Seq sxt_Nat args" "sx_isNat bb" "sx_isNat kk"
					(s "sxtop_hFin " M " T St (c_r34_fin m) V") (s "(c_r34_fin m = sx_Some V -> c_r34_blocks m = sx_Some " L ")")
					(s "sxb_ap Lb " L " = ir_pair (r34_entry " M ") (sxb_ap Lb (sxb_ap Bf V))")
					"A. u (u ec. T -> sxb_ap Lb (sxb_ap Bf u) = r34_B (sxb_ap St u))"
					(s "sxb_ap Dd " D " = " dat)
					(s "(sxb_ap Lb " L " = r34_blocks " M " -> sxb_ap Dd " D " = " dat " -> p4c_src " old
						" -> sxc_out (c_p4c_compile__at_cv_eq " L " " D ") = p4c_compile " old ")")
					(s "ws_valid " M) (s "fg_room " M " (natv bb) (r34_depth " M ")")
					(s "fg_stk (ws_params (fe_fn " M " mz)) (sxb_nats args)") "paLT (natv kk) u20"
					(s "sx_head " R " = sym_ok") (s "a64_start " El " p") (s "x_state " El " p r")
					(s "p4c_run " El " p r tr bit"))
				"zEmpty tr /\\ ((bit = mz /\\ E. k fe_wRet " M " (natv bb) (sxb_nats args) k) \\/ (bit = u1 /\\ fe_wTrap "
				M " (natv bb) (sxb_nats args)))")
			(let* ((q (λ (i) (hyp 18 i)))
					(c (λ (i) `(Lsyl ,(q i) (Lsyl anl (Lsyl anl (Lsyl anl anl))))))
					(tyR (λ (q) (app 'c_r34_compileTy (q 1) (q 2) (q 3) (q 4))))
					(od (λ (q) `(Lsyl sxtop_outAt ,(tyR q))))
					(hBl '(Lsyl anr (Lsyl anl (Lsyl anl anl)))) (hLb '(Lsyl anr (Lsyl anl anl))) (hDd '(Lsyl anr anl))
					(cv `(Lmpd anr (Lmpd ,hDd (Lmpd ,hLb ,(c 10)))))
					(p7 (curry 5 `(mEqTrd ,(od c) (mEqTrd (Lsyl sxtop_outEq (Lsyl sxtop_compileAt ,hBl)) ,cv))))
					(hs (append (list (q 1) (q 5) (q 6) (q 7) (q 8) (q 9) p7) (map q (iota 11 1 15)) (list (od q))
						(map q (iota 15 1 19)))))
				(curry 18 (apply app (cons 'sxtop_modI hs)))))))
