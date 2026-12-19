# The headline: the main theorem for the generated compiler `c_r34_compile` itself, its result decoded by wave 3's
# `sxc_out`; the bridges not proved yet are premises over the real defs
(define-library (SX top final)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (SX top mod) F) SX/top/mod:)
		(prefix (only (SX bridge cc image) F) SX/bridge/cc/image:)
		(prefix (only (SX bridge cc fin) F) SX/bridge/cc/fin:)
		(prefix (only (SX cc full top compile) F) SX/cc/full/top/compile:))
	(export F)
	(begin
		(define F (unit "SX/top/final"))
		(import-unit F SX/top/mod:F)
		(import-unit F SX/bridge/cc/image:F)
		(import-unit F SX/bridge/cc/fin:F)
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
		# traps. Partial: `r34-fin` returns a state `V` (premise 5). Premises 6 to 8 are the bridges not yet proved:
		# the block list decoder `sxc_lbG` at a cons, `r34-data` (`Dd` the data decoder), the backend's
		# `c-p4c-compile__cv-eq`
		(theorem F pub sxtop_final ((m args bb kk V Dd class) (p r tr bit set) (bound k set))
			(s (pre "sx_isc_Module m" "sx_isc_Seq sxt_Nat args" "sx_isNat bb" "sx_isNat kk" "c_r34_fin m = sx_Some V"
					(s "sxb_ap sxc_lbG " L " = ir_pair (r34_entry " M ") (sxb_ap sxc_lbG (sxb_ap sxc_bfG V))")
					(s "sxb_ap Dd " D " = " dat)
					(s "(sxb_ap sxc_lbG " L " = r34_blocks " M " -> sxb_ap Dd " D " = " dat " -> p4c_src " old
						" -> sxc_out (c_p4c_compile__at_cv_eq " L " " D ") = p4c_compile " old ")")
					(s "ws_valid " M) (s "fg_room " M " (natv bb) (r34_depth " M ")")
					(s "fg_stk (ws_params (fe_fn " M " mz)) (sxb_nats args)") "paLT (natv kk) u20"
					(s "sx_head " R " = sym_ok") (s "a64_start " El " p") (s "x_state " El " p r")
					(s "p4c_run " El " p r tr bit"))
				"zEmpty tr /\\ ((bit = mz /\\ E. k fe_wRet " M " (natv bb) (sxb_nats args) k) \\/ (bit = u1 /\\ fe_wTrap "
				M " (natv bb) (sxb_nats args)))")
			(let* ((q (λ (i) (hyp 16 i)))
					(fin `(iand ,(q 5) ,(app 'sxc_r34_finG (q 1) (q 5))))
					(o (λ (i) (cond
						((<= i 4) (q i)) ((= i 5) fin) ((= i 6) `(Lsyl sxc_r34_blocksD ,(q 1))) ((= i 7) (q 6))
						((= i 8) '(La1i sxc_r34_BG)) (else (q (- i 2))))))
					(c (λ (i) `(Lsyl ,(o i) (Lsyl anl (Lsyl anl (Lsyl anl anl))))))
					(tyR (λ (q) (app 'c_r34_compileTy (q 1) (q 2) (q 3) (q 4))))
					(od (λ (q) `(Lsyl sxtop_outAt ,(tyR q))))
					(hBl '(Lsyl anr (Lsyl anl (Lsyl anl anl)))) (hLb '(Lsyl anr (Lsyl anl anl))) (hDd '(Lsyl anr anl))
					(cv `(Lmpd anr (Lmpd ,hDd (Lmpd ,hLb ,(c 10)))))
					(p7 (curry 5 `(mEqTrd ,(od c) (mEqTrd (Lsyl sxtop_outEq (Lsyl sxtop_compileAt ,hBl)) ,cv))))
					(hs (append (list (o 1) (o 5) (o 6) (o 7) (o 8) (o 9) p7) (map o (iota 11 1 15)) (list (od o))
						(map o (iota 15 1 19)))))
				(with-dummies (u1) (curry 16 (apply app (cons 'sxtop_modI hs))))))))
