# The main theorem for the SX compiler at a typed SX module `m`, decoded by wave 1's `sxb_mod`, and the bridge of
# `r34-entry`
(define-library (SX top mod)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (R3.1.3 fe valid) fev-by)
		(prefix (only (SX top from) F) SX/top/from:)
		(prefix (only (SX bridge cc walk) F) SX/bridge/cc/walk:))
	(export F)
	(begin
		(define F (unit "SX/top/mod"))
		(import-unit F SX/top/from:F)
		(import-unit F SX/bridge/cc/walk:F)
		(define (app f h . hs) (fold (λ (acc h) (list 'Lmpd h acc)) (list 'Lsyl f h) hs))
		(define (hyp n i) (if (= i n) (if (= n 1) 'Lid 'anr) (list 'Lsyl (hyp (- n 1) i) 'anl)))
		(define (curry n pf) (if (<= n 1) pf (list 'exp (curry (- n 1) pf))))
		(define (s . l) (apply string-append l))
		(theorem F sxtop_setEq ((A B class)) #"A = B -> ws_isSet A -> ws_isSet B"
			'(exp @ Lmpd anr @ !! eximd a @ exp @ mEqTrd anr (Lsyl anl anl)))
		(theorem F sxtop_entS ((M class)) #"ir_isSet (r34_entry M)" (mm1-proof (fev-by '(ir_pairIsSet _ _))))
		# A template chosen by a test decodes to the template the decoded test chooses
		(theorem F sxtop_tmIf ((G A B class) (p q wff))
			#"(p <-> q) -> sxb_tm G (ws_if p A B) = ws_if q (sxb_tm G A) (sxb_tm G B)"
			'(casesd (exp (mEqTrd (Lsyl sxb_trEq (Lsyl ws_ifT anr)) (Lsyl Teqcom (Lsyl ws_ifT (Lmpd anr (bi1d anl))))))
				(exp (mEqTrd (Lsyl sxb_trEq (Lsyl ws_ifF anr)) (Lsyl Teqcom (Lsyl ws_ifF (mpbid (noteqd anl) anr)))))))
		# `r34-entry`, given the bridge of `fits`
		(theorem F pub sxtop_entry ((X class))
			#"sx_isc_Module X -> (c_fits X = sx_True <-> ws_fits (sxb_mod X)) -> sxb_ap (sxb_blkG sxb_codeG) (c_r34_entry X) = r34_entry (sxb_mod X)"
			(let* ((tm `(mEqTrd (Lsyl sxtop_tmIf anr) (La1i (ws_ifEq Lbiid sxc_fe_tInvoke sxc_fe_tTrap))))
					(eb `(mEqTrd (La1i sxb_blkBlock)
						(sylc ir_pairEq (La1i sxc_fe_aEntry) (sylc ir_pairEq (La1i sxc_fe_S0) ,tm))))
					(set `(Lsyl c_r34_entrySet (Lsyl sx_indSet anl)))
					(rs `(sylc sxtop_setEq (Lsyl Teqcom ,eb) (La1i sxtop_entS))))
				`(exp (mEqTrd (sylc sxb_blkGAt ,set ,rs) ,eb))))
		(define (pre . l) (apply s (map (λ (x) (s x " -> ")) l)))
		(define M "(sxb_mod m)")
		(define En "(c_r34_entry m)")
		(define L (s "(sx_pair " En " (sxb_ap Bf V))"))
		(define old (s "(r34_blocks " M ") (r34_data " M " (sxb_nats args) (natv bb) (natv kk))"))
		(define dat (s "r34_data " M " (sxb_nats args) (natv bb) (natv kk)"))
		# The main theorem at a typed module `m`, typed arguments `args`, `bb`, `kk`: the bridges but those of
		# `r34-entry` and `fits` (here `fits`'s) as premises
		(theorem F pub sxtop_mod ((m args bb kk T St Bf V Fin Bl Lb Dt Dd Cc Od Res class) (H wff) (El class)
				(p r tr bit set) (bound u k set))
			(s (pre "sx_isc_Module m" (s "(c_fits m = sx_True <-> ws_fits " M ")")
					(s "sxtop_hFin " M " T St Fin V") (s "(Fin = sx_Some V -> Bl = sx_Some " L ")")
					(s "sxb_ap Lb " L " = ir_pair (r34_entry " M ") (sxb_ap Lb (sxb_ap Bf V))")
					"A. u (u ec. T -> sxb_ap Lb (sxb_ap Bf u) = r34_B (sxb_ap St u))"
					(s "sxb_ap Dd Dt = " dat) (s "(Bl = sx_Some " L " -> Res = sxb_ap Cc (ws_pr " L " Dt))")
					(s "(sxb_ap Lb " L " = r34_blocks " M " -> sxb_ap Dd Dt = " dat " -> p4c_src " old
						" -> sxb_ap Od (sxb_ap Cc (ws_pr " L " Dt)) = p4c_compile " old ")")
					(s "ws_valid " M) (s "fg_room " M " (natv bb) (r34_depth " M ")")
					(s "fg_stk (ws_params (fe_fn " M " mz)) (sxb_nats args)") "paLT (natv kk) u20"
					"sxb_ap Od Res = ws_if H (bk_okv El) bk_error" "H" "a64_start El p" "x_state El p r"
					"p4c_run El p r tr bit")
				"zEmpty tr /\\ ((bit = mz /\\ E. k fe_wRet " M " (natv bb) (sxb_nats args) k) \\/ (bit = u1 /\\ fe_wTrap "
				M " (natv bb) (sxb_nats args)))")
			(let* ((q (λ (i) (hyp 18 i)))
					(en (app 'sxtop_entry (q 1) (q 2)))
					(c4 `(mEqTrd ,(q 5) (sylc ir_pairEq (Lsyl Teqcom ,en) (La1i mEqId))))
					(hs (append (list (q 3) (q 4) en c4) (map q (iota 6 1 19)))))
				(curry 18 (apply app (cons 'sxtop_main hs)))))))
