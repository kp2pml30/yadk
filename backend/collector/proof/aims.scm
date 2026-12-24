# From the jumps to the targets of a `ref_new` without a collection, on to the state of the ghost
(define-library (backend collector proof aims)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(backend object proof tac)
		(only (backend object proof simtac) V nat mps congr elim)
		(prefix (only (backend collector proof jumps) F) backend/collector/proof/jumps:)
		(prefix (only (backend object proof newgoal) F) backend/object/proof/newgoal:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/aims"))
		(import-unit F backend/collector/proof/jumps:F)
		(import-unit F backend/object/proof/newgoal:F)
		(define str string-append)
		(define names-set '(ax_mp sxd_spSet sxd_from1Set))
		(define args-set `(obl_argsSetC ,V ,names-set))
		(define (cons-set a b) `(ax_mp ,b (ax_mp ,a sxd_consSet)))
		(define (front-set a rest) `(ax_mp ,(cons-set a (cons-set (num 2) rest)) sxd_from1Set))
		(define any-ty (pS (num 2) (num 0)))
		(define (any-set o) (list 'xSetP any-ty (pS (num 1) o)))
		(define (made-set o) `(abp_setSet (obl_argsSetC ,V (ax_mp ,names-set sxd_from1Set)) (xSetP ,(num 1) ,(any-set o))))
		(define extra "cgm_extra w L (natv (sx_arg1 R)) (natv (sx_arg2 R)) v i p q")
		(define given #"((cgm_matched X Y Z /\ yb_layout Z D) /\ obl_fitsEnv g)")
		(define args2 "(sxd_from1 (sxd_from1 (sxd_nats c)))")

		(theorem F pub cgt_made ((X Y Z R D L K F W class) (w m h i n g v p q k c o j set) (bound s t set) (hK "xSet K") (hF "xSet F") (hW "xSet W"))
			(str "(" given #" /\ (obl_store m n i L v p q /\ " extra #")) /\ (((obl_names L v g h /\ (yb_at h F (yb_bv u40) p /\ yb_at h u2 (yb_bv u40) q)) /\ (obl_val L v (pr yo_any (yo_ofObj o)) W /\ pr (ms (ms k)) W e. h)) /\ "
				#"((obl_avoid (sxd_nats c) k /\ sx_isList sxt_Nat c) /\ (yb_argsOk g " args2 #" /\ yo_enters (yod_prog X) K (yo_newArgs g " args2 " mz) j))) -> "
				"cgr_goes Z D (cgm_at R Y L w) m h (yb_jump (ms K) (obl_front F u2 (sxd_cons (ms (ms k)) (sxd_nats (ol_xs c))))) (yo_state i n (yo_newArgs g " args2 " o) j)")
			# the facts at the depth of the opened names s and t
			(let* ((at-env (pth (up 3) 'anr 'anl)) (jump (λ path (apply pth (append (list (up 3) 'anr 'anr) path)))) (body (pth 'anr 'anl)) (leads (pth 'anr 'anr))
					(types `(mEqTrd (La1i (obl_newTypes ,any-ty ,(pS (num 1) V) ,(pS (num 1) (num 0)))) ,(pth leads 'anl 'anr)))
					(enters (mps `(obl_entersMade sxd_spSet ,V ,V hF ,(any-set V) hW)
						`(iand (iand (iand (Lsyl obl_butNames ,(pth at-env 'anl 'anl)) ,(pth (up 2) 'anr)) (iand ,(pth at-env 'anl 'anr) ,(pth at-env 'anr)))
							(iand (iand ,(jump 'anl 'anl) (Lsyl obl_xsUp ,(jump 'anl 'anr))) ,(jump 'anr 'anl)))
						`(iand (iand ,(pth leads 'anl 'anl) ,types) ,(pth leads 'anr))))
					(in-body `(iand (Lsyl obl_bodyIn (iand ,(pth body 'anr 'anl) (iand (iand ,(pth leads 'anl 'anl) ,types) (Lsyl (obl_fitsNew ,V) ,(pth (up 3) 'anl 'anl 'anr)))))
						,(pth body 'anr 'anr)))
					(next (mps 'obl_goodNext
						`(Lsyl (cgp_atGood ,(made-set V)) (iand (iand ,in-body ,(pth (up 3) 'anl 'anr 'anr)) (mEqTrd (Lsyl anr anl) ,(congr 'congr_yo_state same same same (pth body 'anl)))))
						(pth (up 3) 'anl 'anr 'anl))))
				(named `(exp (!! opsUse d1 (La1i ,(pS V V (made-set V) V)) (sylc xElL (Lsyl xEq2 anr) (Lmpd
					(Lsyl (!! cgp_entersBody s t hK ,(made-set (num 0)) ,V)
						(iand ,(pth 'anl 'anl 'anl 'anl 'anl 'anl) (iand ,(pth 'anl 'anl 'anr 'anr 'anr 'anr) (Lsyl (obl_fitsNew ,(num 0)) ,(pth 'anl 'anl 'anl 'anl 'anr)))))
					,(elim '(s t)
						(mps `(obl_entersRun (obl_msSetC hK) sxd_trSet ,(front-set 'hF (cons-set '(obl_msSetC obl_msSet) 'sxd_spSet)))
							`(iand (iand ,(pth (up 3) 'anl 'anl 'anl 'anr) ,(pth (up 2) 'anr)) ,enters) next)))))))))

		(theorem F pub cgt_failed ((X Y Z R D L K class) (w m h i n g v p q c j set) (bound s k set) (hK "xSet K"))
			(str "(" given #" /\ ((obl_store m n i L v p q /\ obl_env L v g h p q) /\ " extra #")) /\ "
				#"(sx_isList sxt_Nat c /\ (yb_argsOk g (sxd_from1 (sxd_nats c)) /\ yo_enters (yod_prog X) K (yb_args g (sxd_from1 (sxd_nats c))) j)) -> "
				"cgr_goes Z D (cgm_at R Y L w) m h (yb_jump (ms K) (obl_front u1 u2 (sxd_nats (ol_xs c)))) (yo_state i n (yb_args g (sxd_from1 (sxd_nats c))) j)")
			`(exp (!! opsUse d1 (La1i ,(pS V V args-set V)) (sylc xElL (Lsyl xEq2 anr)
				(Lmpd ,(mps '(!! cgp_toBlock s k hK)
						`(iand (iand (iand ,(pth 'anl 'anl 'anl 'anl 'anl 'anl) ,(pth 'anl 'anl 'anl 'anl 'anr)) ,(pth 'anl 'anl 'anl 'anr)) ,(pth 'anl 'anl 'anr)) 'anr)
					,(elim '(s k) (mps `(obl_entersRun (obl_msSetC hK) ,V ,(front-set (num 1) 'sxd_spSet))
						`(iand (iand ,(pth (up 3) 'anl 'anl 'anl 'anr) ,(pth (up 2) 'anr)) ,(pth 'anr 'anl 'anr 'anl)) (pth 'anr 'anr))))))))
		))
