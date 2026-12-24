# From the ghost to the program, and from the start of a block of the output on
(define-library (backend collector proof reached)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(backend object proof tac)
		(only (backend object proof simtac) V congr elim)
		(prefix (only (backend collector proof split) F) backend/collector/proof/split:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/reached"))
		(import-unit F backend/collector/proof/split:F)
		(define str string-append)
		(define tr 'sxd_trSet)
		(theorem F pub cgm_byGhost ((T R Y L class) (o w a b z set))
			"cgf_states o w b z -> pr a z e. obl_expand T (cgm_at R Y L w) -> pr a b e. obl_expand T (cgm_rel R Y L)"
			'(exp (!! cgp_expandBack a1)))

		# -- A block with the parameters S and the body K

		(define at-body "(ol_params s (sx_B1 sx_Z))")
		(define state #"((obl_store m n i L v p q /\ obl_env L v g t p q) /\ cgm_extra w L (natv (sx_arg1 R)) (natv (sx_arg2 R)) v i p q)")
		(theorem F cgp_reached1 ((Y Z R D L I U class) (w m t i n g v p q j s k b set))
			(str "(((obl_inBody k " at-body #" g /\ cg_fits (sx_arg2 Y) k = sx_True) /\ " state #") /\ (j = yod_term k /\ b = yo_state i n g j)) /\ "
				"(pr I (pr U (sxd_term (cg_term Y k " at-body #"))) e. Z /\ yb_types t = U) -> cgr_ok Z D (cgm_at R Y L w) I m t b")
			(let ((b-is `(mEqTrd ,(pth 'anlr 'anr) ,(congr 'congr_yo_state same same same (pth 'anlr 'anl)))))
				`(sylc (cgr_enter ,tr)
					(sylc xElL (Lsyl xEq2 (Lsyl xEq1 (opsSym anrr))) anrl)
					(exp (Lsyl (Lsyl (obl_runEnd ,(pS V V tr)) (sylc xElL (Lsyl xEq2 (opsSym ,b-is)) (Lsyl (cgp_atI ,V) anll))) anl)))))
		(theorem F pub cgm_entered ((X Y Z R D L K class) (w m t i n g v p q j set) (bound s set) (hK #"xSet K"))
			(str #"((cgm_matched X Y Z /\ obl_fitsEnv g) /\ yo_enters (yod_prog X) K g j) /\ " state " -> "
				#"E. s ((sx_isList__OTy s /\ yb_types g = sxd_from1 (yod_ty s)) /\ (yb_types t = sxd_from1 (sxd_ty (obl_sig s)) -> "
				"cgr_ok Z D (cgm_at R Y L w) (ms K) m t (yo_state i n g j)))")
			`(Lmpd (Lsyl (!! cgp_entersBody s1 k1 hK ,V ,V) (iand ,(pth 'anll 'anl) (iand anlr ,(pth 'anll 'anr))))
				,(elim '(s1 k1) (put-names '() `((s ,V)) (λ (lf eq)
					`(iand
						,(lf '(and (sx_isList__OTy s) (= (yb_types g) (sxd_from1 (yod_ty s)))) (pth 'anr 'anr 'anl))
						(exp (!! opsUse b1 (La1i ,(pS V V V V))
							(mpbid ,(congr 'congr_cgr_ok same same same same same same 'anr)
								(Lsyl cgp_reached1 (iand
									(iand (iand ,(pth (up 3) 'anr 'anl 'anr) ,(pth (up 3) 'anl 'anr)) (iand ,(pth (up 3) 'anr 'anl 'anl) anr))
									(iand ,(pth (up 3) 'anr 'anr 'anr) (mEqTrd ,(at 3 2)
										(Lsyl sxd_from1Eq (Lsyl congr_sxd_ty (Lsyl congr_obl_sig ,(at 3 1)))))))))))))))))
		))
