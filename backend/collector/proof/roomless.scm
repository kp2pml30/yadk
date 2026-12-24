# A `ref_new` that no collection helps: `cg_full` goes to its 2nd target
(define-library (backend collector proof roomless)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) all sym meet any-set)
		(prefix (only (backend collector proof ways) F) backend/collector/proof/ways:)
		(prefix (only (backend collector proof fullrun) F) backend/collector/proof/fullrun:)
		(prefix (only (backend collector proof ahead) F) backend/collector/proof/ahead:)
		(prefix (only (backend collector proof valued) F) backend/collector/proof/valued:)
		(prefix (only (backend collector proof newroot) F) backend/collector/proof/newroot:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/roomless"))
		(import-unit F backend/collector/proof/ways:F)
		(import-unit F backend/collector/proof/fullrun:F)
		(import-unit F backend/collector/proof/ahead:F)
		(import-unit F backend/collector/proof/valued:F)
		(import-unit F backend/collector/proof/newroot:F)

		# -- The code of `cg_full`
		(define (part i) (let ((p (foldr (λ (_ p) (snd p)) '(Lsyl obl_formNew anr) (iota 0 1 i)))) (if (= i 5) p (fst p))))
		(theorem F pub cgcr_typed ((Y class) (s1 s2 N c1 O d1 set))
			#"sx_isProgram Y /\ sx_isOTerm (sx_oNew s1 s2 N c1 O d1) -> cgx_typed Y (ol_x s1) (ol_x s2) N c1 O d1"
			(named `(iand (iand anl (iand (Lsyl ol_xTy ,(part 0)) (Lsyl ol_xTy ,(part 1))))
				(iand (iand ,(part 2) ,(part 3)) (iand ,(part 4) ,(part 5))))))
		(def F local cgcr_whole ((X class)) wff "sx_head X = sym_Some -> X = sx_Some (sx_arg1 X)")
		(define F (congr-lemmas F '((cgcr_whole 1 #t))))
		(define (in-whole set p) `(ax_mp ,p (ax_mp ,set (!! sx_abI w u congr_cgcr_whole))))
		(theorem F cgcr_wholeAll ((T X class)) "sx_isOption T X -> cgcr_whole X"
			`(Lsyl (!! sx_abE w u congr_cgcr_whole) (!! sx_isOptionInd a
				,(in-whole 'sx_None_set `(sylc absurd (La1i ,(sx-sym-ne 'None 'Some)) (mEqTrd ,(sym '(La1i sx_headNode)) Lid)))
				(La1i ,(in-whole '(ax_mp ws_setSet sx_Some_set) `(La1i (ax_mp tru ,(sym '(Lsyl sx_Some_eq (La1i sx_arg1Node))))))))))
		(theorem F cgcr_wholeAt ((X class)) "cgcr_whole X -> sx_head X = sym_Some -> X = sx_Some (sx_arg1 X)" 'Lid)
		(theorem F pub cgcr_index ((X A B N E O F class) (bound i set))
			#"cgx_typed X A B N E O F -> cgx_index X N O = sx_None \/ E. i cgx_index X N O = sx_Some i"
			(named `(Lmpd (Lsyl sx_isOptionInv cgx_indexTy) (eord (exp (orld anr)) (exp (orrd
				(!! opsUse k1 (Lsyl sx_indSet (Lsyl sx_isNat_elE ,(snd 'anr)))
					(!! xPut i ,V (mEqTrd ,(mps 'cgcr_wholeAt `(Lsyl cgcr_wholeAll (Lsyl cgx_indexTy ,(up 3))) (fst (at 3 1))) (Lsyl sx_Some_eq (mEqTrd (opsSym anlr) (opsSym anr))))))))))))

		# -- The names of the ghost
		(theorem F cgcr_isAny ((X class) (k set) (bound x set)) "X = pr yo_any k -> E. x X = pr yo_any x"
			(named `(!! xPut x ,V (mEqTrd anl (Lsyl xEq2 (opsSym anr))))))
		(theorem F cgcr_valFun ((A class) (u v w set) (bound x y z t set)) "cgf_names A -> cgf_val A u v -> cgf_val A u w -> v = w"
			(named `(exp (exp (Lmpd (Lsyl (!! cgf_valE x y) anlr) (eord
				,(elim '(x y) `(Lmpd (Lsyl (!! cgf_valE z t) anlr) (eord
					,(elim '(z t) `(mEqTrd ,(pth 'anlr 'anr 'anr) (mEqTrd
						(Lsyl xEq2 ,(mps 'cgf_anyFun (up 4) (fst 'anlr) (fst 'anr) (snd `(xInjD ,any-set ,V ,any-set ,V ,(meet (pth 'anlr 'anr 'anl) (pth 'anr 'anr 'anl))))))
						,(sym (pth 'anr 'anr 'anr)))))
					(exp (sylc absurd ,(fst 'anr) (Lsyl (!! cgcr_isAny z) ,(pth 'anlr 'anr 'anl)))))))
				(exp (Lmpd (Lsyl (!! cgf_valE z t) anlr) (eord
					,(elim '(z t) `(sylc absurd ,(fst 'anlr) (Lsyl (!! cgcr_isAny x) ,(pth 'anr 'anr 'anl))))
					(exp (mEqTrd ,(snd 'anlr) ,(sym (snd 'anr)))))))))))))
		(theorem F pub cgcr_ghostMap ((A W H M G I N T class)) "cgf_near A W H M G I N T -> abp_ybMap T"
			(let* ((names (λ (d . path) (apply pth (append (list (up d) 'anr 'anr) path)))) (from (λ (b v d p) (mps `(!! cgf_envF x ,b ,v) (names d 'anl) p))))
				(named (all '(x v u) `(exp (exp (Lmpd ,(from 'b1 'v 2 'anlr) ,(elim '(b1) `(Lmpd ,(from 'c1 'u 3 'anlr) ,(elim '(c1)
					(mps 'cgcr_valFun `(Lsyl cgf_heapNames ,(pth (up 4) 'anl 'anl)) (fst 'anlr)
						`(mpbird ,(congr 'congr_cgf_val same (mps '(!! cgf_mapAt x b1 c1) (names 4 'anr) (snd 'anlr) (snd 'anr)) same) ,(fst 'anr)))))))))))))

		(theorem F pub cgcr_newIs ((G M class))
			"yo_newArgs G (sxd_from1 (sxd_from1 M)) mz = sxd_from1 (sxd_cons (pr yo_any (yo_ofObj mz)) (yb_args G M))" 'cgr_newArgs)

		# -- The run
		(theorem F cgcr_failsI ((P D R M L V G Y Q K C class) (bound u set))
			"A. u (obl_env L V G u Y Q -> cgr_goes P D R M u K C) -> cgx_fails P D R M L V G Y Q K C" (named 'Lid))
		(define (given d . path) (apply pth (append (list (up d) 'anl) path)))
		(define (here d) (given d 'anl 'anl))
		(define state-set (pS V V V (num 12) V V (pS V V) (pS V V)))
		(theorem F pub cgcr_fails ((X Y Z R D L class) (N O c1 d1 w m n i g v p q o h k f r b u a c d x y j l s1 s2 t set))
			(string-append #"((cgmk_here X Y Z R D L N O c1 d1 w m n i g v p q o h k f r b u a c d x y j l /\ obl_env L v (cgop_low g) t p q) /\ "
				#"((sx_isProgram Y /\ sx_isOTerm (sx_oNew s1 s2 N c1 O d1)) /\ ~ (x = mz /\ y = mz))) /\ (q = mz \/ cgx_index Y N O = sx_None) -> "
				"cgr_goes Z D (cgmk_ahead (yod_prog X) (cgm_rel R Y L)) m t (sxd_term (cg_full Y (ol_x s1) (ol_x s2) N c1 O d1)) (yo_state h k f (yo_new r b u a c d))")
			# 1 the step, 2 the state, 3 the low names, 4 the environment of the output, 5 that it is one
			(let ((low (λ (eq) (congr 'congr_obl_env same same eq same same same))))
				(named `(Lmpd (Lsyl (!! eximi s7 (iand anl (Lsyl (!! cgcr_failsI t7) anr))) (Lsyl (!! cgmk_toFail s7 t7) (iand ,(here 0) ,(given 0 'anr 'anr)))) ,(elim '(s7)
					`(!! opsUse c7 (La1i ,state-set) (mpbid ,(congr 'congr_cgr_goes same same same same same same 'anr) (!! opsUse g7 (La1i cgop_lowSet)
						,(mps 'cgx_fullFails
							`(iand (iand (Lsyl cgcr_typed ,(given 3 'anr 'anl)) (iand ,(pth (here 3) 'anl 'anl 'anl 'anr 'anl 'anr) (mpbird ,(low 'anr) ,(given 3 'anl 'anr)))) ,(pth (up 3) 'anr))
							`(Lsyl (!! cgcr_failsI u7) (!! iald u7 (exp (exp (Lsyl (cgmk_aheadBy ,(pS V (pS V 'sxd_trSet))) (iand (sylc xElL (Lsyl xEq1 (opsSym ,(at 5 2))) ,(pth (at 5 1) 'anl))
								(Lmpd anr ,(mps 'cgx_failsAt (pth (at 5 1) 'anr) `(mpbid ,(low (at 5 3)) ,(at 5 4)))))))))))))))))))
		))
