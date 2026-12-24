# A step where the program is not at a `ref_new`, by the form of the body
(define-library (backend collector proof split)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof simtac) V nat mps congr elim)
		(only (backend collector proof kept) inst sym)
		(prefix (only (backend collector proof jumps) F) backend/collector/proof/jumps:)
		(prefix (only (backend collector proof outer) F) backend/collector/proof/outer:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/split"))
		(import-unit F backend/collector/proof/jumps:F)
		(import-unit F backend/collector/proof/outer:F)
		(define str string-append)
		(define L "(obl_words X D)")
		(define at-body (str "cgm_sims Z D (yod_prog X) R Y " L))
		(define given #"((cgm_roomed R /\ cgm_compiled X Y Z R N) /\ (yb_layout Z D /\ yb_low (natv (sx_arg1 R)) D))")

		# -- Every body but a `ref_new`

		(def F cgm_opsMet ((X Y Z R D class) (dummy x f k set)) wff
			(str "A. x A. f A. k " at-body #" (sx_oLet x f k) /\ A. f A. k " at-body " (sx_oDo f k)"))
		(def F local cgp_new ((S class) (dummy r b j x c d set)) wff "E. r E. b E. j E. x E. c E. d yod_term S = yo_new r b j x c d")
		(define F (congr-lemmas F '((cgm_sims 7 #t) (cgp_new 1 #t))))
		(def F local cgp_met ((X Y Z R N D S class)) wff (str given #" /\ cgm_opsMet X Y Z R D -> " at-body #" S \/ cgp_new S"))
		(theorem F cgp_metCg ((X Y Z R N D S T class)) "S = T -> (cgp_met X Y Z R N D S <-> cgp_met X Y Z R N D T)" '(:steps (by congr)))
		(theorem F cgp_newIs ((r b j x c d set))
			#"((((sx_isNat r /\ sx_isNat b) /\ sx_isNat j) /\ sx_isList sxt_Nat x) /\ sx_isNat c) /\ sx_isList sxt_Nat d -> cgp_new (sx_oNew r b j x c d)"
			(let* ((args '(ax_mp sxd_spSet sxd_from1Set)) (ty (λ (i) (at 6 i))))
				(named (put-names '() `((r1 ,nat) (b1 ,nat) (j1 ,nat) (x1 (ax_mp ,args sxd_from1Set)) (c1 ,nat) (d1 ,args)) (λ (lf eq)
					(lf '(= T (yo_new r1 b1 j1 x1 c1 d1)) `(Lsyl yod_termNew (iand (iand (iand ,(pth (up 4) 'anl) ,(pth (up 4) 'anr)) (iand ,(pth (up 3) 'anr) ,(pth (up 2) 'anr))) (iand anlr anr)))))))))
		(theorem F cgp_opsLet ((X Y Z R D class) (bound x f k set)) (str "cgm_opsMet X Y Z R D -> " at-body " (sx_oLet x f k)") `(Lsyl ,(inst '(x f k)) anl))
		(theorem F cgp_opsDo ((X Y Z R D class) (bound f k set)) (str "cgm_opsMet X Y Z R D -> " at-body " (sx_oDo f k)") (named `(Lsyl ,(inst '(f k)) anr)))
		(theorem F cgp_metAll ((X Y Z R N D S class) (bound a b c d e f u v set)) "sx_isOTerm S -> cgp_met X Y Z R N D S"
			(let* ((in '(!! sx_abI u v cgp_metCg)) (set (λ (name n) (fold (λ (p _) `(ax_mp ws_setSet ,p)) name (iota 0 1 n))))
					# the case of the form with the set NAME of ARITY parts, by P from HYPS facts of the induction
					(form (λ (name arity hyps p) (fold (λ (p _) `(exp ,p)) `(sylc ,in (La1i ,(set name arity)) ,p) (iota 1 1 hyps))))
					(end (λ (thm) `(La1i (orld (Lsyl ,thm anl))))))
				`(Lsyl (!! sx_abE u v cgp_metCg) (!! sx_isOTermInd a b c d e f
					,(form 'sx_oLet_set 3 4 '(La1i (orld (Lsyl (!! cgp_opsLet a b c) anr))))
					,(form 'sx_oDo_set 2 3 '(La1i (orld (Lsyl (!! cgp_opsDo a b) anr))))
					,(form 'sx_oBranch_set 3 5 (end 'cgm_simsBranch)) ,(form 'sx_oJump_set 2 2 (end 'cgm_simsJump))
					,(form 'sx_oJumpInd_set 2 2 (end 'cgm_simsJumpInd)) ,(form 'sx_oExit_set 1 1 (end 'cgm_simsExit))
					,(form 'sx_oNew_set 6 6 '(exp (orrd (Lsyl cgp_newIs anl))))))))

		# -- The states

		(theorem F cgp_stateInj ((h m g i n t k set) (K class) (hK "xSet K")) #"yo_state h m g K = yo_state i n t k -> g = t /\ K = k"
			(let ((next (λ (own p) (snd `(xInjD ,V ,own ,V ,(if (equal? own (pS V 'hK)) (pS V V) (pS V V V)) ,p)))))
				`(xInjD ,V hK ,V ,V ,(next (pS V 'hK) (next (pS V V 'hK) 'Lid)))))
		(theorem F cgp_statesFit ((R Y L E class) (a z set)) "cgm_states R Y L E a z -> cgf_fits z"
			(named `(Lsyl (eor
					(!! iald i1 (!! iald n1 (!! iald t1 (!! iald k1 (exp (sylc absurd (La1i (xPairNe ,V)) (mEqTrd ,(sym 'anr) anlr)))))))
					,(foldr (λ (x p) `(!! eex ,x ,p)) `(!! iald i1 (!! iald n1 (!! iald t1 (!! iald k1 (exp
						(mpbid (Lsyl congr_obl_fitsEnv (Lsyl anl (Lsyl (cgp_stateInj sxd_trSet) (mEqTrd ,(sym (pth 'anl 'anr 'anr)) anr)))) ,(pth 'anl 'anl 'anl 'anl 'anr 'anr 'anr)))))))
						'(e s m t i n g v p q)))
				(!! cgm_statesIs e s m t i n g v p q))))
		# where the ghost makes an object the program does
		(theorem F cgp_newMakes ((A E S class) (b z i n g set)) #"cgf_states A E b z /\ (z = yo_state i n g (yod_term S) /\ cgp_new S) -> cgf_makes b"
			(named `(Lmpd (Lsyl (!! cgf_statesE h1 m1 g1 k1 i1 n1 t1) anl) (eord
				(exp (sylc absurd (La1i (xPairNe ,V)) (mEqTrd ,(sym (pth 'anl 'anr 'anl)) (Lsyl anr anr))))
				,(elim '(h1 m1 g1 k1 i1 n1 t1) `(mpbird (Lsyl congr_cgf_makes ,(pth 'anr 'anr 'anl)) (Lsyl (!! cgf_makesI r1 b1 j1 x1 c1 d1)
					(Lmpd ,(pth 'anl 'anr 'anr) ,(foldr (λ (x p) `(!! eximd ,x ,p))
						`(exp (mEqTrd ,(sym `(Lsyl anr (Lsyl (cgp_stateInj sxd_trSet) (mEqTrd ,(sym (pth 'anl 'anl 'anr 'anl)) ,(pth 'anl 'anr 'anr 'anr))))) anr)) '(r1 b1 j1 x1 c1 d1))))))))))
		(theorem F cgp_atE ((R Y L E class) (a z set) (bound a1 z1 set)) "pr a z e. cgm_at R Y L E -> cgm_states R Y L E a z"
			`(Lsyl (!! eex a1 (!! eex z1 (mpbid ,(congr 'congr_cgm_states same same same same 'anll 'anlr) anr))) (!! xRelE a1 z1 ,V ,V)))

		# -- From the ghost back to the program

		(theorem F cgp_expandBack ((S R Y L class) (o w r d c set) (bound a set))
			#"cgf_states o w r d /\ pr c d e. obl_expand S (cgm_at R Y L w) -> pr c r e. obl_expand S (cgm_rel R Y L)"
			(named `(Lsyl (bi2i (!! obl_expandAt a)) (Lmpd (Lsyl (bi1i (!! obl_expandAt a)) anr)
				(!! eximd a (exp (iand anrl (Lsyl cgp_relI (iand anll (Lsyl (!! cgp_atE a1 z1) anrr))))))))))
		(theorem F cgp_meetsE ((P D Q R class) (a b set) (bound e c d set))
			#"cgm_meets P D Q R a b -> pr a (pr e c) e. yb_step P D -> E. d (pr b (pr e d) e. yo_step Q /\ pr c d e. obl_expand (yb_step P D) R)"
			`(Lsyl ,(inst '(e c)) anr))
		# each step of the ghost at `z` is one of the program at `b`
		(def F local cgp_backs ((Q class) (o w b z set) (dummy e s r set)) wff
			#"A. e A. s (pr z (pr e s) e. yo_step Q -> E. r (pr b (pr e r) e. yo_step Q /\ cgf_states o w r s))")
		(theorem F cgp_backsE ((Q class) (o w b z set) (bound e s r set))
			#"cgp_backs Q o w b z -> pr z (pr e s) e. yo_step Q -> E. r (pr b (pr e r) e. yo_step Q /\ cgf_states o w r s)" (inst '(e s)))
		(theorem F cgp_meetsBack ((P D Q R Y L class) (o w a b z set) (bound e s r set))
			#"cgm_meets P D Q (cgm_at R Y L w) a z /\ cgp_backs Q o w b z -> cgm_meets P D Q (cgm_rel R Y L) a b"
			(named `(iand (Lsyl anl anl) (!! iald e (!! iald c1 (exp (Lmpd (Lmpd anr (Lsyl (!! cgp_meetsE e c1 s) anll))
				(!! opsElim s (exp (Lmpd (Lmpd anrl (Lsyl (!! cgp_backsE e s r) ,(pth (up 2) 'anr)))
					(!! eximd r (exp (iand anrl (Lsyl (!! cgp_expandBack a1) (iand anrr ,(pth 'anl 'anr 'anr))))))))))))))))

		# -- The step

		(define states #"((obl_inBody S e g /\ cg_fits (sx_arg2 Y) S = sx_True) /\ ((obl_store m n i L v p q /\ obl_env L v g t p q) /\ cgm_extra w L (natv (sx_arg1 R)) (natv (sx_arg2 R)) v i p q)) /\ (a = yb_state m t (sxd_term (cg_term Y S e)) /\ z = yo_state i n g (yod_term S))")
		(theorem F congr_cgm_meets ((A1 A2 A3 A4 B1 B2 B3 B4 class) (a5 a6 b5 b6 set))
			#"A1 = B1 /\ (A2 = B2 /\ (A3 = B3 /\ (A4 = B4 /\ (a5 = b5 /\ a6 = b6)))) -> (cgm_meets A1 A2 A3 A4 a5 a6 <-> cgm_meets B1 B2 B3 B4 b5 b6)" '(:steps (by congr)))
		(theorem F cgp_simsE1 ((P D Q R Y L S class) (bound w a z e m t i n g v p q r set))
			(str "cgm_sims P D Q R Y L S -> " states " -> pr z r e. yo_step Q -> cgm_meets P D Q (cgm_at R Y L w) a z")
			(inst '(w a z e m t i n g v p q r)))
		(theorem F cgp_simsE ((P D Q R Y L S class) (a set) (bound w z e m t i n g v p q r set))
			(str "cgm_sims P D Q R Y L S -> " states " -> pr z r e. yo_step Q -> cgm_meets P D Q (cgm_at R Y L w) a z")
			(named (of-names `((a1 ,V)) '(imp SIMS (imp (and STORES (and (= a1 A) B)) (imp STEP (cgm_meets P D Q AT a1 z)))) '(!! cgp_simsE1 w a1 z e m t i n g v p q r))))
		(theorem F cgp_ghostMeets ((X Y Z R N D class) (o a b set) (bound w z r set))
			(str "((" given #" /\ cgm_opsMet X Y Z R D) /\ (cgf_states o w b z /\ cgm_states R Y " L #" w a z)) /\ (~ cgf_makes b /\ pr z r e. yo_step (yod_prog X)) -> "
				"cgm_meets Z D (yod_prog X) (cgm_at R Y " L " w) a z")
			(let ((given (λ path (apply pth (cons 'anll path)))) (body 'anlr))
				(named `(Lmpd (Lsyl (!! cgm_statesIs e s m t i n g v p q) ,(pth 'anl 'anr 'anr)) (eord
					(exp (Lsyl cgf_noEnd (iand anrr ,(pth 'anl 'anr 'anr))))
					,(elim '(e s m t i n g v p q) `(Lmpd ,(mps 'cgp_metAll (pth 'anr 'anl 'anl 'anl 'anl 'anl) (given 'anl)) (eord
						(exp ,(mps '(!! cgp_simsE w z e m t i n g v p q r) 'anr 'anlr (pth 'anll 'anr 'anr)))
						(exp (sylc absurd ,(pth 'anll 'anr 'anl) (Lsyl cgp_newMakes (iand ,(given 'anl 'anr 'anl) (iand ,(pth body 'anr 'anr) anr)))))))))))))
		(theorem F cgp_ghostGoes ((X Y Z R N D class) (o a b set) (bound w z r set))
			(str "((" given #" /\ cgm_opsMet X Y Z R D) /\ (cgf_states o w b z /\ cgm_states R Y " L #" w a z)) /\ ~ cgf_makes b -> E. r pr z r e. yo_step (yod_prog X) -> "
				"cgm_meets Z D (yod_prog X) (cgm_at R Y " L " w) a z")
			'(!! opsElim r (exp (Lsyl (!! cgp_ghostMeets w z r) (iand anll (iand anlr anr))))))
		(theorem F pub cgm_stepBy ((X Y Z R N D class) (a b t set)) (str given #" /\ cgm_opsMet X Y Z R D -> pr a b e. cgm_rel R Y " L #" /\ ~ cgf_makes b -> "
				"pr b t e. yo_step (yod_prog X) -> cgm_meets Z D (yod_prog X) (cgm_rel R Y " L ") a b")
			(named `(exp (exp (Lmpd (Lsyl (!! cgm_relAt a1 b1 o w z) ,(pth 'anl 'anr 'anl)) ,(elim '(o w z)
				`(Lmpd ,(mps '(!! cgf_step t1 e s r) `(iand (iand anrl ,(pth (up 1) 'anl 'anr 'anr)) (Lsyl cgp_statesFit anrr))
						`(!! xPut t1 ,V (sylc xElL (Lsyl xEq2 ,(sym 'anr)) ,(pth (up 2) 'anr))))
					(exp (Lsyl (!! cgp_meetsBack e s r) (iand
						,(mps '(!! cgp_ghostGoes w z t1) `(iand (iand ,(pth (up 2) 'anl 'anl) ,(at 2 1)) ,(pth (up 2) 'anl 'anr 'anr)) 'anrl)
						anrr))))))))))
		))
