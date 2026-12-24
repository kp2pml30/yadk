# The step of `ref_new`: from the relation to the code of the body, and back by where that goes
(define-library (backend collector proof makes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(backend object proof tac)
		(only (backend object proof eval) equation)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) sym)
		(prefix (only (backend collector proof steps) F) backend/collector/proof/steps:)
		(prefix (only (backend collector proof crowded) F) backend/collector/proof/crowded:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/makes"))
		(import-unit F backend/collector/proof/steps:F)
		(import-unit F backend/collector/proof/crowded:F)
		(generate F (λ (env mutation) (list
			(equation env '(cgma_termNew (Y R P L A C D E) ((ws_isSet Y) (sx_isOTerm (sx_oNew R P L A C D)) (ws_isSet E)) (cg_term Y (sx_oNew R P L A C D) E))
				'ol_term 'ol_x 'cg_ref_new))))

		# The end isn't at a `ref_new`
		(define (open names p) (foldr (λ (x q) `(!! eex ,x ,q)) p names))
		(theorem F cgma_makesOn ((G wff) (b set) (bound h m g r p j x c d set)) "cgf_makes b -> b = mz -> G"
			(open '(h m g r p j x c d) `(exp (sylc absurd (La1i (xPairNe ,V)) (mEqTrd (opsSym anl) anr)))))
		(theorem F cgma_notEnd ((G wff) (A E class) (b z set) (bound h m g k i n c set)) "cgf_states A E b z /\\ cgf_makes b -> z = mz -> G"
			(named `(exp (Lmpd (Lsyl (!! cgf_statesE h m g k i n c) anll) (eord
				(exp (sylc cgma_makesOn ,(pth (up 1) 'anl 'anr) (Lsyl anl anr)))
				,(elim '(h m g k i n c) `(sylc absurd (La1i (xPairNe ,V)) (mEqTrd (opsSym ,(pth 'anr 'anr 'anr)) anlr))))))))

		# E. XS (A /\ E. YS B) with all names in front
		(define (flat xs ys) (foldr (λ (x p) `(!! eximi ,x ,p)) (list 'imp (foldr (λ (y p) `(!! eximd ,y ,p)) '(exp Lid) ys)) xs))
		(define (ctx . path) (λ (d . more) (apply pth (cons (up d) (append path more)))))
		(define given (ctx 'anl 'anl))
		(define (roomed d) (given d 'anl 'anl 'anl))
		(define (compiled d) (given d 'anl 'anl 'anr))
		(define (typed d) (given d 'anl 'anr))
		(define (layout d) (given d 'anr 'anl))
		(define (matched d) (pth (compiled d) 'anl 'anl))
		(define (program d) (pth (compiled d) 'anr 'anl 'anl))
		(define makes (ctx 'anl 'anr 'anr))
		(define step (ctx 'anr))
		(define (states d) (fst (at d 1)))
		(define (inbody d) (pth (at d 2) 'anl 'anl 'anl))
		(define (fits d) (pth (at d 2) 'anl 'anl 'anr))
		(define (store d) (pth (at d 2) 'anl 'anr 'anl 'anl))
		(define (env-of d) (pth (at d 2) 'anl 'anr 'anl 'anr))
		(define (extra d) (pth (at d 2) 'anl 'anr 'anr))
		(define (words d) (pth (inbody d) 'anr 'anr 'anr))
		(define (near d) (pth (at d 3) 'anl 'anl))
		(define (is-new d) (snd (at d 3)))
		(define (new-ty d) `(mpbid (Lsyl congr_sx_isOTerm ,(is-new d)) ,(pth (inbody d) 'anl 'anl)))
		(define (new-fits d) `(mEqTrd ,(sym (mps 'cg_fitsEq same (is-new d))) ,(fits d)))
		# the program is at the `ref_new`, with the text of the body
		(define (at-text d) `(mEqTrd ,(pth (at d 3) 'anl 'anr) ,(congr 'congr_yo_state same same same (congr 'congr_yod_term (is-new d)))))
		(define (at-new d) `(mEqTrd ,(at-text d) ,(congr 'congr_yo_state same same same (pth (at d 4) 'anl 'anr))))
		(define (eqs d . path) (apply pth (append (list (at d 4) 'anl 'anl) path)))
		(define (asks d) (snd (at d 4)))
		(define (part d i) (let ((p (foldr (λ (_ p) (snd p)) `(Lsyl obl_formNew ,(new-ty d)) (iota 0 1 i)))) (if (= i 5) p (fst p))))
		(define (room-ty d) `(Lsyl sx_indSet (Lsyl anl (Lsyl anr (Lsyl anr (Lsyl sx_isProgramInv ,(program d)))))))
		(define (names d) `(Lsyl cgop_names (iand (iand ,(room-ty d) ,(new-ty d)) ,(new-fits d))))
		(define (here d) `(iand
			(iand (iand ,(roomed d) (iand (iand ,(matched d) ,(layout d)) ,(words d))) (iand ,(store d) ,(extra d)))
			(iand ,(near d) ,(asks d))))
		(define (targets d) `(iand
			(iand (iand (iand ,(part d 2) ,(part d 3)) ,(pth (names d) 'anr 'anl)) (iand (iand ,(part d 4) ,(part d 5)) ,(pth (names d) 'anr 'anr)))
			,(eqs d 'anr)))
		(define (all d) `(iand (iand ,(here d) ,(targets d)) ,(env-of d)))
		(define (counts d) `(iand ,(eqs d 'anl) ,(pth (names d) 'anl)))
		(theorem F pub cgm_new ((X Y Z R N D class) (a b t set))
			#"((cgm_roomed R /\ cgm_compiled X Y Z R N) /\ cgm_typed X Y) /\ (yb_layout Z D /\ yb_low (natv (sx_arg1 R)) D) -> pr a b e. cgm_rel R Y (obl_words X D) /\ cgf_makes b -> pr b t e. yo_step (yod_prog X) -> cgm_meets Z D (yod_prog X) (cgm_rel R Y (obl_words X D)) a b"
			(named `(exp (exp (Lmpd (Lsyl (!! cgm_relAt a7 b7 o1 w1 z1) ,(pth 'anl 'anr 'anl)) ,(elim '(o1 w1 z1)
				`(Lmpd (Lsyl (!! cgm_statesIs e1 s7 m1 t1 i1 n1 g1 v1 p1 y1) ,(snd (at 1 1))) (eord
					(exp (sylc cgma_notEnd (iand ,(states 2) ,(makes 2)) (Lsyl anr anr)))
					,(elim '(e1 s7 m1 t1 i1 n1 g1 v1 p1 y1)
						`(Lmpd (Lsyl ,(flat '(h1 k1 f1) '(r2 p2 l1 a2 l2 d2)) (Lsyl (!! cgop_opened h1 k1 f1 r2 p2 l1 a2 l2 d2) (iand (iand ,(states 2) ,(makes 2)) (iand ,(pth (at 2 2) 'anr 'anr) ,(pth (inbody 2) 'anl 'anl))))) ,(elim '(h1 k1 f1 r2 p2 l1 a2 l2 d2)
								`(Lmpd (Lsyl ,(flat '(r3 b3 u3 a3 c3 d3) '(x3 y3 k3 j3)) (Lsyl (!! cgop_asked r3 b3 u3 a3 c3 d3 x3 y3 k3 j3) (iand (iand ,(near 3) ,(words 3)) (iand ,(new-ty 3) (sylc xElL (Lsyl xEq1 ,(at-text 3)) ,(step 3))))))
									,(elim '(r3 b3 u3 a3 c3 d3 x3 y3 k3 j3)
											`(Lmpd (Lsyl (!! cgmk_picked s3) (iand (iand
													(iand ,(all 4) (iand (iand ,(program 4) (mpbid ,(congr 'congr_obl_inBody (is-new 4) same same) ,(inbody 4))) ,(counts 4)))
													(exp (Lsyl cgcr_crowded (iand (iand ,(all 5) ,(counts 5)) (iand (iand (iand ,(compiled 5) ,(typed 5)) (iand ,(new-ty 5) ,(new-fits 5))) anr)))))
													(mEqTrd ,(pth (at 4 2) 'anr 'anl) ,(congr 'congr_yb_state same same `(Lsyl congr_sxd_term (mEqTrd ,(mps 'cg_termEq same (is-new 4) same)
														,(mps 'cgma_termNew `(Lsyl sx_indSet ,(program 4)) (new-ty 4) `(Lsyl sx_indSet ,(pth (inbody 4) 'anr 'anl)))))))))
												,(elim '(s3) `(sylc cgp_meetsGoes anrr (sylc xElL (Lsyl xEq1 ,(sym (at-new 5))) anrl)))))))))))))))))
		))
