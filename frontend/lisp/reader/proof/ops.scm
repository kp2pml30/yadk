# The op that the second loop writes for a datum gives the value of its text
(define-library (frontend lisp reader proof ops)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp push over) over-classes)
		(only (frontend lisp push ops) use-all)
		(only (frontend sx source tac) tset)
		(only (frontend lisp reader proof tasks) form)
		(prefix (only (frontend lisp reader proof does) F) frontend/lisp/reader/proof/does:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/ops"))
		(import-unit F frontend/lisp/reader/proof/does:F)
		(theorem F lraDataC ((V M N class)) #"M = N -> (lpr_value M V V <-> lpr_value N V V)" (proof (by congr)))
		(theorem F lraDataSet ((V class) (m set)) #"lra_data V -> lpr_value m V V" (use-all '(m1) '(m) 'lraDataC))
		(theorem F lraDataOf ((V M class)) #"lra_data V /\ xSet M -> lpr_value M V V"
			'(!! opsUse m1 anr (mpbid (Lsyl lraDataC anr) (Lsyl lraDataSet (Lsyl anl anl)))))
		(theorem F lraOpLambda ((M class) (s n b q e g f set)) #"lpr_only M b (lpr_lambda n q e s) /\ f = ll_closure n b g -> lpg_op M s (lm_lam q e) g f"
			(proof (by decide lpr_only (same lpiOnlyC))))
		(theorem F lraIsIn ((B class) (k c q d n s e t set))
			#"pr k (lra_read c q d n s) e. B /\ (lt_expr n d e /\ lraScope B s t) -> lraIs B k (lpr_lambda c q e t)"
			`(!! xPut c1 xSetS (!! xPut q1 xSetS (!! xPut d1 xSetS (!! xPut n1 xSetS (!! xPut s1 xSetS (!! xPut e1 xSetS (!! xPut t1 xSetS
				(iand (iand
					(sylc xElL ,(sym `(sylc xPairEq ,refl (sylc xPairEq (sylc xPairEq ,(at 7 1) ,(at 7 2)) (sylc xPairEq ,(at 7 3) (sylc xPairEq ,(at 7 4) ,(at 7 5)))))) ,(fst (up 7)))
					(iand (mpbird (Lsyl lraExprC (iand ,(at 7 4) (iand ,(at 7 3) ,(at 7 6)))) ,(fst (snd (up 7)))) (mpbird (Lsyl sx_indCong (sylc xPairEq ,(at 7 5) ,(at 7 7))) ,(snd (snd (up 7))))))
					,(sym `(sylc xPairEq ,(at 7 1) (sylc xPairEq ,(at 7 2) (sylc xPairEq ,(at 7 6) ,(at 7 7))))))))))))))
		(define F
			(fold (over-classes '(B)) F
				(list (list 'lraIsIn '(k c q d n s e t) #"pr k (lra_read c q d n s) e. B /\ (lt_expr n d e /\ lraScope B s t) -> lraIs B k (lpr_lambda c q e t)"))))

		# -- The value E of the datum A, by the op X, in front of the state Y
		(def F local lraValued ((P B N S A G X Y E class)) wff #"(lt_expr N A E /\ lraGives B S E G X) /\ lraSays P B Y")
		(def F local lraHas ((P B N S A G X Y class) (dummy e set)) wff #"E. e lraValued P B N S A G X Y e")
		(theorem F lraValuedC((P B N S A G X Y E D class)) #"E = D -> (lraValued P B N S A G X Y E <-> lraValued P B N S A G X Y D)" (proof (by congr)))
		(theorem F lraSaysOfC ((P B U V O N S class)) #"U = V -> (lraSays P B (lraAt U O N S) <-> lraSays P B (lraAt V O N S))" (proof (by congr)))
		(define quote-word (tset (cadr (form "#quote"))))
		# the value TREE of the op: that it is A, that the op gives it in the scope t1, and what is left
		(define (valued tree is gives says)
			`(!! xPut e1 ,(tset tree) (mpbird (Lsyl lraValuedC anr) ,(down `(iand (iand ,is (!! iald t1 (exp ,gives))) ,says)))))
		(define (same-state v) `(mpbid (Lsyl lraSaysOfC ,v) ,(snd 'anl)))
		(define constant `(Lsyl lwlOpConst (iand (Lsyl lraDataOf (iand ,(down (fst (snd 'anr))) ,(snd (fst 'anr)))) ,(down (fst (snd (snd 'anr)))))))
		(theorem F lraOpSays ((P B class) (n s a g x u v o set))
			#"lra_op n s a g x u v /\ lraSays P B (lraAt v o n s) -> lraHas P B n s a g x (lraAt u o n s)"
			(open 'anl
				(list '(i1 j1)
					(valued '(0 . a) `(Lsyl lwlName ,(fst (fst 'anr)))
						`(Lsyl lwlOpVar (iand (Lmpd ,(snd 'anr) (Lsyl lraVarOf (Lsyl lraAtVar (iand ,(fst 'anr) ,(down (fst (snd 'anr))))))) ,(down (fst (snd (snd 'anr))))))
						(same-state (snd (snd (snd 'anr))))))
				(list '(v1) (valued '(1 . v1) `(Lsyl lwlKnown ,(fst 'anr)) constant (same-state (snd (snd (snd 'anr))))))
				(list '(v1)
					(valued '(1 . v1)
						`(mpbird (Lsyl lraExprC (iand ,refl (iand ,(fst 'anr) ,refl))) (La1i (ax_mp mEqId (lwlQuoteAt xSetS ,quote-word xSetS))))
						constant (same-state (snd (snd (snd 'anr))))))
				(list '(n2 c2 q2 r2 t2 d2)
					(open (fst 'anr)
						(list '(p2)
							(let ((item `(Lsyl lraBodyItem (mpbid (Lsyl lraSaysOfC ,(down (snd (snd 'anr)))) ,(snd (up 2))))))
								(open `(Lsyl anr ,(fst item))
									(list '(e3 j3)
										(let ((read (down (fst (fst item)))))
											(valued '(2 q2 . e3)
												`(mpbird (Lsyl lraExprC (iand ,refl (iand ,(down (fst 'anr)) ,refl)))
													(Lsyl lraLambda (iand ,(down (fst (snd 'anr))) ,(snd (fst 'anr)))))
												`(Lsyl lraOpLambda (iand
													(Lsyl (lraOnlyAt xSetS ,(tset '(c2 q2 e3 . t1)))
														(iand ,(fst 'anr) (Lsyl (lraIsInAt ,@(map (λ (i) 'xSetS) (iota 0 1 4)) (lnBothSet xSetS xSetS) ,@(map (λ (i) 'xSetS) (iota 0 1 3)))
															(iand ,(down read) (iand ,(down (snd (fst 'anr))) ,(snd 'anr))))))
													,(downs 3 (fst (snd 'anr)))))
												(down (snd item))))))))))))
	))
