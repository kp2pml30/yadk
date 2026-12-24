# A step of a good body, by the rules of `lpg_rule`: the meaning goes on from Y in silence
(define-library (frontend lisp push runs)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(prefix (only (frontend lisp push rules) F) frontend/lisp/push/rules:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/runs"))
		(import-unit F frontend/lisp/push/rules:F)
		# -- An op has the value of its expression
		(def F local lpyGives ((Q M Y V C class) (dummy z w set)) wff #"E. z E. w (V = pr ll_value z /\ (lpr_value M z w /\ lpuTo Q Y (lm_rt (lm_one w) C)))")
		(theorem F lpyBothC ((Q M Y V C Z W class) (z w set))
			#"z = Z /\ w = W -> (V = pr ll_value z /\ (lpr_value M z w /\ lpuTo Q Y (lm_rt (lm_one w) C)) <-> V = pr ll_value Z /\ (lpr_value M Z W /\ lpuTo Q Y (lm_rt (lm_one W) C)))"
			(proof (by congr)))
		(theorem F lpyPut ((Q M Y V C W class) (z set) (hw #"xSet W")) #"V = pr ll_value z /\ (lpr_value M z W /\ lpuTo Q Y (lm_rt (lm_one W) C)) -> lpyGives Q M Y V C"
			`(!! xPut z1 xSetS (!! xPut w1 hw (mpbird (Lsyl lpyBothC (iand ,(at 2 1) ,(at 2 2))) ,(up 2)))))
		(theorem F lpyEvC ((Q Y E D H C class)) #"E = D -> (lpuTo Q Y (lm_ev E H C) <-> lpuTo Q Y (lm_ev D H C))" (proof (by congr)))
		(theorem F lpyMade ((Q M Y class) (v e h c set)) #"lpoMade M v e h /\ lpuTo Q Y (lm_ev e h c) -> lpyGives Q M Y v c"
			(let ((gives (λ (set eq rule side)
						`(Lsyl (lpyPut ,set) (iand ,(fst 'anr) (iand ,(fst (snd 'anr))
							(Lsyl ,rule (iand (mpbid (Lsyl lpyEvC ,eq) ,(snd (up 1))) ,side))))))))
				(open 'anl
					(list '(v1 x1 w1) (gives 'xSetS (fst (snd (snd 'anr))) 'lpuVar (snd (snd (snd 'anr)))))
					(list '(v2 c1) (gives 'xSetS (snd (snd 'anr)) 'lpuConst refl))
					(list '(v3 q1 b1) (gives (tset '(3 (q1 . b1) 0 . h)) (snd (snd 'anr)) 'lpuLam refl)))))
		(define one (λ (type fresh at) `(Lsyl (!! lpoIsSole z9 ,(tset (cons type 0))) (iand ,fresh ,at))))
		# what a frame's names say of the environment and of the continuation
		(def F local lpyEnv ((M D S G H class) (dummy a set)) wff #"E. a (yb_at D G ll_env a /\ lpr_env M S a H)")
		(theorem F lpyNamesEnv ((M D S G K F U H class)) #"lpm_names M D S G K F U H -> lpyEnv M D S G H" (with-dummies (a1) '(Lsyl anl anl)))
		(theorem F lpyNamesAt ((M D S G K F U H class)) #"lpm_names M D S G K F U H -> yb_at D K ll_cont U" (with-dummies (a1) '(Lsyl anr anl)))
		(theorem F lpyNamesCont ((M D S G F H class) (k u set)) #"lpm_names M D S G k F u H -> lpoIs D k ll_cont u"
			(one 5 'lpfNamesFresh 'lpyNamesAt))
		(theorem F lpyOp ((Q P M Y class) (d s g k f u h c e o v set))
			#"((lpg_op M s e g o /\ lpm_names M d s g k f u h) /\ ll_op P d o v) /\ lpuTo Q Y (lm_ev e h c) -> lpyGives Q M Y v c"
			(let ((names (snd (fst 'anl))))
				(open `(Lsyl lpyNamesEnv ,names)
					(list '(a1)
						`(Lsyl lpyMade (iand
							(Lsyl lpoOut (iand (iand (iand ,(fst (fst (fst (up 1)))) ,(snd 'anr)) ,(one 4 (down `(Lsyl lpfNamesFresh ,names)) (fst 'anr))) ,(snd (fst (up 1)))))
							,(snd (up 1))))))))
		(theorem F lpyHere ((D T class) (f v z set)) #"v = pr T z -> yb_at (yb_set D f v) f T z"
			'(sylc xElL (sylc xPairEq (La1i mEqId) Lid) (La1i (lpnHere xSetS xSetS))))

		# -- 1 op, and its value is that of the body
		(define (returns d k f u v w c y)
			(str "t = ll_run " d " (ll_return " k " " f ") /\\ ((lpoIs " d " " k " ll_cont " u " /\\ lpoIs " d " " f " ll_value " v ") /\\ (" y " = lm_rt (lm_one " w ") " c " /\\ (lpr_value M " v " " w " /\\ lpm_cont P M " u " " c ")))"))
		# the facts I to D as 1 conjunction
		(define (given d i) (if (= d i) (at d i) `(iand ,(at d i) ,(given d (+ i 1)))))
		(theorem F lpyReturnC ((P M D E G H I J K L class) (t d e g h i j k l set))
			(str "l = L /\\ (d = D /\\ (e = E /\\ (g = G /\\ (h = H /\\ (i = I /\\ (j = J /\\ k = K)))))) -> (" (returns "d" "e" "g" "h" "i" "j" "k" "l") " <-> " (returns "D" "E" "G" "H" "I" "J" "K" "L") ")")
			(proof (by congr)))
		(theorem F lpyReturn ((P M D class) (t k f u v w c set) (hd #"xSet D"))
			#"(t = ll_run D (ll_return k f) /\ (lpoIs D k ll_cont u /\ lpoIs D f ll_value v)) /\ (lpr_value M v w /\ lpm_cont P M u c) -> pr t (lm_rt (lm_one w) c) e. lpm_states P M"
			(with-dummies (z1)
				`(!! opsUse y1 (La1i ,(tset '(1 (2 w 0 . 0) . c))) (mpbid (Lsyl lpkPairC anr) (Lsyl lpjOfReturn
					(!! xPut d1 hd ,(foldr (λ (x p) `(!! xPut ,x xSetS ,p))
							`(mpbird (Lsyl lpyReturnC ,(given 8 1))
								(iand ,(fst (fst (up 8))) (iand ,(snd (fst (up 8))) (iand ,refl ,(snd (up 8))))))
							'(k1 f1 q1 v1 w1 c1))))))))
		(define after (λ (d) `(smSetSet ,d (xSetP xSetS xSetS))))
		(theorem F lpyCaseOp ((Q P M Y class) (d s g k f u h c e o t set))
			#"(((lpm_names M d s g k f u h /\ lpm_cont P M u c) /\ lpuTo Q Y (lm_ev e h c)) /\ lpg_op M s e g o) /\ lpt_let P t d f o (ll_return k f) -> lpkMeets Q P M Y t"
			(let ((names (fst (fst (fst 'anl)))) (cont (snd (fst (fst 'anl)))) (runs (snd (fst 'anl))))
				(open 'anr
					(list '(v0)
						(open `(Lsyl lpyOp (iand (iand (iand ,(down (snd 'anl)) ,(down names)) ,(fst 'anr)) ,(down runs)))
							(list '(z0 w0)
								(let ((then `(Lsyl (lpfNames xSetS xSetS) ,(downs 2 names))))
									`(Lsyl (lpkMeet ,(tset '(1 (2 w0 0 . 0) . c))) (iand ,(snd (snd 'anr))
										(Lsyl (lpyReturn ,(after 'xSetS))
											(iand (iand ,(snd (at 2 1)) (iand (Lsyl lpyNamesCont ,then) ,(one 3 `(Lsyl lpfNamesFresh ,then) `(Lsyl lpyHere ,(fst 'anr)))))
												(iand ,(fst (snd 'anr)) ,(downs 2 cont)))))))))))))))
