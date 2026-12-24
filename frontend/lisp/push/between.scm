# The states between the ops of 1 expression: before a return, before and at the branch of an `if`, and in a group in a spine
(define-library (frontend lisp push between)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset the)
		(only (frontend lisp push ops) use-all)
		(only (frontend lisp push runs) given after)
		(prefix (only (frontend lisp push bodies) F) frontend/lisp/push/bodies:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/between"))
		(import-unit F frontend/lisp/push/bodies:F)
		(define (goes form) (str form " P M x y /\\ ll_go Q P x e t -> e = mz /\\ lpkMeets Q P M y t"))
		# the meaning stays, and T is related to it by P
		(define (stays p) `(Lsyl (lpkMeet xSetS) (iand (La1i (ax_mp mEqId lpuNone)) ,p)))
		(theorem F lpxRtC ((A B K L class)) #"A = B /\ K = L -> lm_rt (lm_one A) K = lm_rt (lm_one B) L" (proof (by congr)))
		(theorem F lpxReturn ((Q P M class) (x y e t set)) (goes "lpjReturn")
			(with-dummies (b1)
				(open 'anl
					(list '(d0 k0 f0 a0 v0 w0 c0)
						(let ((out `(Lsyl lptReturnOut (iand ,(fst 'anr) ,(snd (up 1))))))
							`(iand ,(fst out)
								,(open (snd out)
									(list '(k2 v2)
										(let* ((held (snd (at 2 1))) (sole (fst held)))
											(stays `(Lsyl lpjOfRt ,(ex '(v0 w0 a0 c0)
												`(iand ,(tr (snd 'anr) `(Lsyl lpxRtC (iand
																(Lsyl lpoIsOne (iand ,(snd sole) ,(snd (fst 'anr))))
																(Lsyl lpoIsOne (iand ,(fst sole) ,(fst (fst 'anr)))))))
													,(snd held))))))))))))))

		# -- Before the branch
		(def F local lpxTest ((V Z class)) wff #"V = lm_false /\ Z = u1 \/ ~ V = lm_false /\ Z = mz")
		(def F local lpxBit ((O V class) (dummy z set)) wff #"E. z (O = pr (yb_bv u1) z /\ lpxTest V z)")
		(theorem F lpxFalseOut ((P class) (d o x a v set)) #"(o = ll_isFalse x /\ lpoIs d x ll_value a) /\ ll_op P d o v -> lpxBit v a"
			(proof (by decide (through lpoIsOne) (same lptAtC lpoIsC))))
		(theorem F lpxFalseOf ((P class) (d x a v set)) #"lpoIs d x ll_value a /\ ll_op P d (ll_isFalse x) v -> lpxBit v a"
			`(!! opsUse o1 (La1i ,(tset '(15 5 . x))) (Lsyl lpxFalseOut (iand (iand anr ,(fst (up 1)))
				(mpbird (Lsyl lptOpC (iand ,refl (iand ,refl (iand anr ,refl)))) ,(snd (up 1)))))))
		(theorem F lpxIsSet ((D T class) (f v z set) (ht #"xSet T")) #"v = pr T z -> lpoIs (yb_set D f v) f T z"
			`(iand lpyHere (!! iald y1 (exp ,(cases* '(Lsyl (lpnSetOf xSetS (xSetP ht xSetS)) anr)
				(snd `(xInjD ht xSetS ht xSetS ,(tr (snd 'anr) (down 'anl))))
				`(sylc absurd ,(fst 'anr) (La1i mEqId)))))))
		(def F local lpxArm ((P M D F V J K Y class) (w set)) wff #"lpm_chosen P M (yb_set D F (pr (yb_bv u1) w)) V J K Y")
		(def F local lpxArms ((P M D F V J K Y class) (dummy w set)) wff #"A. w lpxArm P M D F V J K Y w")
		(theorem F lpxArmC ((P M D F V J K Y class) (w z set)) #"w = z -> (lpxArm P M D F V J K Y w <-> lpxArm P M D F V J K Y z)" (proof (by congr)))
		(theorem F lpxArmsAt ((P M D F V J K Y class) (z set)) #"lpxArms P M D F V J K Y -> lpxArm P M D F V J K Y z" (use-all '(w1) '(z) 'lpxArmC))
		(theorem F lpxChosenC ((P M D F O A V J K Y class)) #"O = A -> (lpm_chosen P M (yb_set D F O) V J K Y <-> lpm_chosen P M (yb_set D F A) V J K Y)"
			(proof (by congr)))
		(define (branch d f j k z)
			(str "t = ll_run " d " (yb_branch " f " " k " " j ") /\\ (lpoIs " d " " f " (yb_bv u1) " z " /\\ (" z " = u1 /\\ lpm_does P M " d " " k " y \\/ " z " = mz /\\ lpm_does P M " d " " j " y))"))
		(theorem F lpxBranchC ((P M D E class) (t y f g j i k h z v set))
			(str "D = E /\\ (f = g /\\ (j = i /\\ (k = h /\\ z = v))) -> (" (branch "D" "f" "j" "k" "z") " <-> " (branch "E" "g" "i" "h" "v") ")") (proof (by congr)))
		(theorem F lpxToBranch ((P M D class) (t y f j k z set) (hd #"xSet D")) (str (branch "D" "f" "j" "k" "z") " -> pr t y e. lpm_states P M")
			(with-dummies (b1)
				`(Lsyl lpjOfBranch (!! xPut d1 hd
					,(foldr (λ (x p) `(!! xPut ,x xSetS ,p)) `(mpbird (Lsyl lpxBranchC ,(given 5 1)) ,(up 5)) '(f1 j1 k1 z1))))))
		(theorem F lpxPick ((P M D class) (v z j k y set))
			#"lpxTest v z /\ lpm_chosen P M D v j k y -> z = u1 /\ lpm_does P M D k y \/ z = mz /\ lpm_does P M D j y" (proof (by decide lpm_does)))
		(theorem F lpxChoose ((Q P M class) (x y e t set)) (goes "lpjChoose")
			(with-dummies (b1 w1)
				(open 'anl
					(list '(d0 z0 f0 j0 k0 v0)
						(let ((out `(Lsyl (lpzLet ,(tset '(15 5 . z0)) ,(tset '(7 f0 k0 . j0))) (iand ,(fst 'anr) ,(snd (up 1))))))
							`(iand ,(fst out)
								,(open (snd out)
									(list '(o1)
										(open `(Lsyl lpxFalseOf (iand ,(fst (snd (at 2 1))) ,(fst 'anr)))
											(list '(z1)
												(let ((arm `(mpbird (Lsyl lpxChosenC ,(fst 'anr)) (Lsyl lpxArmsAt ,(snd (snd (at 3 1)))))))
													(stays `(Lsyl (lpxToBranch ,(after 'xSetS)) (iand ,(snd (at 2 1)) (iand (Lsyl (lpxIsSet ,(tset '(0 . 1))) ,(fst 'anr))
														(Lsyl lpxPick (iand ,(snd 'anr) ,arm)))))))))))))))))

		# -- At the branch
		(theorem F lpxIsOnly ((D X T A B class) (hb #"xSet B")) #"lpoIs D X T A /\ yb_at D X T B -> B = A"
			`(!! opsUse b1 (La1i hb) ,(tr (sym 'anr) `(Lsyl lpoIsOne (iand ,(fst (up 1))
				(mpbird (Lsyl lptAtC (iand ,refl (iand ,refl (iand ,refl anr)))) ,(snd (up 1))))))))
		(theorem F lpxIsTrue ((D X T A class)) #"lpoIs D X T A /\ yb_at D X T u1 -> u1 = A" `(lpxIsOnly ,(tset 1)))
		(theorem F lpxIsFalse ((D X T A class)) #"lpoIs D X T A /\ yb_at D X T mz -> mz = A" `(lpxIsOnly ,(tset 0)))
		(theorem F lpxBranchPick ((P M class) (t d z j k v y set))
			#"((lpoIs d z (yb_bv u1) v /\ lpt_branch t d z k j) /\ (v = u1 /\ lpm_does P M d k y \/ v = mz /\ lpm_does P M d j y)) -> t = ll_run d k /\ lpm_does P M d k y \/ t = ll_run d j /\ lpm_does P M d j y"
			(proof (by decide lpm_does (through lpxIsTrue lpxIsFalse) (same lptAtC lpoIsC))))
		(theorem F lpxBranch ((Q P M class) (x y e t set)) (goes "lpjBranch")
			(with-dummies (b1)
				(open 'anl
					(list '(d0 z0 j0 k0 v0)
						(let ((out `(Lsyl lptBranchOut (iand ,(fst 'anr) ,(snd (up 1))))))
							`(iand ,(fst out)
								,(stays `(Lsyl (eor (lpkRun xSetS xSetS) (lpkRun xSetS xSetS)) (Lsyl lpxBranchPick (iand (iand ,(fst (snd 'anr)) ,(snd out)) ,(snd (snd 'anr))))))))))))

		# -- In a group in a spine
		(def F local lpxNext ((P M D F J B G C class) (v w set)) wff #"lpr_value M v w -> lpm_does P M (yb_set D F (pr ll_value v)) J (lm_ev B G (pr (lm_kRest w) C))")
		(def F local lpxNexts ((P M D F J B G C class) (dummy v w set)) wff #"A. v A. w lpxNext P M D F J B G C v w")
		(theorem F lpxNextC ((P M D F J B G C class) (v w y z set)) #"v = y /\ w = z -> (lpxNext P M D F J B G C v w <-> lpxNext P M D F J B G C y z)" (proof (by congr)))
		(theorem F lpxNextAt ((P M D F J B G C class) (y z set)) #"lpxNexts P M D F J B G C -> lpxNext P M D F J B G C y z" (use-all '(v1 w1) '(y z) 'lpxNextC))
		(theorem F lpxSetC ((D F V W class)) #"V = W -> yb_set D F V = yb_set D F W" (proof (by congr)))
		(theorem F lpxAll ((Q S T class) (bound s set) (hs #"xSet S")) #"S = T -> lpuTo Q S T" '(mpbid (Lsyl lpuToC (iand (La1i mEqId) Lid)) (La1i (lpkHere hs))))
		(theorem F lpxLet ((Q P M class) (x y e t set)) (goes "lpjLet")
			(with-dummies (z8 v8 w8)
				(open 'anl
					(list '(d0 f0 o0 j0 e0 s0 g0 a0 h0 b0 m0 c0)
						(let ((out `(Lsyl lptLetOut (iand ,(fst 'anr) ,(snd (up 1))))))
							`(iand ,(fst out)
								,(open (snd out)
									(list '(v1)
										(let* ((held (snd (at 2 1))) (rest (snd (snd held))))
											`(!! opsUse c1 (La1i ,(tset '((2 b0 . m0) . c0)))
												,(open `(Lsyl lpyMade (iand
															(Lsyl lpoOut (iand (iand ,(down (fst held)) ,(down (fst (snd held)))) ,(fst (at 2 1))))
															(Lsyl (!! lpxAll s1 xSetS) ,(tr (down (fst rest)) `(Lsyl lpyEvKC ,(sym 'anr))))))
													(list '(z1 w1)
														(let ((to '(0 b0 m0 (3 . w1) . c0)))
															`(Lsyl (lpkMeet ,(tset to)) (iand
																(Lsyl lpuRtArg (iand (mpbid (Lsyl lpuToC (iand ,refl (Lsyl lpkRtC ,(at 2 1)))) ,(snd (snd 'anr))) ,refl))
																(Lsyl (lpkRunTo ,(after 'xSetS) xSetS ,(tset to)) (iand ,(snd (at 3 1))
																	(mpbird (Lsyl lpaDoesC (iand (Lsyl lpxSetC ,(fst 'anr)) (iand ,refl ,refl)))
																		(Lmpd ,(fst (snd 'anr)) (Lsyl lpxNextAt ,(downs 2 (snd rest))))))))))))))))))))))))
