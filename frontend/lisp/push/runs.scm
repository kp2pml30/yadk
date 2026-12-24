# A step of a good body, by the rules of `lpg_rule`: the meaning goes on from Y in silence
(define-library (frontend lisp push runs)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset the)
		(prefix (only (frontend lisp push recs) F) frontend/lisp/push/recs:))
	(export F given one after)
	(begin
		(define F (unit "frontend/lisp/push/runs"))
		(import-unit F frontend/lisp/push/recs:F)
		# -- An op has the value of its expression
		(def F local lpyGives ((Q O M Y V C class) (dummy z w set)) wff #"E. z E. w (V = pr ll_value z /\ (lpr_value M z w /\ lpuTo Q O Y (lm_rt (lm_one w) C)))")
		(theorem F lpyBothC ((Q O M Y V C Z W class) (z w set))
			#"z = Z /\ w = W -> (V = pr ll_value z /\ (lpr_value M z w /\ lpuTo Q O Y (lm_rt (lm_one w) C)) <-> V = pr ll_value Z /\ (lpr_value M Z W /\ lpuTo Q O Y (lm_rt (lm_one W) C)))"
			(proof (by congr)))
		(theorem F lpyPut ((Q O M Y V C W class) (z set) (hw #"xSet W")) #"V = pr ll_value z /\ (lpr_value M z W /\ lpuTo Q O Y (lm_rt (lm_one W) C)) -> lpyGives Q O M Y V C"
			`(!! xPut z1 xSetS (!! xPut w1 hw (mpbird (Lsyl lpyBothC (iand ,(at 2 1) ,(at 2 2))) ,(up 2)))))
		(theorem F lpyEvC ((Q O Y E D H C class)) #"E = D -> (lpuTo Q O Y (lm_ev E H C) <-> lpuTo Q O Y (lm_ev D H C))" (proof (by congr)))
		(theorem F lpyMade ((Q O M Y class) (v e h c set)) #"lpoMade M v e h /\ lpuTo Q O Y (lm_ev e h c) -> lpyGives Q O M Y v c"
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
		(theorem F lpyOp ((Q O P M Y class) (d s g k f u h c e o v set))
			#"((lpg_op M s e g o /\ lpm_names M d s g k f u h) /\ ll_op P d o v) /\ lpuTo Q O Y (lm_ev e h c) -> lpyGives Q O M Y v c"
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
		(theorem F lpyCaseOp ((Q O P M Y class) (d s g k f u h c e o t set))
			#"(((lpm_names M d s g k f u h /\ lpm_cont P M u c) /\ lpuTo Q O Y (lm_ev e h c)) /\ lpg_op M s e g o) /\ lpt_let P t d f o (ll_return k f) -> lpkMeets Q O P M Y t"
			(let ((names (fst (fst (fst 'anl)))) (cont (snd (fst (fst 'anl)))) (runs (snd (fst 'anl))))
				(open 'anr
					(list '(v0)
						(open `(Lsyl lpyOp (iand (iand (iand ,(down (snd 'anl)) ,(down names)) ,(fst 'anr)) ,(down runs)))
							(list '(z0 w0)
								(let ((then `(Lsyl (lpfNames xSetS xSetS) ,(downs 2 names))))
									`(Lsyl (lpkMeet ,(tset '(1 (2 w0 0 . 0) . c))) (iand ,(snd (snd 'anr))
										(Lsyl (lpyReturn ,(after 'xSetS))
											(iand (iand ,(snd (at 2 1)) (iand (Lsyl lpyNamesCont ,then) ,(one 3 `(Lsyl lpfNamesFresh ,then) `(Lsyl lpyHere ,(fst 'anr)))))
												(iand ,(fst (snd 'anr)) ,(downs 2 cont)))))))))))))

		# -- 1 op, and the body goes on
		(define contents '(lpm_names lpm_cont lpm_waits lpg_spine lpg_expr (sets lpqMsSet) (same lpcNamesC lpcContC lpcWaitsC lpcSpineC lpoExprC)))
		(theorem F lpyDoesExpr ((P M D S J F T class) (g k u h c e set) (hs #"xSet S") (hf #"xSet F"))
			#"(lpm_names M D S g k F u h /\ lpm_cont P M u c) /\ (lpg_expr P M e S g k F J /\ T = lm_ev e h c) -> lpm_does P M D J T"
			`(:steps (by decide ,@contents)))
		(theorem F lpyDoesSpine ((P M D J F L T C class) (s g k u h c e set) (hf #"xSet F") (hl #"xSet L") (hc #"xSet C"))
			#"((lpm_names M D s g k F u h /\ lpm_cont P M u c) /\ lpm_waits M D L c C) /\ (lpg_spine P M e s g k F L J /\ T = lm_ev e h C) -> lpm_does P M D J T"
			`(:steps (by decide ,@contents)))
		(theorem F lpyGivesC ((Q O M Y V C K class)) #"C = K -> (lpyGives Q O M Y V C <-> lpyGives Q O M Y V K)" (proof (by congr)))
		(theorem F lpyEvKC ((E H C K class)) #"C = K -> lm_ev E H C = lm_ev E H K" (proof (by congr)))
		(theorem F lpyOpTo ((Q O P M Y C class) (d s g k f u h e o v set) (hc #"xSet C"))
			#"((lpg_op M s e g o /\ lpm_names M d s g k f u h) /\ ll_op P d o v) /\ lpuTo Q O Y (lm_ev e h C) -> lpyGives Q O M Y v C"
			`(!! opsUse c1 (La1i hc) (mpbid (Lsyl lpyGivesC anr)
				(Lsyl lpyOp (iand ,(fst (up 1)) (mpbird (Lsyl lpuToC (iand ,refl (Lsyl lpyEvKC anr))) ,(snd (up 1))))))))
		# 1 more value waits
		(theorem F lpyWaits ((M class) (d l f k c v z w set))
			#"(lpm_waits M d l k c /\ lpm_new d f) /\ (v = pr ll_value z /\ lpr_value M z w) -> lpm_waits M (yb_set d f v) (pr l f) k (pr (lm_kRest w) c)"
			`(Lsyl lpwIn (iand (iand (Lsyl lpyHere ,(fst 'anr)) ,(snd 'anr)) (Lsyl lpwGrow anl))))
		(theorem F lpyCaseArg ((Q O P M Y class) (d s g k f u h c x l e a b o m t set))
			#"(((lpm_names M d s g k f u h /\ lpm_cont P M u c) /\ (lpm_waits M d l c x /\ lpuTo Q O Y (lm_ev e h x))) /\ (e = lm_arg a b /\ (lpg_op M s a g o /\ lpg_spine P M b s g k (ms f) (pr l f) m))) /\ lpt_let P t d f o m -> lpkMeets Q O P M Y t"
			(let ((names (fst (fst (fst 'anl)))) (cont (snd (fst (fst 'anl)))) (waits (fst (snd (fst 'anl)))) (runs (snd (snd (fst 'anl))))
					(is (fst (snd 'anl))) (op (fst (snd (snd 'anl)))) (rest (snd (snd (snd 'anl)))))
				(open 'anr
					(list '(v0)
						(open `(Lsyl (lpyOpTo ,(tset '((2 b . h) . x))) (iand (iand (iand ,(down op) ,(down names)) ,(fst 'anr))
								(Lsyl lpuArg (iand (mpbid (Lsyl lpyEvC ,(down is)) ,(down runs)) ,refl))))
							(list '(z0 w0)
								(let ((to '(0 b h (3 . w0) . x)))
									`(Lsyl (lpkMeet ,(tset to)) (iand (Lsyl lpuRtArg (iand ,(snd (snd 'anr)) ,refl))
										(Lsyl (lpkRunTo ,(after 'xSetS) xSetS ,(tset to)) (iand ,(snd (at 2 1))
											(Lsyl (lpyDoesSpine smMsSet ,(tset '(l . f)) ,(tset '((3 . w0) . x)))
												(iand (iand (iand (Lsyl (lpfNames xSetS xSetS) ,(downs 2 names)) ,(downs 2 cont))
														(Lsyl lpyWaits (iand (iand ,(downs 2 waits) (Lsyl lpnFreshNew (Lsyl lpfNamesFresh ,(downs 2 names)))) (iand ,(fst 'anr) ,(fst (snd 'anr))))))
													(iand ,(downs 2 rest) ,refl))))))))))))))

		(theorem F lpyCaseSeq ((Q O P M Y class) (d s g k f u h c e a b o m t set))
			#"(((lpm_names M d s g k f u h /\ lpm_cont P M u c) /\ lpuTo Q O Y (lm_ev e h c)) /\ (e = lm_seq a b /\ (lpg_op M s a g o /\ lpg_expr P M b s g k (ms f) m))) /\ lpt_let P t d f o m -> lpkMeets Q O P M Y t"
			(let ((names (fst (fst (fst 'anl)))) (cont (snd (fst (fst 'anl)))) (runs (snd (fst 'anl)))
					(is (fst (snd 'anl))) (op (fst (snd (snd 'anl)))) (rest (snd (snd (snd 'anl)))))
				(open 'anr
					(list '(v0)
						(open `(Lsyl (lpyOpTo ,(tset '((5 b . h) . c))) (iand (iand (iand ,(down op) ,(down names)) ,(fst 'anr))
								(Lsyl lpuSeq (iand (mpbid (Lsyl lpyEvC ,(down is)) ,(down runs)) ,refl))))
							(list '(z0 w0)
								`(Lsyl (lpkMeet ,(tset '(0 b h . c))) (iand (Lsyl lpuRtSeq (iand ,(snd (snd 'anr)) ,refl))
									(Lsyl (lpkRunTo ,(after 'xSetS) xSetS ,(tset '(0 b h . c))) (iand ,(snd (at 2 1))
										(Lsyl (lpyDoesExpr xSetS smMsSet)
											(iand (iand (Lsyl (lpfNames xSetS xSetS) ,(downs 2 names)) ,(downs 2 cont)) (iand ,(downs 2 rest) ,refl)))))))))))))

		# -- 1 op, and the body goes on in an arm of an `if`
		(theorem F lpyChosen ((P M D F V T class) (s g k u h c w e j l v set) (hf #"xSet F"))
			#"((lpm_names M D s g k F u h /\ lpm_cont P M u c) /\ (lpg_expr P M w s g k (ms F) j /\ lpg_expr P M e s g k (ms F) l)) /\ (v = lm_false /\ T = lm_ev e h c \/ ~ v = lm_false /\ T = lm_ev w h c) -> lpm_chosen P M (yb_set D F V) v j l T"
			(let* ((names `(iand (Lsyl (lpfNames xSetS xSetS) ,(fst (fst (up 2)))) ,(snd (fst (up 2)))))
					(does (λ (expr) `(Lsyl (lpyDoesExpr xSetS (lpqMsSet hf)) (iand ,names (iand ,(down expr) ,(snd 'anr)))))))
				(cases* 'anr
					`(orld (iand ,(fst 'anr) ,(does (snd (snd 'anl)))))
					`(orrd (iand ,(fst 'anr) ,(does (fst (snd 'anl))))))))
		(theorem F lpyCaseIf ((Q O P M Y class) (d s g k f u h c e a b i o l m t set))
			#"(((lpm_names M d s g k f u h /\ lpm_cont P M u c) /\ lpuTo Q O Y (lm_ev e h c)) /\ (e = lm_if a b i /\ (lpg_op M s a g o /\ (lpg_expr P M b s g k (ms (ms f)) l /\ lpg_expr P M i s g k (ms (ms f)) m)))) /\ lpt_let P t d f o (lpg_choose f (ms f) l m) -> lpkMeets Q O P M Y t"
			(let ((names (fst (fst (fst 'anl)))) (cont (snd (fst (fst 'anl)))) (runs (snd (fst 'anl)))
					(is (fst (snd 'anl))) (op (fst (snd (snd 'anl)))) (arms (snd (snd (snd 'anl)))))
				(define (arm step to v-is side)
					`(Lsyl (lpkMeet ,(tset to)) (iand (Lsyl ,step (iand ,(snd (snd (at 2 1))) anr))
						(Lsyl (!! lpkChoose z2 ,(after 'xSetS) xSetS smMsSet ,(tset to)) (iand ,(snd (at 3 1))
							(iand ,(one 3 `(Lsyl lpfNamesFresh (Lsyl (lpfNames xSetS xSetS) ,(downs 3 names))) `(Lsyl lpyHere ,(fst (at 2 1)))) (!! iald z2 (Lsyl (lpyChosen smMsSet)
								(iand (iand (iand (Lsyl (lpfNames xSetS xSetS) ,(downs 3 names)) ,(downs 3 cont)) ,(downs 3 arms)) (,side (iand ,v-is ,refl)))))))))))
				(open 'anr
					(list '(v0)
						(open `(Lsyl (lpyOpTo ,(tset '((1 b i . h) . c))) (iand (iand (iand ,(down op) ,(down names)) ,(fst 'anr))
								(Lsyl lpuIf (iand (mpbid (Lsyl lpyEvC ,(down is)) ,(down runs)) ,refl))))
							(list '(z0 w0)
								(let ((value (fst (snd (at 2 1)))))
									(cases* '(La1i em)
										(arm 'lpuFalse '(0 i h . c) `(Lsyl lpr_valueOfFalse (iand anr ,value)) 'orld)
										(arm 'lpuTrue '(0 b h . c) `(mtand anr (Lsyl lpr_valueFalse (iand anr ,(down value)))) 'orrd)))))))))

		# -- The op of a group
		(theorem F lpyRecOut ((P class) (d o r g a v set)) #"(o = ll_rec r g /\ lpoIs d g ll_env a) /\ ll_op P d o v -> v = pr ll_env (lm_pair (ll_group r) a)"
			(proof (by decide ll_enters (through lpoIsOne) (same lptAtC lptEntersC lpoIsC))))
		(theorem F lpyRecOf ((P class) (d r g a v set)) #"lpoIs d g ll_env a /\ ll_op P d (ll_rec r g) v -> v = pr ll_env (lm_pair (ll_group r) a)"
			`(!! opsUse o1 (La1i ,(tset '(15 3 r . g))) (Lsyl lpyRecOut (iand (iand anr ,(fst (up 1)))
				(mpbird (Lsyl lptOpC (iand ,refl (iand ,refl (iand anr ,refl)))) ,(snd (up 1)))))))
		(theorem F lpyGroup ((P M class) (d s g k f u h r q v j set))
			#"(lpm_names M d s g k f u h /\ j = lm_recEnv q h) /\ ll_op P d (ll_rec r g) v -> lpm_names M (yb_set d f v) (lpr_group r q s) f k (ms f) u j"
			(let* ((names (fst 'anl)) (then `(Lsyl (lpfNames xSetS xSetS) ,names)))
				`(iand (iand
						,(open `(Lsyl lpyNamesEnv ,names)
							(list '(a1)
								`(!! xPut a2 ,(tset '(2 (1 . r) . a1)) (iand
									(Lsyl lpyHere ,(tr `(Lsyl lpyRecOf (iand ,(one 4 `(Lsyl lpfNamesFresh ,(downs 2 names)) (fst (at 2 1))) ,(snd (up 2)))) `(sylc xPairEq ,refl ,(sym 'anr))))
									(mpbird (Lsyl lpoEnvC (iand ,refl (iand ,refl (iand anr ,refl))))
										(Lsyl lpiGroup (iand ,(snd (fst (up 2))) ,(snd (at 2 1)))))))))
						(Lsyl lpyNamesAt ,then))
					(Lsyl lpfNamesFresh ,then))))
		(theorem F lpyCaseRec ((Q O P M Y class) (d s g k f u h c e b q r m t set))
			#"(((lpm_names M d s g k f u h /\ lpm_cont P M u c) /\ lpuTo Q O Y (lm_ev e h c)) /\ (e = lm_rec q b /\ (lpg_group M s r q /\ lpg_expr P M b (lpr_group r q s) f k (ms f) m))) /\ lpt_let P t d f (ll_rec r g) m -> lpkMeets Q O P M Y t"
			(let ((names (fst (fst (fst 'anl)))) (cont (snd (fst (fst 'anl)))) (runs (snd (fst 'anl)))
					(is (fst (snd 'anl))) (rest (snd (snd (snd 'anl)))))
				(open 'anr
					(list '(v0)
						`(!! opsUse j1 (La1i lpbSet) (Lsyl (lpkMeet ,(tset '(0 b j1 . c))) (iand
							(Lsyl lpuRec (iand (mpbid (Lsyl lpyEvC ,(downs 2 is)) ,(downs 2 runs)) anr))
							(Lsyl (lpkRunTo ,(after 'xSetS) xSetS ,(tset '(0 b j1 . c))) (iand ,(snd (at 2 1))
								(Lsyl (lpyDoesExpr ,(tset '((1 r . q) . s)) smMsSet) (iand (iand (Lsyl lpyGroup (iand (iand ,(downs 2 names) anr) ,(fst (at 2 1)))) ,(downs 2 cont)) (iand ,(downs 2 rest) ,refl))))))))))))

		# -- A frame, and the body goes on with the expression whose value it waits for
		(theorem F lpyTakenC ((D E A B class)) #"D = E /\ A = B -> yb_args D A = yb_args E B" (proof (by congr)))
		(theorem F lpyFrameOut ((P class) (d o n p v set)) #"o = ll_frame n p /\ ll_op P d o v -> v = pr ll_cont (pr n (yb_args d p))"
			(proof (by decide ll_enters yb_argsOk (same lptAtC lptEntersC lpyTakenC))))
		(theorem F lpyFrameC ((N P Q class)) #"P = Q -> ll_frame N P = ll_frame N Q" (proof (by congr)))
		(theorem F lpyArgsC ((D N P Q class)) #"P = Q -> pr ll_cont (pr N (yb_args D P)) = pr ll_cont (pr N (yb_args D Q))" (proof (by congr)))
		(theorem F lpyFrameOf ((P A E class) (d n v set) (ha #"xSet A")) #"yb_args d A = E /\ ll_op P d (ll_frame n A) v -> v = pr ll_cont (pr n E)"
			`(!! opsUse p1 (La1i ha) (!! opsUse o1 (La1i ,(tset '(15 4 n . p1)))
				,(tr `(Lsyl lpyFrameOut (iand anr (mpbird (Lsyl lptOpC (iand ,refl (iand ,refl (iand ,(tr 'anr `(Lsyl lpyFrameC ,(at 2 1))) ,refl)))) ,(snd (up 2)))))
					(tr `(Lsyl lpyArgsC ,(at 2 1)) `(sylc xPairEq ,refl (sylc xPairEq ,refl ,(fst (up 2)))))))))
		(theorem F lpyNamesTo ((M class) (d s g k f u h v w set))
			#"lpm_names M d s g k f u h /\ v = pr ll_cont w -> lpm_names M (yb_set d f v) s g f (ms f) w h"
			(let ((then `(Lsyl (lpfNames xSetS xSetS) anl)))
				(with-dummies (a1) `(iand (iand (Lsyl lpyNamesEnv ,then) (Lsyl lpyHere anr)) (Lsyl lpfNamesFresh ,then)))))
		(theorem F lpyDoesFrame ((P M D J F T U C class) (s g k h e set) (hf #"xSet F") (hu #"xSet U") (hc #"xSet C"))
			#"(lpm_names M D s g k F U h /\ lpm_cont P M U C) /\ (lpg_expr P M e s g k F J /\ T = lm_ev e h C) -> lpm_does P M D J T"
			`(:steps (by decide ,@contents)))
		# the state behind such a step, for a frame of block N that holds E
		(theorem F lpyFramed ((Q O P M Y K class) (d s g k f u h a n e v t m set) (hk #"xSet K"))
			#"((lpm_names M d s g k f u h /\ lpg_expr P M a s g f (ms f) m) /\ (lpm_cont P M (pr n e) K /\ lpuTo Q O Y (lm_ev a h K))) /\ (v = pr ll_cont (pr n e) /\ t = ll_run (yb_set d f v) m) -> lpkMeets Q O P M Y t"
			`(!! opsUse w1 (La1i ,(tset '(n . e))) (Lsyl (lpkMeet ,(tset `(0 a h . ,(the 'K 'hk)))) (iand ,(down (snd (snd 'anl)))
				(Lsyl (lpkRunTo ,(after 'xSetS) xSetS ,(tset `(0 a h . ,(the 'K 'hk)))) (iand ,(down (snd 'anr))
					(Lsyl (lpyDoesFrame smMsSet xSetS hk) (iand (iand
							(Lsyl lpyNamesTo (iand ,(down (fst (fst 'anl))) ,(tr (down (fst 'anr)) `(sylc xPairEq ,refl ,(sym 'anr)))))
							(mpbird (Lsyl lpcContC (iand anr ,refl)) ,(down (fst (snd 'anl)))))
						(iand ,(down (snd (fst 'anl))) ,refl)))))))))
		(theorem F lpyHasNone ((P M class) (d s g k f u h c set))
			#"lpm_names M d s g k f u h /\ lpm_cont P M u c -> lpfHas M d s u h c (yb_set (yb_set mz u1 g) u2 k) (Tb1 u1) mz (pr lm_kCall c)"
			`(!! opsUse l1 (La1i ,(tset 0)) (!! opsUse x1 (La1i ,(tset '((0 . 0) . c)))
				(mpbid (Lsyl lpfHasC (iand ,refl (iand ,refl (iand ,refl anr))))
					(Lsyl lpfWaitsFirst (iand (iand ,(fst (up 2)) ,(at 2 1))
						(mpbird (Lsyl lpeWaitsC (iand ,(at 2 1) (iand ,refl ,(at 2 2)))) (La1i lpwNone))))))))
		(theorem F lpyCaseIfFrame ((Q O P M Y class) (d s g k f u h c e a b i n l q m t set))
			#"(((lpm_names M d s g k f u h /\ lpm_cont P M u c) /\ lpuTo Q O Y (lm_ev e h c)) /\ (e = lm_if a b i /\ (lpg_expr P M a s g f (ms f) m /\ (lpg_block P n (lpg_rest (Tb1 u1)) (lpg_choose mz (Tb1 u1) l q) /\ (lpg_expr P M b s u1 u2 u4 l /\ lpg_expr P M i s u1 u2 u4 q))))) /\ lpt_let P t d f (ll_frame n (yb_set (yb_set mz u1 g) u2 k)) m -> lpkMeets Q O P M Y t"
			(let ((names (fst (fst (fst 'anl)))) (cont (snd (fst (fst 'anl)))) (runs (snd (fst 'anl)))
					(is (fst (snd 'anl))) (goes (fst (snd (snd 'anl)))) (block (fst (snd (snd (snd 'anl))))) (arms (snd (snd (snd (snd 'anl))))))
				(open 'anr
					(list '(v0)
						(open `(Lsyl lpyHasNone (iand ,(down names) ,(down cont)))
							(list '(e1)
								`(Lsyl (lpyFramed ,(tset '((1 b i . h) . c))) (iand
									(iand (iand ,(downs 2 names) ,(downs 2 goes)) (iand
										(Lsyl lpcIfIn (iand (iand (Lsyl lpcGoes (iand ,(downs 2 block) ,(snd 'anr))) (iand ,(fst (fst (snd 'anr))) ,(downs 2 arms))) ,(downs 2 cont)))
										(Lsyl lpuIf (iand (mpbid (Lsyl lpyEvC ,(downs 2 is)) ,(downs 2 runs)) ,refl))))
									(iand (Lsyl (lpyFrameOf (smSetSet (smSetSet ,(tset 0) ,(tset '(1 . g))) ,(tset '(2 . k)))) (iand ,(fst (fst (fst 'anr))) ,(fst (at 2 1))))
										,(snd (at 2 1)))))))))))
		(theorem F lpyCaseSeqFrame ((Q O P M Y class) (d s g k f u h c e a b n l m t set))
			#"(((lpm_names M d s g k f u h /\ lpm_cont P M u c) /\ lpuTo Q O Y (lm_ev e h c)) /\ (e = lm_seq a b /\ (lpg_expr P M a s g f (ms f) m /\ (lpg_block P n (lpg_rest (Tb1 u1)) l /\ lpg_expr P M b s u1 u2 (Tb1 u1) l)))) /\ lpt_let P t d f (ll_frame n (yb_set (yb_set mz u1 g) u2 k)) m -> lpkMeets Q O P M Y t"
			(let ((names (fst (fst (fst 'anl)))) (cont (snd (fst (fst 'anl)))) (runs (snd (fst 'anl)))
					(is (fst (snd 'anl))) (goes (fst (snd (snd 'anl)))) (block (fst (snd (snd (snd 'anl))))) (next (snd (snd (snd (snd 'anl))))))
				(open 'anr
					(list '(v0)
						(open `(Lsyl lpyHasNone (iand ,(down names) ,(down cont)))
							(list '(e1)
								`(Lsyl (lpyFramed ,(tset '((5 b . h) . c))) (iand
									(iand (iand ,(downs 2 names) ,(downs 2 goes)) (iand
										(Lsyl lpcSeqIn (iand (iand (Lsyl lpcGoes (iand ,(downs 2 block) ,(snd 'anr))) (iand ,(fst (fst (snd 'anr))) ,(downs 2 next))) ,(downs 2 cont)))
										(Lsyl lpuSeq (iand (mpbid (Lsyl lpyEvC ,(downs 2 is)) ,(downs 2 runs)) ,refl))))
									(iand (Lsyl (lpyFrameOf (smSetSet (smSetSet ,(tset 0) ,(tset '(1 . g))) ,(tset '(2 . k)))) (iand ,(fst (fst (fst 'anr))) ,(fst (at 2 1))))
										,(snd (at 2 1)))))))))))
		(theorem F lpyCaseArgFrame ((Q O P M Y class) (d s g k f u h c x l e a b i n p q r m t set))
			#"(((lpm_names M d s g k f u h /\ lpm_cont P M u c) /\ (lpm_waits M d l c x /\ lpuTo Q O Y (lm_ev e h x))) /\ (e = lm_arg a b /\ (lpg_expr P M a s g f (ms f) m /\ (lpg_saves g k l p q r /\ (lpg_block P n (lpg_rest q) i /\ lpg_spine P M b s u1 u2 q (pr r mz) i))))) /\ lpt_let P t d f (ll_frame n p) m -> lpkMeets Q O P M Y t"
			(let ((names (fst (fst (fst 'anl)))) (cont (snd (fst (fst 'anl)))) (waits (fst (snd (fst 'anl)))) (runs (snd (snd (fst 'anl))))
					(is (fst (snd 'anl))) (goes (fst (snd (snd 'anl)))) (saves (fst (snd (snd (snd 'anl)))))
					(block (fst (snd (snd (snd (snd 'anl)))))) (rest (snd (snd (snd (snd (snd 'anl)))))))
				(open 'anr
					(list '(v0)
						(open `(Lsyl lpfSaves (iand ,(down names) (iand ,(down waits) ,(down saves))))
							(list '(e1)
								`(Lsyl (lpyFramed ,(tset '((2 b . h) . x))) (iand
									(iand (iand ,(downs 2 names) ,(downs 2 goes)) (iand
										(Lsyl lpcArgIn (iand (iand (Lsyl lpcGoes (iand ,(downs 2 block) ,(snd 'anr)))
											(iand (iand ,(fst (fst (snd 'anr))) ,(snd (snd (snd 'anr)))) ,(downs 2 rest))) ,(downs 2 cont)))
										(Lsyl lpuArg (iand (mpbid (Lsyl lpyEvC ,(downs 2 is)) ,(downs 2 runs)) ,refl))))
									(iand (Lsyl (lpyFrameOf xSetS) (iand ,(fst (fst (fst 'anr))) ,(fst (at 2 1)))) ,(snd (at 2 1)))))))))))))
