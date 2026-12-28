# A good body always has a next step, so that no program that the pushing makes is undefined
(define-library (frontend lisp push progress)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset the)
		(only (frontend lisp push runs) given)
		(prefix (only (frontend lisp push match) F) frontend/lisp/push/match:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/progress"))
		(import-unit F frontend/lisp/push/match:F)
		(theorem F lqwGoC ((Q O P S E T D U class)) #"E = D /\ T = U -> (ll_go Q O P S E T <-> ll_go Q O P S D U)" (proof (by congr)))
		(theorem F lqwPut ((Q O P S class) (e t set)) #"ll_go Q O P S e t -> ll_goes Q O P S"
			`(!! xPut e1 xSetS (!! xPut t1 xSetS (mpbird (Lsyl lqwGoC (iand ,(at 2 1) ,(at 2 2))) ,(up 2)))))
		(define after (λ (d) `(smSetSet ,d (xSetP xSetS xSetS))))
		(define (running d j) `(xSetP ,(tset 0) (xSetP ,d ,j)))
		(define (runs x-is is) (tr x-is `(sylc xPairEq ,refl (sylc xPairEq ,refl ,is))))
		(theorem F lqwLet ((Q O P W J class) (x d f set) (ho #"xSet W") (hj #"xSet J")) #"x = ll_run d (yb_let f W J) /\ lpoCanDo P d W -> ll_goes Q O P x"
			(open 'anr
				(list '(v0)
					`(!! opsUse o1 (La1i ho) (!! opsUse j1 (La1i hj) (!! opsUse e1 (La1i ,(tset 0)) (!! opsUse t1 (La1i ,(running (after 'xSetS) 'xSetS))
						(Lsyl lqwPut (Lsyl lptLetIn (iand
							(iand ,(runs (fst (up 5)) `(sylc xPairEq ,refl (sylc xPairEq ,refl (sylc xPairEq ,(sym (at 4 1)) ,(sym (at 4 2)))))) ,(at 4 3))
							(iand (mpbird (Lsyl lptOpC (iand ,refl (iand ,refl (iand ,(at 4 1) ,refl)))) ,(at 5 1)) ,(at 4 4))))))))))))

		# -- What each op needs
		(theorem F lqwOp ((P M class) (d s g k f u h e o set)) #"lpg_lambdas P M /\ (lpg_op M s e g o /\ lpm_names M d s g k f u h) -> lpoCanDo P d o"
			(open `(Lsyl lpyNamesEnv ,(snd 'anr))
				(list '(a1) `(Lsyl lpoCan (iand (iand ,(fst (up 1)) (iand ,(fst (snd (up 1))) ,(snd 'anr))) ,(fst 'anr))))))
		(theorem F lqwRec ((P M class) (d s g k f u h r t set)) #"lpg_lambdas P M /\ (lpg_group M s r t /\ lpm_names M d s g k f u h) -> lpoCanDo P d (ll_rec r g)"
			(open `(Lsyl lpyNamesEnv ,(snd 'anr))
				(list '(a1)
					`(!! opsUse o1 (La1i ,(tset '(15 3 r . g))) (mpbid (Lsyl lpoCanDoC (iand ,refl anr)) (!! xPut z ,(tset '((4 . 0) 2 (1 . r) . a1))
						(Lsyl lpoRecIn (iand (iand ,(at 2 1) anr) (iand ,(fst (at 3 1)) (Lsyl lpoGroupEnters (iand ,(fst (up 3)) ,(fst (snd (up 3))))))))))))))
		(def F local lqwFrameIs ((P D F V B A K class)) wff
			#"F = ll_frame B A /\ (((yb_argsOk D A /\ lpm_new A mz) /\ ll_enters P B (ll_resume (yb_args D A) mz) K) /\ V = pr ll_cont (pr B (yb_args D A)))")
		(theorem F lqwFrameC ((P D F V B A K C E L class)) #"B = C /\ (A = E /\ K = L) -> (lqwFrameIs P D F V B A K <-> lqwFrameIs P D F V C E L)" (proof (by congr)))
		(theorem F lqwResumeC ((D E V class)) #"D = E -> ll_resume D V = ll_resume E V" (proof (by congr)))
		(theorem F lqwFrameOp ((P class) (d f z n a k set)) #"lqwFrameIs P d f z n a k -> ll_op P d f z"
			(with-dummies (d1 d2 d3 d4 d5 d6 d7 d8 d9)
				`(orld (orrd ,(foldr (λ (x p) `(!! xPut ,x xSetS ,p)) `(mpbird (Lsyl lqwFrameC ,(given 3 1)) ,(up 3)) '(b1 a1 k1))))))
		(theorem F lqwFrameIn ((P class) (d f z n a k e set))
			#"(f = ll_frame n a /\ z = pr ll_cont (pr n e)) /\ (lpfKept d a e /\ ll_enters P n (ll_resume e mz) k) -> ll_op P d f z"
			(lets ((kept (fst 'anr)) (args (fst (fst kept))))
				`(Lsyl lqwFrameOp (iand ,(fst 'anl) (iand
					(iand (iand ,(snd (fst kept)) ,(snd kept)) (mpbird (Lsyl lptEntersC (iand ,refl (iand ,refl (iand (Lsyl lqwResumeC ,args) ,refl)))) ,(snd 'anr)))
					,(tr (snd 'anl) `(sylc xPairEq ,refl (sylc xPairEq ,refl ,(sym args)))))))))
		# the block behind a frame, which takes any value
		(theorem F lqwValueC ((D V W class)) #"V = W -> ll_resume D V = ll_resume D W" (proof (by congr)))
		(theorem F lqwEnters ((P F J class) (b d v set)) #"lpm_goesOn P b d F J -> ll_enters P b (ll_resume d v) J"
			(let ((block (fst 'lpaGoesIn)))
				`(iand ,(fst block) (sylc xElL (sylc xPairEq ,refl (sylc xPairEq ,(sym (fst 'lpaGoesTypes)) ,refl)) ,(snd block)))))
		(theorem F lqwEntersNone ((P F class) (b d j set)) #"lpm_goesOn P b d F j -> ll_enters P b (ll_resume d mz) j"
			`(!! opsUse v1 (La1i ,(tset 0)) (mpbid (Lsyl lptEntersC (iand ,refl (iand ,refl (iand (Lsyl lqwValueC anr) ,refl)))) (Lsyl lqwEnters anl))))
		(theorem F lqwKeptC ((D A B E class)) #"A = B -> (lpfKept D A E <-> lpfKept D B E)" (proof (by congr)))
		(theorem F lqwFrameCan ((P M J S U H K C N R A class) (d n e set) (ha #"xSet A") (hj #"xSet J"))
			#"lpg_block P n (lpg_rest N) J /\ (lpfKept d A e /\ lpfHolds M S U H K C e N R) -> lpoCanDo P d (ll_frame n A)"
			`(!! opsUse a1 (La1i ha) (!! opsUse o1 (La1i ,(tset '(15 4 n . a1))) (!! opsUse j1 (La1i hj)
				(mpbid (Lsyl lpoCanDoC (iand ,refl ,(tr (at 3 2) `(Lsyl lpyFrameC ,(at 3 1))))) (!! xPut z ,(tset '((5 . 0) n . e))
					(Lsyl lqwFrameIn (iand (iand ,(at 4 2) anr) (iand
						(mpbird (Lsyl lqwKeptC ,(at 4 1)) ,(fst (snd (up 4))))
						(Lsyl lqwEntersNone (Lsyl lpcGoes (iand
							(mpbird (Lsyl lpqBlockC (iand ,refl (iand ,refl ,(at 4 3)))) ,(fst (up 4))) ,(snd (snd (up 4)))))))))))))))

		# -- The end of a spine
		(def F local lqwLast ((D E N class) (dummy v a set)) wff #"E. v E. a (yb_at D E ll_value v /\ ll_list D N a)")
		(theorem F lqwLastsC ((D E N I J class)) #"E = I /\ N = J -> (lqwLast D E N <-> lqwLast D I J)" (proof (by congr)))
		(theorem F lqwLastC ((D E N A V W B class)) #"V = W /\ A = B -> (yb_at D E ll_value V /\ ll_list D N A <-> yb_at D E ll_value W /\ ll_list D N B)" (proof (by congr)))
		(theorem F lqwLastPut ((D class) (e n v a set)) #"yb_at D e ll_value v /\ pr n a e. sxuOf (ll_listRule D) -> lqwLast D e n"
			`(!! xPut v1 xSetS (!! xPut a1 xSetS (mpbird (Lsyl lqwLastC (iand ,(at 2 1) ,(at 2 2))) (Lsyl (anim2 sxuOfAt) ,(up 2))))))
		(theorem F lqwLastStep ((D class) (e n a i z set) (bound u set))
			#"(A. u (u es. i -> u ec. sxuOf (ll_listRule D)) /\ lplStep D i z) /\ z = pr (pr e n) a -> lqwLast D e n"
			(proof (by decide yb_at lqwLast (through lqwLastPut) (same lptAtC lqwLastsC))))
		(theorem F lqwLastOf ((D class) (e n a set)) #"ll_list D (pr e n) a -> lqwLast D e n"
			'(!! sxuInv z i u lplMono (Lsyl (!! lqwLastStep u) (anim1 (anim2 (bi1i lplAt))))))
		(theorem F lqwApply ((Q O P class) (x d i r k u v a set))
			#"x = ll_run d (ll_apply i r k) /\ (yb_at d k ll_cont u /\ (yb_at d i ll_value v /\ ll_list d r a)) -> ll_goes Q O P x"
			`(!! opsUse e1 (La1i ,(tset 0)) (!! opsUse t1 (La1i ,(tset '(2 v a . u)))
				(Lsyl lqwPut (Lsyl lptApplyIn (iand (iand ,(fst (up 2)) ,(at 2 1)) (iand ,(snd (up 2)) anr)))))))
		(define state " /\\ x = ll_run d j -> ll_goes Q O P x")
		(theorem F lqwEnd ((Q O P M class)(d s g k f u h c w l i r x j set))
			(str "((lpm_names M d s g k f u h /\\ lpm_waits M d l c w) /\\ (j = ll_apply i r k /\\ lpg_order l mz (pr i r)))" state)
			`(!! opsUse r1 (La1i (xSetP xSetS xSetS)) (!! opsUse y1 (La1i ,(tset '(0 (6 . 0) h . w)))
				,(open `(Lsyl (! lpyEnds Q O _ _ _ h _ _ _ _) (iand (iand ,(snd (fst (fst (up 2)))) (Lsyl (!! lpxAll s1 xSetS) anr))
						(mpbird (Lsyl lpqOrderC (iand ,refl (iand ,refl ,(at 2 1)))) ,(snd (snd (fst (up 2)))))))
					(list '(a1 b1)
						(open `(Lsyl lqwLastOf (mpbid (Lsyl lptListC (iand ,refl (iand ,(at 3 1) ,refl))) ,(fst 'anr)))
							(list '(v2 a2)
								`(Lsyl lqwApply (iand ,(runs (snd (up 4)) (fst (snd (fst (up 4)))))
									(iand (Lsyl lpyNamesAt ,(fst (fst (fst (up 4))))) anr))))))))))

		# -- Any good body
		(define next '(the (ms f) smMsSet))
		(define group (tset '(15 3 r1 . g)))
		(define frame `(λ (n a) `(xSetP ,(tset 15) (xSetP ,(tset 4) (xSetP ,n ,a)))))
		(theorem F lqwSpine ((Q O P M class) (d s g k f u h c w l e x j set))
			(str "(lpg_lambdas P M /\\ ((lpm_names M d s g k f u h /\\ lpm_waits M d l c w) /\\ lpg_spine P M e s g k f l j))" state)
			(let* ((is (snd (fst 'anr))) (held (snd 'anr)) (lambdas `,(down (fst 'anl))) (names (down (fst (fst (snd 'anl))))))
				(open '(Lsyl lpqSpine (Lsyl anr (Lsyl anr anl)))
					(list '(h1 r1)
						`(Lsyl lqwEnd (iand (iand ,(down (fst (snd 'anl))) (iand ,is ,held)) ,(down 'anr))))
					(list '(a1 b1 o1 m1)
						`(Lsyl (lqwLet xSetS xSetS) (iand ,(runs (down 'anr) is) (Lsyl lqwOp (iand ,lambdas (iand ,(fst held) ,names))))))
					(list '(a3 b3 h3 m3 n3 p3 q3 r3)
						(open `(Lsyl lpfSaves (iand ,names (iand ,(down (snd (fst (snd 'anl)))) ,(fst (snd held)))))
							(list '(e1)
								`(Lsyl (lqwLet ,(tset '(15 4 n3 . p3)) xSetS) (iand ,(runs (downs 2 'anr) (snd (fst (at 2 1))))
									(Lsyl (lqwFrameCan xSetS xSetS) (iand ,(fst (snd (snd (snd (at 2 1))))) anr))))))))))
		(theorem F lqwExpr ((Q O P M class) (d s g k f u h c e x j set))
			(str "(lpg_lambdas P M /\\ ((lpm_names M d s g k f u h /\\ lpm_cont P M u c) /\\ lpg_expr P M e s g k f j))" state)
			(let* ((is (snd (fst 'anr))) (held (snd 'anr)) (lambdas (down (fst 'anl))) (names (down (fst (fst (snd 'anl)))))
					(saved `(smSetSet (smSetSet ,(tset 0) ,(tset '(1 . g))) ,(tset '(2 . k))))
					# the op of a form with nothing but g and k to save, and the body of the block behind it
					(frame-then (λ (is rest block body)
						(open `(Lsyl lpyHasNone (iand ,names ,(down (snd (fst (snd 'anl))))))
							(list '(e1)
								`(Lsyl (lqwLet (xSetP ,(tset 15) (xSetP ,(tset 4) (xSetP xSetS ,saved))) ,rest) (iand ,(runs (downs 2 'anr) (down is))
									(Lsyl (lqwFrameCan ,saved ,body) (iand ,(down block) anr))))))))
					(framed (λ (block body) (frame-then is 'xSetS block body))))
				(open '(Lsyl lpqExpr (Lsyl anr (Lsyl anr anl)))
					(list '(o1)
						`(Lsyl (lqwLet xSetS ,(tset '(13 k . f))) (iand ,(runs (down 'anr) (fst 'anr)) (Lsyl lqwOp (iand ,lambdas (iand ,(snd 'anr) ,names))))))
					(list '(a1)
						`(!! opsUse l1 (La1i ,(tset 0)) (!! opsUse w1 (La1i ,(tset '((0 . 0) . c)))
							(Lsyl lqwSpine (iand (iand ,(fst (fst (up 3))) (iand
								(iand ,(fst (fst (snd (fst (up 3))))) (mpbird (Lsyl lpeWaitsC (iand ,(at 2 1) (iand ,refl ,(at 2 2)))) (La1i (! lpwNone _ _ c))))
								(mpbird (Lsyl lpcSpineC (iand ,refl (iand ,refl (iand ,refl (iand ,refl (iand ,refl (iand ,(at 2 1) ,refl))))))) ,(snd (at 3 1)))))
								,(snd (up 3)))))))
					(list '(a2 b2 c2 o2 l2 h2)
						`(Lsyl (lqwLet xSetS ,(tset `(5 ,next (15 5 . f) 7 ,next h2 . l2))) (iand ,(runs (down 'anr) is) (Lsyl lqwOp (iand ,lambdas (iand ,(fst held) ,names))))))
					(list '(a3 b3 c3 n3 l3 h3 m3) (framed (fst (snd held)) (tset '(5 3 (15 5 . 0) 7 3 h3 . l3))))
					(list '(a5 b5 o5 l5)
						`(Lsyl (lqwLet xSetS xSetS) (iand ,(runs (down 'anr) is) (Lsyl lqwOp (iand ,lambdas (iand ,(fst held) ,names))))))
					(list '(a6 b6 n3 l6 m6) (framed (fst (snd held)) 'xSetS))
					(list '(r1 t1 a4 l4)
						`(Lsyl (lqwLet ,group xSetS) (iand ,(runs (down 'anr) is) (Lsyl lqwRec (iand ,lambdas (iand ,(fst held) ,names))))))
					(list '(n7 a7 b7 o7 l7)
						`(Lsyl (lqwLet xSetS ,(tset `(5 ,next (15 6 g . f) . l7))) (iand ,(runs (down 'anr) is) (Lsyl lqwOp (iand ,lambdas (iand ,(fst held) ,names))))))
					(list '(x8 a8 b8 n8 l8 m8) (framed (fst (snd held)) (tset '(5 3 (15 6 1 . 0) . l8))))
					(list '(n9 l9) (frame-then (fst 'anr) (tset `(5 ,next (15 0 0 . 0) 13 f . ,next)) (fst held) 'xSetS)))))

		# -- The states between the ops
		(theorem F lqwRun ((Q O P M class) (x y set)) #"lpg_lambdas P M /\ lpjRun P M x y -> ll_goes Q O P x"
			(open 'anr
				(list '(d0 j0)
					(open '(Lsyl lqtDoes (Lsyl anr anr))
						(list '(e1 s1 g1 k1 f1 u0 h1 c1)
							`(Lsyl lqwExpr (iand (iand ,(fst (up 2)) (iand ,(fst 'anr) ,(fst (snd 'anr)))) ,(fst (at 2 1)))))
						(list '(e1 s1 g1 k1 f1 u0 h1 c1 l1 w1)
							`(Lsyl lqwSpine (iand (iand ,(fst (up 2)) (iand (iand ,(fst (fst 'anr)) ,(fst (fst (snd 'anr)))) ,(snd (fst (snd 'anr))))) ,(fst (at 2 1)))))))))
		(theorem F lqwReturn ((Q O P M class) (x y set)) #"lpjReturn P M x y -> ll_goes Q O P x"
			(with-dummies (b1)
				(open 'Lid
					(list '(d0 k0 f0 a0 v0 w0 c0)
						(let ((sole (λ (side) `(Lsyl lpoIsAt ,(side (fst (snd (at 3 1))))))))
							`(!! opsUse e1 (La1i ,(tset 0)) (!! opsUse t1 (La1i ,(tset '(1 (2 v0 0 . 0) . a0)))
								(Lsyl lqwPut (Lsyl lptReturnIn (iand (iand ,(fst (at 3 1)) ,(at 3 2)) (iand (iand ,(sole fst) ,(sole snd)) anr)))))))))))
		(theorem F lqwBefore ((Q O P M class) (x y set)) #"lpjBefore P M x y -> ll_goes Q O P x"
			(with-dummies (b1)
				(open 'Lid (list '(d0 f0 o0 j0) `(Lsyl (lqwLet xSetS xSetS) (iand ,(fst 'anr) ,(fst (snd 'anr))))))))
		(theorem F lqwLost ((Q O P M class) (x y set)) #"lpjLost P M x y -> ll_goes Q O P x"
			(with-dummies (b1)
				(open 'Lid
					(list '(d0 j0)
						(open (snd 'anr)
							(list '(k0 f0 u0 v0)
								(let ((held (fst (snd (at 3 1)))))
									`(!! opsUse e1 (La1i ,(tset 0)) (!! opsUse t1 (La1i ,(tset '(1 (2 v0 0 . 0) . u0)))
										(Lsyl lqwPut (Lsyl lptReturnIn (iand
											(iand ,(tr (fst (at 4 1)) `(sylc xPairEq ,refl (sylc xPairEq ,refl ,(fst (at 3 1))))) ,(at 3 2))
											(iand (iand (Lsyl lpoIsAt ,(fst held)) ,(snd held)) anr)))))))))))))
		(theorem F lqwTest ((P class) (d n v set)) #"yb_at d n ll_value v -> lpoCanDo P d (ll_isFalse n)"
			`(!! opsUse o1 (La1i ,(tset '(15 5 . n))) (mpbid (Lsyl lpoCanDoC (iand ,refl anr))
				,(cases* '(La1i em)
					`(!! xPut z ,(tset '((0 . 1) . 1)) (Lsyl lpoFalseIn (iand (iand ,(at 3 1) anr) (iand ,(fst (up 2)) ,(at 3 2)))))
					`(!! xPut z ,(tset '((0 . 1) . 0)) (Lsyl lpoTrueIn (iand (iand ,(at 3 1) anr) (iand ,(fst (up 2)) ,(at 3 2)))))))))
		(theorem F lqwChoose ((Q O P M class) (x y set)) #"lpjChoose P M x y -> ll_goes Q O P x"
			(with-dummies (b1 w1)
				(open 'Lid
					(list '(d0 z0 f0 j0 k0 v0)
						`(Lsyl (lqwLet ,(tset '(15 5 . z0)) ,(tset '(7 f0 k0 . j0))) (iand ,(fst 'anr) (Lsyl lqwTest (Lsyl lpoIsAt ,(fst (snd 'anr))))))))))
		(theorem F lqwBranch ((Q O P M class) (x y set)) #"lpjBranch P M x y -> ll_goes Q O P x"
			(let ((arm (λ (to side)
							`(!! opsUse e1 (La1i ,(tset 0)) (!! opsUse t1 (La1i ,(tset `(0 d0 . ,to)))
								(Lsyl lqwPut (Lsyl lptBranchIn (iand (iand ,(fst (up 3)) ,(at 2 1))
									(,side (iand (mpbid (Lsyl lptAtC (iand ,refl (iand ,refl (iand ,refl ,(fst (at 3 1)))))) (Lsyl lpoIsAt ,(fst (snd (up 3))))) anr))))))))))
				(with-dummies (b1)
					(open 'Lid
						(list '(d0 z0 j0 k0 v0)
							`(Lsyl ,(cases* (snd (snd 'Lid)) (arm 'k0 'orld) (arm 'j0 'orrd)) anr))))))))
