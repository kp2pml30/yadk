# How many arguments parameters take, and which parameters bind the frame of the call alike: `lpg_takes`
(define-library (frontend lisp push counts)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset the)
		(only (frontend lisp source once) grows)
		(only (frontend lisp push ops) use-all)
		(only (frontend lisp push intro) close-0 close-1)
		(only (frontend lisp push over) over-classes)
		(prefix (only (frontend lisp push calls) F) frontend/lisp/push/calls:)
		(prefix (only (frontend lisp push vars) F) frontend/lisp/push/vars:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/counts"))
		(import-unit F frontend/lisp/push/calls:F)
		(import-unit F frontend/lisp/push/vars:F)
		(define set-of-1 (the '(yb_set g x v) '(smSetSet xSetS (xSetP xSetS xSetS))))

		# -- How arguments are bound
		(theorem F lwcEndStep ((g y i set)) #"mz = mz /\ y = lm_bind lm_qEnd lm_nil g g -> lnBind i y" (proof (by decide)))
		(theorem F lwcEndIn ((g set)) #"lm_binds lm_qEnd lm_nil g g" `(ax_mp mEqId ,(close-0 'lnBindAt 'lwcEndStep '(((0 . 0) 0 . 0) g . g))))
		(theorem F lwcEndAt ((h set) (A G class)) #"A = lm_nil /\ h = G -> lm_binds lm_qEnd A G h"
			`(mpbird (Lsyl lpiBindsC (iand ,refl (iand anl (iand ,(sym 'anr) ,refl)))) (La1i lwcEndIn)))
		(theorem F lwcRestStep ((x a g h y i set)) #"h = yb_set g x a /\ y = lm_bind (lm_qRest x) a g h -> lnBind i y" (proof (by decide)))
		(theorem F lwcRestIn ((x a g h set)) #"h = yb_set g x a -> lm_binds (lm_qRest x) a g h" (close-0 'lnBindAt 'lwcRestStep '(((1 . x) . a) g . h)))
		(theorem F lwcArgStep ((q x v b g h c z y i set))
			#"((((mz = mz /\ c = lm_bind q b (yb_set g x v) h) /\ z = lm_bind q b (yb_set g x v) h) /\ y = lm_bind (lm_qArg x q) (lm_pair v b) g h) /\ c es. i) /\ z es. i -> lnBind i y"
			(proof (by decide)))
		(theorem F lwcArgIn ((q x v b g h set)) #"lm_binds q b (yb_set g x v) h -> lm_binds (lm_qArg x q) (lm_pair v b) g h"
			(close-1 'lnBindAt 'lwcArgStep '(((2 x . q) 2 v . b) g . h) refl 'Lid))
		(theorem F lwcArgBy ((q x v b a g h set)) #"a = lm_pair v b /\ lm_binds q b (yb_set g x v) h -> lm_binds (lm_qArg x q) a g h"
			`(mpbird (Lsyl lpiBindsC (iand ,refl (iand anl (iand ,refl ,refl)))) (Lsyl lwcArgIn anr)))
		(define F (fold (over-classes '()) F
			(list (list 'lwcArgBy '(q x v b a g h) #"a = lm_pair v b /\ lm_binds q b (yb_set g x v) h -> lm_binds (lm_qArg x q) a g h"))))

		# -- The count of what is taken has a number
		(theorem F lwcMore ((r s y set) (bound z set)) #"A. z (z es. r -> z ec. s) /\ lqaTakeStep r y -> lqaTakeStep s y" (proof (by decide (sets lqaSumSet))))
		(theorem F lwcMono () #"sx_mono ll_takesRule" (grows 'lqaTakeAt 'lwcMore))
		(def F local lwcNat ((T class) (dummy a r n c set)) wff #"A. a A. r A. n A. c (T = pr a (pr (ll_count r n) c) -> pNat n)")
		(def F local lwcNatAt ((T A R N C class)) wff #"T = pr A (pr (ll_count R N) C) -> pNat N")
		(theorem F lwcNatAtC ((T A R N C B S M D class)) #"A = B /\ (R = S /\ (N = M /\ C = D)) -> (lwcNatAt T A R N C <-> lwcNatAt T B S M D)" (proof (by congr)))
		(theorem F lwcNatC ((T S class)) #"T = S -> (lwcNat T <-> lwcNat S)" (proof (by congr)))
		(def F local lwcNats ((dummy t set)) class #"{t | lwcNat t}")
		(theorem F lwcNatOf ((T class)) #"T e. lwcNats -> lwcNat T" '(!! sx_abE t v lwcNatC))
		(theorem F lwcNatIn ((y set)) #"lwcNat y -> y ec. lwcNats" '(bi2i (ax_mp mEqId (!! indBeta t lwcNatC))))
		(theorem F lwcNatSet ((T class) (a r n c set)) #"lwcNat T -> lwcNatAt T a r n c" (use-all '(a1 r1 n1 c1) '(a r n c) 'lwcNatAtC))
		(theorem F lwcNatOne ((a r n c set)) #"pr a (pr (ll_count r n) c) e. lwcNats -> pNat n" `(Lmpd ,refl (Lsyl lwcNatSet lwcNatOf)))
		(theorem F lwcNatStep ((i y a r n c set) (bound z set))
			#"(A. z (z es. i -> z ec. lwcNats) /\ lqaTakeStep i y) /\ y = pr a (pr (ll_count r n) c) -> pNat n"
			(proof (by decide (through lwcNatOne) (sets lqaSumSet))))
		(theorem F lwcNatAll ((X class)) #"sx_ind ll_takesRule X -> X e. lwcNats"
			`(!! sx_indInd2 i y z (exp (Lsyl lwcNatIn (!! iald a (!! iald r (!! iald n (!! iald c (exp
				(Lsyl (!! lwcNatStep z) (iand (iand ,(fst 'anl) (Lsyl (bi1i lqaTakeAt) ,(snd 'anl))) anr)))))))))))
		(theorem F lwcTakesNat ((a r n c set)) #"pr a (pr (ll_count r n) c) e. sxuOf ll_takesRule -> pNat n" '(Lsyl lwcNatOne (Lsyl lwcNatAll sxuOfAt)))

		# -- Which rule takes the arguments A
		(def F local lwcTaken ((A N C class) (dummy v e r j d set)) wff
			(str #"(A = lm_nil /\ (N = ll_count mz mz /\ C = lm_nil)) \/ (N = ll_count u1 mz /\ C = lm_one A) \/ "
				#"E. v E. e E. r E. j E. d ((ll_takes e (ll_count r j) d /\ pNat j) /\ (A = lm_pair v e /\ (N = ll_count r (pAdd j u1) /\ C = lm_pair v d)))"))
		(theorem F lwcTakenStep ((i y a n c set) (bound z set))
			#"(A. z (z es. i -> z ec. sxuOf ll_takesRule) /\ lqaTakeStep i y) /\ y = pr a (pr n c) -> lwcTaken a n c"
			(proof (by decide (through lwcTakesNat) (sets lqaSumSet))))
		(theorem F lwcTakenOf ((a n c set)) #"ll_takes a n c -> lwcTaken a n c"
			'(!! sxuInv y i z1 lwcMono (Lsyl (!! lwcTakenStep z1) (anim1 (anim2 (bi1i lqaTakeAt))))))
		(define F (fold (over-classes '()) F
			(list
				(list 'lqaTakesNone '(a n) #"a = lm_nil /\ n = ll_count mz mz -> ll_takes a n a")
				(list 'lqaTakesAll '(a n c) #"n = ll_count u1 mz /\ c = lm_one a -> ll_takes a n c")
				(list 'lqaTakesMore '(b n d v a m r j c)
					#"(b = lm_pair v a /\ ((m = ll_count r j /\ n = ll_count r (pAdd j u1)) /\ d = lm_pair v c)) /\ ll_takes a m c -> ll_takes b n d")
				(list 'lwcTakenOf '(a n c) #"ll_takes a n c -> lwcTaken a n c"))))

		# -- No parameters, 1 for all arguments, and 1 parameter more
		(define none-set (tset '(0 . 0)))
		(define rest-set (tset '(1 . 0)))
		(define more-set '(xSetP xSetS smMsSet))
		# the parts of 2 counts that P says are equal, with numbers of the sets A and B
		(define (counts a b p) `(xInjD xSetS ,a xSetS ,b ,p))
		(define (never ne p) `(sylc absurd ,ne ,p))
		(theorem F lwcCanEnd ((a g set)) #"lqcCan lm_qEnd (ll_count mz mz) a g"
			`(!! eex h1 (!! xPut c1 xSetS (mpbird (Lsyl lptTakesC (iand ,refl (iand ,refl anr)))
				(Lsyl (lqaTakesNoneAt xSetS ,none-set) (iand ,(fst '(Lsyl lwxEndOf anl)) ,refl))))))
		(theorem F lwcSameEnd ((a c g set)) #"lqcSame lm_qEnd (ll_count mz mz) lm_qEnd a c g"
			(let ((is (λ (k) `(xInjD ,(num-set 0) ,(num-set 0) ,k ,(fst (snd 'anr))))))
				(open `(Lsyl (lwcTakenOfAt xSetS ,none-set xSetS) Lid)
					(list '() `(!! xPut h1 xSetS (iand (Lsyl lwcEndAt (iand ,(down (fst 'anr)) anr)) (Lsyl lwcEndAt (iand ,(down (snd (snd 'anr))) anr)))))
					(list '() (never `(La1i ,(ne 0 1)) (fst `(xInjD ,(num-set 0) ,(num-set 0) ,(num-set 1) ,(num-set 0) ,(fst 'anr)))))
					(list '(v1 e1 r1 j1 d1)
						(never `(Lsyl lwxNoNum ,(snd (fst 'anr))) (snd `(xInjD ,(num-set 0) ,(num-set 0) xSetS lqaAddSet ,(fst (snd (snd 'anr))))))))))
		(theorem F lwcTakesEnd () #"lpg_takes lm_qEnd (ll_count mz mz) lm_qEnd"
			(with-dummies (h1) '(iani (!! ax_gen a1 (!! ax_gen g1 lwcCanEnd)) (!! ax_gen a1 (!! ax_gen c1 (!! ax_gen g1 lwcSameEnd))))))

		(theorem F lwcCanRest ((x a g set)) #"lqcCan (lm_qRest x) (ll_count u1 mz) a g"
			(with-dummies (h1) `(La1i (ax_mp tru (!! xPut c1 ,(tset '(2 a 0 . 0)) (Lsyl (lqaTakesAllAt xSetS ,rest-set xSetS) (iand ,refl anr)))))))
		(theorem F lwcSameRest ((x a c g set)) #"lqcSame (lm_qRest x) (ll_count u1 mz) (lm_qArg x lm_qEnd) a c g"
			(let ((zero (λ (p) `(xInjD ,(num-set 1) ,(num-set 0) ,(num-set 0) ,(num-set 0) ,p))))
				(open `(Lsyl (lwcTakenOfAt xSetS ,rest-set xSetS) Lid)
					(list '() (never `(La1i ,(ne 1 0)) (fst (zero (fst (snd 'anr))))))
					(list '()
						`(!! xPut h1 (smSetSet xSetS (xSetP xSetS xSetS)) (iand (Lsyl lwcRestIn anr)
							(Lsyl (lwcArgByAt ,none-set xSetS xSetS ,none-set xSetS xSetS xSetS) (iand ,(down (snd 'anr)) (Lsyl lwcEndAt (iand ,refl anr)))))))
					(list '(v1 e1 r1 j1 d1)
						(never `(Lsyl lwxNoNum ,(snd (fst 'anr))) (snd `(xInjD ,(num-set 1) ,(num-set 0) xSetS lqaAddSet ,(fst (snd (snd 'anr))))))))))
		(theorem F lwcTakesRest ((x set)) #"lpg_takes (lm_qRest x) (ll_count u1 mz) (lm_qArg x lm_qEnd)"
			(with-dummies (h1) '(iani (!! ax_gen a1 (!! ax_gen g1 lwcCanRest)) (!! ax_gen a1 (!! ax_gen c1 (!! ax_gen g1 lwcSameRest))))))

		(theorem F lwcCansPast ((Q N class) (a g x v set)) #"lqcCans Q N -> lqcCan Q N a (yb_set g x v)" (use-all '(a1 g1) `(a ,set-of-1) 'lqcCanC))
		(theorem F lwcSamesPast ((Q N T class) (a c g x v set)) #"lqcSames Q N T -> lqcSame Q N T a c (yb_set g x v)" (use-all '(a1 c1 g1) `(a c ,set-of-1) 'lqcSameC))
		(theorem F lwcCanPast ((Q N T class) (a g x v set)) #"lpg_takes Q N T -> lqcCan Q N a (yb_set g x v)" '(Lsyl lwcCansPast lqcCansOf))
		(theorem F lwcSamePast ((Q N T class) (a c g x v set)) #"lpg_takes Q N T -> lqcSame Q N T a c (yb_set g x v)" '(Lsyl lwcSamesPast lqcSamesOf))
		(def F local lwcRest ((Q R N T class)) wff #"pNat N /\ lpg_takes Q (ll_count R N) T")
		(theorem F lwcCanMore ((q x t r n a g set)) #"lwcRest q r n t -> lqcCan (lm_qArg x q) (ll_count r (ms n)) a g"
			`(Lcom12 ,(el-ex '(h1) (leaf
				(open '(Lsyl lwxFirstOf anr) (list '(v1 b1)
					(open `(Lmpd ,(ex '(h1) (snd 'anr)) (Lsyl lwcCanPast ,(snd (up 2)))) (list '(d1)
						`(!! xPut c1 ,(tset '(2 v1 . d1)) (Lsyl (lqaTakesMoreAt xSetS ,more-set xSetS xSetS xSetS ,(tset '(r . n)) xSetS xSetS xSetS) (iand
							(iand ,(fst (at 3 1)) (iand (iand ,refl (sylc xPairEq ,refl (Lsyl lwxNextNum ,(fst (up 4))))) anr))
							,(at 2 1))))))))))))
		(theorem F lwcSameMore ((q x t r n a c g set)) #"lwcRest q r n t -> lqcSame (lm_qArg x q) (ll_count r (ms n)) (lm_qArg x t) a c g"
			(let ((no (λ (set p) (never `(Lsyl pPeano1 ,(fst (up 2))) (snd `(xInjD xSetS smMsSet ,set ,(num-set 0) ,p))))))
				`(exp ,(open `(Lsyl (lwcTakenOfAt xSetS ,more-set xSetS) anr)
					(list '() (no (num-set 0) (fst (snd 'anr))))
					(list '() (no (num-set 1) (fst 'anr)))
					(list '(v1 e1 r1 j1 d1)
						(let ((is `(xInjD xSetS smMsSet xSetS lqaAddSet ,(fst (snd (snd 'anr))))))
							(open
								`(Lmpd
									(mpbid (Lsyl lptTakesC (iand ,refl (iand
											(sylc xPairEq ,(sym (fst is)) (Lsyl lwxSameNum (iand (iand ,(fst (up 2)) ,(snd (fst 'anr))) ,(snd is))))
											,refl)))
										,(fst (fst 'anr)))
									(Lsyl lwcSamePast ,(snd (up 2))))
								(list '(h1) (ex '(h1)
									`(iand
										(Lsyl lwcArgBy (iand ,(fst (snd (at 2 1))) ,(fst 'anr)))
										(Lsyl lwcArgBy (iand ,(snd (snd (snd (at 2 1)))) ,(snd 'anr)))))))))))))
		(theorem F lwcTakesArg ((q x t r n set)) #"lwcRest q r n t -> lpg_takes (lm_qArg x q) (ll_count r (ms n)) (lm_qArg x t)"
			(with-dummies (h1) '(iand (!! iald a1 (!! iald g1 lwcCanMore)) (!! iald a1 (!! iald c1 (!! iald g1 lwcSameMore))))))
		(define F (fold (over-classes '()) F
			(list
				(list 'lwcTakesRest '(x) #"lpg_takes (lm_qRest x) (ll_count u1 mz) (lm_qArg x lm_qEnd)")
				(list 'lwcTakesArg '(q x t r n) #"lwcRest q r n t -> lpg_takes (lm_qArg x q) (ll_count r (ms n)) (lm_qArg x t)"))))))
