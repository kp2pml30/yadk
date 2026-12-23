(define-library (example link run)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(model yair link tac)
		(only (model yair link step) V vars inj iands state-eq)
		(prefix (only (model yair link link) F) model/yair/link/link:)
		(prefix (only (frontend sx baseline proof words) F) frontend/sx/baseline/proof/words:)
		(prefix (only (frontend sx baseline proof exec) F) frontend/sx/baseline/proof/exec:)
		(prefix (only (frontend sx baseline proof fresh) F) frontend/sx/baseline/proof/fresh:))
	(export F)
	(begin
		(define F (unit "example/link/run"))
		(import-unit F model/yair/link/link:F)
		(import-unit F frontend/sx/baseline/proof/words:F)
		(import-unit F frontend/sx/baseline/proof/exec:F)
		(import-unit F frontend/sx/baseline/proof/fresh:F)
		(define Z '(xSetN pZeroNat))
		(define ES (vars 2))
		(def F lk_one ((dummy x set)) class #"{x | x = mz}")
		(def F lk_at ((T K Z V L class) (dummy w s x set)) class #"{w | E. s E. x (w = pr s mz /\ (x = pr s L /\ yl_until T K Z V x))}")
		(define (Lsyl* a b) (list 'Lsyl a b))
		(define (set-eq p) `(Lsyl (bi1i mSetEq) ,p))
		(define (until-at eq p) `(mpbird (Lsyl congr_yl_until ,(iands same same same same eq)) ,p))

		(define one-at '(!! mBeta x1 (Lsyl Teqeq1 (bi2i mSetEq))))
		(theorem F lkReach ((b h set)) #"skr_reach lk_one mz b h -> h = mz"
			(named (wits `((o ,Z)) (el 'anl (el-ex '(s x y) (leaf
				(let ((parts (λ (d) (at d 2))))
					(el '(Lsyl (!! ylHead t) (Lsyl anr anr)) (el-or
						(leaf (snd (inj V V V Z (tr2 (snd (snd (fst (parts 3)))) `(mEqTrd anr ,(fst (snd (fst (parts 3)))))))))
						(el-ex '(t) (leaf
							`(Lmpd (Lsyl (!! ylRunE e1 t1 k1)
									(iand
										(iand (Lsyl (ax_mp skrUbNe con2) (Lsyl (bi1i ,one-at) ,(fst (fst (parts 3)))))
											(mEqTrd ,(fst (snd (fst (parts 3)))) (Lsyl xEq2 (opsSym ,(at 3 1)))))
										,(fst 'anr)))
								(La1i (!! eex e1 @ !! eex t1 @ !! eex k1 @ Lsyl ylInNone (Lsyl anl anr)))))))))))))))
		(theorem F lkGood ((T K V class) (y s l set) (bound s1 l1 set)) #"(y = pr s l /\ ~ run_ub T s) /\ pr V l e. K -> E. s1 E. l1 ((y = pr s1 l1 /\ ~ run_ub T s1) /\ pr V l1 e. K)"
			(put-as 's1 V (put-as 'l1 V
				`(iand
					(iand (mEqTrd ,(fst (fst (up 2))) (opsSym ,(cong2 (at 2 1) 'anr))) (mpbird (noteqd (Lsyl ylUbC ,(at 2 1))) ,(snd (fst (up 2)))))
					(sylc xElL (Lsyl xEq2 (opsSym anr)) ,(snd (up 2)))))))
		(theorem F pub lk_step ((G wff) (T K Z V class) (s l x set) (bound p e r k set)
				(some #"G -> E. p pr s p e. T") (hist #"G -> pr V l e. K /\ x = pr s l")
				(all #"(G /\ pr s (pr e r) e. T) /\ (e = mz /\ k = l \/ ~ e = mz /\ k = pr e l) -> yl_until T K Z V (pr r k)"))
			#"G -> yl_until T K Z V x"
			`(Lsyl (bi2i (!! ylUntilAt x1 y1 s1 l1)) @ !! iald x1 @ !! iald y1 @ exp @ exp
				(Lmpd (Lsyl (!! ylHead t1) anr) (eord
					(exp (orrd (Lsyl (!! lkGood s1 l1) (iand (iand (mEqTrd anr (mEqTrd ,(at 3 1) ,(snd `(Lsyl hist ,(up 3))))) (Lsyl (!! skrCanStep p) (Lsyl some ,(up 3)))) ,(fst `(Lsyl hist ,(up 3)))))))
					,(case-ex '(t1)
						(uses '(e r k)
							`(Lsyl (!! ylRunE e r k)
								(iand (iand (Lsyl (!! skrCanStep p) (Lsyl some ,(up 3))) (mEqTrd ,(at 3 1) ,(snd `(Lsyl hist ,(up 3)))))
									,(fst `(Lsyl (bi1i ylOffAt) ,(fst 'anr)))))
							`(Lmpd ,(snd (at 2 1)) (Lsyl (!! ylUntilE s1 l1)
									,(until-at (fst 'anr) `(Lsyl all (iand (iand ,(up 4) ,(fst (snd 'anr))) ,(snd (snd 'anr)))))))))))))

		# The run of the rules of `skr_run` from A with the history mz, for the run of T from A with the history L
		(define T "(yl_step P N X Q R)")
		(define SS "(yo_step (yl_open P N))")
		(define AT (string-append "(skr_at lk_one mz (lk_at " T " K Z V l))"))
		(define FREE (string-append "(skr_free lk_one mz " SS " (lk_at " T " K Z V l))"))
		(define safe (string-append "skr_safe lk_one mz " SS " (lk_at " T " K Z V l) a mz"))
		(define (str . xs) (foldr string-append "" xs))
		(theorem F lkReachMz ((o set)) #"o = mz -> skr_reach lk_one mz mz o"
			(named (put-as 's1 Z (put-as 'x2 (pS V Z) (put-as 'y2 (pS Z V)
				`(iand (iand (Lsyl (bi2i ,one-at) ,(at 3 1)) (iand ,(at 3 2) anr))
					(Lsyl ioR0 (mEqTrd anr (mEqTrd ,(cong2 `(opsSym ,(at 3 1)) (up 3)) (opsSym ,(at 3 2)))))))))))
		(theorem F lkStay ((P N X Q R K Z V class) (a l o w v set))
			(str "(" safe " /\\ o = mz) /\\ (w = pr a o /\\ io_chain w " FREE " v) -> v ec. " AT " \\/ v ec. skr_good lk_one mz " SS)
			`(Lmpd ,(snd 'anr) (Lsyl (!! get y1 (bi1d (imeqd ioRC (oreqd xClel xClel)))) (Lsyl (bi1i (!! skrStaysAt y1))
							(Lsyl skrUse (iand (iand ,(fst 'anl) (Lsyl lkReachMz ,(snd 'anl))) ,(fst 'anr)))))))
		(theorem F lkStayH ((P N X Q R K Z V class) (a l o w v t h set))
			(str "((" safe " /\\ o = mz) /\\ (w = pr a o /\\ io_chain w " FREE " v)) /\\ v = pr t h -> h = mz")
			(let ((end (λ (at-it) `(Lsyl ,(el-ex '(s1 h1 b1) (leaf `(mEqTrd ,(snd (inj V V V V (tr2 (snd (up 1)) (fst 'anr)))) (Lsyl lkReach ,(fst (snd 'anr)))))) (bi1i (!! ,at-it s1 h1 b1))))))
				(el '(Lsyl lkStay anl) (el-or (end 'skrAtAt) (end 'skrGoodAt)))))
		# at a state from which `yl_until` is known
		(theorem F lkAtAt ((T K Z V L class) (w set) (bound s x set)) #"w ec. lk_at T K Z V L <-> E. s E. x (w = pr s mz /\ (x = pr s L /\ yl_until T K Z V x))"
			'(!! mBeta w2 (!! exeqd s @ !! exeqd x @ aneq1d @ Lsyl Teqeq1 (bi2i mSetEq))))
		(theorem F lkThere ((P N X Q R K Z V class) (s l o u y set))
			(str "u ec. " AT " /\\ (u = pr s o /\\ y = pr s l) -> yl_until " T " K Z V y")
			(named (el 'anl (Lsyl* (el-ex '(s1 h1 b1) (leaf
				(uses '(w1) `(Lsyl (bi1i (!! df_clel w1)) ,(snd (snd 'anr)))
					(el `(Lsyl (bi1i (!! lkAtAt s2 x2)) ,(snd 'anr)) (el-ex '(s2 x2) (leaf
						(let ((s-is `(mEqTrd ,(fst (inj V V V V (tr2 (fst (snd (up 3))) (fst (at 3 1))))) ,(fst (inj V V V Z (tr2 (fst (at 3 2)) (fst 'anr)))))))
							(until-at `(mEqTrd ,(snd (snd (up 3))) (mEqTrd ,(cong2 s-is same) (opsSym ,(fst (snd 'anr))))) (snd (snd 'anr))))))))))
				'(bi1i (!! skrAtAt s1 h1 b1))))))
		(theorem F lkCan ((S class) (s set) (bound p set)) #"~ run_ub S s /\ ~ s = mz -> E. p pr s p e. S"
			(named (split '(La1i em) 'anr `(sylc absurd ,(fst (up 1)) (iand ,(snd (up 1)) anr)))))

		# 1 step of T from a state of the run in the middle of its rules
		(theorem F lkGo ((P N X Q R K Z V class) (a l o w s u y z set) (bound t v set))
			(str "(((" safe " /\\ o = mz) /\\ (w = pr a o /\\ io_chain w " FREE " u)) /\\ ((u = pr s o /\\ ~ u ec. " AT ") /\\ ~ run_ub " SS " s)) /\\ (y = pr s l /\\ iterEdge y z (run_step " T ")) -> E. t E. v (z = pr t l /\\ (v = pr t o /\\ io_chain w " FREE " v))")
			(named (split '(La1i em)
				(uses '(e1 t1 k1) `(Lsyl (!! ylRunE e1 t1 k1) (iand (iand (Lsyl (ax_mp skrUbNe con2) anr) ,(fst (snd (up 1)))) ,(snd (snd (up 1)))))
					`(Lsyl (ylStepMz ,(vars 2)) (iand ,(at 2 1) ,(fst (snd 'anr)))))
				(uses '(p1) `(Lsyl (!! lkCan p1) (iand ,(snd (snd (fst (up 1)))) anr))
					(el `(Lsyl (!! xRelE s3 t3 ,V ,V) anr) (el-ex '(s3 t3) (el-and (el-ex '(h3 m3 g3 k3 e3 r3) (leaf
						(let* ((s-is `(mEqTrd (opsSym ,(fst (at 4 3))) ,(fst (fst 'anr)))) (p-is `(mEqTrd (opsSym ,(snd (at 4 3))) ,(snd (fst 'anr)))))
							(uses '(e1 t1 k1)
								`(Lsyl (!! ylRunE e1 t1 k1)
									(iand
										(iand (Lsyl (ylDefI ,(vars 2)) (sylc xElL (Lsyl xEq1 (opsSym ,s-is)) (Lsyl ylStepY (sylc xElL ,(cong2 s-is p-is) ,(at 4 2)))))
											,(fst (snd (up 4))))
										,(snd (snd (up 4)))))
								(let ((s-is `(mEqTrd (opsSym ,(fst (at 5 3))) ,(fst (fst (at 5 4))))) (p-is `(mEqTrd (opsSym ,(snd (at 5 3))) ,(snd (fst (at 5 4))))))
									(let ((no (λ (d set side form)
												`(Lsyl (ylNoYo ,set) (iand (,side ,form) (sylc xElL ,(cong2 (list 'Lsyl s-is (up d)) (list 'Lsyl p-is (up d))) ,(at (+ d 5) 2)))))))
										(el `(Lsyl ylStepE (sylc xElL (Lsyl xEq1 ,s-is) ,(fst (snd 'anr)))) (el-or
											(leaf
												(let ((yo `(sylc xElL (Lsyl xEq1 (opsSym ,(list 'Lsyl s-is 'anl))) anr)) (hist (snd (snd (at 6 5)))) (z-is (fst (at 6 5))) (gg (fst (up 6))))
													(let ((next (λ (d k-is)
															(let ((dn (λ (p) (list 'Lsyl p (up d)))))
																`(Lsyl ioRS (iand ,(snd (snd (fst (dn gg)))) (Lsyl (bi2i skrFreeAt)
																			(iand (Lsyl ylRunI (iand (iand ,(dn yo) ,k-is) (iand ,(fst (fst (snd (dn gg)))) anr))) ,(snd (fst (snd (dn gg))))))))))))
														(split hist
															(put-as 't V (put-as 'v (vars 2)
																`(iand (mEqTrd ,(list 'Lsyl z-is (up 3)) ,(cong2 `(opsSym ,(at 3 2)) (snd (at 3 1))))
																	(iand (mEqTrd anr ,(cong2 `(opsSym ,(at 3 2)) same))
																		,(next 3 `(orld (iand ,(fst (at 3 1)) (La1i mEqId))))))))
															(wits `((k4 ,(vars 2)) (v4 ,(vars 2)))
																(note (next 3 `(orrd (iand ,(fst (at 3 1)) ,(at 3 2))))
																	`(sylc absurd (La1i (xPairNe ,V))
																		(mEqTrd (opsSym ,(at 4 2)) (Lsyl lkStayH (iand (iand ,(fst (fst (fst (up 10)))) (iand ,(fst (snd (fst (fst (up 10))))) anr)) ,(at 4 3)))))))))))
											(el-ex '(b4 c4) (leaf (no 1 V 'orld (fst (fst 'anr)))))
											(el-ex '(b4 c4) (leaf (no 1 (vars 2) 'orrd (fst (fst 'anr))))))))))))))))))))

		(theorem F lkUb ((P N X Q R class) (s set)) (str "~ run_ub " SS " s -> ~ run_ub " T " s")
			(named (split '(La1i em)
				'(Lsyl (ax_mp skrUbNe con2) anr)
				(uses '(p1) '(Lsyl (!! lkCan p1) Lid)
					(el `(Lsyl (!! xRelE s3 t3 ,V ,V) anr) (el-ex '(s3 t3) (el-and (el-ex '(h3 m3 g3 k3 e3 r3) (leaf
						(let* ((s-is `(mEqTrd (opsSym ,(fst (at 2 1))) ,(fst (fst 'anr)))) (p-is `(mEqTrd (opsSym ,(snd (at 2 1))) ,(snd (fst 'anr)))))
							`(Lsyl (ylDefI ,(vars 2)) (sylc xElL (Lsyl xEq1 (opsSym ,s-is)) (Lsyl ylStepY (sylc xElL ,(cong2 s-is p-is) ,(snd (up 2))))))))))))))))
		(theorem F lkNow ((P N X Q R K Z V class) (a l o w s u y set))
			(str "((" safe " /\\ o = mz) /\\ (w = pr a o /\\ io_chain w " FREE " u)) /\\ (u = pr s o /\\ y = pr s l) -> yl_until " T " K Z V y \\/ (~ u ec. " AT " /\\ ~ run_ub " SS " s)")
			(split '(La1i em)
				`(orld (Lsyl lkThere (iand anr ,(snd (up 1)))))
				(el `(Lsyl lkStay ,(fst (up 1))) (el-or
					(leaf `(sylc absurd ,(snd (up 1)) anr))
					(Lsyl* (el-ex '(s1 h1 b1) (leaf
							`(orrd (iand ,(snd (up 1)) (mpbid (noteqd (Lsyl ylUbC ,(fst (inj V V V V (tr2 (fst 'anr) (fst (snd (up 2)))))))) ,(snd (snd 'anr)))))))
						'(bi1i (!! skrGoodAt s1 h1 b1)))))))
		(def F local lkL ((P N X Q R K Z V Y class) (a l set) (dummy t v o w set)) wff
			(str "E. t E. v E. o E. w ((Y = pr t l /\\ o = mz) /\\ (w = pr a o /\\ (v = pr t o /\\ io_chain w " FREE " v)))"))
		(def F local lkJ ((P N X Q R K Z V class) (a l set) (dummy y set)) class (str "{y | lkL P N X Q R K Z V y a l \\/ yl_until " T " K Z V y}"))
		(theorem F lkLC ((P N X Q R K Z V Y W class) (a l set)) #"Y = W -> (lkL P N X Q R K Z V Y a l <-> lkL P N X Q R K Z V W a l)" (proof (by congr)))
		(theorem F lkJAt ((P N X Q R K Z V class) (a l y set))
			(str "y ec. lkJ P N X Q R K Z V a l <-> lkL P N X Q R K Z V y a l \\/ yl_until " T " K Z V y")
			`(!! mBeta z (oreqd (Lsyl lkLC ,(eqs 'Lid)) (Lsyl congr_yl_until ,(iands same same same same (eqs 'Lid))))))
		(theorem F lkLS ((P N X Q R K Z V class) (a l y z set))
			(str "(" safe " /\\ lkL P N X Q R K Z V y a l) /\\ iterEdge y z (yl_off (run_step " T ") Z) -> lkL P N X Q R K Z V z a l \\/ yl_until " T " K Z V z")
			(named (el (snd 'anl) (el-ex '(t v o w) (leaf
				(let* ((safe0 `(iand ,(fst (fst (up 1))) ,(snd (fst 'anr)))) (run `(iand ,safe0 (iand ,(fst (snd 'anr)) ,(snd (snd (snd 'anr)))))) (edge `(Lsyl (bi1i ylOffAt) ,(snd (up 1)))))
					(el `(Lsyl lkNow (iand ,run (iand ,(fst (snd (snd 'anr))) ,(fst (fst 'anr))))) (el-or
						(leaf `(orrd (Lsyl ylUntilS (iand (iand anr ,(list 'Lsyl (snd edge) 'anl)) ,(list 'Lsyl (fst edge) 'anl)))))
						(leaf (uses '(t1 v1)
							`(Lsyl (!! lkGo t1 v1)
								(iand (iand ,(list 'Lsyl run 'anl) (iand (iand ,(fst (snd (snd (at 2 1)))) ,(fst 'anr)) ,(snd 'anr))) (iand ,(fst (fst (at 2 1))) ,(list 'Lsyl (fst edge) 'anl))))
							`(orld ,(put-as 't2 V (put-as 'v2 V (ex '(o w)
											`(iand (iand (mEqTrd ,(fst (at 3 1)) (Lsyl xEq1 (opsSym ,(at 3 2)))) ,(snd (fst (at 5 1))))
												(iand ,(fst (snd (at 5 1)))
													(iand (mEqTrd anr (mEqTrd ,(fst (snd (at 3 1))) (Lsyl xEq1 (opsSym ,(at 3 2)))))
														(mpbird (Lsyl ioRC ,(set-eq 'anr)) ,(snd (snd (at 3 1)))))))))))))))))))))
		(theorem F lkJS ((P N X Q R K Z V class) (a l set) (bound y z set))
			(str "(" safe " /\\ y ec. lkJ P N X Q R K Z V a l) /\\ iterEdge y z (yl_off (run_step " T ") Z) -> z ec. lkJ P N X Q R K Z V a l")
			`(Lsyl (bi2i lkJAt) ,(split '(Lsyl (bi1i lkJAt) (Lsyl anr anl))
					`(Lsyl lkLS (iand (iand ,(fst (fst (up 1))) anr) ,(snd (up 1))))
					`(orrd (Lsyl ylUntilS (iand (iand anr ,(snd `(Lsyl (bi1i ylOffAt) ,(snd (up 1))))) ,(fst `(Lsyl (bi1i ylOffAt) ,(snd (up 1))))))))))
		(theorem F lkLOk ((P N X Q R K Z V class) (a l y set) (bound s1 l1 set))
			(str "(pr V l e. K /\\ " safe ") /\\ lkL P N X Q R K Z V y a l -> y ec. Z \\/ E. s1 E. l1 ((y = pr s1 l1 /\\ ~ run_ub " T " s1) /\\ pr V l1 e. K)")
			(named (el 'anr (el-ex '(t v o w) (leaf
				(el `(Lsyl lkNow (iand (iand (iand ,(snd (fst (up 1))) ,(snd (fst 'anr))) (iand ,(fst (snd 'anr)) ,(snd (snd (snd 'anr))))) (iand ,(fst (snd (snd 'anr))) ,(fst (fst 'anr))))) (el-or
					(leaf '(Lsyl (!! ylUntil0 s1 l1) anr))
					(leaf `(orrd (Lsyl (!! lkGood s1 l1) (iand (iand ,(fst (fst (at 2 1))) (Lsyl lkUb ,(snd 'anr))) ,(fst (fst (up 2))))))))))))))
		(theorem F pub lk_run ((P N X Q R K Z V class) (a l x set))
			(str "(pr V l e. K /\\ " safe ") /\\ x = pr a l -> yl_until " T " K Z V x")
			(named `(Lsyl (bi2i (!! ylUntilAt x1 y1 s1 l1)) @ !! iald x1 @ !! iald y1 @ exp @ exp
				,(el `(Lsyl (bi1i lkJAt) (Lsyl (!! ioInd v w lkJS)
							(iand
								(iand ,(snd (fst (up 2)))
									(Lsyl (bi2i lkJAt) (orld ,(put-as 't1 V (put-as 'v1 (pS V Z) (put-as 'o1 Z (put-as 'w1 (vars 2)
														`(iand (iand (mEqTrd ,(at 6 1) (mEqTrd ,(snd (up 6)) (Lsyl xEq1 (opsSym ,(at 6 3))))) ,(at 6 5))
															(iand anr (iand (mEqTrd ,(at 6 4) (Lsyl xEq2 (opsSym ,(at 6 5)))) (Lsyl ioR0 ,(to `(mEqTrd ,(at 6 4) ,(cong2 (at 6 3) `(opsSym ,(at 6 5)))) 'anr))))))))))))
								anr)))
					(el-or (leaf `(Lsyl (!! lkLOk s1 l1) (iand ,(fst (up 3)) anr))) (leaf '(Lsyl (!! ylUntil0 s1 l1) anr)))))))
		(theorem F pub lk_stop ((P N X Q R K Z V class) (a l set)) (str "yl_until " T " K Z V (pr a l) -> " safe)
			(named `(Lsyl (skr_in ,V ,Z) ,(wits `((w ,(pS V Z)))
						`(Lsyl (!! ylMemR w) (iand anr (Lsyl (bi2i (!! lkAtAt s x)) ,(put-as 's V (put-as 'x (vars 2)
										`(iand (mEqTrd ,(at 3 1) (Lsyl xEq1 (opsSym ,(at 3 2)))) (iand (mEqTrd anr (Lsyl xEq1 (opsSym ,(at 3 2)))) ,(until-at 'anr (up 3)))))))))))))
))
