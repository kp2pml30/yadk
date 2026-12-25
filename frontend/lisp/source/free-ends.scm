# Why no allowed run goes on forever where the eager run ends. No steps are counted: an endless run of the free machine would give an endless
# descent of the eager one, each time by a step or to a part of the state after it, and so an endless eager run
(define-library (frontend lisp source free-ends)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core form) def-text)
		(frontend sx text terms)
		(only (frontend sx source tac) tset inst)
		(only (frontend lisp source fine) add-theorem add-lifted fine show)
		(only (frontend lisp source once) grows)
		(only (frontend lisp source free-relation) same)
		(prefix (only (frontend lisp source free-cut) F) frontend/lisp/source/free-cut:)
		(prefix (only (frontend lisp source clear) F) frontend/lisp/source/clear:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/source/free-ends"))
		(import-unit F frontend/lisp/source/free-cut:F)
		(import-unit F frontend/lisp/source/clear:F)

		# -- Chains of steps
		(def F local lfmReach ((R class) (x set) (dummy v set)) class #"{v | io_chain x R v}")
		(theorem F lfmReachAt ((R class) (x v set) (bound a b set)) #"v ec. lfmReach R x <-> io_chain x R v" '(!! lvBeta a b ioRC))
		(theorem F lfmTrans ((R class) (x y z set)) #"io_chain x R y /\ io_chain y R z -> io_chain x R z"
			'(Lsyl (bi1i (!! lfmReachAt a b)) (Lsyl (!! ioInd v w (Lsyl (bi2i (!! lfmReachAt a b)) (Lsyl ioRS (anim1 (Lsyl (bi1i (!! lfmReachAt a b)) anr)))))
				(iand (iand (La1i tru) (Lsyl (bi2i (!! lfmReachAt a b)) anl)) anr))))
		# 1 step or more
		(def F local lfmFar ((R class) (x y set) (dummy v set)) wff #"E. v (iterEdge x v R /\ io_chain v R y)")
		(theorem F lfmHead ((R class) (x y set)) #"io_chain x R y -> y = x \/ lfmFar R x y" '(!! io_chainHead t))

		# -- Where from each of C the steps R get to another of C, by 1 step or more, they never stop
		(def F local lfmFarIn ((R C class) (x set) (dummy w set)) wff #"E. w (w ec. C /\ lfmFar R x w)")
		(def F local lfmSoon ((R C X class) (dummy u w set)) wff #"E. u E. w (u = X /\ (w ec. C /\ io_chain u R w))")
		(theorem F lfmSoonC ((R C X Y class)) #"X = Y -> (lfmSoon R C X <-> lfmSoon R C Y)" (proof (by congr)))
		(def F local lfmSoons ((R C class) (dummy v set)) class #"{v | lfmSoon R C v}")
		(theorem F lfmSoonAt ((R C class) (x set) (bound a b set)) #"x ec. lfmSoons R C <-> lfmSoon R C x" '(!! lvBeta a b (Lsyl lfmSoonC (bi2i mSetEq))))
		(theorem F lfmFromC ((R class) (a b y set)) #"a =s b -> (io_chain a R y <-> io_chain b R y)" '(!! exeqd n (Lsyl foldInit Lid)))
		(theorem F lfmSoonIn ((R C class) (x w set)) #"w ec. C /\ io_chain x R w -> x ec. lfmSoons R C"
			`(Lsyl (bi2i (!! lfmSoonAt a b)) (!! xPut u xSetS (!! xPut w1 xSetS (iand ,(at 2 1)
				(iand (mpbird (Lsyl xClel (Lsyl (bi1i mSetEq) anr)) ,(fst (up 2)))
					(mpbird (Lsyl ioRC (Lsyl (bi1i mSetEq) anr)) (mpbird (Lsyl lfmFromC (Lsyl (bi1i mSetEq) ,(at 2 1))) ,(snd (up 2))))))))))
		(def F local lfmGoesOn ((R C class) (x set) (dummy v set)) wff #"E. v (v ec. lfmSoons R C /\ iterEdge x v R)")
		(theorem F lfmSoonOn ((R C class) (x y w set)) #"(w ec. C /\ lfmFar R x w) /\ x = y -> lfmGoesOn R C y"
			(open (snd 'anl)
				(list '(v) (ex '(v) `(iand (Lsyl lfmSoonIn (iand ,(fst (fst (up 1))) ,(snd 'anr))) (mpbid (Lsyl edgeL (Lsyl (bi1i mSetEq) ,(snd (up 1)))) ,(fst 'anr)))))))
		(def F local lfmAllFar ((R C class) (dummy c set)) wff #"A. c (c ec. C -> lfmFarIn R C c)")
		(theorem F lfmSoonStep ((R C class) (y set)) #"lfmAllFar R C /\ y ec. lfmSoons R C -> lfmGoesOn R C y"
			(open '(Lsyl (bi1i (!! lfmSoonAt a b)) anr)
				(list '(u1 w1)
					(cases* `(Lsyl lfmHead ,(snd (snd 'anr)))
						(inst '(c) '(w1) (fst (up 2))
							(λ (p)
								(open `(Lmpd (mpbird (Lsyl xClel (Lsyl (bi1i mSetEq) anr)) ,(fst (snd (at 3 1)))) ,p)
									(list '(w2) `(Lsyl lfmSoonOn (iand anr ,(tr (at 2 1) (tr (at 3 1) (fst (at 4 1))))))))))
						`(Lsyl lfmSoonOn (iand (iand ,(fst (snd (at 2 1))) anr) ,(fst (at 2 1))))))))
		(theorem F lfmEndless ((R C class) (x set)) #"x ec. C /\ lfmAllFar R C -> run_endless R x"
			`(Lsyl (!! run_endlessIn y v) (iand (Lsyl lfmSoonIn (iand anl (La1i (ax_mp mEqId ioR0)))) (!! iald y (exp (Lsyl lfmSoonStep (anim1 anr)))))))

		# -- The descent: a step of R, and then to a part, which is what is there with something behind it
		(def F local lfmOver ((X Y class) (dummy k x y set)) wff #"E. x E. y E. k ((x = X /\ y = Y) /\ lfcS k x y)")
		(theorem F lfmOverC ((X Y V W class)) #"X = V /\ Y = W -> (lfmOver X Y <-> lfmOver V W)" (proof (by congr)))
		(def F local lfmOn ((dummy x y set)) class #"relationClass x y (lfmOver x y)")
		(theorem F lfmOnAt ((x y set)) #"iterEdge x y lfmOn <-> lfmOver x y" `(!! relationAt a b (exp (Lsyl lfmOverC (iand ,(eqs 'anl) ,(eqs 'anr))))))
		(theorem F lfmOnIn ((k x y set)) #"lfcS k x y -> iterEdge x y lfmOn"
			`(Lsyl (bi2i lfmOnAt) (!! xPut x1 xSetS (!! xPut y1 xSetS (!! xPut k1 xSetS
				(iand (iand ,(at 3 1) ,(at 3 2)) (mpbird (Lsyl lfcSC (iand ,(at 3 3) (iand ,(at 3 1) ,(at 3 2)))) ,(up 3))))))))
		(def F local lfmNextOn ((R class) (k t x set) (dummy y set)) wff #"E. y (iterEdge t y R /\ lfcS k x y)")
		# a step of R is one with K behind too
		(def F local lfmFrames ((R class) (dummy k s t x set)) wff #"A. k A. s A. t A. x (lfcS k s t /\ iterEdge s x R -> lfmNextOn R k t x)")
		(def F local lfmLift ((R class) (x v set) (dummy y set)) wff #"E. y (iterEdge v y R /\ io_chain x lfmOn y)")
		(theorem F lfmLiftC ((R class) (x a b set) (bound y set)) #"a =s b -> (lfmLift R x a <-> lfmLift R x b)" '(!! exeqd y (aneq1d edgeL)))
		(def F local lfmLifts ((R class) (x set) (dummy v set)) class #"{v | lfmLift R x v}")
		(theorem F lfmLiftAt ((R class) (x v set) (bound a b c set)) #"v ec. lfmLifts R x <-> lfmLift R x v" '(!! lvBeta a b (!! lfmLiftC c)))
		(theorem F lfmFrame ((R class) (k s t x set)) #"lfmFrames R /\ (lfcS k s t /\ iterEdge s x R) -> lfmNextOn R k t x"
			(inst '(k1 s1 t1 x1) '(k s t x) 'anl
				(λ (p)
					(let ((is (λ (i) `(Lsyl (bi1i mSetEq) ,(at 4 i)))))
						(open `(Lmpd (iand (mpbird (Lsyl lfcSC (iand ,(at 4 1) (iand ,(at 4 2) ,(at 4 3)))) ,(fst (snd (up 4))))
									(mpbird (Lsyl edgeL ,(is 2)) (mpbird (Lsyl edgeR ,(is 4)) ,(snd (snd (up 4)))))) ,p)
							(list '(y) (ex '(y) `(iand (mpbid (Lsyl edgeL (Lsyl (bi1i mSetEq) ,(at 5 3))) ,(fst 'anr))
								(mpbid (Lsyl lfcSC (iand ,(at 5 1) (iand ,(at 5 4) ,refl))) ,(snd 'anr))))))))))
		(theorem F lfmLiftStep ((R class) (x v w set)) #"(lfmFrames R /\ v ec. lfmLifts R x) /\ iterEdge v w lfmOn -> w ec. lfmLifts R x"
			(open '(Lsyl (bi1i (!! lfmLiftAt a b c)) (Lsyl anr anl))
				(list '(y1)
					(open `(Lsyl (bi1i lfmOnAt) ,(snd (up 1)))
						(list '(x2 y2 k2)
							(open `(Lsyl lfmFrame (iand ,(fst (fst (up 2)))
										(iand (mpbid (Lsyl lfcSC (iand ,refl (iand ,(fst (fst 'anr)) ,(snd (fst 'anr))))) ,(snd 'anr)) ,(fst (at 2 1)))))
								(list '(y3)
									`(Lsyl (bi2i (!! lfmLiftAt a b c)) ,(ex '(y3) `(iand ,(fst 'anr) (Lsyl ioRS (iand ,(snd (at 3 1)) (Lsyl lfmOnIn ,(snd 'anr))))))))))))))
		(theorem F lfmLifted ((R class) (s t x set)) #"lfmFrames R /\ (io_chain s lfmOn t /\ iterEdge s x R) -> lfmLift R x t"
			`(Lsyl (bi1i (!! lfmLiftAt a b c)) (Lsyl (!! ioInd v w lfmLiftStep)
				(iand (iand anl (Lsyl (bi2i (!! lfmLiftAt a b c))
							(!! xPut y xSetS (iand (mpbird (Lsyl edgeR (Lsyl (bi1i mSetEq) anr)) ,(snd (snd (up 1)))) (Lsyl ioR0 anr)))))
					,(fst 'anr)))))
		(def F local lfmPart ((R X Y class) (dummy x y t set)) wff #"E. x E. y E. t ((x = X /\ y = Y) /\ (iterEdge x t R /\ (t = y \/ lfmOver y t)))")
		(theorem F lfmPartC ((R X Y V W class)) #"X = V /\ Y = W -> (lfmPart R X Y <-> lfmPart R V W)" (proof (by congr)))
		(def F local lfmDown ((R class) (dummy x y set)) class #"relationClass x y (lfmPart R x y)")
		(theorem F lfmDownAt ((R class) (x y set)) #"iterEdge x y (lfmDown R) <-> lfmPart R x y" `(!! relationAt a b (exp (Lsyl lfmPartC (iand ,(eqs 'anl) ,(eqs 'anr))))))
		(def F local lfmAbove ((z set) (X class) (dummy v x set)) wff #"E. v E. x (v = X /\ (x es. z /\ io_chain x lfmOn v))")
		(theorem F lfmAboveC ((z set) (X Y class)) #"X = Y -> (lfmAbove z X <-> lfmAbove z Y)" (proof (by congr)))
		(def F local lfmAboves ((z set) (dummy v set)) class #"{v | lfmAbove z v}")
		(theorem F lfmAboveAt ((z x set) (bound a b set)) #"x ec. lfmAboves z <-> lfmAbove z x" '(!! lvBeta a b (Lsyl lfmAboveC (bi2i mSetEq))))
		(def F local lfmRuns ((R class) (x set) (dummy z set)) wff #"E. z (x es. z /\ run_on R z)")
		(theorem F lfmOutRuns ((R class) (x set)) #"run_endless R x -> lfmRuns R x" 'Lid)
		(theorem F lfmToRuns ((R class) (x set) (bound z set)) #"x es. z /\ run_on R z -> run_endless R x" '(!! iex z))
		(def F local lfmAboveOn ((R class) (z y set) (dummy v set)) wff #"E. v (v ec. lfmAboves z /\ iterEdge y v R)")
		(theorem F lfmAboveStep ((R class) (z y set)) #"(lfmFrames R /\ run_on (lfmDown R) z) /\ y ec. lfmAboves z -> lfmAboveOn R z y"
			(open '(Lsyl (bi1i (!! lfmAboveAt a b)) anr)
				(list '(v1 x1)
					(open `(Lsyl lfcNext (iand ,(snd (fst (up 1))) ,(fst (snd 'anr))))
						(list '(x2)
							(open `(Lsyl (bi1i lfmDownAt) ,(snd 'anr))
								(list '(x3 y3 t3)
									(open
										`(Lsyl lfmLifted (iand ,(fst (fst (up 3)))
											(iand ,(snd (snd (at 3 1))) (mpbid (Lsyl edgeL (Lsyl (bi1i mSetEq) ,(fst (fst 'anr)))) ,(fst (snd 'anr))))))
										(list '(y4)
											(ex '(y4)
												`(iand
													(Lsyl (bi2i (!! lfmAboveAt a b)) (!! xPut v xSetS (!! xPut x5 (! xSetS x2)
														(iand ,(at 2 1)
															(iand (mpbird (Lsyl elemEq (Lsyl (bi1i mSetEq) anr)) ,(fst (at 6 2)))
																(mpbird (Lsyl lfmFromC (Lsyl (bi1i mSetEq) anr))
																	(mpbird (Lsyl ioRC (Lsyl (bi1i mSetEq) ,(at 2 1)))
																		(Lsyl (! lfmTrans _ _ t3 _) (iand
																				,(cases* (snd (snd (at 6 3)))
																					`(Lsyl ioR0 ,(tr 'anr (snd (fst (at 7 3)))))
																					`(Lsyl ioRS (iand (La1i (ax_mp mEqId ioR0))
																						(mpbid (Lsyl edgeL (Lsyl (bi1i mSetEq) ,(snd (fst (at 7 3))))) (Lsyl (bi2i lfmOnAt) anr)))))
																				,(snd (at 6 4)))))))))))
													(mpbid (Lsyl edgeL (Lsyl (bi1i mSetEq) ,(fst (at 4 1)))) ,(fst 'anr)))))))))))))
		(def F local lfmOnward ((R class) (z y set) (dummy w set)) wff #"E. w (w es. z /\ iterEdge y w R)")
		(theorem F lfmOutOnward ((R class) (z y set) (bound w set)) #"lfmOnward R z y -> E. w (w es. z /\ iterEdge y w R)" 'Lid)
		(theorem F lfmDownIn ((R class) (x t y set)) #"iterEdge x t R /\ (t = y \/ lfmOver y t) -> iterEdge x y (lfmDown R)"
			`(Lsyl (bi2i lfmDownAt) (!! xPut x1 xSetS (!! xPut y1 xSetS (!! xPut t1 (! xSetS t)
				(iand (iand ,(at 3 1) ,(at 3 2))
					(iand (mpbird (Lsyl edgeL (Lsyl (bi1i mSetEq) ,(at 3 1))) (mpbird (Lsyl edgeR (Lsyl (bi1i mSetEq) anr)) ,(fst (up 3))))
						(mpbird (oreqd (bitrd (Lsyl Teqeq1 anr) (Lsyl Teqeq2 ,(at 3 2))) (Lsyl lfmOverC (iand ,(at 3 2) anr))) ,(snd (up 3))))))))))
		(theorem F lfmDownOn ((R class) (z set)) #"run_on R z -> run_on (lfmDown R) z"
			`(!! iald y (exp (Lsyl (!! lfmOutOnward w) ,(open '(Lsyl lfcNext Lid)
						(list '(x1) (ex '(x1) `(iand ,(fst 'anr) (Lsyl lfmDownIn (iand ,(snd 'anr) (orld (La1i mEqId))))))))))))
		(theorem F lfmDescend ((R class) (x set)) #"lfmFrames R /\ run_endless (lfmDown R) x -> run_endless R x"
			(open '(Lsyl lfmOutRuns anr)
				(list '(z)
					`(Lsyl (!! run_endlessIn y v)
						(iand (Lsyl (bi2i (!! lfmAboveAt a b)) (!! xPut v xSetS (!! xPut x1 (! xSetS x)
									(iand ,(at 2 1) (iand (mpbird (Lsyl elemEq (Lsyl (bi1i mSetEq) anr)) ,(fst (at 3 1))) (Lsyl ioR0 ,(tr (at 2 1) (sym 'anr))))))))
							(!! iald y (exp (Lsyl lfmAboveStep (iand (iand ,(fst (up 2)) ,(snd (at 2 1))) anr)))))))))

		# -- The steps of both machines to a state that is not the end of the program
		(theorem F lfmNotDone0 ((k x y set)) #"lfcOnes k x y /\ y = mz -> mz = u1" (proof (by decide lfcK)))
		(theorem F lfmNotDone ((k x y set)) #"lfcS k x y -> ~ y = mz"
			`(Lsyl inot (exp (sylc absurd (La1i ,(ne 0 1)) (Lsyl lfmNotDone0 (anim1 lfcOfS))))))
		(theorem F lfmNotDoneL0 ((k x y set)) #"lfcOnes k x y /\ x = mz -> mz = u1" (proof (by decide lfcK)))
		(theorem F lfmNotDoneL ((k x y set)) #"lfcS k x y -> ~ x = mz"
			`(Lsyl inot (exp (sylc absurd (La1i ,(ne 0 1)) (Lsyl lfmNotDoneL0 (anim1 lfcOfS))))))
		(define (add-steps u name step)
			(lets ((n (λ (s) (string->symbol (str "lfm" name s)))) (on (λ (s t) (str step " " s " " t " /\\ ~ " t " = mz")))
					(u (put u 'decls (cons (list 'def (n "P") 'local (def-text (n "P") '((S T class)) 'wff (on "S" "T")) #false) (get u 'decls '()))))
					(u (put u 'decls (cons (list 'def (n "") 'local (def-text (n "") '((dummy s t set)) 'class (str "relationClass s t (lfm" name "P s t)")) #false) (get u 'decls '()))))
					(u (add-theorem u (n "C") '((S T V W class)) (str "S = V /\\ T = W -> (lfm" name "P S T <-> lfm" name "P V W)") '(:steps (by congr)))))
				(add-theorem u (n "At") '((s t set)) (str "iterEdge s t lfm" name " <-> " (on "s" "t")) `(!! relationAt a b (exp (Lsyl ,(n "C") (iand ,(eqs 'anl) ,(eqs 'anr))))))))
		(define F (add-steps (add-steps F "Free" "lfrFreeP") "Eager" "lfcMoves"))
		(define (frames at forth)
			`(ax_mp tru (!! iald k (!! iald s (!! iald t (!! iald x (exp
				,(open `(Lsyl ,forth (iand ,(fst 'anr) (Lsyl (bi1i ,at) ,(snd 'anr))))
					(list '(y) (ex '(y) `(iand (Lsyl (bi2i ,at) (iand ,(fst 'anr) (Lsyl lfmNotDone ,(snd 'anr)))) ,(snd 'anr))))))))))))
		(theorem F lfmFreeFrames () #"lfmFrames lfmFree" (frames 'lfmFreeAt 'lfcForth))
		(theorem F lfmEagerFrames () #"lfmFrames lfmEager" (frames 'lfmEagerAt 'lfcMoveForth))
		(theorem F lfmFreeRuns ((x set)) #"run_endless lfrFree x -> run_endless lfmFree x"
			(open '(Lsyl lfmOutRuns Lid)
				(list '(z)
					`(Lsyl (!! lfmToRuns z) (iand ,(fst 'anr)
						(!! iald y (exp (Lsyl (!! lfmOutOnward w) ,(open `(Lsyl lfcNext (iand ,(snd (at 2 1)) anr))
									(list '(x1)
										(let ((free `(Lsyl (bi1i lfrFreeAt) ,(snd 'anr))))
											(ex '(x1)`(iand ,(fst 'anr) (Lsyl (bi2i lfmFreeAt) (iand ,free (Lsyl lfcAlive (iand ,(snd (at 3 1)) (iand ,(fst 'anr) ,free))))))))))))))))))
		(define (weaker from to)
			(open '(Lsyl lfmOutRuns Lid)
				(list '(z)
					`(Lsyl (!! lfmToRuns z) (iand ,(fst 'anr)
						(!! iald y (exp (Lsyl (!! lfmOutOnward w) ,(open `(Lsyl lfcNext (iand ,(snd (at 2 1)) anr)) (list '(x1) (ex '(x1) `(iand ,(fst 'anr) (Lsyl (bi2i ,to) (Lsyl anl (Lsyl (bi1i ,from) ,(snd 'anr))))))))))))))))
		(theorem F lfmRunsFree ((x set)) #"run_endless lfmFree x -> run_endless lfrFree x" (weaker 'lfmFreeAt 'lfrFreeAt))
		(theorem F lfmRunsEager ((x set)) #"run_endless lfmEager x -> run_endless (lm_quiet lp_table) x" (weaker 'lfmEagerAt '(!! lmQuietAt e)))

		# -- The cut once more, where a suspension that S gives back and that is then evaluated still belongs to S
		(theorem F lfmEvAt ((e g k set)) #"mz = mz -> lfcS k (lm_ev e g mz) (lm_ev e g k)"
			`(Lsyl lfcMkEv (iand (iand (La1i (! xSetS e)) (iand (La1i (! xSetS g)) (iand (La1i ,(num-set 0)) (iand (La1i (! xSetS k)) (La1i (! xSetS k)))))) (La1i lfcInEmpty))))
		(def F local lfmWakeTo ((K X W class) (dummy t set)) wff #"E. t (lfcWakes X t /\ lfcS K t W)")
		(def F local lfmWoke ((A K W class) (dummy e g set)) wff #"E. e E. g (A = lm_one (lf_sus e g) /\ W = lm_ev e g K)")
		(theorem F lfmWokeOf ((y w a k set)) #"y = lm_rt a k /\ lfcWakes y w -> lfmWoke a k w" (proof (by decide)))
		(theorem F lfmWakes ((x t a e g set)) #"(x = lm_rt a mz /\ a = lm_one (lf_sus e g)) /\ t = lm_ev e g mz -> lfcWakes x t" (proof (by decide)))
		(theorem F lfmWakeBack ((k x y w a set)) #"(x = lm_rt a mz /\ y = lm_rt a k) /\ lfcWakes y w -> lfmWakeTo k x w"
			(open '(Lsyl lfmWokeOf (anim1 anr))
				(list '(e1 g1)
					`(!! xPut t ,(tset '(0 e1 g1 . 0))
						(iand (Lsyl lfmWakes (iand (iand ,(fst (fst (up 2))) ,(fst (at 2 1))) anr))
							(mpbird (Lsyl lfcSC (iand ,refl (iand anr ,(snd (at 2 1))))) (La1i (ax_mp mEqId lfmEvAt))))))))
		(def F local lfmBack ((k x w set) (dummy t set)) wff #"E. t (iterEdge x t lfmFree /\ lfcS k t w)")
		(def F local lfmOff ((k x y w set) (dummy a set)) wff #"E. a (x = lm_rt a mz /\ y = lm_rt a k) /\ ~ lfcWakes y w")
		(theorem F lfmWakeFree ((s t set)) #"lfcWakes s t -> lfrFreeP s t"
			`(!! xPut e ,(num-set 0) (iand anr (orrd (iand anr (Lsyl lfcToLazy (orld (orld (orrd ,(up 1))))))))))
		(theorem F lfmOneBack ((k x y w set)) #"lfcS k x y /\ iterEdge y w lfmFree -> lfmBack k x w \/ lfmOff k x y w"
			(cases* '(La1i (! em (lfcEnd x)))
				(open 'anr
					(list '(a)
						(note `(iand anr (Lsyl lfcAtEnd (iand (iand (La1i lfcOfTo) ,(fst (up 2))) anr)))
							(cases* '(La1i (! em (lfcWakes y w)))
								(open `(Lsyl lfmWakeBack (iand ,(at 2 1) anr))
									(list '(t) `(orld ,(ex '(t) `(iand (Lsyl (bi2i lfmFreeAt) (iand (Lsyl lfmWakeFree ,(fst 'anr)) (Lsyl lfmNotDoneL ,(snd 'anr)))) ,(snd 'anr))))))
								`(orrd (iand ,(ex '(a) (at 2 1)) anr))))))
				(open `(Lsyl lfcStep (iand (iand ,(fst (up 1)) anr) (Lsyl (bi1i lfmFreeAt) ,(snd (up 1)))))
					(list '(t) `(orld ,(ex '(t) `(iand (Lsyl (bi2i lfmFreeAt) (iand ,(fst 'anr) (Lsyl lfmNotDoneL ,(snd 'anr)))) ,(snd 'anr))))))))
		# S gives a value, and what waits does a step to W with it that is not to evaluate it
		(def F local lfmLeft ((k s w set) (dummy v y set)) wff #"E. v E. y ((io_chain s lfmFree v /\ lfmOff k v y w) /\ iterEdge y w lfmFree)")
		(theorem F lfmOffC ((k x y a b set)) #"a = b -> (lfmOff k x y a <-> lfmOff k x y b)" (proof (by congr)))
		(theorem F lfmLeftC ((k s a b set) (bound v y set)) #"a =s b -> (lfmLeft k s a <-> lfmLeft k s b)"
			'(!! exeqd v (!! exeqd y (aneqd (aneq2d (Lsyl lfmOffC (bi2i mSetEq))) edgeR))))
		(def F local lfmLeaves((k s set) (dummy w set)) wff #"E. w (lfmLeft k s w /\ run_endless lfmFree w)")
		(def F local lfmAt ((k z v set) (dummy y set)) wff #"E. y (y es. z /\ lfcS k v y)")
		(theorem F lfmAtC ((k z a b set) (bound y set)) #"a =s b -> (lfmAt k z a <-> lfmAt k z b)"
			`(!! exeqd y (aneq2d (Lsyl lfcSC (iand ,refl (iand (Lsyl (bi2i mSetEq) Lid) ,refl))))))
		(def F local lfmHere ((k s z set) (dummy v set)) class #"{v | io_chain s lfmFree v /\ lfmAt k z v}")
		(theorem F lfmHereAt ((k s z v set) (bound a b y set)) #"v ec. lfmHere k s z <-> io_chain s lfmFree v /\ lfmAt k z v" '(!! lvBeta a b (aneqd ioRC (!! lfmAtC y))))
		(define here '(!! lfmHereAt a b y))
		(def F local lfmHereOn ((k s z v set) (dummy x set)) wff #"E. x (x ec. lfmHere k s z /\ iterEdge v x lfmFree)")
		(theorem F lfmOutHereOn ((k s z v set) (bound x set)) #"lfmHereOn k s z v -> E. x (x ec. lfmHere k s z /\ iterEdge v x lfmFree)" 'Lid)
		(theorem F lfmHereStep ((k s set) (bound v z set)) #"run_on lfmFree z /\ v ec. lfmHere k s z -> lfmHereOn k s z v \/ lfmLeaves k s"
			(note `(Lsyl (bi1i ,here) anr)
				(open (snd 'anr)
					(list '(y1)
						(open `(Lsyl lfcNext (iand ,(fst (up 2)) ,(fst 'anr)))
							(list '(w1)
								(cases* `(Lsyl lfmOneBack (iand ,(snd (at 2 1)) ,(snd 'anr)))
									(open 'anr
										(list '(t)
											`(orld ,(ex '(t)
													`(iand (Lsyl (bi2i ,here) (iand (Lsyl ioRS (iand ,(fst (at 5 1)) ,(fst 'anr))) ,(ex '(w1) `(iand ,(fst (at 5 3)) ,(snd 'anr)))))
														,(fst 'anr))))))
									`(orrd ,(ex '(w1)
											`(iand ,(ex '(v y1) `(iand (iand ,(fst (at 4 1)) anr) ,(snd (at 4 3)))) (Lsyl (!! lfmToRuns z) (iand ,(fst (at 4 3)) ,(fst (up 4))))))))))))))
		(theorem F lfmCut ((k s t set)) #"lfcS k s t /\ run_endless lfmFree t -> run_endless lfmFree s \/ lfmLeaves k s"
			(open '(Lsyl lfmOutRuns anr)
				(list '(z)
					(cases* '(La1i (! em (lfmLeaves k s)))
						'(orrd anr)
						`(orld (Lsyl (!! run_endlessIn v x)
								(iand (Lsyl (bi2i ,here) (iand (La1i (ax_mp mEqId ioR0))
											(!! xPut y1 (! xSetS t) (iand (mpbird (Lsyl elemEq (Lsyl (bi1i mSetEq) anr)) ,(fst (at 3 1)))
													(mpbird (Lsyl lfcSC (iand ,refl (iand ,refl anr))) ,(fst (up 3)))))))
									(!! iald v (exp (Lsyl (!! lfmOutHereOn x)
										,(cases* `(Lsyl (!! lfmHereStep v z) (iand ,(snd (at 3 1)) anr)) 'anr `(sylc absurd ,(at 3 1) anr))))))))))))
		# The same for a chain of steps
		(def F local lfmWithin ((k s y set) (dummy v set)) wff #"E. v (io_chain s lfmFree v /\ lfcS k v y)")
		(def F local lfmPassed ((k s y set) (dummy w set)) wff #"E. w (lfmLeft k s w /\ io_chain w lfmFree y)")
		(theorem F lfmGoneC ((k s a b set) (bound v w set)) #"a =s b -> (lfmWithin k s a \/ lfmPassed k s a <-> lfmWithin k s b \/ lfmPassed k s b)"
			`(oreqd (!! exeqd v (aneq2d (Lsyl lfcSC (iand ,refl (iand ,refl (Lsyl (bi2i mSetEq) Lid)))))) (!! exeqd w (aneq2d ioRC))))
		(def F local lfmGone ((k s set) (dummy y set)) class #"{y | lfmWithin k s y \/ lfmPassed k s y}")
		(theorem F lfmGoneAt ((k s y set) (bound a b v w set)) #"y ec. lfmGone k s <-> lfmWithin k s y \/ lfmPassed k s y" '(!! lvBeta a b (!! lfmGoneC v w)))
		(define gone '(!! lfmGoneAt a b c d))
		(theorem F lfmGoneStep ((k s set) (bound y2 x2 set)) #"(mz = mz /\ y2 ec. lfmGone k s) /\ iterEdge y2 x2 lfmFree -> x2 ec. lfmGone k s"
			`(Lsyl (bi2i ,gone)
				,(cases* `(Lsyl (bi1i ,gone) (Lsyl anr anl))
					(open 'anr
						(list '(v1)
							(cases* `(Lsyl lfmOneBack (iand ,(snd 'anr) ,(snd (up 2))))
								(open 'anr (list '(t) `(orld ,(ex '(t) `(iand (Lsyl ioRS (iand ,(fst (at 3 1)) ,(fst 'anr))) ,(snd 'anr))))))
								`(orrd (!! xPut w3 (! xSetS x2)
										(iand (mpbird (Lsyl (!! lfmLeftC c d) (Lsyl (bi1i mSetEq) anr)) ,(ex '(v1 y2) `(iand (iand ,(fst (at 3 1)) ,(at 2 1)) ,(snd (up 4)))))
											(Lsyl ioR0 (opsSym anr))))))))
					(open 'anr (list '(w1) `(orrd ,(ex '(w1) `(iand ,(fst 'anr) (Lsyl ioRS (iand ,(snd 'anr) ,(snd (up 2))))))))))))
		(theorem F lfmCutChain ((k s t y set)) #"lfcS k s t /\ io_chain t lfmFree y -> lfmWithin k s y \/ lfmPassed k s y"
			`(Lsyl (bi1i ,gone) (Lsyl (!! ioInd v1 y1 lfmGoneStep) (iand
					(iand (La1i mEqId) (Lsyl (bi2i ,gone)
							(orld (!! xPut v xSetS (iand (Lsyl ioR0 anr) (mpbird (Lsyl lfcSC (iand ,refl (iand anr ,refl))) ,(fst (up 1))))))))
					anr))))

		# -- The eager machine: 1 step at most, from a fine state to a fine one
		(define (rel k x y) (same k x y))
		(theorem F lfmNoTable () #"lm_clearTable mz" (foldr (λ (x p) `(!! ax_gen ,x ,p)) '(sylc absurd (La1i lnNot0) anl) '(n a e v f w)))
		(theorem F lfmEagerOnce ((s t u set)) (str (fine 6 's) " /\\ (iterEdge s t lfmEager /\\ iterEdge s u lfmEager) -> t = u")
			(open `(Lsyl anl (Lsyl (bi1i lfmEagerAt) ,(fst 'anr)))
				(list '(e1)
					(open `(Lsyl anl (Lsyl (bi1i lfmEagerAt) ,(snd (snd (up 1)))))
						(list '(e2)
							`(Lmpd ,(tr (fst (at 2 1)) (sym (fst 'anr)))
								,(snd `(Lsyl lnGoOnce (iand (iand (La1i (iani lcTableClear lfmNoTable)) (Lsyl lcClear ,(fst (up 2)))) (iand ,(snd (at 2 1)) ,(snd 'anr)))))))))))
		(theorem F lfmRunOps ((s e t set)) #"lm_runStep mz s e t -> lm_runStep lp_operations s e t" (proof (by decide (through lfcNoRow))))
		(theorem F lfmFineOn ((s t set)) (str (fine 6 's) " /\\ iterEdge s t lfmEager -> " (fine 6 't))
			(open `(Lsyl anl (Lsyl (bi1i lfmEagerAt) anr))
				(list '(e1)
					`(Lsyl klGo (iand ,(fst (up 1))
						,(cases* (snd 'anr) '(orld anr) `(orrd ,(cases* 'anr '(orld (Lsyl lfmRunOps anr)) '(orrd anr)))))))))

		# -- States in which no runner waits, as when an argument is evaluated: these waiting forms are all but `lm_kRun` and `lm_kThen`
		(define frame-tags '((0 . mz) (1 . u1) (2 . u2) (3 . (Tb1 u1)) (4 . u4) (5 . (Tb1 u2))))
		(define (tagged s) (map (λ (t) (string->symbol (str s (car t)))) frame-tags))
		(def F local lfmArgTag ((N class)) wff (foldr (λ (t s) (str "N = " (show (cdr t)) (if (equal? s "") "" (str " \\/ (" s ")")))) "" frame-tags))
		(def F local lfmArgFrame ((D class) (dummy n x set)) wff #"E. n E. x (D = pr n x /\ lfmArgTag n)")
		(theorem F lfmArgFrameC ((D E class)) #"D = E -> (lfmArgFrame D <-> lfmArgFrame E)" (proof (by congr)))
		(def F local lfmCalmRow ((i y set) (dummy d k set)) wff #"y = mz \/ E. d E. k ((k e. i /\ lfmArgFrame d) /\ y = pr d k)")
		(def F local lfmCalmRule ((dummy i y set)) class #"relationClass i y (lfmCalmRow i y)")
		(theorem F lfmCalmRowC ((i y j x set)) #"i = j /\ y = x -> (lfmCalmRow i y <-> lfmCalmRow j x)" (proof (by congr)))
		(theorem F lfmCalmRowAt ((i y set)) #"iterEdge i y lfmCalmRule <-> lfmCalmRow i y" `(!! relationAt i1 y1 @ exp @ Lsyl lfmCalmRowC (iand ,(eqs 'anl) ,(eqs 'anr))))
		(theorem F lfmCalmMore ((r s y set) (bound z set)) #"A. z (z es. r -> z ec. s) /\ lfmCalmRow r y -> lfmCalmRow s y" (proof (by decide lfmArgFrame (same lfmArgFrameC))))
		(theorem F lfmCalmMono () #"sx_mono lfmCalmRule" (grows 'lfmCalmRowAt 'lfmCalmMore))
		(def F local lfmCalmK ((K class)) wff #"sx_ind lfmCalmRule K")
		(theorem F lfmCalmKC ((K L class)) #"K = L -> (lfmCalmK K <-> lfmCalmK L)" (proof (by congr)))
		(theorem F lfmCalmAt0 ((i y set)) #"y = mz -> lfmCalmRow i y" (proof (by decide)))
		(theorem F lfmCalmEmpty () #"mz = mz -> lfmCalmK mz"
			`(sylc (!! sx_indI0c y (exp (!! iald i (Lsyl (bi2i lfmCalmRowAt) (Lsyl lfmCalmAt0 anr))))) Lid (La1i ,(num-set 0))))
		(define F
			(add-theorem F 'lfmCalmFrom '((d k x1 j1 set) (bound z1 set)) #"(A. z1 (z1 es. j1 -> z1 ec. sxuOf lfmCalmRule) /\ lfmCalmRow j1 x1) /\ x1 = pr d k -> lfmCalmK k /\ lfmArgFrame d"
				'(:steps (by decide lfmCalmK lfmArgFrame (same lfmCalmKC lfmArgFrameC)))))
		(theorem F lfmCalmOf ((d k set)) #"lfmCalmK (pr d k) -> lfmCalmK k /\ lfmArgFrame d"
			`(!! sxuInv x1 j1 z1 lfmCalmMono (Lsyl (!! lfmCalmFrom z1) (iand (iand ,(fst 'anl) (Lsyl (bi1i lfmCalmRowAt) ,(snd 'anl))) anr))))
		(define F
			(add-theorem F 'lfmCalmAt '((d k x1 z1 w1 y1 i1 set))
				#"(((((((lfmCalmK k /\ lfmArgFrame d) /\ x1 = k) /\ z1 = k) /\ w1 = k) /\ y1 = pr d k) /\ x1 es. i1) /\ z1 es. i1) /\ w1 es. i1 -> lfmCalmRow i1 y1" '(:steps (by decide lfmCalmK lfmArgFrame (same lfmCalmKC lfmArgFrameC)))))
		(theorem F lfmCalmIn ((d k set)) #"lfmCalmK k /\ lfmArgFrame d -> lfmCalmK (pr d k)"
			`(!! lfrCloseAny x1 z1 w1 y1 i1 ,(tset '(d . k)) (iand anl (iand anl anl)) (Lsyl (bi2i lfmCalmRowAt) lfmCalmAt)))
		(define F (add-lifted F 'lfmCalmBy 'lfmCalmOf '(d k) (λ (on) (str "lfmCalmK (pr " (on 'd) " " (on 'k) ")")) (λ (on) (str "lfmCalmK " (on 'k) " /\\ lfmArgFrame " (on 'd)))))
		(define F
			(fold
				(λ (u t)
					(lets ((n (λ (s) (string->symbol (str s (car t))))) (tag (show (cdr t)))
							(u (add-theorem u (n 'lfmTagged) '((d x set)) (str "d = pr " tag " x -> lfmArgFrame d") '(:steps (by decide))))
							(u
								(add-theorem u (n 'lfmCalmFrame) '((x k set)) (str "lfmCalmK k -> lfmCalmK (pr (pr " tag " x) k)")
									`(!! opsUse d (La1i ,(tset (cons (car t) 'x)))
										(mpbid (Lsyl lfmCalmKC (sylc xPairEq anr ,refl)) (Lsyl lfmCalmIn (iand anl (Lsyl ,(n 'lfmTagged) anr))))))))
						(add-lifted u (n 'lfmCalmMk) (n 'lfmCalmFrame) '(x k) (λ (on) (str "lfmCalmK " (on 'k))) (λ (on) (str "lfmCalmK (pr (pr " tag " " (on 'x) ") " (on 'k) ")")))))
				F frame-tags))
		(def F local lfmCalm ((S class) (dummy a b c d e f g h set)) wff
			#"(E. e E. g E. h (S = lm_ev e g h /\ lfmCalmK h) \/ E. a E. b (S = lm_rt a b /\ lfmCalmK b)) \/ E. f E. c E. d (S = lm_ap f c d /\ lfmCalmK d)")
		(theorem F lfmCalmC ((S T class)) #"S = T -> (lfmCalm S <-> lfmCalm T)" (proof (by congr)))
		(define F
			(fold
				(λ (u row)
					(lets ((n (λ (s) (string->symbol (str s (car row))))) (xs (cadr row)) (state (λ (on) (str "lfmCalm (lm_" (caddr row) (foldr (λ (x s) (str " " (on x) s)) ")" xs))))
							(k (λ (on) (str "lfmCalmK " (on 'k)))) (id (λ (x) x)) (decided '(:steps (by decide lfmCalmK (same lfmCalmKC))))
							(u (add-theorem u (n 'lfmCalmTo) (list (append xs '(set))) (str (k id) " -> " (state id)) decided))
							(u (add-theorem u (n 'lfmCalmFor) (list (append xs '(set))) (str (state id) " -> " (k id)) decided)))
						(add-lifted (add-lifted u (n 'lfmCalmMk) (n 'lfmCalmTo) xs k state) (n 'lfmCalmBy) (n 'lfmCalmFor) xs state k)))
				F '(("Ev" (e g k) "ev") ("Rt" (a k) "rt") ("Ap" (f a k) "ap"))))
		(define F
			(fold
				(λ (u step)
					(add-theorem u (string->symbol (str "lfmCalm" (car step))) '((s t set)) (str "lfmCalm s /\\ " (cadr step) " s t -> lfmCalm t")
						`(:steps (by decide lfmCalmK lm_binds lm_isList lfmCalm (through lfmCalmBy lfmCalmByEv lfmCalmByRt lfmCalmByAp)
							(back lfmCalmEmpty lfmCalmMkEv lfmCalmMkRt lfmCalmMkAp ,@(tagged 'lfmCalmMk)) (sets lfcRecSet) (same lfmCalmKC lfmCalmC lfrBindsC lfcListC)))))
				F '(("Ev" "lm_evStep") ("Rt" "lm_rtStep") ("Ap" "lm_apStep") ("Call" "lfcCalls") ("Act" "lfcActs"))))
		(theorem F lfmCalmOn ((s t set)) #"lfmCalm s /\ iterEdge s t lfmEager -> lfmCalm t"
			(let ((is0 (λ (d) (fst (at d 1)))) (own (λ (name d p) `(Lsyl ,name (iand ,(fst (up d)) ,p)))))
				(note '(Lsyl (bi1i lfmEagerAt) anr)
					(open (fst 'anr)
						(list '(e1)
							(cases* (snd 'anr)
								(cases* 'anr
									(cases* (snd 'anr) (cases* 'anr (own 'lfmCalmEv 6 'anr) (own 'lfmCalmRt 6 'anr)) (own 'lfmCalmAp 5 'anr))
									(own 'lfmCalmCall 4 `(Lsyl lfcOutPrim (iand (iand ,(is0 3) ,(snd (at 4 1))) anr))))
								(cases* 'anr
									(own 'lfmCalmAct 4 `(Lsyl lfcOutRun (iand ,(is0 3) anr)))
									`(sylc absurd (La1i ,(ne 0 1)) (Lsyl lfcNoEnd (iand ,(is0 3) anr))))))))))
		(def F local lfmCalms ((dummy v set)) class #"{v | lfmCalm v}")
		(theorem F lfmCalmsAt ((v set) (bound a b set)) #"v ec. lfmCalms <-> lfmCalm v" '(!! lvBeta a b (Lsyl lfmCalmC (bi2i mSetEq))))
		(define calms '(!! lfmCalmsAt a b))
		(theorem F lfmCalmAll ((x y set)) #"lfmCalm x /\ io_chain x lfmEager y -> lfmCalm y"
			`(Lsyl (bi1i ,calms) (Lsyl (!! ioInd v w (Lsyl (bi2i ,calms) (Lsyl lfmCalmOn (iand (Lsyl (bi1i ,calms) ,(snd 'anl)) anr))))
				(iand (iand (La1i tru) (Lsyl (bi2i ,calms) anl)) anr))))

		# -- More of runs and their parts
		(def F local lfmWith ((x z set) (dummy v set)) class #"{v | v = x \/ v es. z}")
		(theorem F lfmWithAt ((x z v set) (bound a b set)) #"v ec. lfmWith x z <-> v = x \/ v es. z" '(!! lvBeta a b (oreqd (Lsyl Teqeq1 (bi2i mSetEq)) elemEq)))
		(define with '(!! lfmWithAt a b))
		(def F local lfmOnwardIn ((R C class) (y set) (dummy w set)) wff #"E. w (w ec. C /\ iterEdge y w R)")
		(theorem F lfmOutOnwardIn ((R C class) (y set) (bound w set)) #"lfmOnwardIn R C y -> E. w (w ec. C /\ iterEdge y w R)" 'Lid)
		(theorem F lfmPrepend ((R class) (x y set)) #"iterEdge x y R /\ run_endless R y -> run_endless R x"
			(open '(Lsyl lfmOutRuns anr)
				(list '(z)
					`(Lsyl (!! run_endlessIn v w)
						(iand (Lsyl (bi2i ,with) (orld (La1i mEqId)))
							(!! iald v (exp (Lsyl (!! lfmOutOnwardIn w)
								,(cases* `(Lsyl (bi1i ,with) anr)
										`(!! xPut u (! xSetS y) (iand (Lsyl (bi2i ,with) (orrd (mpbird (Lsyl elemEq (Lsyl (bi1i mSetEq) anr)) ,(fst (at 4 1)))))
											(mpbird (Lsyl edgeL (Lsyl (bi1i mSetEq) ,(at 2 1))) (mpbird (Lsyl edgeR (Lsyl (bi1i mSetEq) anr)) ,(fst (up 4))))))
										(open `(Lsyl lfcNext (iand ,(snd (at 3 1)) anr))
											(list '(u) (ex '(u) `(iand (Lsyl (bi2i ,with) (orrd ,(fst 'anr))) ,(snd 'anr))))))))))))))
		# A state without a step that is reached
		(def F local lfmSteps ((R class) (y set) (dummy w set)) wff #"E. w iterEdge y w R")
		(def F local lfmStuck ((R class) (x set) (dummy y set)) wff #"E. y (io_chain x R y /\ ~ lfmSteps R y)")
		(theorem F lfmStop ((R class) (x set)) #"~ run_endless R x -> lfmStuck R x"
			(cases* '(La1i (! em (lfmStuck R x))) 'anr
				`(sylc absurd anl
					(Lsyl (!! run_endlessIn v w)
						(iand (Lsyl (bi2i (!! lfmReachAt a b)) (La1i (ax_mp mEqId ioR0)))
							(!! iald v (exp (Lsyl (!! lfmOutOnwardIn w)
								,(cases* '(La1i (! em (lfmSteps R v)))
										(open 'anr
											(list '(u) (ex '(u) `(iand (Lsyl (bi2i (!! lfmReachAt a b)) (Lsyl ioRS (iand (Lsyl (bi1i (!! lfmReachAt a b)) ,(at 3 1)) anr))) anr))))
										`(sylc absurd ,(at 3 1) (Lsyl (!! iex v) (iand (Lsyl (bi1i (!! lfmReachAt a b)) ,(at 2 1)) anr))))))))))))
		(theorem F lfmBehindRuns ((R class) (k x y set)) #"(lfmFrames R /\ lfcS k x y) /\ run_endless R x -> run_endless R y"
			(open '(Lsyl lfmOutRuns anr)
				(list '(z)
					`(Lsyl (!! run_endlessIn v w)
						(iand (Lsyl (bi2i (!! lfmAboveAt a b)) (!! xPut v1 xSetS (!! xPut x1 (! xSetS x)
									(iand ,(at 2 1) (iand (mpbird (Lsyl elemEq (Lsyl (bi1i mSetEq) anr)) ,(fst (at 3 1)))
										(Lsyl ioRS (iand (Lsyl ioR0 (opsSym anr))
											(mpbird (Lsyl edgeR (Lsyl (bi1i mSetEq) ,(at 2 1))) (Lsyl lfmOnIn ,(snd (fst (up 3))))))))))))
							(!! iald v (exp (Lsyl lfmAboveStep (iand (iand ,(fst (fst (up 2))) (Lsyl lfmDownOn ,(snd (at 2 1)))) anr)))))))))
		(def F local lfmReachOn ((R class) (k t x set) (dummy y set)) wff #"E. y (io_chain t R y /\ lfcS k x y)")
		(theorem F lfmReachOnC ((R class) (k t a b set) (bound y set)) #"a =s b -> (lfmReachOn R k t a <-> lfmReachOn R k t b)"
			`(!! exeqd y (aneq2d (Lsyl lfcSC (iand ,refl (iand (Lsyl (bi2i mSetEq) Lid) ,refl))))))
		(def F local lfmReachOns ((R class) (k t set) (dummy v set)) class #"{v | lfmReachOn R k t v}")
		(theorem F lfmReachOnAt ((R class) (k t x set) (bound a b c set)) #"x ec. lfmReachOns R k t <-> lfmReachOn R k t x" '(!! lvBeta a b (!! lfmReachOnC c)))
		(define reach-on '(!! lfmReachOnAt a b c))
		(theorem F lfmChainOn ((R class) (k s t x set)) #"(lfmFrames R /\ lfcS k s t) /\ io_chain s R x -> lfmReachOn R k t x"
			`(Lsyl (bi1i ,reach-on)
				(Lsyl
					(!! ioInd v1 w1 (Lsyl (bi2i ,reach-on)
							,(open `(Lsyl (bi1i ,reach-on) ,(snd 'anl))
									(list '(y1)
										(open `(Lsyl lfmFrame (iand ,(fst (fst (up 1))) (iand ,(snd 'anr) ,(snd (up 1)))))
											(list '(y2) (ex '(y2) `(iand (Lsyl ioRS (iand ,(fst (at 2 1)) ,(fst 'anr))) ,(snd 'anr)))))))))
					(iand (iand ,(fst 'anl) (Lsyl (bi2i ,reach-on) (!! xPut y1 (! xSetS t) (iand (Lsyl ioR0 anr) (mpbird (Lsyl lfcSC (iand ,refl (iand ,refl anr))) ,(snd (fst (up 1)))))))) anr))))

		# -- The eager run of an argument. A state is good if it has a value, or a step, or an action that the platform is asked for
		(def F local lfmActs ((S class) (dummy a k n set)) wff #"E. n E. a E. k S = lm_rt (lm_one (la_op n a)) (pr lm_kRun k)")
		(def F local lfmGoes ((S class) (dummy w x set)) wff #"E. x E. w (x = S /\ iterEdge x w lfmEager)")
		(def F local lfmGood ((S class)) wff #"(lfcEnd S \/ lfmGoes S) \/ lfmActs S")
		(theorem F lfmGoodC ((S T class)) #"S = T -> (lfmGood S <-> lfmGood T)" (proof (by congr)))
		(def F local lfmOk ((s set) (dummy x set)) wff #"A. x (io_chain s lfmEager x -> lfmGood x)")
		(theorem F lfmOkAt ((s x set)) #"lfmOk s /\ io_chain s lfmEager x -> lfmGood x"
			(inst '(x1) '(x) 'anl (λ (p) `(mpbid (Lsyl lfmGoodC anr) (Lmpd (mpbird (Lsyl ioRC (Lsyl (bi1i mSetEq) anr)) ,(snd (up 1))) ,p)))))
		(theorem F lfmEagerStep ((s t set)) #"lfcMoves s t /\ ~ t = mz -> iterEdge s t lfmEager" '(bi2i lfmEagerAt))
		(def F local lfmBackE ((k s y set) (dummy x set)) wff #"E. x (iterEdge s x lfmEager /\ lfcS k x y)")
		(theorem F lfmEagerBack ((k s t y set)) #"(lfcS k s t /\ ~ lfcEnd s) /\ iterEdge t y lfmEager -> lfmBackE k s y"
			(open '(Lsyl lfcMoveBack (anim2 (bi1i lfmEagerAt)))
				(list '(x) (ex '(x) `(iand (Lsyl lfmEagerStep (iand ,(fst 'anr) (Lsyl lfmNotDoneL ,(snd 'anr)))) ,(snd 'anr))))))
		(theorem F lfmToEmpty ((k u x1 j1 set) (bound z1 set)) #"(A. z1 (z1 es. j1 -> z1 ec. sxuOf (lfcRule k)) /\ lfcRow k j1 x1) /\ x1 = pr mz (pr u mz) -> u = mz"
			(proof (by decide lfcFrame lfcEnd (same lfcFrameC lfcEndC))))
		(theorem F lfmOfToEmpty ((k u set)) #"lfcK k u mz -> u = mz"
			`(!! sxuInv x1 j1 z1 lfcMono (Lsyl (!! lfmToEmpty z1) (iand (iand ,(fst 'anl) (Lsyl (bi1i lfcRowAt) ,(snd 'anl))) anr))))
		(define F (add-lifted F 'lfmByToEmpty 'lfmOfToEmpty '(k u) (λ (on) (str "lfcK " (on 'k) " " (on 'u) " mz")) (λ (on) (str (on 'u) " = mz"))))
		(theorem F lfmEndOfAt ((k s t set)) #"(lfcS k s t /\ lfcTo s) /\ lfcEnd t -> lfcEnd s"
			(proof (by decide lfcK lfcS lfcTo (through lfcOfMarked lfmByToEmpty) (same lfcKC lfcSC lfcToC))))
		(theorem F lfmEndOf ((k s t set)) #"lfcS k s t /\ lfcEnd t -> lfcEnd s" '(Lsyl lfmEndOfAt (anim1 (iand Lid (La1i lfcOfTo)))))
		(theorem F lfmActsOfAt ((k s t set)) #"((lfcS k s t /\ lfcTo s) /\ ~ lfcEnd s) /\ lfmActs t -> lfmActs s"
			(proof (by decide lfcEnd lfcK lfcS lfcTo (through lfcOfMarked lfcByPush) (back lfcBackEnd) (same lfcEndC lfcKC lfcSC lfcToC))))
		(theorem F lfmActsOf ((k s t set)) #"(lfcS k s t /\ ~ lfcEnd s) /\ lfmActs t -> lfmActs s"
			`(Lsyl lfmActsOfAt (anim1 (iand (iand anl (La1i lfcOfTo)) anr))))
		(theorem F lfmNoAct ((s set)) #"lfmCalm s /\ lfmActs s -> mz = u1"
			(proof (by decide lfmCalm lfmCalmK (through lfmCalmBy lfmCalmByRt) (same lfmCalmC lfmCalmKC))))
		(theorem F lfmArgStarts ((s t a b g k set)) #"s = lm_ev (lm_arg a b) g k /\ t = lm_ev a g (pr (lm_kArg b g) k) -> lfcMoves s t" (proof (by decide)))
		(def F local lfmTaken ((B C G K W class) (dummy v set)) wff #"E. v (C = lm_one v /\ W = lm_ev B G (pr (lm_kRest v) K))")
		(theorem F lfmArgEnds ((c b g k y w set)) #"y = lm_rt c (pr (lm_kArg b g) k) /\ lfcMoves y w -> lfmTaken b c g k w" (proof (by decide lm_binds lm_isList)))
		(theorem F lfmArgWaits ((c b g k y set)) #"y = lm_rt c (pr (lm_kArg b g) k) /\ (lfcEnd y \/ lfmActs y) -> mz = u1" (proof (by decide)))
		(theorem F lfmCalmStart ((a g x set)) #"x = lm_ev a g mz -> lfmCalm x"
			(proof (by decide lfmCalm lfmCalmK (back lfmCalmEmpty lfmCalmMkEv) (same lfmCalmC lfmCalmKC))))
		# A gives a value v in G, and S goes on with it to B
		(def F local lfmArgDone ((a b g k s set) (dummy v x y t set)) wff
			#"E. v E. x E. y E. t (((x = lm_ev a g mz /\ y = lm_rt (lm_one v) mz) /\ io_chain x lfmEager y) /\ (t = lm_ev b g (pr (lm_kRest v) k) /\ lfmFar lfmEager s t))")
		(theorem F lfmArg ((s a b g k set)) #"(lfmOk s /\ ~ run_endless lfmEager s) /\ s = lm_ev (lm_arg a b) g k -> lfmArgDone a b g k s"
			# facts: 1 x, 2 j, 3 u, 4 u is x with j behind, 5 the step to u, 6 y, 7 z, y with j behind, 8 z is good, 9 whether y is an end
			(let ((given (λ (n) (up n))) (z-goes (λ (n) `(mpbid (Lsyl edgeL (Lsyl (bi1i mSetEq) ,(fst (at n n)))) ,(snd (at n n))))) (never (λ (p) `(sylc absurd (La1i ,(ne 0 1)) ,p))))
				`(!! opsUse x (La1i ,(tset '(0 a g . 0))) (!! opsUse j (La1i ,(tset '((2 b . g) . k))) (!! opsUse u (La1i ,(tset '(0 a g (2 b . g) . k)))
					,(note
							`(mpbird (Lsyl lfcSC (iand ,refl (iand ,(at 3 1) ,(tr (at 3 3) `(sylc xPairEq ,refl (sylc xPairEq ,refl (sylc xPairEq ,refl ,(sym (at 3 2)))))))))
								(La1i (ax_mp mEqId lfmEvAt)))
							(note `(Lsyl lfmEagerStep (iand (Lsyl lfmArgStarts (iand ,(snd (given 4)) ,(at 4 3))) (Lsyl lfmNotDone ,(at 4 4))))
								(open
									`(Lsyl lfmStop (sylc con3
											(exp (Lsyl lfmPrepend (iand ,(at 6 5) (Lsyl lfmBehindRuns (iand (iand (La1i lfmEagerFrames) ,(at 6 4)) anr)))))
											,(snd (fst (given 5)))))
									(list '(y)
										(open `(Lsyl lfmChainOn (iand (iand (La1i lfmEagerFrames) ,(at 6 4)) ,(fst (at 6 6))))
											(list '(z)
												(note
													`(Lsyl lfmOkAt (iand ,(fst (fst (given 7)))
														(Lsyl (! lfmTrans _ _ u _) (iand (Lsyl ioRS (iand (La1i (ax_mp mEqId ioR0)) ,(at 7 5))) ,(fst (at 7 7))))))
													(cases* '(La1i (! em (lfcEnd y)))
														(open (at 9 9)
															(list '(c)
																(note
																	(tr `(Lsyl lfcAtEnd (iand (iand (La1i lfcOfTo) ,(snd (at 10 7))) ,(at 10 10)))
																		`(sylc xPairEq ,refl (sylc xPairEq ,refl ,(at 10 2))))
																	(cases* (at 11 8)
																		(cases* 'anr
																			(never `(Lsyl lfmArgWaits (iand ,(at 13 11) (orld anr))))
																			(open 'anr
																				(list '(x1 w1)
																					(open `(Lsyl lfmArgEnds (iand ,(at 14 11) (Lsyl anl (Lsyl (bi1i lfmEagerAt) ,(z-goes 14)))))
																						(list '(v)
																							(ex '(v x y w1)
																								`(iand
																									(iand (iand ,(at 15 1) ,(tr (at 15 10) `(sylc xPairEq ,refl (sylc xPairEq ,(fst (at 15 15)) ,refl)))) ,(fst (at 15 6)))
																									(iand ,(snd (at 15 15))
																										,(ex '(u) `(iand ,(at 15 5) (Lsyl ioRS (iand ,(fst (at 15 7)) (mpbid (Lsyl edgeL (Lsyl (bi1i mSetEq) ,(fst (at 15 14)))) ,(snd (at 15 14)))))))))))))))
																		(never `(Lsyl lfmArgWaits (iand ,(at 12 11) (orrd anr))))))))
														(cases* (at 9 8)
															(cases* 'anr
																`(sylc absurd ,(at 11 9) (Lsyl lfmEndOf (iand ,(snd (at 11 7)) anr)))
																(open 'anr
																	(list '(x1 w1)
																		(open `(Lsyl lfmEagerBack (iand (iand ,(snd (at 12 7)) ,(at 12 9)) ,(z-goes 12)))
																			(list '(x2) `(sylc absurd ,(snd (at 13 6)) ,(ex '(x2) (fst 'anr))))))))
															(never
																`(Lsyl lfmNoAct (iand (Lsyl lfmCalmAll (iand (Lsyl lfmCalmStart ,(at 10 1)) ,(fst (at 10 6))))
																	(Lsyl lfmActsOf (iand (iand ,(snd (at 10 7)) ,(at 10 9)) anr)))))))))))))))))))

		# -- An eager run that gives a value is the only one from there
		(theorem F lfmChainMore ((R Q class) (x y set) (bound v w set) (h #"iterEdge v w R -> iterEdge v w Q")) #"io_chain x R y -> io_chain x Q y"
			`(Lsyl (bi1i (!! lfmReachAt a b)) (Lsyl (!! ioInd v w (Lsyl (bi2i (!! lfmReachAt a b)) (Lsyl ioRS (iand (Lsyl (bi1i (!! lfmReachAt a b)) ,(snd 'anl)) (Lsyl h anr)))))
				(iand (iand (La1i tru) (Lsyl (bi2i (!! lfmReachAt a b)) (La1i (ax_mp mEqId ioR0)))) Lid))))
		(theorem F lfmEagerQuiet ((x y set)) #"io_chain x lfmEager y -> io_chain x (lm_quiet lp_table) y"
			'(!! lfmChainMore v w (Lsyl (bi2i (!! lmQuietAt e)) (Lsyl anl (bi1i lfmEagerAt)))))
		(theorem F lfmDeadE ((s t set)) #"s = mz /\ lfcMoves s t -> mz = u1" (proof (by decide lm_binds lm_isList)))
		(def F local lfmAlive ((x set) (dummy v set)) class #"{v | v = mz \/ io_chain x lfmEager v}")
		(theorem F lfmAliveAt ((x v set) (bound a b set)) #"v ec. lfmAlive x <-> v = mz \/ io_chain x lfmEager v" '(!! lvBeta a b (oreqd (Lsyl Teqeq1 (bi2i mSetEq)) ioRC)))
		(define alive-at '(!! lfmAliveAt a b))
		(theorem F lfmQuietEager ((x y set)) #"io_chain x (lm_quiet lp_table) y -> y = mz \/ io_chain x lfmEager y"
			`(Lsyl (bi1i ,alive-at)
				(Lsyl
					(!! ioInd v w (Lsyl (bi2i ,alive-at)
							,(cases* '(La1i (! em (wceq (cv w) (mz))))
									'(orld anr)
									(cases* `(Lsyl (bi1i ,alive-at) ,(snd (fst (up 1))))
										`(sylc absurd (La1i ,(ne 0 1)) (Lsyl lfmDeadE (iand anr (Lsyl (bi1i (!! lmQuietAt e)) ,(snd (up 2))))))
										`(orrd (Lsyl ioRS (iand anr (Lsyl lfmEagerStep (iand (Lsyl (bi1i (!! lmQuietAt e)) ,(snd (up 2))) ,(at 2 1))))))))))
					(iand (iand (La1i tru) (Lsyl (bi2i ,alive-at) (orrd (La1i (ax_mp mEqId ioR0))))) Lid))))
		(theorem F lfmEndMoves ((s t set)) #"lfcEnd s /\ lfcMoves s t -> mz = u1" (proof (by decide lm_binds lm_isList)))
		(theorem F lfmEndStuck ((s t set)) #"lfcEnd s /\ iterEdge s t lfmEager -> mz = u1" '(Lsyl lfmEndMoves (anim2 (Lsyl anl (bi1i lfmEagerAt)))))
		# What is fine and still goes to E
		(def F local lfmToward ((e v set)) wff (str (fine 6 'v) " /\\ io_chain v lfmEager e"))
		(theorem F lfmTowardC ((e v w set)) #"v =s w -> (lfmToward e v <-> lfmToward e w)" `(aneqd (Lsyl sx_indCong (sylc xPairEq ,refl (bi2i mSetEq))) lfmFromC))
		(def F local lfmTowards ((e set) (dummy v set)) class #"{v | lfmToward e v}")
		(theorem F lfmTowardAt ((e v set) (bound a b set)) #"v ec. lfmTowards e <-> lfmToward e v" '(!! lvBeta a b lfmTowardC))
		(define toward '(!! lfmTowardAt a b))
		(theorem F lfmTowardOn ((e v w set)) #"(lfcEnd e /\ lfmToward e v) /\ iterEdge v w lfmEager -> lfmToward e w"
			`(iand (Lsyl lfmFineOn (iand ,(fst (snd 'anl)) anr))
				,(cases* `(Lsyl lfmHead ,(snd (snd 'anl)))
					`(sylc absurd (La1i ,(ne 0 1)) (Lsyl lfmEndStuck (iand ,(fst (fst (up 1))) (mpbird (Lsyl edgeL (Lsyl (bi1i mSetEq) anr)) ,(snd (up 1))))))
					(open 'anr
						(list '(u)
							`(mpbid (Lsyl lfmFromC (Lsyl (bi1i mSetEq) (Lsyl lfmEagerOnce (iand ,(fst (snd (fst (up 2)))) (iand ,(fst 'anr) ,(snd (up 2))))))) ,(snd 'anr)))))))
		(theorem F lfmStillTo ((s e x set)) #"(lfcEnd e /\ lfmToward e s) /\ io_chain s lfmEager x -> lfmToward e x"
			`(Lsyl (bi1i ,toward) (Lsyl (!! ioInd v w (Lsyl (bi2i ,toward) (Lsyl lfmTowardOn (iand (iand ,(fst 'anl) (Lsyl (bi1i ,toward) ,(snd 'anl))) anr))))
					(iand (iand ,(fst 'anl) (Lsyl (bi2i ,toward) ,(snd 'anl))) anr))))
		(theorem F lfmOkTo ((s e set)) #"lfcEnd e /\ lfmToward e s -> lfmOk s"
			`(!! iald x (exp ,(note '(Lsyl lfmStillTo Lid)
						(cases* `(Lsyl lfmHead ,(snd 'anr))
							`(orld (orld (mpbid (Lsyl lfcEndC anr) ,(fst (fst (up 2))))))
							(open 'anr (list '(u) `(orld (orrd (!! xPut x1 xSetS (!! xPut u1 (! xSetS u) (iand ,(at 2 1)
													(mpbird (Lsyl edgeL (Lsyl (bi1i mSetEq) ,(at 2 1))) (mpbird (Lsyl edgeR (Lsyl (bi1i mSetEq) anr)) ,(fst (at 3 1))))))))))))))))
		(def F local lfmNextRun ((R class) (x set) (dummy w set)) wff #"E. w (iterEdge x w R /\ run_endless R w)")
		(theorem F lfmRunNext ((R class) (x set)) #"run_endless R x -> lfmNextRun R x"
			(open '(Lsyl lfmOutRuns Lid)
				(list '(z) (open `(Lsyl lfcNext (iand ,(snd 'anr) ,(fst 'anr)))
						(list '(u) (ex '(u) `(iand ,(snd 'anr) (Lsyl (!! lfmToRuns z) (iand ,(fst 'anr) ,(snd (at 2 1)))))))))))
	))
