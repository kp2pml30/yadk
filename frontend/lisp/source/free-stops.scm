# No run of the free machine from what is related to an eager state is endless, if the eager one goes on well and ends
(define-library (frontend lisp source free-stops)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core form) def-text)
		(frontend sx text terms)
		(only (frontend sx source tac) tset inst)
		(only (frontend lisp source fine) add-theorem fine)
		(only (frontend lisp source free-relation) same add-related)
		(prefix (only (frontend lisp source free-partial) F) frontend/lisp/source/free-partial:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/source/free-stops"))
		(import-unit F frontend/lisp/source/free-partial:F)
		(define (same-on a b) `(Lsyl sx_indCong (sylc xPairEq ,refl (sylc xPairEq ,a ,b))))
		(define (never p) `(sylc absurd (La1i ,(ne 0 1)) ,p))

		# -- What else is taken from the simulation as long as it isn't proved: where the eager state asks the platform, the free one has no
		# quiet step of its own; and states related to 1 eager state can't look at suspensions without an end, each look putting a head form there
		(def F local lfqWait ((S Z T class)) wff (str (same 6 'S 'Z) " /\\ lfmActs Z -> ~ lfcMoves S T"))
		(def F local lfqWaits ((dummy s z t set)) wff #"A. s A. z A. t lfqWait s z t")
		(theorem F lfqWaitC ((S Z T A B C class)) #"S = A /\ (Z = B /\ T = C) -> (lfqWait S Z T <-> lfqWait A B C)" (proof (by congr)))
		(theorem F lfqWaited ((s z t set)) (str "lfqWaits /\\ (" (same 6 's 'z) " /\\ lfmActs z) -> ~ lfcMoves s t")
			(inst '(s1 z1 t1) '(s z t) 'anl (λ (p) `(Lmpd ,(snd (up 3)) (mpbid (Lsyl lfqWaitC (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))) ,p)))))
		(def F local lfqLooked ((S T class) (dummy e g v set)) wff #"E. e E. g E. v (lfcHead v /\ lf_looks (lf_sus e g) v S T)")
		(def F local lfqLook ((Z class) (dummy s t set)) class (str "relationClass s t ((" (same 6 's 'Z) " /\\ " (same 6 't 'Z) ") /\\ lfqLooked s t)"))
		(theorem F lfqLookedC ((S T A B class)) #"S = A /\ T = B -> (lfqLooked S T <-> lfqLooked A B)" (proof (by congr)))
		(theorem F lfqLookAt ((z s t set)) (str "iterEdge s t (lfqLook z) <-> (" (same 6 's 'z) " /\\ " (same 6 't 'z) ") /\\ lfqLooked s t")
			`(!! relationAt a b (exp (aneqd (aneqd ,(same-on (eqs 'anl) refl) ,(same-on (eqs 'anr) refl)) (Lsyl lfqLookedC (iand ,(eqs 'anl) ,(eqs 'anr)))))))
		(def F local lfqLooks ((dummy s z set)) wff #"A. s A. z ~ run_endless (lfqLook z) s")
		(def F local lfqGiven () wff #"(lfpMatches /\ lfpPlaces) /\ (lfqWaits /\ lfqLooks)")

		# -- Z is a trap if it goes on well and something related to it runs without an end
		(def F local lfqEndless ((z set) (dummy s set)) wff (str "E. s (" (same 6 's 'z) " /\\ run_endless lfmFree s)"))
		(def F local lfqTrap ((z set)) wff #"lfmOk z /\ lfqEndless z")
		(def F local lfqMore ((z set) (dummy w set)) wff #"E. w (lfmFar (lfmDown lfmEager) z w /\ lfqTrap w)")
		(theorem F lfqOkC ((s t set)) #"s =s t -> (lfmOk s <-> lfmOk t)" '(!! aleqd x (imeq1d lfmFromC)))
		(theorem F lfqTrapC ((s t set)) #"s =s t -> (lfqTrap s <-> lfqTrap t)" `(aneqd lfqOkC (!! exeqd s1 (aneq1d ,(same-on refl '(bi2i mSetEq))))))
		(theorem F lfqMoreOf ((z w t set)) (str "lfmFar (lfmDown lfmEager) z w /\\ (lfmOk w /\\ (" (same 6 't 'w) " /\\ run_endless lfmFree t)) -> lfqMore z")
			`(!! xPut w1 (! xSetS w) (iand
				,(open (fst (up 1)) (list '(v) (ex '(v) `(iand ,(fst 'anr) (mpbird (Lsyl ioRC (Lsyl (bi1i mSetEq) ,(at 2 1))) ,(snd 'anr))))))
				(mpbird (Lsyl lfqTrapC (Lsyl (bi1i mSetEq) anr))
					(iand ,(fst (snd (up 1)))
						(!! xPut s1 (! xSetS t) (iand (mpbird ,(same-on 'anr refl) ,(fst (snd (snd (up 2))))) (mpbird (Lsyl lfpOnC (Lsyl (bi1i mSetEq) anr)) ,(snd (snd (snd (up 2))))))))))))
		(theorem F lfqOkOn ((s t set)) #"lfmOk s /\ io_chain s lfmEager t -> lfmOk t"
			`(!! iald x (exp (Lsyl lfmOkAt (iand ,(fst (up 1)) (Lsyl lfmTrans (iand ,(snd (up 1)) anr)))))))
		# a part of what goes on well does so
		(theorem F lfqGoesOf ((s t set)) #"iterEdge s t lfmEager -> lfmGoes s"
			`(!! xPut x xSetS (!! xPut w (! xSetS t) (iand ,(at 2 1) (mpbird (Lsyl edgeL (Lsyl (bi1i mSetEq) ,(at 2 1))) (mpbird (Lsyl edgeR (Lsyl (bi1i mSetEq) anr)) ,(up 2)))))))
		(theorem F lfqGoodPart ((k s t set)) #"lfcS k s t /\ lfmGood t -> lfmGood s"
			(cases* '(La1i (! em (lfcEnd s)))
				'(orld (orld anr))
				(cases* (snd (up 1))
					(cases* 'anr
						`(orld (orld (Lsyl lfmEndOf (iand ,(fst (up 3)) anr))))
						(open 'anr
							(list '(x w)
								(open `(Lsyl lfmEagerBack (iand (iand ,(fst (up 4)) ,(at 4 1)) (mpbid (Lsyl edgeL (Lsyl (bi1i mSetEq) ,(fst 'anr))) ,(snd 'anr))))
									(list '(y) `(orld (orrd (Lsyl lfqGoesOf ,(fst 'anr)))))))))
					`(orrd (Lsyl lfmActsOf (iand (iand ,(fst (up 2)) ,(at 2 1)) anr))))))
		(theorem F lfqOkPart ((k s t set)) #"lfcS k s t /\ lfmOk t -> lfmOk s"
			`(!! iald x (exp ,(open `(Lsyl lfmChainOn (iand (iand (La1i lfmEagerFrames) ,(fst (up 1))) anr))
						(list '(y) `(Lsyl lfqGoodPart (iand ,(snd 'anr) (Lsyl lfmOkAt (iand ,(snd (up 2)) ,(fst 'anr))))))))))

		# -- Down in the eager run
		(theorem F lfqDowns ((R class) (s y set)) #"io_chain s R y -> io_chain s (lfmDown R) y" '(!! lfmChainMore v w (Lsyl lfmDownIn (iand Lid (orld (La1i mEqId))))))
		(theorem F lfqFarDown ((R class) (s y set)) #"lfmFar R s y -> lfmFar (lfmDown R) s y"
			(open 'Lid (list '(t) `(Lsyl lfpFarOf (iand (Lsyl lfmDownIn (iand ,(fst 'anr) (orld (La1i mEqId)))) (Lsyl lfqDowns ,(snd 'anr)))))))
		(theorem F lfqFarPart ((R class) (k s t x set)) #"iterEdge s t R /\ lfcS k x t -> lfmFar (lfmDown R) s x"
			`(Lsyl lfpFarOf (iand
					(Lsyl lfmDownIn (iand anl (orrd (!! xPut x1 xSetS (!! xPut y1 xSetS (!! xPut k1 (! xSetS k)
									(iand (iand ,(at 3 1) ,(at 3 2)) (mpbird (Lsyl lfcSC (iand anr (iand ,(at 3 1) ,(at 3 2)))) ,(snd (up 3))))))))))
					(La1i (ax_mp mEqId ioR0)))))
		(theorem F lfqOne ((R class) (s t set)) #"iterEdge s t R -> io_chain s R t" '(Lsyl ioRS (iand (La1i (ax_mp mEqId ioR0)) Lid)))
		(def F local lfqFines ((dummy v set)) class (str "{v | " (fine 6 'v) "}"))
		(theorem F lfqFineAt ((v set) (bound a b set)) (str "v ec. lfqFines <-> " (fine 6 'v)) `(!! lvBeta a b (Lsyl sx_indCong (sylc xPairEq ,refl (bi2i mSetEq)))))
		(define fines '(!! lfqFineAt a b))
		(theorem F lfqFineTo ((x y set)) (str (fine 6 'x) " /\\ io_chain x lfmEager y -> " (fine 6 'y))
			`(Lsyl (bi1i ,fines) (Lsyl (!! ioInd v w (Lsyl (bi2i ,fines) (Lsyl lfmFineOn (iand (Lsyl (bi1i ,fines) ,(snd 'anl)) anr)))) (iand (iand (La1i tru) (Lsyl (bi2i ,fines) anl)) anr))))

		# -- An expression that may be a suspension has no endless run, and its value is right
		(theorem F lfqStops ((c g x set)) #"x = lm_ev c g mz /\ ~ run_endless lfmFree x -> lfrStops c g"
			`(!! iald s (exp (sylc con3 (exp (Lsyl lfmFreeRuns (mpbid (Lsyl lfcOnC (Lsyl (bi1i mSetEq) ,(tr (at 2 1) (sym (fst (up 2)))))) anr))) ,(snd (up 1))))))
		(theorem F lfqStopped ((c g x set)) #"lfrStops c g /\ x = lm_ev c g mz -> ~ run_endless lfmFree x"
			(inst '(s) '(x) 'anl
				(λ (p) `(sylc con3 (exp (mpbird (Lsyl lfcOnC (Lsyl (bi1i mSetEq) ,(at 2 1))) (Lsyl lfmRunsFree anr))) (Lmpd ,(tr (at 1 1) (snd (up 1))) ,p)))))
		(theorem F lfqLikeStops ((c g u set)) #"lfrLikeSus c g u -> lfrStops c g" (open 'Lid (list '(h) (snd (snd (fst 'anr))))))
		(theorem F lfqValue ((c g u x b y set))
			(str "((lfpMatches /\\ lfpPlaces) /\\ (lfrLikeSus c g u /\\ x = lm_ev c g mz)) /\\ (y = lm_rt b mz /\\ io_chain x lfmFree y) -> " (same 0 'b '(lm_one u)))
			(open `(Lsyl lfpSusRuns ,(fst (snd 'anl)))
				(list '(x1 z1)
					(cases* `(Lsyl lfpRightOne (iand (iand (mpbid ,(same-on (tr (fst (fst 'anr)) (sym (snd (snd (fst (up 1)))))) refl) ,(snd (fst 'anr))) ,(snd 'anr)) ,(snd (up 1))))
						'anr
						`(sylc absurd (Lsyl lfpPartial (iand ,(fst (fst (up 2))) (Lsyl lfqStopped (iand (Lsyl lfqLikeStops ,(fst (snd (fst (up 2))))) ,(snd (snd (fst (up 2)))))))) anr)))))
		(def F local lfqAfter ((k x set) (dummy w b c u set)) wff
			#"E. w E. b E. c E. u (((c = lm_rt b mz /\ u = lm_rt b k) /\ io_chain x lfmFree c) /\ ((iterEdge u w lfmFree /\ ~ lfcWakes u w) /\ run_endless lfmFree w))")
		(theorem F lfqLeft ((k x set)) #"lfmLeaves k x -> lfqAfter k x"
			(open 'Lid
				(list '(w)
					(open (fst 'anr)
						(list '(c u)
							(open (fst (snd (fst 'anr)))
								(list '(b)
									(ex '(w b c u) `(iand (iand anr ,(fst (fst (at 3 2)))) (iand (iand ,(snd (at 3 2)) (Lsyl lfpOffNo ,(snd (fst (at 3 2))))) ,(snd (at 3 1))))))))))))

		# -- The cases of a step from S to T, after which the run is endless
		(define (case-of x like)
			(str "((lfqGiven /\\ (lfmOk z /\\ ~ run_endless lfmEager z)) /\\ (" (same 6 's 'z) " /\\ run_endless lfmFree t)) /\\ (iterEdge s t lfmFree /\\ " x ") -> " like))
		(define (given d) (fst (fst (fst (up d)))))
		(define (right d) (fst (given d)))
		(define (ok d) (fst (snd (fst (fst (up d))))))
		(define (calm d) (snd (snd (fst (fst (up d))))))
		(define (related d) (fst (snd (fst (up d)))))
		(define (endless d) (snd (snd (fst (up d)))))
		(define (edge d) (fst (snd (up d))))
		(define (step d) (snd (snd (up d))))
		(define (more far ok rel runs) `(Lsyl lfqMoreOf (iand ,far (iand ,ok (iand ,rel ,runs)))))
		(theorem F lfqOwn ((s t z set)) (case-of "(~ lf_early s /\\ lfcMoves s t)" "lfqMore z")
			(cases* `(Lsyl lfmOkAt (iand ,(ok 0) (La1i (ax_mp mEqId ioR0))))
				(cases* 'anr
					(open 'anr
						(list '(v)
							(open `(Lsyl lfpEndL (iand ,(related 3) anr))
								(list '(b) (never `(Lsyl lfpEnded (iand anr ,(snd (step 4)))))))))
					(open 'anr
						(list '(x w)
							(note `(mpbid (Lsyl edgeL (Lsyl (bi1i mSetEq) ,(fst 'anr))) ,(snd 'anr))
								(more '(Lsyl lfqFarDown (Lsyl lfpFarOf (iand anr (La1i (ax_mp mEqId ioR0)))))
									`(Lsyl lfqOkOn (iand ,(ok 4) (Lsyl lfqOne anr)))
									`(Lsyl lfpMatched (iand ,(fst (right 4)) (iand (iand ,(related 4) anr) (iand ,(fst (step 4)) (iand ,(snd (step 4)) (Lsyl anr (Lsyl (bi1i lfmFreeAt) ,(edge 4))))))))
									(endless 4))))))
				`(sylc absurd (Lsyl lfqWaited (iand ,(fst (snd (given 1))) (iand ,(related 1) anr))) ,(snd (step 1)))))
		(theorem F lfqPassing ((s t z set)) (case-of "lfcPasses s t" "lfqMore z")
			(open `(Lsyl lfpPassOf (iand ,(related 0) ,(step 0)))
				(list '(c b g k h l)
					`(!! opsUse x (La1i ,(tset '(0 c g . 0)))
						,(cases* '(La1i (! em (run_endless (lfmFree) x)))
								# the argument runs on: so does the eager one, which S goes to with something behind it
								`(!! opsUse p (La1i ,(tset '(0 c h . 0))) (!! opsUse j (La1i ,(tset '((2 b . h) . l))) (!! opsUse u (La1i ,(tset '(0 c h (2 b . h) . l)))
									,(note
											`(mpbird (Lsyl lfcSC (iand ,refl (iand ,(at 6 4) ,(tr (at 6 6) `(sylc xPairEq ,refl (sylc xPairEq ,refl (sylc xPairEq ,refl ,(sym (at 6 5)))))))))
												(La1i (ax_mp mEqId lfmEvAt)))
											(note `(Lsyl lfmEagerStep (iand (Lsyl lfmArgStarts (iand ,(snd (fst (at 7 1))) ,(at 7 6))) (Lsyl lfmNotDone anr)))
												(more `(Lsyl lfqFarPart (iand anr ,(at 8 7)))
													`(Lsyl lfqOkPart (iand ,(at 8 7) (Lsyl lfqOkOn (iand ,(ok 8) (Lsyl lfqOne anr)))))
													`(Lsyl lfpStartAt (iand (iand ,(fst (fst (snd (at 8 1)))) ,(fst (snd (snd (at 8 1))))) (iand ,(at 8 2) ,(at 8 4))))
													(at 8 3)))))))
								(open `(Lsyl lfmArg (iand (iand ,(ok 3) ,(calm 3)) ,(snd (fst (at 3 1)))))
									(list '(v x1 y w)
										(note `(Lsyl lfpChainOf ,(snd (snd 'anr)))
											(more `(Lsyl lfqFarDown ,(snd (snd (at 5 4))))
												`(Lsyl lfqOkOn (iand ,(ok 5) anr))
												`(Lsyl lfpPassed
													(iand
														(iand ,(snd (at 5 1))
															(iand (iand ,(ex '(x1 y) `(iand ,(fst (fst (at 5 4))) (Lsyl lfmEagerQuiet ,(snd (fst (at 5 4)))))) (Lsyl lfqStops (iand ,(at 5 2) ,(at 5 3))))
																(Lsyl lfpFineRest (iand (Lsyl lfqFineTo (iand (Lsyl lfrRight6 (Lsyl lfrRightAll ,(related 5))) anr)) ,(fst (snd (at 5 4)))))))
														(iand ,(snd (fst (fst (at 5 1)))) ,(fst (snd (at 5 4))))))
												(endless 5))))))))))
		# a look: the state that looked goes on without an end, with a head form in 1 place more
		(def F local lfqNext ((z s set) (dummy w set)) wff (str "E. w ((" (same 6 'w 'z) " /\\ lfqLooked s w) /\\ run_endless lfmFree w)"))
		(theorem F lfqAsking ((s t z set)) (case-of "lfcAsks s t" "lfqNext z s")
			(open (step 0)
				(list '(c g u0)
					`(!! opsUse k (La1i ,(tset '((8 (12 c . g) . s) . 0))) (!! opsUse x (La1i ,(tset '(0 c g . 0))) (!! opsUse r (La1i ,(tset '(12 c . g))) (!! opsUse n (La1i ,(num-set 0))
						,(note `(Lsyl lfpEvAt (iand ,(at 5 3) ,(tr (snd (at 5 1)) `(sylc xPairEq ,refl (sylc xPairEq ,refl (sylc xPairEq ,refl ,(sym (at 5 2))))))))
							(cases* `(Lsyl lfmCut (iand anr ,(endless 6)))
								(open `(Lsyl lfpPlaced (iand ,(snd (right 7)) (iand ,(related 7)
												(mpbird (Lsyl lfcLooksC (iand ,(at 7 4) (iand ,(at 7 5) (iand ,refl ,refl)))) ,(fst (at 7 1))))))
									(list '(u3)
										`(sylc absurd (Lsyl lfqStopped (iand (Lsyl lfqLikeStops (Lsyl lfrOfSus (mpbid ,(same-on (at 8 4) refl) ,(fst 'anr)))) ,(at 8 3))) ,(at 8 7))))
								(open '(Lsyl lfqLeft anr)
									(list '(w b c1 u1)
										(open `(Lsyl lfpTold (iand (iand
														,(tr (snd (fst (fst 'anr))) `(sylc xPairEq ,refl (sylc xPairEq ,refl ,(tr (at 8 2) `(sylc xPairEq (sylc xPairEq ,refl (sylc xPairEq ,(sym (at 8 4)) ,refl)) ,refl)))))
														,(fst (fst (snd 'anr)))) ,(snd (fst (snd 'anr)))))
											(list '(u2)
												(open `(Lsyl lfpPlaced (iand ,(snd (right 9)) (iand ,(related 9) ,(snd 'anr))))
													(list '(u3)
														(ex '(w)
															`(iand
																(iand
																	(Lmpd
																		(Lsyl lfpOnes (iand ,(fst (fst (at 10 9)))
																			(Lsyl lfqValue (iand
																				(iand ,(right 10) (iand (Lsyl lfrOfSus (mpbid ,(same-on (at 10 4) refl) ,(fst 'anr))) ,(at 10 3)))
																				(iand ,(fst (fst (fst (at 10 8)))) ,(snd (fst (at 10 8))))))))
																		,(snd 'anr))
																	,(ex '(c g u2) `(iand ,(snd (fst (at 10 9))) (mpbid (Lsyl lfcLooksC (iand ,(at 10 4) (iand ,refl (iand ,refl ,refl)))) ,(snd (at 10 9))))))
																,(snd (snd (at 10 8))))))))))))))))))))

		# a suspension that was given back: S is then a state with its value, whose next step is no such evaluation
		(def F local lfqWoken ((z set) (dummy y w set)) wff
			(str "E. y E. w ((" (same 6 'y 'z) " /\\ (iterEdge y w lfmFree /\\ ~ lfcWakes y w)) /\\ run_endless lfmFree w)"))
		(theorem F lfqWaking ((s t z set)) (case-of "lfcWakes s t" "lfqWoken z")
			(open `(Lsyl lfpWakeOf (iand ,(related 0) ,(step 0)))
				(list '(c g k u l)
					`(!! opsUse x (La1i ,(tset '(0 c g . 0)))
						,(note `(Lsyl lfpEvAt (iand anr ,(fst (fst (at 2 1)))))
							(cases* `(Lsyl lfmCut (iand anr ,(endless 3)))
								`(sylc absurd (Lsyl lfqStopped (iand (Lsyl lfqLikeStops ,(fst (snd (at 4 1)))) ,(at 4 2))) anr)
								(open '(Lsyl lfqLeft anr)
									(list '(w b c1 u1)
										(note
											`(Lsyl lfqValue (iand
													(iand ,(right 5) (iand ,(fst (snd (at 5 1))) ,(at 5 2)))
													(iand ,(fst (fst (fst 'anr))) ,(snd (fst 'anr)))))
											(ex '(u1 w)
												`(iand
													(iand
														(Lsyl lfpWoken (iand (iand anr ,(snd (snd (at 6 1)))) (iand ,(snd (fst (fst (at 6 5)))) ,(snd (fst (at 6 1))))))
														,(fst (snd (at 6 5))))
													,(snd (snd (at 6 5))))))))))))))

		# -- Any step but that one leads down in the eager run, or to a look; and there are finitely many looks
		(theorem F lfqStep ((s t z set)) (case-of "~ lfcWakes s t" "lfqMore z \\/ lfqNext z s")
			(let ((as (λ (d x) `(iand ,(fst (up d)) (iand ,(edge d) ,x)))))
				(cases* `(Lsyl lfpKinds (Lsyl anl (Lsyl (bi1i lfmFreeAt) ,(edge 0))))
					`(orld (Lsyl lfqOwn ,(as 1 'anr)))
					(cases* 'anr
						(cases* 'anr
							(cases* 'anr `(orld (Lsyl lfqPassing ,(as 4 'anr))) `(sylc absurd ,(step 4) anr))
							`(orrd (Lsyl lfqAsking ,(as 3 'anr))))
						(never `(Lsyl lfpNoTold (iand ,(related 2) anr)))))))
		(def F local lfqWakes ((s set) (dummy t set)) wff #"E. t lfcWakes s t")
		(theorem F lfqNoWakeAt ((s w t set)) #"lfqLooked s w /\ lfcWakes w t -> mz = u1" (proof (by decide lf_inCall lf_inArgs lf_inList)))
		(def F local lfqStill ((z set) (dummy v set)) class (str "{v | (" (same 6 'v 'z) " /\\ run_endless lfmFree v) /\\ ~ lfqWakes v}"))
		(theorem F lfqWakesC ((S T A B class)) #"S = A /\ T = B -> (lfcWakes S T <-> lfcWakes A B)" (proof (by congr)))
		(theorem F lfqStillAt ((z v set) (bound a b set)) (str "v ec. lfqStill z <-> (" (same 6 'v 'z) " /\\ run_endless lfmFree v) /\\ ~ lfqWakes v")
			`(!! lvBeta a b (aneqd (aneqd ,(same-on '(bi2i mSetEq) refl) lfpOnC) (noteqd (!! exeqd t (Lsyl lfqWakesC (iand (bi2i mSetEq) ,refl)))))))
		(define still '(!! lfqStillAt a b))
		(define known "(lfqGiven /\\ (lfmOk z /\\ ~ run_endless lfmEager z))")
		(theorem F lfqToStill ((z s w set)) (str "(" (same 6 'w 'z) " /\\ lfqLooked s w) /\\ run_endless lfmFree w -> w ec. lfqStill z")
			`(Lsyl (bi2i ,still) (iand (iand ,(fst 'anl) anr) (Lsyl inot (exp ,(open 'anr (list '(t) (never `(Lsyl lfqNoWakeAt (iand ,(snd (fst (up 2))) anr))))))))))
		(theorem F lfqLooksOn ((z set)) (str known " /\\ ~ lfqMore z -> lfmAllFar (lfqLook z) (lfqStill z)")
			`(!! iald c (exp ,(note `(Lsyl (bi1i ,still) anr)
						(open `(Lsyl lfmRunNext ,(snd (fst 'anr)))
							(list '(t)
								(cases*
									`(Lsyl lfqStep (iand (iand ,(fst (up 3)) (iand ,(fst (fst (at 3 2))) ,(snd 'anr)))
											(iand ,(fst 'anr) (sylc con3 (exp ,(ex '(t) 'anr)) ,(snd (at 3 2))))))
									`(sylc absurd ,(snd (up 4)) anr)
									(open 'anr
										(list '(w)
											(ex '(w)
												`(iand (Lsyl lfqToStill anr)
													(Lsyl lfpFarOf (iand
														(Lsyl (bi2i lfqLookAt) (iand (iand ,(fst (fst (at 5 2))) ,(fst (fst 'anr))) ,(snd (fst 'anr))))
														(La1i (ax_mp mEqId ioR0)))))))))))))))
		(theorem F lfqLookC ((Y Z class) (s set)) #"Y = Z -> (run_endless (lfqLook Y) s <-> run_endless (lfqLook Z) s)" (proof (by congr)))
		(theorem F lfqLooksEnd ((s z set)) #"lfqGiven -> ~ run_endless (lfqLook z) s"
			(inst '(s1 z1) '(s z) '(Lsyl anr anr)
				(λ (p) `(sylc con3 (exp (mpbird (Lsyl lfqLookC ,(at 3 2)) (mpbird (Lsyl lfpOnC (Lsyl (bi1i mSetEq) ,(at 3 1))) anr))) ,p))))
		(theorem F lfqStillNot ((z w set)) (str "(" known " /\\ ~ lfqMore z) /\\ w ec. lfqStill z -> mz = u1")
			`(sylc absurd (Lsyl lfqLooksEnd ,(fst (fst 'anl))) (Lsyl lfmEndless (iand anr (Lsyl lfqLooksOn anl)))))
		(theorem F lfqSettles ((s t z set)) (str "(" known " /\\ ~ lfqMore z) /\\ ((" (same 6 's 'z) " /\\ (iterEdge s t lfmFree /\\ ~ lfcWakes s t)) /\\ run_endless lfmFree t) -> mz = u1")
			(cases* `(Lsyl lfqStep (iand (iand ,(fst 'anl) (iand ,(fst (fst 'anr)) ,(snd 'anr))) ,(snd (fst 'anr))))
				(never `(sylc absurd ,(snd (fst (up 1))) anr))
				(open 'anr (list '(w) `(Lsyl lfqStillNot (iand ,(fst (up 2)) (Lsyl lfqToStill anr)))))))
		(theorem F lfqTrapped ((z set)) #"(lfqGiven /\ ~ run_endless lfmEager z) /\ lfqTrap z -> lfqMore z"
			(cases* '(La1i (! em (lfqMore z)))
				'anr
				(note `(iand (iand ,(fst (fst (up 1))) (iand ,(fst (snd (up 1))) ,(snd (fst (up 1))))) anr)
					(open (snd (snd (up 2)))
						(list '(s)
							(open `(Lsyl lfmRunNext ,(snd 'anr))
								(list '(t)
									(cases* '(La1i (! em (lfcWakes s t)))
										(open `(Lsyl lfqWaking (iand (iand ,(fst (at 5 2)) (iand ,(fst (at 5 3)) ,(snd (at 5 4)))) (iand ,(fst (at 5 4)) anr)))
											(list '(y w) (never `(Lsyl lfqSettles (iand ,(at 6 2) anr)))))
										(never `(Lsyl lfqSettles (iand ,(at 5 2) (iand (iand ,(fst (at 5 3)) (iand ,(fst (at 5 4)) anr)) ,(snd (at 5 4))))))))))))))

		# -- So where the eager run goes on well and ends, no run from a related state is endless
		(def F local lfqTraps ((dummy v set)) class #"{v | ~ run_endless (lfmDown lfmEager) v /\ lfqTrap v}")
		(theorem F lfqTrapAt ((v set) (bound a b set)) #"v ec. lfqTraps <-> ~ run_endless (lfmDown lfmEager) v /\ lfqTrap v" '(!! lvBeta a b (aneqd (noteqd lfpOnC) lfqTrapC)))
		(define traps '(!! lfqTrapAt a b))
		(theorem F lfqTrapsOn () #"lfqGiven -> lfmAllFar (lfmDown lfmEager) lfqTraps"
			`(!! iald c (exp ,(note `(Lsyl (bi1i ,traps) anr)
						(open `(Lsyl lfqTrapped (iand (iand ,(fst (up 1)) (sylc con3 (exp (Lsyl lfpDownRuns anr)) ,(fst 'anr))) ,(snd 'anr)))
							(list '(w) (ex '(w) `(iand (Lsyl (bi2i ,traps) (iand (Lsyl lfpStays (iand ,(fst (at 2 1)) ,(fst 'anr))) ,(snd 'anr))) ,(fst 'anr)))))))))
		(theorem F lfqEnds ((s z set))
			(str "(lfqGiven /\\ (lfmOk z /\\ ~ run_endless lfmEager z)) /\\ " (same 6 's 'z) " -> ~ run_endless lfmFree s")
			`(Lsyl inot (exp ,(note `(sylc con3 (exp (Lsyl lfmDescend (iand (La1i lfmEagerFrames) anr))) ,(snd (snd (fst (up 1)))))
						`(sylc absurd anr (Lsyl lfmEndless (iand
							(Lsyl (bi2i ,traps) (iand anr (iand ,(fst (snd (fst (up 2))))
								(!! xPut s1 (! xSetS s) (iand (mpbird ,(same-on 'anr refl) ,(snd (up 3)))
									(mpbird (Lsyl lfpOnC (Lsyl (bi1i mSetEq) anr)) ,(at 3 1)))))))
							(Lsyl lfqTrapsOn ,(fst (fst (up 2)))))))))))
	))
