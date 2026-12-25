# The claims on eager and free runs of a text, from the steps of free-whole.scm
(define-library (frontend lisp source free-leads)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset inst)
		(only (frontend lisp source fine) add-theorem fine)
		(only (frontend lisp source free-relation) same)
		(prefix (only (frontend lisp source free-whole) F) frontend/lisp/source/free-whole:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/source/free-leads"))
		(import-unit F frontend/lisp/source/free-whole:F)
		(define (never p) `(sylc absurd (La1i ,(ne 0 1)) ,p))
		(define (parts p) `(xInjD xSetS xSetS xSetS xSetS ,p))
		(define well "(lf_wellStep lp_table lp_operations)")
		(define wells (str "(run_step " well ")"))
		(define free "(lf_step lp_table lp_operations)")
		(define frees (str "(run_step " free ")"))
		(define end (str "(y = pr s h /\\ ~ run_ub " well " s)"))
		(define along "(lf_along lp_table lp_operations r)")

		# -- The start of a text
		(theorem F lfgStart ((i p t x y s h n set))
			(str "(((lm_text i p /\\ t = lm_ev p mz (pr lm_kRun mz)) /\\ n = mz) /\\ (x = pr t n /\\ io_chain x " wells " y)) /\\ " end " -> (h = n /\\ (s = mz -> t = mz)) \\/ lfaOwn t n y")
			(note `(Lsyl lfeStartFine (iand (Lsyl ltTextFine ,(fst (fst (fst 'anl)))) ,(snd (fst (fst 'anl)))))
				`(Lsyl lfaBegins (iand (iand (iand (iand (Lsyl lfrFine6 anr) (Lsyl lfxStart ,(fst (fst (fst (up 1)))))) anr) ,(snd (fst (up 1)))) ,(snd (up 1))))))
		(theorem F lfgStartIs ((t y s h n set)) #"(h = n /\ (s = mz -> t = mz)) \/ lfaOwn t n y -> lfaIs t n y s h"
			(cases* 'Lid '(orrd (orld (orld (Lsyl lfaOverIn anr)))) '(orld (Lsyl lfaOwnAt anr))))

		# -- What the history of a free run is
		(theorem F lfgFollowsC ((h j k set)) #"j = k -> (lf_follows h j <-> lf_follows h k)"
			'(oreqd (oreqd lfhFromC (!! exeqd l (aneq1d Teqeq1))) (!! exeqd l (!! exeqd a (!! exeqd b (aneq1d (aneq2d (!! exeqd x (aneq2d lfhToC)))))))))
		(theorem F lfgFollowsIn ((h j set) (bound k a b set))
			#"(io_chain j io_adds h \/ E. k (j = pr lm_gaveUp k /\ io_chain k io_adds h)) \/ E. k E. a E. b ((lm_did k a h /\ lm_did k b j) /\ (lm_alike a b /\ ~ a = b)) -> lf_follows h j" 'Lid)
		(theorem F lfgIsSo ((t j y s h set)) #"lfaIs t j y s h /\ y = pr s h -> (lf_follows h j \/ io_chain h io_adds j) /\ (s = mz -> lf_follows h j)"
			(let ((both (λ (p) `(iand (orld ,p) (a1d ,p)))) (follows (λ (p) `(Lsyl (!! lfgFollowsIn k a b) ,p))))
				(cases* 'anl
					(both (follows '(orld (orld (Lsyl lfaAtGrows (iand anr (Lsyl anr anl)))))))
					(cases* 'anr
						(cases* 'anr
							`(iand (orrd ,(fst 'anr)) (exp ,(follows `(orld (orld (Lsyl ioR0 ,(sym (snd `(Lmpd anr ,(snd (at 2 1)))))))))))
							(both (follows `(orld (orrd ,(snd 'anr))))))
						(both (follows '(orrd anr)))))))
		(theorem F lfgIsC ((t j a b y s h set)) #"t = a /\ j = b -> (lfaIs t j y s h <-> lfaIs a b y s h)"
			`(oreqd lfaAtC
				(oreqd
					(oreqd (aneqd (Lsyl lfhToC anr) (imeq2d (aneqd (Lsyl Teqeq1 anl) (Lsyl Teqeq1 anr)))) (aneqd (Lsyl Teqeq1 anl) (!! exeqd k (aneq1d (Lsyl Teqeq1 anr)))))
					(!! exeqd l (!! exeqd c (!! exeqd d (aneq1d (aneq2d (!! exeqd x (aneq2d (Lsyl lfhToC anr)))))))))))
		(theorem F lfgSaysC ((h j k s set)) #"j = k -> ((lf_follows h j \/ io_chain h io_adds j) /\ (s = mz -> lf_follows h j) <-> (lf_follows h k \/ io_chain h io_adds k) /\ (s = mz -> lf_follows h k))"
			'(aneqd (oreqd lfgFollowsC lfhToC) (imeq2d lfgFollowsC)))
		(theorem F lfgTrace ((i p j y s h x set))
			(str "((lm_text i p /\\ x = pr (lm_ev p mz (pr lm_kRun mz)) mz) /\\ (" end " /\\ io_chain x " wells " y)) /\\ j ec. lf_limited lp_table lp_operations p -> (lf_follows h j \\/ io_chain h io_adds j) /\\ (s = mz -> lf_follows h j)")
			(open '(Lsyl (bi1i (!! xTracesAt s1 t1 x1 y1 n1)) anr)
				(list '(s1 t1 x1 y1 n1)
					`(!! opsUse n (La1i ,(num-set 0))
						,(note `(Lsyl (bi1i lfeStartAt) ,(fst (fst (at 2 1))))
							(open
								`(Lsyl (bi1i lfaRunsAt) (Lsyl (!! ioInd v w lfaRunsStep)
									(iand
										(iand ,(fst (snd (fst (up 3))))
											(Lsyl (bi2i lfaRunsAt) (!! xPut t (! xSetS s1) (!! xPut j2 (! xSetS n)
												(iand
													,(tr (fst (snd (fst (at 5 1)))) `(sylc xPairEq ,(sym (at 2 1)) (mEqTrd ,(sym (at 4 1)) ,(sym 'anr))))
													(mpbird (Lsyl lfgIsC (iand ,(at 2 1) anr))
														(Lsyl lfgStartIs (Lsyl lfgStart (iand
															(iand (iand (iand ,(fst (fst (fst (up 5)))) ,(at 3 1)) ,(at 4 1))
																(iand ,(tr (snd (fst (fst (up 5)))) `(sylc xPairEq ,(sym (at 3 1)) ,(sym (at 4 1)))) ,(snd (snd (fst (up 5))))))
															,(fst (snd (fst (up 5)))))))))))))
										,(ex '(n1) (snd (at 3 1))))))
								(list '(t j2)
									(note `(Lsyl lfgIsSo (iand ,(snd 'anr) ,(fst (fst (snd (fst (up 4)))))))
										`(mpbird (Lsyl lfgSaysC ,(snd (parts (tr2 (snd (snd (fst (at 5 1)))) (fst (at 2 1)))))) anr)))))))))

		# -- No free run goes on forever before the last event A of the eager one, whose history was R there
		(theorem F lfgEnds ((t j y set)) #"lfaOwn t j y -> ~ run_endless lfmFree t"
			(open 'Lid
				(list '(z)
					(open (snd 'anr)
						(list '(e f u c)
							`(Lsyl lfkStops (iand (Lsyl lfsOkEnds (iand (Lsyl lfdHalts ,(snd (fst 'anr))) (iand ,(snd (fst (at 2 1))) ,(fst (fst 'anr))))) ,(fst (fst (fst (at 2 1)))))))))))
		(theorem F lfgAlongAt ((r v w set) (bound s k set))
			(str "iterEdge v w " along " <-> iterEdge v w " frees " /\\ E. s E. k (w = pr s k /\\ io_chain k io_adds r)")
			'(!! relationAt a b (exp (aneqd (bitrd (Lsyl edgeL anl) (Lsyl edgeR anr)) (!! exeqd s (!! exeqd k (aneq1d (Lsyl Teqeq1 (Lsyl (bi2i mSetEq) anr)))))))))
		(def F local lfgWithin ((w r set) (dummy s k set)) wff #"E. s E. k (w = pr s k /\ io_chain k io_adds r)")
		(theorem F lfgWithinIn ((w r set) (bound s k set)) #"E. s E. k (w = pr s k /\ io_chain k io_adds r) -> lfgWithin w r" 'Lid)
		(theorem F lfgAlongTo ((r v w set)) (str "iterEdge v w " along " -> iterEdge v w " frees " /\\ lfgWithin w r")
			'(Lsyl (anim2 (!! lfgWithinIn s k)) (bi1i (!! lfgAlongAt s k))))
		(def F local lfgMove ((r z t j set) (dummy w x k e set)) wff
			#"E. w E. x E. k E. e (((w es. z /\ w = pr x k) /\ (lfdKind t e x /\ lfaAdds e j k)) /\ io_chain k io_adds r)")
		(theorem F lfgMoves ((r z t j v set)) (str "(run_on " along " z /\\ v es. z) /\\ v = pr t j -> lfgMove r z t j")
			(open '(Lsyl lfcNext anl)
				(list '(w)
					(note `(Lsyl lfgAlongTo ,(snd 'anr))
						(open (snd 'anr)
							(list '(s1 k1)
								(open `(Lsyl lfaTaken (iand ,(snd (up 3)) ,(fst (at 2 1))))
									(list '(x k)
										(cases* `(Lsyl lfaTakenAs ,(snd 'anr))
											(open 'anr
												(list '(e)
													(ex '(w x k e)
														`(iand (iand (iand ,(fst (at 6 1)) ,(fst (at 3 1))) (iand (Lsyl lfdKinds ,(fst 'anr)) ,(snd 'anr)))
															(mpbird (Lsyl lfhFromC ,(snd (parts (tr2 (fst (at 3 1)) (fst (at 4 1)))))) ,(snd (at 4 1)))))))
											(never '(Lsyl lfaNoUb (Lsyl anl anr))))))))))))
		(theorem F lfgDead ((r z t j v set)) (str "((run_on " along " z /\\ v es. z) /\\ v = pr t j) /\\ t = mz -> mz = u1")
			(open '(Lsyl lfgMoves anl)
				(list '(w x k e) `(Lsyl lfaNoKind (iand ,(fst (snd (fst 'anr))) ,(snd (up 1)))))))
		# the free states where the history is still J
		(def F local lfgHere ((j y z set) (V class) (dummy v set)) wff #"E. v (v = pr V j /\ v es. z) /\ lfaAt V j y")
		(def F local lfgHeres ((j y z set) (dummy v set)) class #"{v | lfgHere j y z v}")
		(theorem F lfgHereC ((j y z set) (V W class)) #"V = W -> (lfgHere j y z V <-> lfgHere j y z W)" (proof (by congr)))
		(theorem F lfgHeresAt ((j y z v set)) #"v ec. lfgHeres j y z <-> lfgHere j y z v" '(ax_mp mEqId (!! indBeta v1 lfgHereC)))
		(theorem F lfgHereOut ((j y z t set) (bound v set)) #"lfgHere j y z t -> E. v (v = pr t j /\ v es. z) /\ lfaAt t j y" 'Lid)
		(theorem F lfgHereAt ((j y z t set)) #"lfgHere j y z t -> lfaAt t j y" '(Lsyl anr (!! lfgHereOut v1)))
		(theorem F lfgHereIn ((j y z t v set)) #"(v = pr t j /\ v es. z) /\ lfaAt t j y -> t ec. lfgHeres j y z"
			`(Lsyl (bi2i lfgHeresAt) (iand (!! xPut v1 (! xSetS v) (iand ,(tr 'anr (fst (fst (up 1)))) (mpbird (Lsyl elemEq (Lsyl (bi1i mSetEq) anr)) ,(snd (fst (up 1)))))) anr)))
		(def F local lfgStay ((j y z u set) (dummy w set)) wff #"E. w (w ec. lfgHeres j y z /\ iterEdge u w lfmFree)")
		(theorem F lfgStayOut ((j y z u set) (bound w set)) #"lfgStay j y z u -> E. w (w ec. lfgHeres j y z /\ iterEdge u w lfmFree)" 'Lid)
		# the free run had the next event of the eager one
		(def F local lfgAgain ((r y z set) (J class) (dummy k x v f set)) wff
			#"E. k E. x E. v E. f (((v = pr x k /\ v es. z) /\ lfaOwn x k y) /\ (k = pr f J /\ io_chain k io_adds r))")
		(theorem F lfgAgainC ((r y z set) (J K class)) #"J = K -> (lfgAgain r y z J <-> lfgAgain r y z K)" (proof (by congr)))
		# R is the history before the last event of H, or the eager run ended with H, and R is H
		(def F local lfgTop ((s h r a set)) wff #"(h = pr a r /\ ~ lfhLoop r) \/ ((s = mz /\ r = h) /\ ~ lfhLoop h)")
		(define given (str "((" end " /\\ n = mz) /\\ lfgTop s h r a) /\\ run_on " along " z"))
		(theorem F lfgUnder ((s h a r k set)) #"lfgTop s h r a /\ io_chain k io_adds r -> io_chain k io_adds h"
			(cases* 'anl
				`(Lsyl lfhMore (iand ,(snd (up 1)) ,(fst 'anr)))
				`(mpbid (Lsyl lfhToC ,(snd (fst 'anr))) ,(snd (up 1)))))
		(theorem F lfgAfter ((s h a r k x set)) #"(lfgTop s h r a /\ (h = k /\ (s = mz -> x = mz))) /\ io_chain k io_adds r -> x = mz"
			(cases* '(Lsyl anl anl)
				(never `(sylc absurd ,(snd 'anr) (Lsyl lfhLoopIn (iand ,(fst 'anr) (mpbird (Lsyl lfhFromC ,(fst (snd (fst (up 1))))) ,(snd (up 1)))))))
				`(Lmpd ,(fst (fst 'anr)) ,(snd (snd (fst (up 1)))))))
		(theorem F lfgOver ((s h a r k d f set)) #"(lfgTop s h r a /\ (d = h /\ k = pr f d)) /\ io_chain k io_adds r -> mz = u1"
			(note `(Lsyl lfhLoopIn (iand ,(snd (snd 'anl)) (mpbird (Lsyl lfhToC ,(fst (snd 'anl))) (Lsyl lfgUnder (anim1 anl)))))
				(cases* (fst (fst (up 1)))
					(never `(sylc absurd ,(snd 'anr) (Lsyl lfhLoopOn (iand ,(tr (fst (snd (fst (up 2)))) (fst 'anr)) ,(at 2 1)))))
					(never `(sylc absurd ,(snd 'anr) (mpbid (Lsyl lfhLoopC (Lsyl (bi1i mSetEq) ,(fst (snd (fst (up 2)))))) ,(at 2 1)))))))
		(theorem F lfgTurn ((y s h n a r z j u set))
			(str "((" given ") /\\ io_chain n io_adds j) /\\ u ec. lfgHeres j y z -> lfgAgain r y z j \\/ lfgStay j y z u")
			(note '(Lsyl (bi1i lfgHeresAt) anr)
				(open '(Lsyl anl (Lsyl (!! lfgHereOut v) anr))
					(list '(v)
						(open `(Lsyl lfgMoves (iand (iand ,(snd (fst (fst (up 2)))) ,(snd 'anr)) ,(fst 'anr)))
							(list '(w x k e)
								(cases* (fst (snd (fst 'anr)))
									(cases* 'anr
										`(orrd ,(ex '(x)
											`(iand
													(Lsyl lfgHereIn (iand
														(iand ,(tr (snd (fst (fst (at 3 1)))) `(sylc xPairEq ,refl (Lsyl lfaNoAdd (iand ,(snd (snd (fst (at 3 1)))) ,(fst 'anr))))) ,(fst (fst (fst (at 3 1)))))
														(Lsyl lfaAtQuiet (iand (iand (Lsyl lfgHereAt ,(at 5 1)) ,(snd 'anr)) ,refl))))
													,(snd 'anr))))
										(cases* `(Lsyl lfaAtEvent (iand (iand (iand (Lsyl lfgHereAt ,(at 5 1)) ,(fst (fst (fst (fst (fst (up 5))))))) anr) ,(snd (snd (fst (at 3 1))))))
											(cases* 'anr
												(never `(Lsyl lfgDead (iand
														(iand (iand ,(snd (fst (fst (up 7)))) ,(fst (fst (fst (at 5 1))))) ,(snd (fst (fst (at 5 1)))))
														(Lsyl lfgAfter (iand (iand ,(snd (fst (fst (fst (up 7))))) anr) ,(snd (at 5 1)))))))
												`(orld ,(ex '(k x w e)
													`(iand (iand (iand ,(snd (fst (fst (at 5 1)))) ,(fst (fst (fst (at 5 1))))) anr)
														(iand (Lsyl lfaAdd (iand ,(snd (snd (fst (at 5 1)))) (Lsyl inot (exp ,(never `(Lsyl lfaReal (iand ,(at 4 1) anr))))))) ,(snd (at 5 1)))))))
											(open 'anr
												(list '(f)
													(open `(Lsyl (!! lcDidE p) ,(fst (fst 'anr)))
														(list '(p)
															(open `(Lsyl (!! lcDidE q) ,(snd (fst (at 2 1))))
																(list '(q)
																	(never `(sylc absurd ,(snd (snd (at 3 1)))
																			(Lsyl lfhOne (iand
																				(iand (iand ,(snd (fst (fst (fst (fst (up 9)))))) ,(snd (fst (up 9)))) (iand ,(fst (at 2 1)) ,(fst 'anr)))
																				(iand ,(snd (at 2 1))
																					(Lsyl lfgUnder (iand ,(snd (fst (fst (fst (up 9)))))
																						(Lsyl lfmTrans (iand ,(snd 'anr) ,(snd (at 7 1)))))))))))))))))))
									(never `(Lsyl lfgDead (iand
											(iand (iand ,(snd (fst (fst (up 4)))) ,(fst (fst (fst (at 2 1))))) ,(snd (fst (fst (at 2 1)))))
											,(fst 'anr)))))))))))
		(theorem F lfgOnAt ((y s h n a r z j t v set))
			(str "((" given ") /\\ io_chain n io_adds j) /\\ ((v = pr t j /\\ v es. z) /\\ lfaOwn t j y) -> lfgAgain r y z j")
			(cases* '(La1i (! em #"lfgAgain r y z j"))
				'anr
				`(sylc absurd (Lsyl lfgEnds ,(snd (at 2 1)))
					(Lsyl (!! run_endlessIn v1 w1)
						(iand
							(Lsyl lfgHereIn (iand ,(fst (at 2 1)) (Lsyl lfaOwnAt ,(snd (at 2 1)))))
							(!! iald v1 (exp ,(cases* `(Lsyl lfgTurn (iand ,(fst (up 2)) anr))
								`(sylc absurd ,(at 3 1) anr)
								'(Lsyl (!! lfgStayOut w1) anr)))))))))
		(def F local lfgOwns ((y z set) (J class) (dummy d t v set)) wff #"E. d E. t E. v (d = J /\ ((v = pr t d /\ v es. z) /\ lfaOwn t d y))")
		(theorem F lfgOwnsIn ((bound d t v set) (y z set) (J class)) #"d = J /\ ((v = pr t d /\ v es. z) /\ lfaOwn t d y) -> lfgOwns y z J" (ex '(d t v) 'Lid))
		(theorem F lfgOn ((y s h n a r z j set)) (str "((" given ") /\\ io_chain n io_adds j) /\\ lfgOwns y z j -> lfgAgain r y z j")
			(open 'anr
				(list '(d t v)
					`(mpbid (Lsyl lfgAgainC ,(fst 'anr))
						(Lsyl lfgOnAt (iand (iand ,(fst (fst (up 1))) (mpbird (Lsyl lfhToC ,(fst 'anr)) ,(snd (fst (up 1))))) ,(snd 'anr)))))))
		# each start of H, so H itself, is the history of some free state of this run
		(def F local lfgKept ((n h y z set) (V class) (dummy d set)) wff #"E. d (d = V /\ (io_chain n io_adds d /\ (io_chain d io_adds h -> lfgOwns y z d)))")
		(def F local lfgKepts ((n h y z set) (dummy v set)) class #"{v | lfgKept n h y z v}")
		(theorem F lfgKeptC ((n h y z set) (V W class)) #"V = W -> (lfgKept n h y z V <-> lfgKept n h y z W)" (proof (by congr)))
		(theorem F lfgKeptsAt ((n h y z v set)) #"v ec. lfgKepts n h y z <-> lfgKept n h y z v" '(ax_mp mEqId (!! indBeta v1 lfgKeptC)))
		(theorem F lfgKeptOn ((y s h n a r z v w set))
			(str "((" given ") /\\ v ec. lfgKepts n h y z) /\\ iterEdge v w io_adds -> w ec. lfgKepts n h y z")
			(open '(Lsyl (bi1i lfgKeptsAt) (Lsyl anr anl))
				(list '(d)
					(open `(Lsyl (bi1i (!! ioAddAt b)) ,(snd (up 1)))
						(list '(b)
							`(Lsyl (bi2i lfgKeptsAt) (!! xPut d1 (! xSetS w)
								,(note (tr 'anr (tr (at 2 1) `(sylc xPairEq ,refl ,(sym (fst (at 3 1))))))
									`(iand ,(at 2 1)
										(iand (Lsyl lfhMore (iand ,(fst (snd (at 4 1))) anr))
											(exp
												,(open
													`(Lsyl lfgOn (iand (iand ,(fst (fst (up 5))) ,(fst (snd (at 5 1))))
														(Lmpd (Lsyl lfhFrom (iand ,(at 2 1) anr)) ,(snd (snd (at 5 1))))))
													(list '(k x u f)
														(note
															`(Lsyl lfhOne (iand
																(iand (iand ,(snd (fst (fst (fst (fst (up 6)))))) ,(fst (snd (at 6 1)))) (iand ,(at 3 1) ,(fst (snd 'anr))))
																(iand ,(at 2 1) (Lsyl lfgUnder (iand ,(snd (fst (fst (fst (up 6))))) ,(snd (snd 'anr)))))))
															`(Lsyl (!! lfgOwnsIn k x u)
																(iand ,(tr (fst (snd (at 2 1))) `(mEqTrd (sylc xPairEq ,(sym 'anr) ,refl) ,(sym (at 4 1)))) ,(fst (at 2 1))))))))))))))))))

		(theorem F lfgOwnC ((t j a b y set)) #"t = a /\ j = b -> (lfaOwn t j y <-> lfaOwn a b y)"
			`(!! exeqd z (aneqd (aneq1d (Lsyl lfsOwnC (iand anl ,refl)))
				(!! exeqd e (!! exeqd f (!! exeqd u (!! exeqd c (aneq2d (aneq1d (Lsyl Teqeq2 (sylc xPairEq ,refl (sylc xPairEq ,refl anr))))))))))))
		(theorem F lfgNever ((y s h n a r z x t set))
			(str "((" given ") /\\ io_chain n io_adds h) /\\ ((x = pr t n /\\ x es. z) /\\ lfaOwn t n y) -> mz = u1")
			(open
				`(Lsyl (bi1i lfgKeptsAt) (Lsyl (!! ioInd v w lfgKeptOn)
					(iand
						(iand ,(fst 'anl)
							(Lsyl (bi2i lfgKeptsAt) (!! xPut d (! xSetS n)
								(iand anr (iand (Lsyl ioR0 anr)
									(a1d (!! xPut d1 (! xSetS n) (!! xPut t1 (! xSetS t) (!! xPut v1 (! xSetS x)
										(iand ,(tr (at 3 1) (sym (at 4 1)))
											(iand
												(iand ,(tr 'anr (tr (fst (fst (snd (up 4)))) `(sylc xPairEq ,(sym (at 2 1)) ,(sym (at 3 1)))))
													(mpbird (Lsyl elemEq (Lsyl (bi1i mSetEq) anr)) ,(snd (fst (snd (up 4))))))
												(mpbird (Lsyl lfgOwnC (iand ,(at 2 1) ,(at 3 1))) ,(snd (snd (up 4)))))))))))))))
						,(snd 'anl))))
				(list '(d)
					(note `(mpbird (Lsyl lfhFromC ,(fst 'anr)) (La1i (ax_mp mEqId ioR0)))
						(open
							`(Lsyl lfgOn (iand (iand ,(fst (fst (up 2))) ,(fst (snd (at 2 1)))) (Lmpd anr ,(snd (snd (at 2 1))))))
							(list '(k x1 u f)
								`(Lsyl lfgOver (iand (iand ,(snd (fst (fst (fst (up 3))))) (iand ,(fst (at 3 1)) ,(fst (snd 'anr)))) ,(snd (snd 'anr))))))))))

		# -- The claims, of the start of a text
		(define start "(lm_text i p /\\ t = lm_ev p mz (pr lm_kRun mz))")
		(define F (add-theorem F 'lfgNoEnd '((p t set)) #"t = lm_ev p mz (pr lm_kRun mz) /\ t = mz -> mz = u1" '(:steps (by decide))))
		(theorem F lfgGrown ((x t n y s h set)) (str "(x = pr t n /\\ io_chain x " wells " y) /\\ y = pr s h -> io_chain n io_adds h") 'lfaGrows)
		(theorem F lfgStuck ((i p t n x y s h r a set))
			(str "(((" end " /\\ n = mz) /\\ lfgTop s h r a) /\\ (" start " /\\ (x = pr t n /\\ io_chain x " wells " y))) -> ~ run_endless " along " x")
			`(Lsyl inot (exp ,(never
					(open '(Lsyl lfmOutRuns anr)
						(list '(z)
							(cases*
								`(Lsyl lfgStart (iand (iand (iand ,(fst (snd (up 2))) ,(snd (fst (fst (up 2))))) ,(snd (snd (up 2)))) ,(fst (fst (fst (up 2))))))
								(cases* (snd (fst (up 3)))
									`(sylc absurd (La1i (xPairNe xSetS)) ,(tr2 (fst 'anr) (tr (fst (at 2 1)) (snd (fst (fst (up 4)))))))
									`(Lsyl lfgNoEnd (iand ,(snd (fst (snd (up 4)))) (Lmpd ,(fst (fst 'anr)) ,(snd (at 2 1))))))
								`(Lsyl lfgNever (iand
									(iand (iand ,(fst (up 3)) ,(snd (at 2 1)))
										(Lsyl lfgGrown (iand ,(snd (snd (up 3))) ,(fst (fst (fst (fst (up 3))))))))
									(iand (iand ,(fst (snd (snd (up 3)))) ,(fst (at 2 1))) anr))))))))))
		(theorem F lfgBefore ((n h a r set)) #"(n = mz /\ io_chain n io_adds h) /\ h = pr a r -> io_chain n io_adds r"
			(cases* '(Lsyl lfhBefore (anim1 anr))
				(never `(sylc absurd (La1i (xPairNe xSetS)) ,(tr2 (snd (up 1)) (tr 'anr (fst (fst (up 1)))))))
				'anr))
		(theorem F lfgTopOf ((s h r a n set)) #"(n = mz /\ io_chain n io_adds h) /\ h = pr a r -> lfgTop s h r a"
			`(orld (iand anr (Lsyl lfhNoLoop (iand ,(fst 'anl) lfgBefore)))))
		(theorem F lfgTopEnd ((s h r a n set)) #"(n = mz /\ io_chain n io_adds h) /\ (s = mz /\ r = h) -> lfgTop s h r a"
			'(orrd (iand anr (Lsyl lfhNoLoop anl))))
		(define premise
			(str "(((lm_text i p /\\ x = pr (lm_ev p mz (pr lm_kRun mz)) mz) /\\ (y = pr s h /\\ io_chain x " wells " y)) /\\ ~ run_ub " well " s)"))
		(define started "(t = lm_ev p mz (pr lm_kRun mz) /\\ n = mz)")
		(define (with-start body) `(!! opsUse n (La1i ,(num-set 0)) (!! opsUse t (La1i ,(tset '(0 p 0 (6 . 0) . 0))) ,body)))
		(theorem F lfgStarts ((p x t n set)) (str "x = pr (lm_ev p mz (pr lm_kRun mz)) mz /\\ " started " -> x = pr t n")
			(tr 'anl `(sylc xPairEq ,(sym (fst 'anr)) ,(sym (snd 'anr)))))
		(theorem F lfgReached ((i p h x y s t n set)) (str premise " /\\ " started " -> n = mz /\\ io_chain n io_adds h")
			`(iand ,(snd 'anr)
				(Lsyl lfgGrown (iand (iand (Lsyl lfgStarts (iand ,(snd (fst (fst 'anl))) anr)) ,(snd (snd (fst 'anl)))) ,(fst (snd (fst 'anl)))))))
		(theorem F lfgStuckTop ((i p h x y s t n r a set))
			(str "(" premise " /\\ lfgTop s h r a) /\\ " started " -> ~ run_endless " along " x")
			(let ((g (fst 'anl)))
				`(Lsyl lfgStuck (iand
					(iand (iand (iand ,(fst (snd (fst g))) ,(snd g)) ,(snd 'anr)) ,(snd 'anl))
					(iand (iand ,(fst (fst (fst g))) ,(fst 'anr)) (iand (Lsyl lfgStarts (iand ,(snd (fst (fst g))) anr)) ,(snd (snd (fst g)))))))))
		(theorem F lfgLeadsAt ((i p h x y s set) (bound j e k set))
			(str premise " -> A. j (j ec. lf_limited lp_table lp_operations p -> lf_follows h j \\/ io_chain h io_adds j) /\\ "
				"A. e A. k (h = pr e k -> ~ run_endless (lf_along lp_table lp_operations k) x)")
			`(iand
				(!! iald j (exp (Lsyl anl (Lsyl lfgTrace (iand
					(iand ,(fst (fst 'anl)) (iand (iand ,(fst (snd (fst 'anl))) ,(snd 'anl)) ,(snd (snd (fst 'anl))))) anr)))))
				(!! iald e (!! iald k (exp
					,(with-start
						`(Lsyl lfgStuckTop (iand
							(iand ,(fst (up 2)) (Lsyl lfgTopOf (iand (Lsyl lfgReached (iand ,(fst (up 2)) (iand anr ,(at 2 1)))) ,(snd (up 2)))))
							(iand anr ,(at 2 1))))))))))

		# with S = 0 the eager run has ended
		(theorem F lfgUbEnd ((s set)) (str "s = mz -> ~ run_ub " well " s")
			`(Lsyl inot (exp (sylc absurd ,(fst '(Lsyl (!! lfaUbE p) anr)) anl))))
		(theorem F lfgWellOut ((p h set) (bound x y set))
			(str "lf_endsWell lp_table lp_operations p h -> "
				"E. x E. y ((x = pr (lm_ev p mz (pr lm_kRun mz)) mz /\\ y = pr mz h) /\\ io_chain x " wells " y)")
			'Lid)
		(theorem F lfgPremise ((i p h x x1 y s set))
			(str "(lm_text i p /\\ ((x1 = pr (lm_ev p mz (pr lm_kRun mz)) mz /\\ y = pr mz h) /\\ io_chain x1 " wells " y)) /\\ "
				"(x = pr (lm_ev p mz (pr lm_kRun mz)) mz /\\ s = mz) -> " premise)
			`(iand
				(iand (iand ,(fst 'anl) ,(fst 'anr))
					(iand ,(tr (snd (fst (snd 'anl))) `(sylc xPairEq ,(sym (snd 'anr)) ,refl))
						(mpbird (Lsyl lfmFromC (Lsyl (bi1i mSetEq) ,(tr (fst 'anr) (sym (fst (fst (snd 'anl))))))) ,(snd (snd 'anl)))))
				(Lsyl lfgUbEnd ,(snd 'anr))))
		(define (with-end body)
			(open `(Lsyl (!! lfgWellOut x1 y1) ,(snd 'anl)) (list '(x1 y1) `(!! opsUse s (La1i ,(num-set 0)) ,body))))
		(theorem F lfgIsAllAt ((i p h j set))
			"(lm_text i p /\\ lf_endsWell lp_table lp_operations p h) /\\ j ec. lf_limited lp_table lp_operations p -> lf_follows h j"
			(with-end
				(note `(Lsyl lfgPremise (iand (iand ,(fst (fst (up 2))) ,(at 2 1)) (iand ,(fst (fst (at 2 1))) anr)))
					`(Lmpd ,(at 2 1)
						(Lsyl anr (Lsyl lfgTrace (iand
							(iand ,(fst (fst 'anr)) (iand (iand ,(fst (snd (fst 'anr))) ,(snd 'anr)) ,(snd (snd (fst 'anr))))) ,(snd (up 3)))))))))
		(theorem F lfgEndsAllAt ((i p h x set))
			(str "(lm_text i p /\\ lf_endsWell lp_table lp_operations p h) /\\ x = pr (lm_ev p mz (pr lm_kRun mz)) mz -> "
				"~ run_endless (lf_along lp_table lp_operations h) x")
			(with-end
				(note `(Lsyl lfgPremise (iand (iand ,(fst (fst (up 2))) ,(at 2 1)) (iand ,(snd (up 2)) anr)))
					(with-start
						`(Lsyl lfgStuckTop (iand
							(iand ,(at 3 1)
								(Lsyl (! lfgTopEnd s h h h n) (iand (Lsyl lfgReached (iand ,(at 3 1) (iand anr ,(at 2 1)))) (iand ,(at 4 1) ,refl))))
							(iand anr ,(at 2 1))))))))

		# -- The same as they are in free-claims.mm0
		(theorem F lfgLeadsIs ((bound i p h j x y s e k set))
			(str "A. i A. p A. h A. x A. y A. s (" premise
				" -> A. j (j ec. lf_limited lp_table lp_operations p -> lf_follows h j \\/ io_chain h io_adds j) /\\ "
				"A. e A. k (h = pr e k -> ~ run_endless (lf_along lp_table lp_operations k) x)) -> lf_eagerLeads")
			'Lid)
		(theorem F pub lf_leads () #"lf_eagerLeads"
			'(ax_mp tru (Lsyl (!! lfgLeadsIs i p h j x y s e k)
				(!! iald i (!! iald p (!! iald h (!! iald x (!! iald y (!! iald s (La1i (!! lfgLeadsAt j e k)))))))))))
		(theorem F lfgIsAllIs ((bound i p h j set))
			(str "A. i A. p A. h (lm_text i p /\\ lf_endsWell lp_table lp_operations p h -> "
				"A. j (j ec. lf_limited lp_table lp_operations p -> lf_follows h j)) -> lf_eagerIsAll")
			'Lid)
		(theorem F pub lf_isAll () #"lf_eagerIsAll"
			'(ax_mp tru (Lsyl (!! lfgIsAllIs i p h j) (!! iald i (!! iald p (!! iald h (La1i (!! iald j (exp lfgIsAllAt)))))))))
		(theorem F lfgEndsAllIs ((bound i p h x set))
			(str "A. i A. p A. h (lm_text i p /\\ lf_endsWell lp_table lp_operations p h -> "
				"A. x (x = pr (lm_ev p mz (pr lm_kRun mz)) mz -> ~ run_endless (lf_along lp_table lp_operations h) x)) -> lf_eagerEndsAll")
			'Lid)
		(theorem F pub lf_endsAll () #"lf_eagerEndsAll"
			'(ax_mp tru (Lsyl (!! lfgEndsAllIs i p h x) (!! iald i (!! iald p (!! iald h (La1i (!! iald x (exp lfgEndsAllAt)))))))))
	))
