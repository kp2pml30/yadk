# Whole runs: as far as an eager run gets without an error, each free run has its history, or gives up, or was told something else
(define-library (frontend lisp source free-whole)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset inst)
		(only (frontend lisp source fine) add-theorem fine)
		(only (frontend lisp source free-relation) same)
		(only (frontend lisp source free-tidy) tidy add-tidy)
		(prefix (only (frontend lisp source free-claims) F) frontend/lisp/source/free-claims:)
		(prefix (only (frontend lisp source free-phases) F) frontend/lisp/source/free-phases:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/source/free-whole"))
		(import-unit F frontend/lisp/source/free-phases:F)
		(import-unit F frontend/lisp/source/free-claims:F)
		(define (never p) `(sylc absurd (La1i ,(ne 0 1)) ,p))
		(define (parts p) `(xInjD xSetS xSetS xSetS xSetS ,p))
		(define well "(lf_wellStep lp_table lp_operations)")
		(define wells (str "(run_step " well ")"))
		(define free "(lf_step lp_table lp_operations)")
		(define frees (str "(run_step " free ")"))

		# -- 1 step of a run with its history
		(def F local lfaTake ((S class) (t j w set) (dummy h k s x set)) wff #"E. x E. k (w = pr x k /\ ioTake S t j x k)")
		(theorem F lfaTaken ((S class) (v w t j set)) #"v = pr t j /\ iterEdge v w (run_step S) -> lfaTake S t j w"
			(open '(Lsyl ioRunAt anr)
				(list '(s h x k)
					(let ((is (parts (tr2 (fst (up 1)) (fst (fst 'anr))))))
						(ex '(x k) `(iand ,(snd (fst 'anr)) (mpbird (Lsyl ioStepC ,is) ,(snd 'anr))))))))
		(def F local lfaAdds ((E J K class)) wff #"E = mz /\ K = J \/ ~ E = mz /\ K = pr E J")
		(def F local lfaSteps ((S class) (t j x k set) (dummy e set)) wff #"E. e (pr t (pr e x) e. S /\ lfaAdds e j k)")
		(theorem F lfaTakes ((S class) (t j x k set) (bound e set)) #"ioTake S t j x k -> E. e (pr t (pr e x) e. S /\ lfaAdds e j k \/ run_ub S t /\ (x = t /\ k = pr e j))" 'Lid)
		(theorem F lfaTakenAs ((S class) (t j x k set)) #"ioTake S t j x k -> lfaSteps S t j x k \/ (run_ub S t /\ x = t)"
			(open '(Lsyl (!! lfaTakes e) Lid)
				(list '(e) (cases* 'anr `(orld ,(ex '(e) 'anr)) `(orrd (iand ,(fst 'anr) ,(fst (snd 'anr))))))))
		(theorem F lfaLog ((h j e k set)) #"io_chain h io_adds j /\ lfaAdds e j k -> io_chain h io_adds k"
			(cases* 'anr
				`(mpbird (Lsyl lfhToC ,(snd 'anr)) ,(fst (up 1)))
				`(Lsyl lfhMore (iand ,(fst (up 1)) ,(snd 'anr)))))
		# a run from <t, k> to <s, h> has k as a start of h
		(theorem F lfaGrows ((S class) (x y t s k h set)) #"(x = pr t k /\ io_chain x (run_step S) y) /\ y = pr s h -> io_chain k io_adds h"
			`(Lsyl (lcLogOf xSetS) (iand
				(Lsyl (!! ioInd v w lcLogStep)
					(iand (iand (La1i tru) (Lsyl (bi2i lcLogsAt) (!! xPut s1 (! xSetS t) (!! xPut h1 (! xSetS k)
						(iand ,(tr (fst (fst (up 2))) `(sylc xPairEq ,(sym (at 2 1)) ,(sym 'anr))) (Lsyl ioR0 anr)))))) ,(snd 'anl)))
				anr)))

		# -- The steps of the eager run
		(def F local lfaIsWell ((s y set) (dummy e t set)) wff #"E. e E. t (y = pr e t /\ (lm_go lp_table lp_operations s e t /\ ~ lm_primStep lp_table s e mz))")
		(theorem F lfaIsWellC ((s y t x set)) #"s = t /\ y = x -> (lfaIsWell s y <-> lfaIsWell t x)" (proof (by congr)))
		(theorem F lfaIsWellAt ((s y set)) (str "iterEdge s y " well " <-> lfaIsWell s y")
			(with-dummies (d1 d2) `(!! relationAt s1 y1 (exp (Lsyl lfaIsWellC (iand ,(eqs 'anl) ,(eqs 'anr)))))))
		(def F local lfaMoves ((s e t set)) wff #"(e = mz /\ iterEdge s t lfmEager) \/ lfdEvent s e t")
		(theorem F lfaQuiet ((e s t set)) #"(e = mz /\ lm_go lp_table mz s e t) /\ ~ t = mz -> iterEdge s t lfmEager" '(Lsyl lfmEagerStep (anim1 lfdMoves)))
		(define F
			(fold
				(λ (u r)
					(let ((step (cadr r)) (move (caddr r)) (no (cadddr r)))
						(add-theorem u (car r) '((e s t set)) (str "e = mz /\\ " step " s t -> lfaMoves s e t")
							`(orld (iand anl (Lsyl lfaQuiet (iand (iand anl (Lsyl ,move Lid)) (Lsyl inot (exp ,(never `(Lsyl ,no (iand anr ,(snd 'anl)))))))))))))
				F
				'((lfaEv "lm_evStep" lfzMoveEv lfzMoveEvOn) (lfaRt "lm_rtStep" lfzMoveRt lfzMoveRtOn) (lfaAp "lm_apStep" lfzMoveAp lfzMoveApOn) (lfaActs "lfcActs" lfzMoveActs lfzMoveActsOn))))
		(theorem F lfaPrim ((s e t set)) #"lm_primStep lp_table s e t /\ ~ lm_primStep lp_table s e mz -> lfaMoves s e t"
			(cases* '(La1i (! em #"t = mz"))
				`(sylc absurd ,(snd 'anl) (mpbid (Lsyl lfdPrimC anr) ,(fst 'anl)))
				(note `(Lsyl lfdPrimQuiet (iand ,(fst 'anl) anr))
					`(orld (iand anr (Lsyl lfaQuiet (iand (iand anr (orld (orrd ,(fst (up 2))))) ,(at 2 1))))))))
		(theorem F lfaRun ((s e t set)) #"lm_runStep lp_operations s e t -> lfaMoves s e t"
			(open 'lfvRunsOf
				(list '(v k)
					(let ((quiet (λ (name) `(Lsyl lfaActs (Lsyl ,name (iand ,(fst (at 3 1)) anr))))))
						(cases* (snd 'anr)
							(cases* 'anr (quiet 'lfdActPure) (quiet 'lfdActBind))
							`(orrd (orld (iand (Lsyl lfdActOp (iand ,(fst (at 2 1)) anr)) ,(up 2)))))))))
		(theorem F lfaMove ((s e t set)) #"lm_go lp_table lp_operations s e t /\ ~ lm_primStep lp_table s e mz -> lfaMoves s e t"
			(cases* 'anl
				(cases* 'anr
					(let ((quiet (λ (d name) `(Lsyl ,name (iand ,(fst (at d 1)) anr)))))
						(cases* '(Lsyl anr anr) (cases* 'anr (quiet 3 'lfaEv) (quiet 3 'lfaRt)) (quiet 2 'lfaAp)))
					`(Lsyl lfaPrim (iand anr ,(snd (up 2)))))
				(cases* 'anr '(Lsyl lfaRun anr) '(orrd (orrd (Lsyl lfvOkOf anr))))))
		(theorem F lfaEventC ((S E T D U class)) #"E = D /\ T = U -> (lfdEvent S E T <-> lfdEvent S D U)" (proof (by congr)))
		(theorem F lfaMovesC ((s e t d u set)) #"e = d /\ t = u -> (lfaMoves s e t <-> lfaMoves s d u)"
			'(oreqd (aneqd (Lsyl Teqeq1 anl) (Lsyl edgeR (Lsyl (bi1i mSetEq) anr))) lfaEventC))
		(theorem F lfaMoveOf ((s e t set)) (str "pr s (pr e t) e. " well " -> lfaMoves s e t")
			`(!! opsUse y (La1i (xSetP xSetS xSetS))
				,(open `(Lsyl (bi1i lfaIsWellAt) (Lsyl (bi2i xEdge) (sylc xElL (sylc xPairEq ,refl ,(sym 'anr)) anl)))
					(list '(e1 t1) `(mpbird (Lsyl lfaMovesC ,(parts (tr2 (at 2 1) (fst 'anr)))) (Lsyl lfaMove ,(snd 'anr)))))))
		(define F (add-theorem F 'lfaOkReal '((e set)) #"e = lm_ok /\ e = mz -> mz = u1" '(:steps (by decide))))
		(theorem F lfaReal ((s e t set)) #"lfdEvent s e t /\ e = mz -> mz = u1"
			(cases* 'anl
				(open `(Lsyl lfvDoesOf anr) (list '(n a w k) `(Lsyl lfvEventReal (iand ,(fst (snd 'anr)) ,(snd (up 2))))))
				`(Lsyl lfaOkReal (iand ,(fst (snd 'anr)) ,(snd (up 1))))))

		# -- An eager run is a quiet one to its end, or up to the 1st event, or up to an error
		(def F local lfaAlong ((a j set) (V class) (dummy b set)) wff #"E. b (V = pr b j /\ io_chain a lfmEager b)")
		(def F local lfaNext ((a j y set) (dummy c e f u set)) wff
			(str "E. e E. f E. u E. c ((io_chain a lfmEager e /\\ lfdEvent e f u) /\\ (c = pr u (pr f j) /\\ io_chain c " wells " y))"))
		(def F local lfaNexts ((a j set) (V class) (dummy d set)) wff #"E. d (d = V /\ lfaNext a j d)")
		(def F local lfaDead ((V class) (dummy b k set)) wff (str "E. b E. k (V = pr b k /\\ run_ub " well " b)"))
		(def F local lfaSplit ((a j set) (V class)) wff #"(lfaAlong a j V \/ lfaNexts a j V) \/ lfaDead V")
		(theorem F lfaAlongIn ((bound b set) (a j set) (V class)) #"V = pr b j /\ io_chain a lfmEager b -> lfaAlong a j V" (ex '(b) 'Lid))
		(theorem F lfaNextIn ((bound e f u c set) (a j y set))
			(str "(io_chain a lfmEager e /\\ lfdEvent e f u) /\\ (c = pr u (pr f j) /\\ io_chain c " wells " y) -> lfaNext a j y") (ex '(e f u c) 'Lid))
		(theorem F lfaNextC ((a j y x set)) #"y =s x -> (lfaNext a j y <-> lfaNext a j x)" '(!! exeqd e (!! exeqd f (!! exeqd u (!! exeqd c (aneq2d (aneq2d ioRC)))))))
		(theorem F lfaNextsIn((a j y set)) #"lfaNext a j y -> lfaNexts a j y"
			`(!! xPut d (! xSetS y) (iand anr (mpbird (Lsyl lfaNextC (Lsyl (bi1i mSetEq) anr)) anl))))
		(theorem F lfaDeadIn ((bound b k set) (V class)) (str "V = pr b k /\\ run_ub " well " b -> lfaDead V") (ex '(b k) 'Lid))
		(theorem F lfaNoAdd ((e j k set)) #"lfaAdds e j k /\ e = mz -> k = j" (cases* 'anl (snd 'anr) `(sylc absurd ,(fst 'anr) ,(snd (up 1)))))
		(theorem F lfaAdd ((e j k set)) #"lfaAdds e j k /\ ~ e = mz -> k = pr e j" (cases* 'anl `(sylc absurd ,(snd (up 1)) ,(fst 'anr)) (snd 'anr)))
		(theorem F lfaUbE ((S class) (s set) (bound p set)) #"run_ub S s -> ~ s = mz /\ ~ E. p pr s p e. S" 'Lid)
		(theorem F lfaUbNo ((S class) (s e x set)) #"run_ub S s /\ pr s (pr e x) e. S -> mz = u1"
			(never `(sylc absurd ,(snd '(Lsyl (!! lfaUbE p) anl)) (!! xPut p (xSetP xSetS xSetS) (sylc xElL (sylc xPairEq ,refl ,(sym 'anr)) ,(snd (up 1)))))))
		(theorem F lfaSplitStep ((bound v w set) (a j set)) (str "lfaSplit a j v /\\ iterEdge v w " wells " -> lfaSplit a j w")
			(let ((go (λ (d body) (open `(Lsyl lfaTaken (iand ,(fst 'anr) ,(snd (up d)))) (list '(x k) (body `(Lsyl lfaTakenAs ,(snd 'anr))))))))
				(cases* 'anl
					(cases* 'anr
						(open 'anr
							(list '(b)
								(go 3
									(λ (t)
										(cases* t
											(open 'anr
												(list '(e)
													(cases* '(Lsyl lfaMoveOf (Lsyl anl anr))
														`(orld (orld (Lsyl (!! lfaAlongIn x)
															(iand ,(tr (fst (at 4 1)) `(sylc xPairEq ,refl (Lsyl lfaNoAdd (iand ,(snd (at 2 1)) ,(fst 'anr)))))
																(Lsyl ioRS (iand ,(snd (at 5 1)) ,(snd 'anr)))))))
														`(orld (orrd (Lsyl lfaNextsIn (!! opsUse c (La1i (! xSetS w)) (Lsyl (!! lfaNextIn b e x c)
															(iand (iand ,(snd (at 6 1)) ,(at 2 1))
																(iand ,(tr 'anr (tr (fst (at 5 1)) `(sylc xPairEq ,refl (Lsyl lfaAdd (iand ,(snd (at 3 1)) (Lsyl inot (exp ,(never `(Lsyl lfaReal (iand ,(at 3 1) anr))))))))))
																	(Lsyl ioR0 ,(sym 'anr))))))))))))
											`(orrd (Lsyl (!! lfaDeadIn x k) (iand ,(fst (at 2 1)) (mpbird (Lsyl ioUbC ,(snd 'anr)) ,(fst 'anr))))))))))
						(open 'anr
							(list '(d)
								(open (snd 'anr)
									(list '(e f u c)
										`(orld (orrd (Lsyl lfaNextsIn (Lsyl (!! lfaNextIn e f u c)
											(iand ,(fst 'anr) (iand ,(fst (snd 'anr))
												(Lsyl ioRS (iand (mpbid (Lsyl ioRC (Lsyl (bi1i mSetEq) ,(fst (at 2 1)))) ,(snd (snd 'anr))) ,(snd (up 4)))))))))))))))
					(open 'anr
						(list '(b l)
							(go 2
								(λ (t)
									(cases* t
										(open 'anr (list '(e) (never `(Lsyl lfaUbNo (iand ,(snd (at 4 1)) ,(fst 'anr))))))
										`(orrd (Lsyl (!! lfaDeadIn x k) (iand ,(fst (at 2 1)) (mpbird (Lsyl ioUbC ,(snd 'anr)) ,(fst 'anr)))))))))))))
		(theorem F lfaNextsC ((a j set) (V W class)) #"V = W -> (lfaNexts a j V <-> lfaNexts a j W)" '(!! exeqd d (aneq1d Teqeq2)))
		(theorem F lfaSplitC ((a j set) (V W class)) #"V = W -> (lfaSplit a j V <-> lfaSplit a j W)"
			'(oreqd (oreqd (!! exeqd b (aneq1d Teqeq1)) lfaNextsC) (!! exeqd b (!! exeqd k (aneq1d Teqeq1)))))
		(def F local lfaSplits ((a j set) (dummy v set)) class #"{v | lfaSplit a j v}")
		(theorem F lfaSplitsAt ((a j v set)) #"v ec. lfaSplits a j <-> lfaSplit a j v" '(ax_mp mEqId (!! indBeta v1 lfaSplitC)))
		(theorem F lfaSplitAll ((x a j v set)) (str "x = pr a j /\\ io_chain x " wells " v -> lfaSplit a j v")
			`(Lsyl (bi1i lfaSplitsAt) (Lsyl (!! ioInd v1 w1 (Lsyl (bi2i lfaSplitsAt) (Lsyl (!! lfaSplitStep v1 w1) (anim1 (Lsyl (bi1i lfaSplitsAt) anr)))))
				(iand (iand (La1i tru) (Lsyl (bi2i lfaSplitsAt) (orld (orld (!! xPut b (! xSetS a)
						(iand ,(tr (fst (up 1)) `(sylc xPairEq ,(sym 'anr) ,refl)) (Lsyl ioR0 anr)))))))
					anr))))
		(define end (str "(y = pr s h /\\ ~ run_ub " well " s)"))
		(theorem F lfaNextFrom ((a b j y set)) #"a = b -> (lfaNext a j y <-> lfaNext b j y)" '(!! exeqd e (!! exeqd f (!! exeqd u (!! exeqd c (aneq1d (aneqd (Lsyl lfmFromC (bi1i mSetEq)) biidd)))))))
		(theorem F lfaNextOf ((a j y set)) #"lfaNexts a j y -> lfaNext a j y"
			(open 'Lid (list '(d) `(mpbid (Lsyl lfaNextC (Lsyl (bi1i mSetEq) ,(fst 'anr))) ,(snd 'anr)))))
		(theorem F lfaToEnd ((a b set)) #"io_chain a lfmEager b /\ b = mz -> a = mz"
			(cases* '(Lsyl lfhTail anl)
				`,(tr (sym 'anr) (snd (up 1)))
				(open 'anr (list '(v) `(sylc absurd ,(snd '(Lsyl (bi1i lfmEagerAt) (Lsyl anr anr))) ,(snd (up 2)))))))
		(theorem F lfaPhase ((x a j y s h set)) (str "(x = pr a j /\\ io_chain x " wells " y) /\\ " end " -> (h = j /\\ (s = mz -> a = mz)) \\/ lfaNext a j y")
			(cases* '(Lsyl lfaSplitAll anl)
				(cases* 'anr
					(open 'anr
						(list '(b)
							(let ((is (λ (d) (parts (tr2 (fst (snd (up (+ d 3)))) (fst (at (+ d 1) 1)))))))
								`(orld (iand ,(snd (is 0)) (exp (Lsyl lfaToEnd (iand ,(snd (at 2 1)) ,(tr2 (fst (is 1)) 'anr)))))))))
					'(orrd (Lsyl lfaNextOf anr)))
				(open 'anr
					(list '(b k)
						`(sylc absurd ,(snd (snd (up 2))) (mpbird (Lsyl ioUbC ,(fst (parts (tr2 (fst (snd (up 2))) (fst 'anr))))) ,(snd 'anr)))))))

		# -- A free state on its way to the next event of the eager run, and 1 that starts on it
		(def F local lfaAt ((T J class) (y set) (dummy c e f u z set)) wff
			(str "E. e E. f E. u E. c E. z ((lfsStands T z /\\ lfmToward e z) /\\ (lfdEvent e f u /\\ (c = pr u (pr f J) /\\ io_chain c " wells " y)))"))
		(theorem F lfaAtC ((T J S K class) (y set)) #"T = S /\ J = K -> (lfaAt T J y <-> lfaAt S K y)" (proof (by congr)))
		(theorem F lfaAtIn ((bound e f u c z set) (T J class) (y set))
			(str "(lfsStands T z /\\ lfmToward e z) /\\ (lfdEvent e f u /\\ (c = pr u (pr f J) /\\ io_chain c " wells " y)) -> lfaAt T J y") (ex '(e f u c z) 'Lid))
		(def F local lfaOwn ((T class) (j y set) (dummy z set)) wff (str "E. z ((lfsOwn T z /\\ " (fine 6 'z) ") /\\ lfaNext z j y)"))
		(theorem F lfaOwnAt ((t j y set)) #"lfaOwn t j y -> lfaAt t j y"
			(open 'Lid
				(list '(z)
					(open (snd 'anr)
						(list '(e f u c)
							`(Lsyl (!! lfaAtIn e f u c z)
								(iand (iand (Lsyl lfsInOwn ,(fst (fst (at 2 1)))) (iand ,(snd (fst (at 2 1))) ,(fst (fst 'anr))))
									(iand ,(snd (fst 'anr)) ,(snd 'anr)))))))))
		(define F
			(add-theorem F 'lfaEndFrom '((t x1 j1 set) (bound z1 set)) #"(A. z1 (z1 es. j1 -> z1 ec. sxuOf lfrRule) /\ lfrStep j1 x1) /\ x1 = pr (Tb0 (Tb1 u1)) (pr t mz) -> t = mz"
				'(:steps (by decide lfrGives lfrStops (same lfrGivesC lfrStopsC lfrIsRecC lfPlainC)))))
		(theorem F lfaEndIs ((t set)) (str (same 6 't 'mz) " -> t = mz")
			`(!! sxuInv x1 j1 z1 lfrMono (Lsyl (!! lfaEndFrom z1) (iand (iand ,(fst 'anl) (Lsyl (bi1i lfrStepAt) ,(snd 'anl))) anr))))
		(theorem F lfaOfEnd ((t a set)) (str (same 6 't 'a) " /\\ a = mz -> t = mz")
			`(Lsyl lfaEndIs (mpbid (Lsyl sx_indCong (sylc xPairEq ,refl (sylc xPairEq ,refl anr))) anl)))
		(theorem F lfaBegins ((t a x j y s h set)) (str "((lfsOwn t a /\\ " (fine 6 'a) ") /\\ (x = pr a j /\\ io_chain x " wells " y)) /\\ " end " -> (h = j /\\ (s = mz -> t = mz)) \\/ lfaOwn t j y")
			(cases* '(Lsyl lfaPhase (anim1 anr))
				`(orld (iand ,(fst 'anr) (exp (Lsyl lfaOfEnd (iand ,(fst (fst (fst (fst (up 2))))) (Lmpd anr ,(snd (at 2 1))))))))
				`(orrd (!! xPut z (! xSetS a) (iand
							(iand (mpbird (Lsyl lfsOwnC (iand ,refl anr)) ,(fst (fst (fst (up 2))))) (mpbird (Lsyl sx_indCong (sylc xPairEq ,refl anr)) ,(snd (fst (fst (up 2))))))
							(mpbird (Lsyl lfaNextFrom anr) ,(at 2 1)))))))

		# -- An event of the free run where the eager one has its next event
		(theorem F lfaGoOf ((s e t set)) #"lfdEvent s e t -> lm_go lp_table lp_operations s e t"
			(cases* 'Lid `(orrd (orld ,(snd 'anr))) '(orrd (orrd (Lsyl lfvOkIn anr)))))
		(theorem F lfaFine ((s e t set)) (str (fine 6 's) " /\\ lfdEvent s e t -> " (fine 6 't)) '(Lsyl klGo (anim2 lfaGoOf)))
		(theorem F lfaStill ((s e t set)) #"lfdEvent s e t -> lfsStill s" (cases* 'Lid `(orrd (orld ,(fst 'anr))) `(orld (orld (Lsyl lfvEndOk ,(fst 'anr))))))
		(define F (add-tidy F 'lfaTidyDone '((t set)) (str "t = mz /\\ mz = mz -> " (tidy 8 't))))
		(theorem F lfaAlikeC ((a b c set)) #"a = b -> (lm_alike a c <-> lm_alike b c)" (proof (by congr)))
		(theorem F lfaAlikeIn ((a b set) (bound s t u n x v w set))
			#"((a = b \/ E. s E. t E. u (a = lm_out s t /\ b = lm_out s u)) \/ (lm_isRead a /\ lm_isRead b)) \/ E. n E. x E. v E. w (a = lm_asked n x v /\ b = lm_asked n x w) -> lm_alike a b" 'Lid)
		(theorem F lfaAlike ((a b set)) #"a = b -> lm_alike a b" '(Lsyl (!! lfaAlikeIn s t u n x v w) (orld (orld (orld Lid)))))
		(theorem F lfaMeet ((t e f u g w set))
			(str "((lfsOwn t e /\\ " (fine 6 'e) ") /\\ lfdEvent e f u) /\\ lfdEvent t g w -> lm_alike f g /\\ (f = g -> lfsOwn w u)")
			(cases* 'anr
				'(Lsyl lfdActing (anim1 anl))
				(note `(Lsyl lfdEnding (iand (iand ,(fst (fst (fst 'anl))) ,(snd (fst 'anl))) ,(fst 'anr)))
					`(iand (Lsyl lfaAlike ,(tr (fst 'anr) (sym (fst (snd (at 2 1))))))
						(a1d (iand (Lsyl lfvDone (iand ,(snd (snd (at 2 1))) ,(snd 'anr))) (Lsyl lfaTidyDone (iand ,(snd (snd (at 2 1))) (La1i mEqId)))))))))

		# -- What a free run may be: on its way, or as far as the eager one, or it gave up, or was told something else
		(def F local lfaGave ((j h set) (dummy k set)) wff #"E. k (j = pr lm_gaveUp k /\ io_chain k io_adds h)")
		(def F local lfaParts ((h j set) (dummy k a b set)) wff #"E. k E. a E. b ((lm_did k a h /\ lm_did k b j) /\ (lm_alike a b /\ ~ a = b))")
		# where the eager one ended, so did the free one
		(def F local lfaOver ((t j s h set)) wff #"io_chain h io_adds j /\ (s = mz -> t = mz /\ j = h)")
		(def F local lfaDone ((t j s h set)) wff #"(lfaOver t j s h \/ (t = mz /\ lfaGave j h)) \/ lfaParts h j")
		(def F local lfaIs ((t j y s h set)) wff #"lfaAt t j y \/ lfaDone t j s h")
		(theorem F lfaGaveIn ((bound k set) (j h set)) #"j = pr lm_gaveUp k /\ io_chain k io_adds h -> lfaGave j h" '(!! iex k))
		(theorem F lfaPartsIn ((bound k a b set) (h j set)) #"(lm_did k a h /\ lm_did k b j) /\ (lm_alike a b /\ ~ a = b) -> lfaParts h j" (ex '(k a b) 'Lid))
		(theorem F lfaDidIn ((bound p set) (h a j set)) #"p = pr a h /\ io_chain p io_adds j -> lm_did h a j" '(!! iex p))
		(theorem F lfaDidLog ((h a j e k set)) #"lm_did h a j /\ lfaAdds e j k -> lm_did h a k"
			(open '(Lsyl (!! lcDidE p) anl) (list '(p) `(Lsyl (!! lfaDidIn p) (iand ,(fst 'anr) (Lsyl lfaLog (iand ,(snd 'anr) ,(snd (up 1)))))))))
		(theorem F lfaDidC ((H A D class) (j set)) #"A = D -> (lm_did H A j <-> lm_did H D j)" (proof (by congr)))
		(theorem F lfaPartC ((K L A F0 B E class) (h j set))
			#"K = L /\ (A = F0 /\ B = E) -> ((lm_did K A h /\ lm_did K B j) /\ (lm_alike A B /\ ~ A = B) <-> (lm_did L F0 h /\ lm_did L E j) /\ (lm_alike F0 E /\ ~ F0 = E))" (proof (by congr)))
		(define F (add-theorem F 'lfaGaveReal '((e set)) #"e = lm_gaveUp /\ e = mz -> mz = u1" '(:steps (by decide))))
		(define F (add-theorem F 'lfaActsMz '((s set)) #"lfmActs s /\ s = mz -> mz = u1" '(:steps (by decide))))
		(define F (add-theorem F 'lfaOkMz '((s set)) #"lfvOk s /\ s = mz -> mz = u1" '(:steps (by decide))))
		(define F (add-theorem F 'lfaErrsMz '((s set)) #"lfsErrs s /\ s = mz -> mz = u1" '(:steps (by decide))))
		(theorem F lfaNoKind ((s e t set)) #"lfdKind s e t /\ s = mz -> mz = u1"
			(cases* 'anl
				(cases* 'anr
					`(Lsyl lfcDead (iand ,(snd (up 2)) (Lsyl anl (Lsyl (bi1i lfmFreeAt) ,(snd 'anr)))))
					(cases* 'anr `(Lsyl lfaActsMz (iand ,(fst 'anr) ,(snd (up 3)))) `(Lsyl lfaOkMz (iand ,(fst 'anr) ,(snd (up 3))))))
				(cases* '(Lsyl anr anr)
					(cases* 'anr `(sylc absurd ,(fst 'anr) ,(snd (up 3))) `(Lsyl lfaErrsMz (iand anr ,(snd (up 3)))))
					`(sylc absurd ,(fst 'anr) ,(snd (up 2))))))
		(theorem F lfaDoIn ((P O class) (s e t set) (bound m n set))
			#"lf_go P O s e t \/ t = mz /\ (lf_fails P O s /\ E. m E. n (bytes_seq m n /\ e = lm_err m) \/ ~ s = mz /\ e = lm_gaveUp) -> lfeDo P O s e t" 'Lid)
		(theorem F lfaMay ((s p set)) (str "~ s = mz /\\ p = pr lm_gaveUp mz -> pr s p e. " free)
			`(!! opsUse e (La1i (xSetP ,(num-set 4) ,(num-set 0))) (!! opsUse t (La1i ,(num-set 0))
				(sylc xElL (sylc xPairEq ,refl ,(tr `(sylc xPairEq ,(at 2 1) ,(at 2 2)) (sym (snd (up 2)))))
					(Lsyl lfeMayIn (Lsyl (!! lfaDoIn m n) (orrd (iand ,(at 2 2) (orrd (iand ,(fst (up 2)) ,(at 2 1)))))))))))
		(theorem F lfaNoUb ((s set)) (str "run_ub " free " s -> mz = u1")
			(never `(sylc absurd ,(snd '(!! lfaUbE p)) (!! xPut p (xSetP (xSetP ,(num-set 4) ,(num-set 0)) ,(num-set 0)) (Lsyl lfaMay (iand ,(fst '(Lsyl (!! lfaUbE p) anl)) anr))))))
		(theorem F lfaAtGrows ((t j y s h set)) #"lfaAt t j y /\ y = pr s h -> io_chain j io_adds h"
			(open 'anl
				(list '(e f u c z)
					`(!! opsUse p (La1i (xSetP xSetS xSetS))
						(Lsyl lfhFrom (iand anr
							(Lsyl lfaGrows (iand (iand ,(tr (fst (snd (snd (at 2 1)))) `(sylc xPairEq ,refl ,(sym 'anr))) ,(snd (snd (snd (at 2 1))))) ,(snd (up 2))))))))))
		(theorem F lfaDoneOn ((t e x j k s h set)) #"(lfaDone t j s h /\ lfdKind t e x) /\ lfaAdds e j k -> lfaDone x k s h"
			(cases* '(Lsyl anl anl)
				(cases* 'anr
					`(orld (orld (iand (Lsyl lfaLog (iand ,(fst 'anr) ,(snd (up 2))))
							(exp ,(never `(Lsyl lfaNoKind (iand ,(snd (fst (up 3))) ,(fst `(Lmpd anr ,(snd (at 2 1)))))))))))
					(never `(Lsyl lfaNoKind (iand ,(snd (fst (up 2))) ,(fst 'anr)))))
				(open 'anr
					(list '(l a b)
						`(orrd (Lsyl (!! lfaPartsIn l a b)
							(iand (iand ,(fst (fst 'anr)) (Lsyl lfaDidLog (iand ,(snd (fst 'anr)) ,(snd (up 2))))) ,(snd 'anr))))))))
		(theorem F lfaAtQuiet ((t x j k y set)) #"(lfaAt t j y /\ iterEdge t x lfmFree) /\ k = j -> lfaAt x k y"
			(open '(Lsyl anl anl)
				(list '(e f u c z)
					(open `(Lsyl lfsStep (iand (iand ,(fst (fst 'anr)) (iand (Lsyl lfdHalts ,(fst (snd 'anr))) ,(snd (fst 'anr)))) ,(snd (fst (up 1)))))
						(list '(e2 z2)
							`(Lsyl (!! lfaAtIn e f u c z2)
								(iand (iand ,(snd 'anr) (Lsyl lfsTowardE (iand ,(snd (fst 'anr)) ,(fst (fst 'anr)))))
									(iand ,(fst (snd (at 2 1)))
										(iand ,(tr (fst (snd (snd (at 2 1)))) `(sylc xPairEq ,refl (sylc xPairEq ,refl ,(sym (snd (up 2))))))
											,(snd (snd (snd (at 2 1)))))))))))))
		(theorem F lfaMeets ((t e z set)) (str "((lfsStands t z /\\ lfmToward e z) /\\ lfsStill t) -> lfsOwn t e /\\ " (fine 6 'e))
			`(iand lfdMeets (Lsyl lfqFineTo ,(snd (fst 'Lid)))))
		(theorem F lfaAtFails ((t j y set)) #"lfaAt t j y /\ lfdFails t -> mz = u1"
			(open 'anl
				(list '(e f u c z)
					`(Lsyl lfdNoFail (iand (iand (Lsyl anl (Lsyl lfaMeets (iand ,(fst 'anr) (Lsyl lfdStill ,(snd (up 1)))))) ,(fst (snd 'anr))) ,(snd (up 1)))))))
		# the platform told the free run E after the history J, and the eager one something else
		(def F local lfaTold ((h k j e set) (dummy f set)) wff #"E. f ((lm_did j f h /\ lm_did j e k) /\ (lm_alike f e /\ ~ f = e))")
		(theorem F lfaAtEvent ((t j y e x k s h set))
			(str "((lfaAt t j y /\\ " end ") /\\ lfdEvent t e x) /\\ lfaAdds e j k -> ((h = k /\\ (s = mz -> x = mz)) \\/ lfaOwn x k y) \\/ lfaTold h k j e")
			(open '(Lsyl anl (Lsyl anl anl))
				(list '(f g u c z)
					(note `(Lsyl lfaMeets (iand ,(fst 'anr) (Lsyl lfaStill ,(snd (fst (up 1))))))
						(note `(Lsyl lfaAdd (iand ,(snd (up 2)) (Lsyl inot (exp ,(never `(Lsyl lfaReal (iand ,(snd (fst (up 3))) anr)))))))
							(note `(Lsyl lfaMeet (iand (iand ,(at 2 1) ,(fst (snd (at 3 1)))) ,(snd (fst (up 3)))))
								(cases* '(La1i (! em #"g = e"))
									`(orld (Lsyl lfaBegins (iand
										(iand
											(iand (Lmpd anr ,(snd (at 2 1))) (Lsyl lfaFine (iand ,(snd (at 4 1)) ,(fst (snd (at 5 1))))))
											(iand ,(tr (fst (snd (snd (at 5 1)))) `(sylc xPairEq ,refl ,(tr `(sylc xPairEq ,(at 2 2) ,refl) (sym (at 3 1)))))
												,(snd (snd (snd (at 5 1))))))
										,(snd (fst (fst (up 5)))))))
									`(!! opsUse p (La1i (xSetP xSetS xSetS)) (!! opsUse q (La1i (! xSetS k))
										(orrd (!! xPut f1 (! xSetS g)
											(iand
												(iand
													(mpbird (Lsyl lfaDidC anr)
														(Lsyl (!! lfaDidIn p)
															(iand ,(at 3 1) (Lsyl lfaGrows (iand (iand ,(tr (fst (snd (snd (at 8 1)))) `(sylc xPairEq ,refl ,(sym (at 3 1)))) ,(snd (snd (snd (at 8 1))))) ,(fst (snd (fst (fst (up 8))))))))))
													(Lsyl (!! lfaDidIn q) (iand ,(tr (at 2 1) (at 6 1)) (Lsyl ioR0 ,(sym (at 2 1))))))
												(iand (mpbird (Lsyl lfaAlikeC anr) ,(fst (at 5 1))) (mpbird (noteqd (Lsyl Teqeq1 anr)) ,(at 4 1)))))))))))))))
		(theorem F lfaPartsAt ((l f e h j set)) #"(lm_did l f h /\ lm_did l e j) /\ (lm_alike f e /\ ~ f = e) -> lfaParts h j"
			`(!! xPut k (! xSetS l) (!! xPut a (! xSetS f) (!! xPut b (! xSetS e)
				(mpbird (Lsyl lfaPartC (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))) ,(up 3))))))
		(theorem F lfaGaveUp ((j k h e set)) #"(e = lm_gaveUp /\ lfaAdds e j k) /\ io_chain j io_adds h -> lfaGave k h"
			`(!! xPut l (! xSetS j)
				(iand ,(tr `(Lsyl lfaAdd (iand ,(snd (fst (up 1))) (Lsyl inot (exp ,(never `(Lsyl lfaGaveReal (iand ,(fst (fst (up 2))) anr))))))) `(sylc xPairEq ,(fst (fst (up 1))) ,(sym 'anr)))
					(mpbird (Lsyl lfhFromC anr) ,(snd (up 1))))))
		(theorem F lfaOverIn ((t j s h set)) #"h = j /\ (s = mz -> t = mz) -> lfaOver t j s h"
			`(iand (Lsyl ioR0 ,(sym 'anl)) (exp (iand (Lmpd anr ,(snd 'anl)) ,(sym (fst 'anl))))))
		(theorem F lfaIsStep ((t j y s h x k set)) (str "((lfaIs t j y s h /\\ " end ") /\\ lfaSteps " free " t j x k) -> lfaIs x k y s h")
			(open 'anr
				(list '(e)
					(note '(Lsyl lfdKinds (Lsyl anl anr))
						(cases* (fst (fst (up 2)))
							(cases* (at 2 1)
								(cases* 'anr
									`(orld (Lsyl lfaAtQuiet (iand (iand ,(at 3 1) ,(snd 'anr)) (Lsyl lfaNoAdd (iand ,(snd (at 5 1)) ,(fst 'anr))))))
									(cases* `(Lsyl lfaAtEvent (iand (iand (iand ,(at 3 1) ,(snd (fst (up 5)))) anr) ,(snd (at 5 1))))
										(cases* 'anr
											'(orrd (orld (orld (Lsyl lfaOverIn anr))))
											'(orld (Lsyl lfaOwnAt anr)))
										(open 'anr (list '(f) '(orrd (orrd (Lsyl lfaPartsAt anr)))))))
								(cases* (snd 'anr)
									(never `(Lsyl lfaAtFails (iand ,(at 3 1) anr)))
									`(orrd (orld (orrd (iand ,(fst (at 2 1))
										(Lsyl lfaGaveUp (iand (iand ,(snd 'anr) ,(snd (at 5 1))) (Lsyl lfaAtGrows (iand ,(at 3 1) ,(fst (snd (fst (up 5))))))))))))))
							`(orrd (Lsyl lfaDoneOn (iand (iand anr ,(at 2 1)) ,(snd (at 3 1))))))))))
		(def F local lfaRuns ((y s h set) (V class) (dummy t j set)) wff #"E. t E. j (V = pr t j /\ lfaIs t j y s h)")
		(def F local lfaRunning ((y s h set) (dummy v set)) class #"{v | lfaRuns y s h v}")
		(theorem F lfaRunsC ((y s h set) (V W class)) #"V = W -> (lfaRuns y s h V <-> lfaRuns y s h W)" (proof (by congr)))
		(theorem F lfaRunsAt ((y s h v set)) #"v ec. lfaRunning y s h <-> lfaRuns y s h v" '(ax_mp mEqId (!! indBeta v1 lfaRunsC)))
		(theorem F lfaRunsStep ((y s h v w set)) (str "(" end " /\\ v ec. lfaRunning y s h) /\\ iterEdge v w " frees " -> w ec. lfaRunning y s h")
			(open '(Lsyl (bi1i lfaRunsAt) (Lsyl anr anl))
				(list '(t j)
					(open `(Lsyl lfaTaken (iand ,(fst 'anr) ,(snd (up 1))))
						(list '(x k)
							(cases* `(Lsyl lfaTakenAs ,(snd 'anr))
								`(Lsyl (bi2i lfaRunsAt) ,(ex '(x k) `(iand ,(fst (at 2 1)) (Lsyl lfaIsStep (iand (iand ,(snd (at 3 1)) ,(fst (fst (up 3)))) anr)))))
								(never '(Lsyl lfaNoUb (Lsyl anl anr)))))))))
	))
