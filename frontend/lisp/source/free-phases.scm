# The kinds of steps that a free run has, and which of them are there where the eager one does an event next
(define-library (frontend lisp source free-phases)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset inst)
		(only (frontend lisp source fine) add-theorem fine)
		(only (frontend lisp source free-relation) same)
		(only (frontend lisp source free-tidy) tidy)
		(prefix (only (frontend lisp source free-events) F) frontend/lisp/source/free-events:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/source/free-phases"))
		(import-unit F frontend/lisp/source/free-events:F)
		(define (never p) `(sylc absurd (La1i ,(ne 0 1)) ,p))

		# -- The primitives: a quiet step, or an error
		(define F (add-theorem F 'lfdRowQuiet '((n y a e v set)) #"(rwRow n y /\ y = pr a (pr e v)) /\ ~ v = mz -> e = mz" '(:steps (by decide lp_pure bytes_seq))))
		(define F (add-theorem F 'lfdRowError '((n y a e v set)) #"(rwRow n y /\ y = pr a (pr e v)) /\ v = mz -> n = lp_error" '(:steps (by decide lp_pure bytes_seq))))
		(define (row-of name)
			`(!! opsUse y1 (La1i (xSetP xSetS (xSetP xSetS xSetS)))
				(Lsyl ,name (iand (iand (Lsyl (bi1i rwRowAt) (Lsyl (bi2i xEdge) (sylc xElL (sylc xPairEq ,refl ,(sym 'anr)) ,(fst 'anl)))) anr) ,(snd 'anl)))))
		(theorem F lfdQuietRow ((n a e v set)) #"pr n (pr a (pr e v)) e. lp_table /\ ~ v = mz -> e = mz" (row-of 'lfdRowQuiet))
		(theorem F lfdErrorRow ((n a e v set)) #"pr n (pr a (pr e v)) e. lp_table /\ v = mz -> n = lp_error" (row-of 'lfdRowError))
		(define F (add-theorem F 'lfdPrimQuiet '((s e t set)) #"lm_primStep lp_table s e t /\ ~ t = mz -> e = mz" '(:steps (by decide lp_table (through lfdQuietRow)))))
		(define F (add-theorem F 'lfdRtOn '((t v k set)) #"t = lm_rt v k /\ t = mz -> mz = u1" '(:steps (by decide))))
		(theorem F lfdPrimErrs((s e t set)) #"lm_primStep lp_table s e t /\ t = mz -> lfsErrs s"
			(open 'anl
				(list '(n a v k)
					(cases* (snd 'anr)
						(ex '(a k)
							(tr (fst (fst (at 2 1)))
								`(sylc xPairEq ,refl (sylc xPairEq (sylc xPairEq ,refl (Lsyl lfdErrorRow (iand ,(snd (fst (at 2 1))) ,(fst 'anr)))) ,refl))))
						(never `(Lsyl lfdRtOn (iand ,(snd 'anr) ,(snd (up 2)))))))))

		# -- The kinds of steps
		(def F local lfdGoes ((S class) (dummy e t set)) wff #"E. e E. t lf_go lp_table lp_operations S e t")
		(def F local lfdFails ((S class)) wff #"(~ S = mz /\ ~ lfdGoes S) \/ lfsErrs S")
		(def F local lfdQuiet ((s e t set)) wff #"e = mz /\ iterEdge s t lfmFree")
		(def F local lfdEvent ((S E T class)) wff #"lfvDoes S E T \/ (lfvOk S /\ (E = lm_ok /\ T = mz))")
		(def F local lfdKind ((s e t set)) wff #"(lfdQuiet s e t \/ lfdEvent s e t) \/ (t = mz /\ (lfdFails s \/ (~ s = mz /\ e = lm_gaveUp)))")
		(theorem F lfdGoC ((P O S E T D class)) #"E = D -> (lm_go P O S E T <-> lm_go P O S D T)" (proof (by congr)))
		(theorem F lfdMoves ((e s t set)) #"e = mz /\ lm_go lp_table mz s e t -> lfcMoves s t"
			`(!! xPut e1 (! xSetS e) (iand ,(tr 'anr (fst (up 1))) (mpbird (Lsyl lfdGoC anr) ,(snd (up 1))))))
		(theorem F lfdOwn ((e s t set)) #"(~ lf_early s /\ (e = mz /\ lm_go lp_table mz s e t)) /\ ~ t = mz -> iterEdge s t lfmFree"
			`(Lsyl (bi2i lfmFreeAt) (anim1 (Lsyl lfpFreeOf (anim2 lfdMoves)))))
		(define F
			(fold
				(λ (u r)
					(let ((step (cadr r)) (move (caddr r)) (no (cadddr r)))
						(add-theorem u (car r) '((e s t set)) (str "~ lf_early s /\\ (e = mz /\\ " step " s t) -> lfdQuiet s e t")
							`(iand ,(fst 'anr) (Lsyl lfdOwn (iand (iand anl (iand ,(fst 'anr) (Lsyl ,move anr))) (Lsyl inot (exp ,(never `(Lsyl ,no (iand anr ,(snd (snd 'anl)))))))))))))
				F
				'((lfdEv "lm_evStep" lfzMoveEv lfzMoveEvOn) (lfdRt "lm_rtStep" lfzMoveRt lfzMoveRtOn) (lfdAp "lm_apStep" lfzMoveAp lfzMoveApOn) (lfdActs "lfcActs" lfzMoveActs lfzMoveActsOn))))
		(theorem F lfdPrim ((s e t set)) #"~ lf_early s /\ lm_primStep lp_table s e t -> lfdKind s e t"
			(cases* '(La1i (! em #"t = mz"))
				`(orrd (iand anr (orld (orrd (Lsyl lfdPrimErrs (iand ,(snd 'anl) anr))))))
				(note `(Lsyl lfdPrimQuiet (iand ,(snd 'anl) anr))
					`(orld (orld (iand anr (Lsyl lfdOwn (iand (iand ,(fst (up 2)) (iand anr (orld (orrd ,(snd (up 2)))))) ,(at 2 1)))))))))
		(define F
			(fold
				(λ (u r)
					(add-theorem u (car r) '((s v k e t set)) (str "s = lm_rt (lm_one v) (pr lm_kRun k) /\\ " (cadr r) " v e t k -> " (caddr r)) '(:steps (by decide lp_operations))))
				F
				'((lfdActPure "lfvAsPure" "e = mz /\\ lfcActs s t") (lfdActBind "lfvAsBind" "e = mz /\\ lfcActs s t") (lfdActOp "lfvAsOp" "lfmActs s"))))
		(theorem F lfdRun ((s e t set)) #"~ lf_early s /\ lm_runStep lp_operations s e t -> lfdKind s e t"
			(open '(Lsyl lfvRunsOf anr)
				(list '(v k)
					(let ((quiet (λ (name) `(orld (orld (Lsyl lfdActs (iand ,(fst (up 3)) (Lsyl ,name (iand ,(fst (at 3 1)) anr)))))))))
						(cases* (snd 'anr)
							(cases* 'anr (quiet 'lfdActPure) (quiet 'lfdActBind))
							`(orld (orrd (orld (iand (Lsyl lfdActOp (iand ,(fst (at 2 1)) anr)) ,(snd (up 2)))))))))))
		(define F
			(fold
				(λ (u r) (add-theorem u (car r) '((s t set)) (str (cadr r) " s t /\\ t = mz -> mz = u1") '(:steps (by decide lf_looks (through lfsLookedNo)))))
				F '((lfdPassesOn "lfcPasses") (lfdWakesOn "lfcWakes") (lfdAsksOn "lfcAsks") (lfdToldOn "lfcTold"))))
		(theorem F lfdLazy ((s t set)) #"lf_lazyStep s t -> ~ t = mz"
			(let ((no (λ (name) (never `(Lsyl ,name ,(let ((k (if (memq name '(lfdPassesOn lfdWakesOn)) 3 (if (eq? name 'lfdAsksOn) 2 1)))) `(iand anr ,(snd (up k)))))))))
				`(Lsyl inot (exp ,(cases* '(Lsyl lfcOutLazy anl) (cases* 'anr (cases* 'anr (no 'lfdPassesOn) (no 'lfdWakesOn)) (no 'lfdAsksOn)) (no 'lfdToldOn))))))
		(theorem F lfdGoKind ((s e t set)) #"lf_go lp_table lp_operations s e t -> lfdKind s e t"
			(cases* 'Lid
				(let ((quiet (λ (d name) `(orld (orld (Lsyl ,name (iand ,(fst (at (+ d 2) 1)) (iand ,(fst (at d 1)) anr))))))))
					(cases* '(Lsyl anr anr)
						(cases* 'anr
							(cases* '(Lsyl anr anr) (cases* 'anr (quiet 3 'lfdEv) (quiet 3 'lfdRt)) (quiet 2 'lfdAp))
							`(Lsyl lfdPrim (iand ,(fst (at 3 1)) anr)))
						(cases* 'anr
							`(Lsyl lfdRun (iand ,(fst (at 3 1)) anr))
							'(orld (orrd (orrd (Lsyl lfvOkOf anr)))))))
				`(orld (orld (iand ,(fst 'anr) (Lsyl (bi2i lfmFreeAt) (iand (!! xPut e1 ,(num-set 0) (iand anr (orrd (iand anr ,(snd (at 2 1)))))) (Lsyl lfdLazy ,(snd 'anr)))))))))
		(theorem F lfdPrimC ((P S E T U class)) #"T = U -> (lm_primStep P S E T <-> lm_primStep P S E U)" (proof (by congr)))
		(def F local lfdErring ((P S class) (dummy e set)) wff #"E. e lm_primStep P S e mz")
		(theorem F lfdFailsE ((P O class) (s set) (bound e t set)) #"lf_fails P O s -> (~ s = mz /\ ~ E. e E. t lf_go P O s e t) \/ lfdErring P s" 'Lid)
		(theorem F lfdDoE ((P O class) (s e t set) (bound m n set))
			#"lfeDo P O s e t -> lf_go P O s e t \/ t = mz /\ (lf_fails P O s /\ E. m E. n (bytes_seq m n /\ e = lm_err m) \/ ~ s = mz /\ e = lm_gaveUp)" 'Lid)
		(theorem F lfdFailsOf ((s set)) #"lf_fails lp_table lp_operations s -> lfdFails s"
			(cases* '(!! lfdFailsE e1 t1) '(orld anr)
				(open 'anr (list '(e1) `(!! opsUse t (La1i ,(num-set 0)) (orrd (Lsyl lfdPrimErrs (iand (mpbird (Lsyl lfdPrimC anr) ,(at 2 1)) anr))))))))
		(theorem F lfdKinds ((s e t set)) #"pr s (pr e t) e. lf_step lp_table lp_operations -> lfdKind s e t"
			`(!! opsUse y (La1i (xSetP xSetS xSetS))
				,(open `(Lsyl (bi1i lfeMayAt) (Lsyl (bi2i xEdge) (sylc xElL (sylc xPairEq ,refl ,(sym 'anr)) anl)))
					(list '(e1 t1)
						(let ((is `(xInjD xSetS xSetS xSetS xSetS ,(tr2 (at 2 1) (fst 'anr)))))
							(cases* `(Lsyl (!! lfdDoE m n) (mpbird (Lsyl lfeDoC (iand ,refl ,is)) ,(snd 'anr)))
								'(Lsyl lfdGoKind anr)
								(cases* '(Lsyl anr anr)
									`(orrd (iand ,(fst (at 2 1)) (orld (Lsyl lfdFailsOf ,(fst 'anr)))))
									`(orrd (iand ,(fst (at 2 1)) (orrd anr))))))))))

		# -- Where the eager state does an event, the free one can go on, and at an event the 2 are related
		(theorem F lfdGoOps ((s e t set)) #"lm_go lp_table mz s e t -> lm_go lp_table lp_operations s e t"
			(cases* 'Lid '(orld anr) (cases* 'anr '(orrd (orld (Lsyl lfmRunOps anr))) '(orrd (orrd anr)))))
		(theorem F lfdGoesIn ((s e t set)) #"lf_go lp_table lp_operations s e t -> lfdGoes s"
			`(!! xPut e1 (! xSetS e) (!! xPut t1 (! xSetS t) (mpbird (Lsyl lfeGoC (iand ,refl (iand ,(at 2 1) ,(at 2 2)))) ,(up 2)))))
		(theorem F lfdOfSteps ((s set)) #"lfzSteps s -> lfdGoes s"
			(open 'Lid
				(list '(t)
					(open '(Lsyl anl anr)
						(list '(e)
							(cases* (snd 'anr)
								`(Lsyl lfdGoesIn (orld (iand ,(fst 'anr) (Lsyl lfdGoOps ,(snd 'anr)))))
								'(Lsyl lfdGoesIn (orrd anr))))))))
		(theorem F lfdOfGo ((s e t set)) #"lm_go lp_table lp_operations s e t -> lfdGoes s"
			(cases* '(La1i (! em (lf_early s)))
				'(Lsyl lfdOfSteps (Lsyl lfzEarly anr))
				'(Lsyl lfdGoesIn (orld (iand anr anl)))))
		(theorem F lfdOfOk ((s set)) #"lfvOk s -> lfdGoes s"
			`(!! opsUse e (La1i ,(tset '(0 . 0))) (!! opsUse t (La1i ,(num-set 0)) (Lsyl lfdOfGo (orrd (orrd (Lsyl lfvOkIn (iand ,(up 2) (iand ,(at 2 1) ,(at 2 2))))))))))
		(theorem F lfdCan ((t z e u set)) #"lfsOwn t z /\ lfdEvent z e u -> lfdGoes t"
			(cases* 'anr
				(cases* '(Lsyl lfvBack (anim1 anl)) '(Lsyl lfdOfSteps anr)
					(open 'anr (list '(v) `(Lsyl lfdOfGo (orrd (orld ,(snd 'anr)))))))
				`(Lsyl lfdOfOk (Lsyl lfvOkBack (iand ,(fst 'anl) ,(fst 'anr))))))
		(define F (add-theorem F 'lfdOkActs '((s set)) #"lfmActs s /\ lfvOk s -> mz = u1" '(:steps (by decide))))
		(define F (add-theorem F 'lfdErrsActs '((s set)) #"lfsErrs s /\ lfmActs s -> mz = u1" '(:steps (by decide))))
		(define F (add-theorem F 'lfdErrsOk '((s set)) #"lfsErrs s /\ lfvOk s -> mz = u1" '(:steps (by decide))))
		(theorem F lfdHalts ((s e t set)) #"lfdEvent s e t -> lfsHalts s" (cases* 'Lid `(orrd ,(fst 'anr)) `(orld (Lsyl lfvEndOk ,(fst 'anr)))))
		(theorem F lfdStill ((s set)) #"lfdFails s -> lfsStill s"
			(cases* 'Lid `(orld (orrd (sylc con3 (La1i lfdOfSteps) ,(snd 'anr)))) '(orrd (orrd anr))))
		(theorem F lfdMeets ((t z e set)) #"(lfsStands t z /\ lfmToward e z) /\ lfsStill t -> lfsOwn t e"
			(note '(Lsyl lfsStops (anim1 anl))
				(cases* `(Lsyl lfsNext ,(snd (fst 'anl)))
					`(mpbid (Lsyl lfsOwnC (iand ,refl anr)) ,(at 2 1))
					(open 'anr
						(list '(w)
							(lets ((own (λ (d) (at (+ d 3) 1))) (step (λ (d) (at (+ d 1) 1)))
									(over (λ (d no name) (never `(Lsyl ,no (iand (Lsyl ,name (iand ,(fst (own d)) anr)) ,(step d)))))))
								(cases* (snd (fst (up 2)))
									(cases* 'anr (over 2 'lfmEndStuck 'lfvEndOver) (never `(sylc absurd anr (Lsyl lfzGoes (iand ,(own 2) ,(step 2))))))
									(cases* 'anr (over 2 'lfsActsNo 'lfsActsOver) (over 2 'lfsErrsNo 'lfsErrsOver)))))))))
		(theorem F lfdNoFail ((t e f u set)) #"(lfsOwn t e /\ lfdEvent e f u) /\ lfdFails t -> mz = u1"
			(cases* 'anr
				`(sylc absurd ,(snd 'anr) (Lsyl lfdCan ,(fst 'anl)))
				(note `(Lsyl lfsErrsOver (iand ,(fst (fst (fst 'anl))) anr))
					(cases* (snd (fst (up 2)))
						`(Lsyl lfdErrsActs (iand ,(at 2 1) ,(fst 'anr)))
						`(Lsyl lfdErrsOk (iand ,(at 2 1) ,(fst 'anr)))))))
		(theorem F lfdEnding ((t e f u set)) #"(lfsOwn t e /\ lfdEvent e f u) /\ lfvOk t -> f = lm_ok /\ u = mz"
			(note `(Lsyl lfvOkOver (iand ,(fst (fst 'anl)) anr))
				(cases* (snd (fst (up 1)))
					(never `(Lsyl lfdOkActs (iand ,(fst 'anr) ,(at 2 1))))
					(snd 'anr))))
		(theorem F lfdActing ((t e f u g w set))
			(str "((lfsOwn t e /\\ " (fine 6 'e) ") /\\ lfdEvent e f u) /\\ lfvDoes t g w -> lm_alike f g /\\ (f = g -> lfsOwn w u)")
			(open `(Lsyl lfvOver (iand ,(fst (fst (fst 'anl))) anr))
				(list '(v)
					(cases* (snd (fst (up 1)))
						(note `(Lsyl lnGoOnce (iand (iand (La1i lm_tablesClear) (Lsyl lcClear ,(snd (fst (fst (up 2))))))
									(iand (orrd (orld ,(snd 'anr))) (orrd (orld ,(snd (fst (at 2 1))))))))
							`(iand ,(fst 'anr)
								(exp (iand
									(mpbird (Lsyl sx_indCong (sylc xPairEq ,refl (sylc xPairEq ,refl (Lmpd anr ,(snd (at 2 1)))))) ,(snd (at 4 1)))
									(Lsyl lfyGoRun (iand ,(snd (fst (fst (fst (up 4))))) ,(snd (snd (up 4)))))))))
						(never `(Lsyl lfdOkActs (iand ,(fst (fst (at 2 1))) ,(fst 'anr))))))))
	))
