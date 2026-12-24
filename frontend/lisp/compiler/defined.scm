# A program of the dialect that does only what a program of the language does never gets to an undefined state
(define-library (frontend lisp compiler defined)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(prefix (only (frontend lisp push correct) F) frontend/lisp/push/correct:)
		(prefix (only (frontend sx baseline proof safe) F) frontend/sx/baseline/proof/safe:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/compiler/defined"))
		(import-unit F frontend/lisp/push/correct:F)
		(import-unit F frontend/sx/baseline/proof/safe:F)
		(define V 'xSetS)

		# -- `pr u8 mz` is no event of the language
		(define alien (tset '(8 . 0)))
		(theorem F lccGoNo ((s e t set)) #"lm_go lp_table lp_operations s e t /\ e = pr u8 mz -> mz = u1"
			(proof (by decide lm_binds lm_isList lp_pure bytes_seq io_starts finiteNat (through lqnOut lqnOperOut))))
		(theorem F lccErrNo ((s e t set)) #"lmErr lp_table lp_operations s e t /\ e = pr u8 mz -> mz = u1" (proof (by decide lm_go bytes_seq)))
		(theorem F lccUpNo ((y e t set)) #"(y = pr e t /\ y = pr lm_gaveUp mz) /\ e = pr u8 mz -> mz = u1" (proof (by decide)))
		(theorem F lccLimitedNo ((s e t set)) #"pr s (pr e t) e. lm_stepLimited lp_table lp_operations /\ e = pr u8 mz -> mz = u1"
			`(!! opsUse y1 (La1i ,(tset '(e . t)))
				,(cases* `(Lsyl (bi1i lpuLimited) (Lsyl (bi2i xEdge) (sylc xElL (sylc xPairEq ,refl ,(sym 'anr)) ,(fst 'anl))))
					(cases* `(mpbid (Lsyl (lmStepAt xSetS) ,refl) (sylc xElL (sylc xPairEq ,refl ,(at 2 1)) anr))
						`(Lsyl lccGoNo (iand anr ,(snd (up 3))))
						`(Lsyl lccErrNo (iand anr ,(snd (up 3)))))
					`(Lsyl lccUpNo (iand (iand ,(at 2 1) ,(snd 'anr)) ,(snd (up 2)))))))
		(theorem F lccLimited ((s e t set)) #"pr s (pr e t) e. lm_stepLimited lp_table lp_operations -> ~ e = pr u8 mz" '(lrwNever lccLimitedNo))

		# -- So it is never the last one of a history
		(def F local lccFree ((h set) (dummy k set)) wff #"~ E. k h = pr (pr u8 mz) k")
		(theorem F lccFreeC ((h j set)) #"h = j -> (lccFree h <-> lccFree j)" (proof (by congr)))
		(theorem F lccSome ((h set) (bound k set)) #"E. k h = pr (pr u8 mz) k -> ~ h = mz"
			`(!! eex k (lrwNever (sylc absurd (La1i (xPairNe ,alien)) ,(tr2 'anl 'anr)))))
		(theorem F lccFree0 ((h set)) #"h = mz -> lccFree h" '(Lsyl (ax_mp (!! lccSome k) con3) notnot1))
		(theorem F lccSame ((e h j set) (bound k set)) #"E. k j = pr (pr u8 mz) k -> ~ (~ e = pr u8 mz /\ j = pr e h)"
			`(!! eex k (lrwNever (sylc absurd ,(fst 'anr) ,(fst `(xInjD ,V ,V ,alien ,V ,(tr2 (snd 'anr) 'anl)))))))
		(theorem F lccFreeS ((e h j set)) #"~ e = pr u8 mz /\ j = pr e h -> lccFree j" '(Lsyl (ax_mp (!! lccSame k) con3) notnot1))
		(theorem F lccCan ((Q O class) (s set) (bound p set)) #"~ s = mz -> E. p pr s p e. lm_stepLimited Q O"
			`(!! xPut p ,(tset '((4 . 0) . 0)) (sylc xElL (sylc xPairEq ,refl ,(sym 'anr)) (Lsyl lpuGivesUp anl))))
		(theorem F lccNoUb ((Q O class) (s set)) #"~ run_ub (lm_stepLimited Q O) s"
			'(ax_mp (sylc absurd anr (Lsyl (!! lccCan p1) anl)) inot))
		(def F local lccK ((dummy v s h set)) class #"{v | E. s E. h (v = pr s h /\ lccFree h)}")
		(theorem F lccKAt ((v set) (bound s h set)) #"v ec. lccK <-> E. s E. h (v = pr s h /\ lccFree h)"
			'(!! mBeta x (!! exeqd s (!! exeqd h (aneq1d (Lsyl Teqeq1 (bi2i mSetEq)))))))
		(theorem F lccKI ((v s h set)) #"v = pr s h /\ lccFree h -> v ec. lccK"
			`(Lsyl (bi2i (!! lccKAt s1 h1)) (!! xPut s1 ,V (!! xPut h1 ,V
				(iand ,(tr (fst (up 2)) `(sylc xPairEq ,(sym (at 2 1)) ,(sym (at 2 2)))) (mpbird (Lsyl lccFreeC ,(at 2 2)) ,(snd (up 2))))))))
		(theorem F lccKS ((G wff) (v w set)) #"(G /\ v ec. lccK) /\ iterEdge v w (run_step (lm_stepLimited lp_table lp_operations)) -> w ec. lccK"
			(open `(Lsyl (bi1i (!! lccKAt s0 j0)) ,(snd 'anl))
				(list '(s0 j0)
					(open `(Lsyl ioRunAt ,(snd (up 1)))
						(list '(s h t1 k)
							(note `(mpbid (Lsyl lccFreeC ,(snd `(xInjD ,V ,V ,V ,V ,(tr2 (fst (at 2 1)) (fst (fst (at 2 2))))))) ,(snd (at 2 1)))
								`(Lsyl lccKI (iand ,(snd (fst (at 3 2)))
									,(open (snd (at 3 2))
										(list '(e)
											(cases* 'anr
												(cases* (snd 'anr)
													`(mpbird (Lsyl lccFreeC ,(snd 'anr)) ,(at 6 3))
													`(Lsyl lccFreeS (iand (Lsyl lccLimited ,(fst (at 2 1))) ,(snd 'anr))))
												`(sylc absurd (La1i lccNoUb) ,(fst 'anr)))))))))))))
		(theorem F lccLast ((E class) (g h set)) #"g ec. lm_limited lp_table lp_operations E /\ g = pr (pr u8 mz) h -> mz = u1"
			(open `(Lsyl (bi1i (!! xTracesAt s t x y n)) anl)
				(list '(s t x y n)
					(note `(Lsyl (!! xReach v1 w1 lccKS) (iand
							(iand (La1i tru) (!! opsUse h1 (La1i ,(num-set 0))
								(Lsyl lccKI (iand ,(tr (fst (snd (fst (at 2 1)))) `(sylc xPairEq ,refl ,(sym 'anr))) (Lsyl lccFree0 anr)))))
							,(snd 'anr)))
						(open '(Lsyl (bi1i (!! lccKAt s1 h2)) anr)
							(list '(s1 h2)
								`(sylc absurd ,(snd 'anr)
									(!! xPut k1 ,V
										,(tr (snd `(xInjD ,V ,V ,V ,V ,(tr2 (fst (at 4 3)) (snd (snd (fst (at 4 1)))))))
											(tr (snd (up 4)) `(sylc xPairEq ,refl ,(sym 'anr))))))))))))

		# -- A state where nothing is defined would give it
		(theorem F lccAny ((I T class) (bound b set) (h e g set)) #"(skr_reach I T b h /\ run_ub T b) /\ g = pr e h -> g ec. traces I T"
			`(Lsyl (!! skrOut1 b) (iand (Lsyl skrReachS (iand ,(fst 'anl) (Lsyl abpS_runU (iand (iand ,(snd 'anl) ,refl) anr)))) ,refl)))
		(theorem F lccDefinedNo ((P E class) (bound b set) (h set))
			#"(refines (ll_traces lp_table lp_operations P) (lm_limited lp_table lp_operations E) /\ skr_reach (ll_start P) (ll_step lp_table lp_operations P) b h) /\ run_ub (ll_step lp_table lp_operations P) b -> mz = u1"
			`(!! opsUse e1 (La1i ,alien) (!! opsUse g1 (La1i ,(tset '((8 . 0) . h)))
				(Lsyl lccLast (iand
					(Lmpd (Lsyl (!! lccAny b) (iand (iand ,(snd (fst (up 2))) ,(snd (up 2))) ,(tr 'anr `(sylc xPairEq ,(sym (at 2 1)) ,refl))))
						(Lsyl refines_at ,(fst (fst (up 2)))))
					anr)))))
		(def F lcc_defined ((P class) (dummy h b set)) wff
			#"A. h A. b (skr_reach (ll_start P) (ll_step lp_table lp_operations P) b h -> ~ run_ub (ll_step lp_table lp_operations P) b)")
		(theorem F pub lcc_definedOf ((P E class))
			#"refines (ll_traces lp_table lp_operations P) (lm_limited lp_table lp_operations E) -> lcc_defined P"
			'(!! iald h1 (!! iald b1 (exp (lrwNever (!! lccDefinedNo b1))))))))
