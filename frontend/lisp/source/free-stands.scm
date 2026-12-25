# The states of a free run between 2 events, also while a suspension is evaluated: each stands for a state of the eager run, and never gets
# stuck before that run waits for an event
(define-library (frontend lisp source free-stands)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset inst)
		(only (frontend lisp source once) grows)
		(only (frontend lisp source fine) add-theorem fine)
		(only (frontend lisp source free-relation) same add-related)
		(only (frontend lisp source free-tidy) tidy add-tidy)
		(prefix (only (frontend lisp source free-goes) F) frontend/lisp/source/free-goes:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/source/free-stands"))
		(import-unit F frontend/lisp/source/free-goes:F)
		(define (same-on a b) `(Lsyl sx_indCong (sylc xPairEq ,refl (sylc xPairEq ,a ,b))))
		(define (never p) `(sylc absurd (La1i ,(ne 0 1)) ,p))
		(define (none p) `(Lsyl inot (exp ,(never p))))

		# -- An eager run that waits: it has a value, or an operation for the platform. As `lfmToward` and what follows it, for both
		(def F local lfsHalts ((E class)) wff #"lfcEnd E \/ lfmActs E")
		(define F (add-theorem F 'lfsActsMoves '((s t set)) #"lfmActs s /\ lfcMoves s t -> mz = u1" '(:steps (by decide lm_binds lm_isList (through lfcNoRow)))))
		(theorem F lfsStuck ((s t set)) #"lfsHalts s /\ iterEdge s t lfmEager -> mz = u1"
			(cases* 'anl '(Lsyl lfmEndStuck (iand anr (Lsyl anr anl))) '(Lsyl lfsActsMoves (iand anr (Lsyl anl (Lsyl (bi1i lfmEagerAt) (Lsyl anr anl)))))))
		(define toward '(!! lfmTowardAt a b))
		(theorem F lfsOn ((e v w set)) #"(lfsHalts e /\ lfmToward e v) /\ iterEdge v w lfmEager -> lfmToward e w"
			`(iand (Lsyl lfmFineOn (iand ,(fst (snd 'anl)) anr))
				,(cases* `(Lsyl lfmHead ,(snd (snd 'anl)))
					(never `(Lsyl lfsStuck (iand ,(fst (fst (up 1))) (mpbird (Lsyl edgeL (Lsyl (bi1i mSetEq) anr)) ,(snd (up 1))))))
					(open 'anr
						(list '(u)
							`(mpbid (Lsyl lfmFromC (Lsyl (bi1i mSetEq) (Lsyl lfmEagerOnce (iand ,(fst (snd (fst (up 2)))) (iand ,(fst 'anr) ,(snd (up 2))))))) ,(snd 'anr)))))))
		(theorem F lfsStillTo ((s e x set)) #"(lfsHalts e /\ lfmToward e s) /\ io_chain s lfmEager x -> lfmToward e x"
			`(Lsyl (bi1i ,toward) (Lsyl (!! ioInd v w (Lsyl (bi2i ,toward) (Lsyl lfsOn (iand (iand ,(fst 'anl) (Lsyl (bi1i ,toward) ,(snd 'anl))) anr))))
					(iand (iand ,(fst 'anl) (Lsyl (bi2i ,toward) ,(snd 'anl))) anr))))
		(theorem F lfsHaltsC ((A B class)) #"A = B -> (lfsHalts A <-> lfsHalts B)" (proof (by congr)))
		(theorem F lfsNext ((e z set)) #"lfmToward e z -> z = e \/ lfmSteps lfmEager z"
			(cases* '(Lsyl lfmHead anr) `(orld ,(sym 'anr)) (open 'anr (list '(w) `(orrd ,(ex '(w) (fst 'anr)))))))
		(theorem F lfsGoodOf ((x set)) #"lfsHalts x \/ lfmSteps lfmEager x -> lfmGood x"
			(cases* 'Lid
				(cases* 'anr '(orld (orld anr)) '(orrd anr))
				(open 'anr (list '(w) `(orld (orrd (!! xPut x1 xSetS (!! xPut w1 (! xSetS w)
									(iand ,(at 2 1) (mpbird (Lsyl edgeL (Lsyl (bi1i mSetEq) ,(at 2 1))) (mpbird (Lsyl edgeR (Lsyl (bi1i mSetEq) anr)) ,(at 3 1))))))))))))
		(theorem F lfsOk ((s e set)) #"lfsHalts e /\ lfmToward e s -> lfmOk s"
			`(!! iald x (exp ,(cases* '(Lsyl lfsNext (Lsyl lfsStillTo Lid))
						`(Lsyl lfsGoodOf (orld (mpbird (Lsyl lfsHaltsC anr) ,(fst (fst (up 1))))))
						'(Lsyl lfsGoodOf (orrd anr))))))
		(def F local lfsLongs ((e set) (dummy v set)) class #"{v | lfmToward e v /\ run_endless lfmEager v}")
		(theorem F lfsLongAt ((e v set) (bound a b set)) #"v ec. lfsLongs e <-> lfmToward e v /\ run_endless lfmEager v" '(!! lvBeta a b (aneqd lfmTowardC lfpOnC)))
		(define long '(!! lfsLongAt a b))
		(theorem F lfsLongOn ((e v w set)) #"(lfsHalts e /\ v ec. lfsLongs e) /\ iterEdge v w lfmEager -> w ec. lfsLongs e"
			(note `(Lsyl (bi1i ,long) ,(snd 'anl))
				(open `(Lsyl lfmRunNext ,(snd 'anr))
					(list '(u)
						`(Lsyl (bi2i ,long)
							(iand (Lsyl lfsOn (iand (iand ,(fst (fst (up 2))) ,(fst (at 2 1))) ,(snd (up 2))))
								(mpbid (Lsyl lfpOnC (Lsyl (bi1i mSetEq) (Lsyl lfmEagerOnce (iand ,(fst (fst (at 2 1))) (iand ,(fst 'anr) ,(snd (up 2))))))) ,(snd 'anr))))))))
		(theorem F lfsEnds ((e z set)) #"lfsHalts e /\ lfmToward e z -> ~ run_endless lfmEager z"
			`(Lsyl inot (exp
				,(open `(Lsyl lfmRunNext (Lsyl anr (Lsyl (bi1i ,long)
								(Lsyl (!! ioInd v w lfsLongOn) (iand (iand ,(fst 'anl) (Lsyl (bi2i ,long) (iand ,(snd 'anl) anr))) ,(snd (snd 'anl)))))))
						(list '(u) (never `(Lsyl lfsStuck (iand ,(fst (fst (up 1))) ,(fst 'anr)))))))))
		(theorem F lfsOkEnds ((e z set)) #"lfsHalts e /\ lfmToward e z -> lfmOk z /\ ~ run_endless lfmEager z" '(iand lfsOk lfsEnds))

		# -- T stands for Z, by itself; or by its part X, a suspension that is evaluated, while K waits for its value, that of C
		(def F local lfsOwn ((T Z class)) wff (str (same 6 'T 'Z) " /\\ " (tidy 8 'T)))
		(def F local lfsBehind ((K U Z class) (dummy l set)) wff (str "E. l ((~ K = mz /\\ Z = lm_rt (lm_one U) l) /\\ (" (same 4 'K 'l) " /\\ " (tidy 5 'K) "))"))
		(def F local lfsRan ((E G X class) (dummy x y set)) wff #"E. y E. x ((y = lm_ev E G mz /\ x = X) /\ io_chain y lfmFree x)")
		(def F local lfsLooks ((K X Z class) (dummy e g s t set)) wff
			(str "E. e E. g E. s E. t ((K = pr (lf_kLook (lf_sus e g) s) mz /\\ lf_looks (lf_sus e g) mz s t) /\\ ((" (tidy 8 's) " /\\ " (same 6 's 'Z) ") /\\ lfsRan e g X))"))
		(def F local lfsWaits ((K X U Z class)) wff #"lfsBehind K U Z \/ lfsLooks K X Z")
		(def F local lfsAim ((U C class) (dummy c set)) wff #"E. c (c = C /\ lfpAim (lm_one U) c)")
		(theorem F lfsAimC ((U C V D class)) #"U = V /\ C = D -> (lfsAim U C <-> lfsAim V D)" (proof (by congr)))
		(theorem F lfsAimIn ((u c set)) #"lfpAim (lm_one u) c -> lfsAim u c" `(!! xPut c1 (! xSetS c) (iand anr (mpbird (Lsyl lfpAimC (iand ,refl (Lsyl (bi1i mSetEq) anr))) anl))))
		(theorem F lfsAimOut ((u c set)) #"lfsAim u c -> lfpAim (lm_one u) c" (open 'Lid (list '(c1) `(mpbid (Lsyl lfpAimC (iand ,refl (Lsyl (bi1i mSetEq) ,(fst 'anr)))) ,(snd 'anr)))))
		(def F local lfsPart ((i t z set) (dummy c k u x set)) wff #"E. x E. c E. u E. k ((pr x c e. i /\ lfcS k x t) /\ (lfsAim u c /\ lfsWaits k x u z))")
		(theorem F lfsOwnC ((A B C D class)) #"A = C /\ B = D -> (lfsOwn A B <-> lfsOwn C D)" (proof (by congr)))
		(theorem F lfsWaitsC ((K X U Z L W V Y class)) #"K = L /\ (X = W /\ (U = V /\ Z = Y)) -> (lfsWaits K X U Z <-> lfsWaits L W V Y)" (proof (by congr)))
		(define rules '(same lfsOwnC lfsWaitsC lfsAimC lfcSC))
		(def F local lfsRow ((i y set) (dummy t z set)) wff #"E. t E. z (y = pr t z /\ (lfsOwn t z \/ lfsPart i t z))")
		(def F local lfsRule ((dummy i y set)) class #"relationClass i y (lfsRow i y)")
		(def F local lfsStands ((T Z class)) wff #"sx_ind lfsRule (pr T Z)")
		(theorem F lfsRowC ((i y j x set)) #"i = j /\ y = x -> (lfsRow i y <-> lfsRow j x)" (proof (by congr)))
		(theorem F lfsRowAt ((i y set)) #"iterEdge i y lfsRule <-> lfsRow i y" `(!! relationAt i1 y1 (exp (Lsyl lfsRowC (iand ,(eqs 'anl) ,(eqs 'anr))))))
		(theorem F lfsRowMore ((r s y set) (bound z set)) #"A. z (z es. r -> z ec. s) /\ lfsRow r y -> lfsRow s y" `(:steps (by decide lfsOwn lfsWaits lfcS lfsAim ,rules)))
		(theorem F lfsMono () #"sx_mono lfsRule" (grows 'lfsRowAt 'lfsRowMore))
		(define F (add-theorem F 'lfsAtOwn '((t z y i set)) #"lfsOwn t z /\ y = pr t z -> lfsRow i y" `(:steps (by decide lfsOwn ,rules))))
		(theorem F lfsInOwn ((t z set)) #"lfsOwn t z -> lfsStands t z" `(sylc (!! sx_indI0c y (exp (!! iald i (Lsyl (bi2i lfsRowAt) lfsAtOwn)))) Lid (La1i (xSetP xSetS xSetS))))
		(define F
			(add-theorem F 'lfsAtPart '((t z x c k u x1 z1 w1 y1 i1 set))
				#"((((((((lfsStands x c /\ lfcS k x t) /\ (lfsAim u c /\ lfsWaits k x u z)) /\ x1 = pr x c) /\ z1 = pr x c) /\ w1 = pr x c) /\ y1 = pr t z) /\ x1 es. i1) /\ z1 es. i1) /\ w1 es. i1 -> lfsRow i1 y1"
				`(:steps (by decide lfsStands lfsWaits lfcS lfsAim ,rules))))
		(theorem F lfsInPart ((t z x c k u set)) #"(lfsStands x c /\ lfcS k x t) /\ (lfpAim (lm_one u) c /\ lfsWaits k x u z) -> lfsStands t z"
			`(Lsyl (!! lfrCloseAny x1 z1 w1 y1 i1 (xSetP xSetS xSetS) (iand ,(fst 'anl) (iand ,(fst 'anl) ,(fst 'anl))) (Lsyl (bi2i lfsRowAt) lfsAtPart)) (anim2 (anim1 lfsAimIn))))

		# -- What the part gave: B, and what its state T is with K behind
		(def F local lfsGave ((X U class) (dummy b set)) wff (str "E. b (X = lm_rt b mz /\\ (" (same 0 'b '(lm_one U)) " /\\ " (tidy 7 'b) "))"))
		(define F (add-tidy F 'lfsTidyRt '((x a set)) (str (tidy 8 'x) " /\\ x = lm_rt a mz -> " (tidy 7 'a)) '(through lfyOfList)))
		(define one-u (tset '(2 u 0 . 0)))
		(theorem F lfsAimEnd ((z w u set)) #"z = lm_rt w mz /\ lfpAim (lm_one u) z -> w = lm_one u"
			`(!! opsUse q (La1i ,one-u)
				,(tr `(Lsyl lfpAimEnd (iand ,(fst (up 1)) (mpbird (Lsyl lfpAimC (iand anr (La1i (ax_mp mEqId (bi1i mSetEq))))) ,(snd (up 1))))) 'anr)))
		(theorem F lfsGives ((x c u set)) #"(lfsOwn x c /\ lfcEnd x) /\ lfpAim (lm_one u) c -> lfsGave x u"
			(open '(Lsyl anr anl)
				(list '(a)
					(open `(Lsyl lfpEndOf (iand ,(fst (fst (fst (up 1)))) anr))
						(list '(b)
							(ex '(a) `(iand ,(at 2 1) (iand (mpbid ,(same-on refl `(Lsyl lfsAimEnd (iand ,(fst 'anr) ,(snd (up 2))))) ,(snd 'anr))
								(Lsyl lfsTidyRt (iand ,(snd (fst (fst (up 2)))) ,(at 2 1)))))))))))
		(define F (add-tidy F 'lfsBehindTidy '((t b k set)) (str "(" (tidy 7 'b) " /\\ " (tidy 5 'k) ") /\\ t = lm_rt b k -> " (tidy 8 't))))
		(theorem F lfsBehindOwn ((t z b k u set)) (str "((" (same 0 'b '(lm_one u)) " /\\ " (tidy 7 'b) ") /\\ t = lm_rt b k) /\\ lfsBehind k u z -> lfsOwn t z")
			(open 'anr
				(list '(l)
					`(iand (Lsyl lfpWoken (iand (iand ,(fst (fst (fst (up 1)))) ,(fst (snd 'anr))) (iand ,(snd (fst (up 1))) ,(snd (fst 'anr)))))
						(Lsyl lfsBehindTidy (iand (iand ,(snd (fst (fst (up 1)))) ,(snd (snd 'anr))) ,(snd (fst (up 1)))))))))

		# -- 1 step from a state that stands for Z by itself
		(def F local lfsFound ((E W class) (dummy e z set)) wff (str "E. e E. z ((e = E /\\ lfmToward e z) /\\ " (same 6 'W 'z) ")"))
		(def F local lfsAfter ((E W class) (dummy e z set)) wff #"E. e E. z ((e = E /\ lfmToward e z) /\ lfsStands W z)")
		(define premise #"(lfsOwn t z /\ (lfsHalts e /\ lfmToward e z)) /\ ")
		(define (own-of d) (fst (fst (up d))))
		(define (halts d) (fst (snd (fst (up d)))))
		(define (towards d) (snd (snd (fst (up d)))))
		(theorem F lfsHaltNo ((t z w set)) (str "(" (same 6 't 'z) " /\\ lfsHalts z) /\\ lfcMoves t w -> mz = u1")
			(cases* '(Lsyl anr anl)
				(open 'anr (list '(b) (open `(Lsyl lfpEndL (iand ,(fst (fst (up 2))) anr)) (list '(a) `(Lsyl lfpEnded (iand anr ,(snd (up 3))))))))
				`(Lsyl lfwIdle (iand (iand ,(fst (fst (up 1))) anr) ,(snd (up 1))))))
		(theorem F lfsMeets ((e w z set)) (str "lfmToward e z /\\ " (same 6 'w 'z) " -> lfsFound e w")
			`(!! xPut e1 (! xSetS e) (!! xPut z1 (! xSetS z)
				(iand (iand ,(at 2 1) (iand (mpbird ,`(Lsyl sx_indCong (sylc xPairEq ,refl anr)) ,(fst (fst (up 2)))) (mpbird (Lsyl ioRC (Lsyl (bi1i mSetEq) ,(at 2 1))) (mpbird (Lsyl lfmFromC (Lsyl (bi1i mSetEq) anr)) ,(snd (fst (up 2)))))))
					(mpbird ,(same-on refl 'anr) ,(snd (up 2)))))))
		(theorem F lfsMoves ((t z e w set)) (str premise "(~ lf_early t /\\ (lfcMoves t w /\\ ~ w = mz)) -> lfsFound e w")
			(cases* `(Lsyl lfsNext ,(towards 0))
				(never `(Lsyl lfsHaltNo (iand (iand ,(fst (own-of 1)) (mpbird (Lsyl lfsHaltsC anr) ,(halts 1))) ,(fst (snd (snd (up 1)))))))
				(open 'anr
					(list '(v)
						`(Lsyl lfsMeets (iand (Lsyl lfsOn (iand ,(snd (fst (up 2))) anr))
							(Lsyl lfpMatched (iand (La1i lfwMatches) (iand (iand ,(fst (own-of 2)) anr) ,(snd (up 2)))))))))))
		(theorem F lfsNoDown ((t z e set)) #"lfsOwn t z /\ (lfsHalts e /\ lfmToward e z) -> ~ run_endless (lfmDown lfmFree) t"
			`(sylc con3 (La1i (Lsyl lfmDescend (iand (La1i lfmFreeFrames) Lid))) (Lsyl lfkStops (iand (Lsyl lfsOkEnds anr) ,(fst 'anl)))))
		(theorem F lfsPasses ((t z e w set)) (str premise "lfcPasses t w -> lfsFound e w")
			(open `(Lsyl lfpPassOf (iand ,(fst (own-of 0)) anr))
				(list '(c b g k h l)
					(open `(Lsyl lfmArg (iand (Lsyl lfsOkEnds ,(snd (fst (up 1)))) ,(snd (fst 'anr))))
						(list '(u x x1 v)
							(note `(Lsyl lfsStillTo (iand ,(snd (fst (up 2))) (Lsyl lfpChainOf ,(snd (snd 'anr)))))
								`(Lsyl lfsMeets (iand anr
									(Lsyl lfpPassed
										(iand
											(iand ,(snd (at 3 1))
												(iand (iand ,(ex '(x x1) `(iand ,(fst (fst (at 3 2))) (Lsyl lfmEagerQuiet ,(snd (fst (at 3 2)))))) (Lsyl lfpStops (iand (Lsyl lfsNoDown ,(fst (up 3))) ,(fst (fst (fst (at 3 1)))))))
													(Lsyl lfpFineRest (iand ,(fst 'anr) ,(fst (snd (at 3 2)))))))
											(iand ,(snd (fst (fst (at 3 1)))) ,(fst (snd (at 3 2))))))))))))))
		(theorem F lfsKeeps ((e w set)) (str "lfsFound e w /\\ " (tidy 8 'w) " -> lfsAfter e w")
			(open 'anl (list '(e1 z) (ex '(e1 z) `(iand ,(fst 'anr) (Lsyl lfsInOwn (iand ,(snd 'anr) ,(snd (up 1)))))))))
		(theorem F lfsTowardE ((e f z set)) #"lfmToward e z /\ e = f -> lfmToward f z" `(iand ,(fst 'anl) (mpbid (Lsyl ioRC (Lsyl (bi1i mSetEq) anr)) ,(snd 'anl))))
		(theorem F lfsReaches ((e w z set)) #"lfmToward e z /\ lfsStands w z -> lfsAfter e w"
			`(!! xPut e1 (! xSetS e) (!! xPut z1 (! xSetS z)
				(iand (iand ,(at 2 1) (mpbird (Lsyl lfmTowardC (Lsyl (bi1i mSetEq) anr)) (Lsyl lfsTowardE (iand ,(fst (up 2)) ,(sym (at 2 1))))))
					(mpbird (Lsyl sx_indCong (sylc xPairEq ,refl anr)) ,(snd (up 2)))))))
		# an expression E in G that a tidy suspension keeps, alone
		(define F (add-tidy F 'lfsTidySus '((x e g set)) (str (tidy 0 '(lf_sus e g)) " /\\ x = lm_ev e g mz -> " (tidy 8 'x))))
		(def F local lfsWoke ((T W class) (dummy e g k set)) wff (str "E. e E. g E. k ((T = lm_rt (lm_one (lf_sus e g)) k /\\ W = lm_ev e g k) /\\ (" (tidy 0 '(lf_sus e g)) " /\\ " (tidy 5 'k) "))"))
		(define F (add-tidy F 'lfsWokeOf '((t w set)) (str (tidy 8 't) " /\\ lfcWakes t w -> lfsWoke t w")))
		(def F local lfsLikes ((C G K Z class) (dummy l v set)) wff (str "E. v E. l (Z = lm_rt (lm_one v) l /\\ (lfrLikeSus C G v /\\ " (same 4 'K 'l) "))"))
		(define F (add-related F 'lfsLikesOf '((t z c g k set)) (str (same 6 't 'z) " /\\ t = lm_rt (lm_one (lf_sus c g)) k -> lfsLikes c g k z")))
		(define F (add-theorem F 'lfsRtEnd '((z v l set)) #"z = lm_rt (lm_one v) l /\ l = mz -> lfcEnd z" '(:steps (by decide))))
		(theorem F lfsWakes ((t z e w set)) (str premise "lfcWakes t w -> lfsAfter e w")
			(open `(Lsyl lfsWokeOf (iand ,(snd (own-of 0)) anr))
				(list '(c g k)
					(open `(Lsyl lfsLikesOf (iand ,(fst (own-of 1)) ,(fst (fst 'anr))))
						(list '(v l)
							(open `(Lsyl lfpSusRuns ,(fst (snd 'anr)))
								(list '(x z1)
									(cases* '(La1i (! em #"k = mz"))
										(note `(Lsyl lfpNothing (iand anr ,(snd (snd (at 3 1)))))
											(cases* `(Lsyl lfsNext ,(towards 5))
												(open (snd (at 4 1))
													(list '(e1)
														`(Lsyl lfsKeeps (iand
															(Lsyl lfsMeets (iand
																(Lsyl lfsTowardE (iand ,(snd 'anr)
																	,(tr (fst 'anr) (tr (tr `(sylc xPairEq ,refl (sylc xPairEq ,refl ,(sym (at 3 1)))) (sym (fst (at 6 1)))) (at 2 1)))))
																(mpbird ,(same-on (tr (tr (snd (fst (at 7 1))) `(sylc xPairEq ,refl (sylc xPairEq ,refl (sylc xPairEq ,refl ,(at 4 1))))) (sym (fst (fst (at 5 1))))) refl) ,(snd (fst (at 5 1))))))
															(Lsyl lfyGoWake (iand ,(snd (own-of 7)) ,(snd (up 7))))))))
												(open 'anr (list '(z2) (never `(Lsyl lfmEndStuck (iand (Lsyl lfsRtEnd (iand ,(fst (at 6 1)) ,(at 3 1))) anr)))))))
										`(Lsyl lfsReaches (iand ,(towards 4)
											(Lsyl lfsInPart (iand
												(iand (Lsyl lfsInOwn (iand ,(snd (fst (at 2 1))) (Lsyl lfsTidySus (iand ,(fst (snd (at 4 1))) ,(fst (fst (at 2 1)))))))
													(Lsyl lfpEvAt (iand ,(fst (fst (at 2 1))) ,(snd (fst (at 4 1))))))
												(iand ,(snd (at 2 1)) (orld ,(ex '(l) `(iand (iand anr ,(fst (at 3 1))) (iand ,(snd (snd (at 3 1))) ,(snd (snd (at 4 1))))))))))))))))))))
		(theorem F lfsRanNone ((c g x set)) #"x = lm_ev c g mz -> lfsRan c g x"
			`(!! xPut y1 (! xSetS x) (!! xPut x1 (! xSetS x) (iand (iand ,(tr (at 2 1) (up 2)) anr) (Lsyl ioR0 ,(tr 'anr (sym (at 2 1))))))))
		(theorem F lfsRanC ((E G X D H Y class)) #"E = D /\ (G = H /\ X = Y) -> (lfsRan E G X <-> lfsRan D H Y)" (proof (by congr)))
		(define F
			(add-tidy F 'lfsLooksIn '((k x z c g s u set))
				(str "(k = pr (lf_kLook (lf_sus c g) s) mz /\\ lf_looks (lf_sus c g) mz s u) /\\ ((" (tidy 8 's) " /\\ " (same 6 's 'z) ") /\\ lfsRan c g x) -> lfsLooks k x z")
				'lf_looks 'lfsRan '(same lfcLooksC lfsRanC)))
		(theorem F lfsAsks ((t z e w set)) (str premise "lfcAsks t w -> lfsAfter e w")
			(open 'anr
				(list '(c g u0)
					`(!! opsUse k (La1i ,(tset '((8 (12 c . g) . t) . 0))) (!! opsUse r (La1i ,(tset '(12 c . g))) (!! opsUse v (La1i ,(num-set 0))
						,(note `(mpbird (Lsyl lfcLooksC (iand ,(at 3 2) (iand ,(at 3 3) (iand ,refl ,refl)))) ,(fst (at 4 1)))
							(open `(Lsyl lfpPlaced (iand (La1i lfvPlaces) (iand ,(fst (own-of 5)) anr)))
								(list '(u3)
									(open `(Lsyl lfpSusRuns (Lsyl lfrOfSus (mpbid ,(same-on (at 5 2) refl) ,(fst 'anr))))
										(list '(x z1)
											`(Lsyl lfsReaches (iand ,(towards 7)
												(Lsyl lfsInPart (iand
													(iand (Lsyl lfsInOwn (iand ,(snd (fst 'anr))
																(Lsyl lfsTidySus (iand (mpbid (Lsyl sx_indCong (sylc xPairEq ,refl ,(at 6 2))) (Lsyl lfyHeldLook (iand ,(at 3 1) ,(snd (own-of 7))))) ,(fst (fst 'anr))))))
														(Lsyl lfpEvAt (iand ,(fst (fst 'anr)) ,(tr (snd (at 7 1)) `(sylc xPairEq ,refl (sylc xPairEq ,refl (sylc xPairEq ,refl ,(sym (at 6 1)))))))))
													(iand ,(snd 'anr) (orrd (Lsyl lfsLooksIn (iand (iand ,(at 6 1) ,(fst (at 7 1)))
														(iand (iand ,(snd (own-of 7)) ,(fst (own-of 7))) (Lsyl lfsRanNone ,(fst (fst 'anr)))))))))))))))))))))))
		(theorem F lfsOwnSteps ((t z e w set)) (str premise "iterEdge t w lfmFree -> lfsAfter e w")
			(note `(Lsyl (bi1i lfmFreeAt) anr)
				(note `(Lsyl lfyGo (iand ,(snd (own-of 1)) ,(fst 'anr)))
					(let ((own (λ (d name) `(Lsyl lfsKeeps (iand (Lsyl ,name (iand ,(fst (up d)) ,(if (= d 3) `(iand ,(fst 'anr) (iand ,(snd 'anr) ,(snd (at 3 1)))) 'anr))) ,(at (- d 1) 1)))))
							(part (λ (d name) `(Lsyl ,name (iand ,(fst (up d)) anr)))))
						(cases* `(Lsyl lfpKinds ,(fst (at 2 1)))
							(own 3 'lfsMoves)
							(cases* 'anr
								(cases* 'anr (cases* 'anr (own 6 'lfsPasses) (part 6 'lfsWakes)) (part 5 'lfsAsks))
								(never `(Lsyl lfpNoTold (iand ,(fst (own-of 4)) anr)))))))))

		# -- A state that does no quiet step, or not only: at its end, stuck, at an action or at an error. If it is a part, it is at its end
		(def F local lfsErrs ((S class) (dummy a k set)) wff #"E. a E. k S = lm_ap (lm_prim lp_error) a k")
		(def F local lfsStill ((T class)) wff #"(lfcEnd T \/ ~ lfzSteps T) \/ (lfmActs T \/ lfsErrs T)")
		(theorem F lfsStillC ((A B class)) #"A = B -> (lfsStill A <-> lfsStill B)" (proof (by congr)))
		(define F (add-related F 'lfsActsOver '((s z set)) (str (same 6 's 'z) " /\\ lfmActs s -> lfmActs z") '(through lfwBySym)))
		(define F (add-related F 'lfsErrsOver '((s z set)) (str (same 6 's 'z) " /\\ lfsErrs s -> lfsErrs z") '(through lfrByPrim)))
		(define F (add-theorem F 'lfsErrsNoCall '((s t set)) #"lfsErrs s /\ lfwCalls s t -> mz = u1" '(:steps (by decide lfcOther))))
		(define F
			(fold
				(λ (u r) (add-theorem u (car r) '((s t set)) (str "lfsErrs s /\\ " (cadr r) " s t -> mz = u1") '(:steps (by decide lm_binds lm_isList))))
				F '((lfsErrsNoEv "lm_evStep") (lfsErrsNoRt "lm_rtStep") (lfsErrsNoAp "lm_apStep") (lfsErrsNoAct "lfcActs"))))
		(theorem F lfsErrsNo ((s t set)) #"lfsErrs s /\ iterEdge s t lfmEager -> mz = u1"
			(let ((no (λ (d name) `(Lsyl ,name (iand ,(fst (up d)) anr)))))
				(cases* '(Lsyl lfwKinds (Lsyl (bi1i lfmEagerAt) anr))
					(cases* 'anr (cases* 'anr (no 3 'lfsErrsNoEv) (no 3 'lfsErrsNoRt)) (no 2 'lfsErrsNoAp))
					(cases* 'anr (no 2 'lfsErrsNoCall) (no 2 'lfsErrsNoAct)))))
		(theorem F lfsActsNo ((s t set)) #"lfmActs s /\ iterEdge s t lfmEager -> mz = u1" '(Lsyl lfsActsMoves (anim2 (Lsyl anl (bi1i lfmEagerAt)))))
		(theorem F lfsAimNext ((c u set)) #"lfpAim (lm_one u) c -> c = lm_rt (lm_one u) mz \/ lfmSteps lfmEager c"
			`(!! opsUse v (La1i ,one-u)
				,(cases* `(Lsyl lfpAimNext (mpbird (Lsyl lfpAimC (iand anr (La1i (ax_mp mEqId (bi1i mSetEq))))) anl))
					`(orld ,(tr 'anr `(sylc xPairEq ,refl (sylc xPairEq ,(at 2 1) ,refl)))) '(orrd anr))))
		(theorem F lfsStillEnds ((x c u set)) #"(lfsOwn x c /\ lfsStill x) /\ lfpAim (lm_one u) c -> lfcEnd x"
			(cases* '(Lsyl lfsAimNext anr)
				`(!! opsUse v (La1i ,one-u) (Lsyl lfpEndL (iand ,(fst (fst (fst (up 2)))) ,(tr (at 2 1) `(sylc xPairEq ,refl (sylc xPairEq ,(sym 'anr) ,refl))))))
				(open 'anr
					(list '(w)
						(cases* (snd (fst (up 2)))
							(cases* 'anr 'anr `(sylc absurd anr (Lsyl lfzGoes (iand ,(fst (fst (up 4))) ,(at 3 1)))))
							(cases* 'anr
								(never `(Lsyl lfsActsNo (iand (Lsyl lfsActsOver (iand ,(fst (fst (fst (up 4)))) anr)) ,(at 3 1))))
								(never `(Lsyl lfsErrsNo (iand (Lsyl lfsErrsOver (iand ,(fst (fst (fst (up 4)))) anr)) ,(at 3 1))))))))))
		# T with K behind X is still only where X is
		(define F
			(fold
				(λ (u r)
					(add-theorem u (car r) '((k s t set)) (str "((lfcS k s t /\\ lfcTo s) /\\ ~ lfcEnd s) /\\ " (cadr r) " t -> " (caddr r))
						'(:steps (by decide lfcEnd lfcK lfcS lfcTo (through lfcOfMarked lfcByPush) (back lfcBackEnd) (same lfcEndC lfcKC lfcSC lfcToC)))))
				F '((lfsErrsOf "lfsErrs" "lfsErrs s"))))
		(theorem F lfsBareOf ((k u x1 j1 set) (bound z1 set)) #"(A. z1 (z1 es. j1 -> z1 ec. sxuOf (lfcRule k)) /\ lfcRow k j1 x1) /\ x1 = pr mz (pr u mz) -> u = mz"
			(proof (by decide lfcFrame lfcEnd (same lfcFrameC lfcEndC))))
		(theorem F lfsBare ((k u w set)) #"lfcK k u w /\ w = mz -> u = mz"
			`(Lsyl (!! sxuInv x1 j1 z1 lfcMono (Lsyl (!! lfsBareOf z1) (iand (iand ,(fst 'anl) (Lsyl (bi1i lfcRowAt) ,(snd 'anl))) anr)))
				(mpbid (Lsyl lfcKC (iand ,refl (iand ,refl anr))) anl)))
		(define F
			(add-theorem F 'lfsEndOf '((k s t a set)) #"((lfcS k s t /\ lfcTo s) /\ ~ lfcEnd s) /\ t = lm_rt a mz -> mz = u1"
				'(:steps (by decide lfcEnd lfcK lfcS lfcTo (through lfcOfMarked lfsBare) (back lfcBackEnd) (same lfcEndC lfcKC lfcSC lfcToC)))))
		(theorem F lfsStepsOn ((k s t set)) #"lfcS k s t /\ lfzSteps s -> lfzSteps t"
			(open 'anr
				(list '(y)
					(open `(Lsyl lfcForth (iand ,(fst (up 1)) anr))
						(list '(y1) `(Lsyl (!! lfzStepsIn y1) (iand ,(fst 'anr) (Lsyl lfmNotDone ,(snd 'anr)))))))))
		(theorem F lfsStillOf ((k s t set)) #"(lfcS k s t /\ ~ lfcEnd s) /\ lfsStill t -> lfsStill s"
			(let ((marked (λ (d) `(iand (iand ,(fst (fst (up d))) (La1i lfcOfTo)) ,(snd (fst (up d)))))))
				(cases* 'anr
					(cases* 'anr
						(open 'anr (list '(a) (never `(Lsyl lfsEndOf (iand ,(marked 3) anr)))))
						`(orld (orrd (sylc con3 (exp (Lsyl lfsStepsOn (iand ,(fst (fst (up 3))) anr))) anr))))
					(cases* 'anr
						`(orrd (orld (Lsyl lfmActsOf (iand ,(fst (up 2)) anr))))
						`(orrd (orrd (Lsyl lfsErrsOf (iand ,(marked 2) anr))))))))
		# with a value in front of a look there is a step
		(define F (add-theorem F 'lfsLookNo '((t v r s set)) #"t = lm_rt (lm_one v) (pr (lf_kLook r s) mz) /\ ((lfcEnd t \/ lfmActs t) \/ lfsErrs t) -> mz = u1" '(:steps (by decide))))
		(define F (add-theorem F 'lfsLookedNo '((r v s u set)) #"lf_looks r v s u /\ u = mz -> mz = u1" '(:steps (by decide lf_inCall lf_inAction))))
		(theorem F lfsLookSteps ((t w x set) (bound v r s set))#"t = lm_rt (lm_one v) (pr (lf_kLook r s) mz) /\ lf_looks r w s x -> lfzSteps t"
			(cases* '(La1i (! em (lfwSus v)))
				(open 'anr
					(list '(e g)
						`(!! opsUse k (La1i ,(tset '((8 r . s) . 0)))
							(Lsyl lfzOnWake ,(ex '(e g k) (tr (fst (up 3)) `(sylc xPairEq ,refl (sylc xPairEq (sylc xPairEq ,refl (sylc xPairEq ,(at 2 1) ,refl)) ,(sym 'anr)))))))))
				(open `(Lsyl (! lfzLooksOn _ _ v _ _) ,(snd (up 1)))
					(list '(u)
						`(Lsyl (!! lfzLazy u)
							(iand (orrd ,(ex '(r s v) `(iand ,(fst (up 2)) (iand ,(at 2 1) anr))))
								(Lsyl inot (exp ,(never `(Lsyl lfsLookedNo (iand ,(at 2 1) anr)))))))))))

		# -- By induction on what is a part of what: each step of T is one from a state that stands for a state of the same eager run, and T that is
		# still stands for Z by itself
		(def F local lfsGoes ((t z set) (dummy e w set)) wff #"A. e A. w ((lfsHalts e /\ lfmToward e z) /\ iterEdge t w lfmFree -> lfsAfter e w)")
		(def F local lfsMine ((t z set)) wff #"lfsStill t -> lfsOwn t z")
		(def F local lfsMove ((t z set)) wff #"(lfsStands t z /\ lfsMine t z) /\ lfsGoes t z")
		(def F local lfsMover ((Y class) (dummy t z set)) wff #"A. t A. z (Y = pr t z -> lfsMove t z)")
		(def F local lfsMovers ((dummy y set)) class #"{y | lfsMover y}")
		(theorem F lfsAfterC ((A B V W class)) #"A = B /\ V = W -> (lfsAfter A V <-> lfsAfter B W)" (proof (by congr)))
		(theorem F lfsMoverC ((T S class)) #"T = S -> (lfsMover T <-> lfsMover S)" (proof (by congr)))
		(theorem F lfsMoverAt ((T class)) #"T e. lfsMovers -> lfsMover T" '(!! sx_abE t v lfsMoverC))
		(theorem F lfsMoverIn ((y set)) #"lfsMover y -> y ec. lfsMovers" '(bi2i (ax_mp mEqId (!! indBeta t lfsMoverC))))
		(define (edges l r) `(bitrd (Lsyl edgeL (Lsyl (bi1i mSetEq) ,l)) (Lsyl edgeR (Lsyl (bi1i mSetEq) ,r))))
		(theorem F lfsTowardBoth ((e a z b set)) #"e = a /\ z = b -> (lfmToward e z <-> lfmToward a b)"
			`(aneqd (Lsyl sx_indCong (sylc xPairEq ,refl anr)) (bitrd (Lsyl lfmFromC (Lsyl (bi1i mSetEq) anr)) (Lsyl ioRC (Lsyl (bi1i mSetEq) anl)))))
		(theorem F lfsGoesC ((e z a w t v b c set)) #"(e = a /\ w = v) /\ (t = b /\ z = c) -> ((lfsHalts e /\ lfmToward e z) /\ iterEdge t w lfmFree -> lfsAfter e w <-> (lfsHalts a /\ lfmToward a c) /\ iterEdge b v lfmFree -> lfsAfter a v)"
			`(imeqd (aneqd (aneqd (Lsyl lfsHaltsC ,(fst 'anl)) (Lsyl lfsTowardBoth (iand ,(fst 'anl) ,(snd 'anr)))) ,(edges (fst 'anr) (snd 'anl))) (Lsyl lfsAfterC anl)))
		(theorem F lfsGoesBoth ((t z b c set)) #"t = b /\ z = c -> (lfsGoes t z <-> lfsGoes b c)"
			`(!! aleqd e (!! aleqd w (Lsyl lfsGoesC (iand (iand ,refl ,refl) Lid)))))
		(theorem F lfsMoveC ((t z a b set)) #"t = a /\ z = b -> (lfsMove t z <-> lfsMove a b)"
			`(aneqd (aneqd (Lsyl sx_indCong (sylc xPairEq anl anr)) (imeqd (Lsyl lfsStillC anl) lfsOwnC)) lfsGoesBoth))
		(theorem F lfsMoveUse ((t z set)) #"pr t z e. lfsMovers -> lfsMove t z"
			(inst '(t1 z1) '(t z) 'lfsMoverAt (λ (p) `(mpbid (Lsyl lfsMoveC (iand ,(at 2 1) ,(at 2 2))) (Lmpd (sylc xPairEq ,(sym (at 2 1)) ,(sym (at 2 2))) ,p)))))
		(theorem F lfsGoesUse ((t z e w set)) #"lfsGoes t z /\ ((lfsHalts e /\ lfmToward e z) /\ iterEdge t w lfmFree) -> lfsAfter e w"
			(inst '(e1 w1) '(e w) 'anl (λ (p) `(Lmpd ,(snd (up 2)) (mpbid (Lsyl lfsGoesC (iand (iand ,(at 2 1) ,(at 2 2)) (iand ,refl ,refl))) ,p)))))
		(def F local lfsPartOf ((T Z class) (dummy c k u x set)) wff #"E. x E. c E. u E. k ((lfsMove x c /\ lfcS k x T) /\ (lfsAim u c /\ lfsWaits k x u Z))")
		(theorem F lfsRowOf ((i y t z set) (bound z1 set)) #"(A. z1 (z1 es. i -> z1 ec. lfsMovers) /\ lfsRow i y) /\ y = pr t z -> lfsOwn t z \/ lfsPartOf t z"
			`(:steps (by decide lfsOwn lfsMove lfsWaits lfcS lfsAim (through lfsMoveUse) (same lfsMoveC lfsOwnC lfsWaitsC lfsAimC lfcSC))))
		# the 3 parts of `lfsMove`
		(theorem F lfsOwnMove ((t z set)) #"lfsOwn t z -> lfsMove t z"
			`(iand (iand lfsInOwn (exp anl)) (!! iald e (!! iald w (exp (Lsyl lfsOwnSteps (iand (iand anl ,(fst 'anr)) ,(snd 'anr))))))))
		# after a step of the part
		(theorem F lfsRanOn ((e g x y set)) #"lfsRan e g x /\ iterEdge x y lfmFree -> lfsRan e g y"
			(open 'anl
				(list '(y1 x1) (ex '(y1) `(!! xPut x2 (! xSetS y) (iand (iand ,(fst (fst (at 2 1))) anr)
					(mpbird (Lsyl ioRC (Lsyl (bi1i mSetEq) anr)) (Lsyl ioRS (iand ,(snd (at 2 1)) (mpbird (Lsyl edgeL (Lsyl (bi1i mSetEq) ,(snd (fst (at 2 1))))) ,(snd (up 2))))))))))))
		(theorem F lfsWaitsOn ((k x y u z set)) #"lfsWaits k x u z /\ iterEdge x y lfmFree -> lfsWaits k y u z"
			(cases* 'anl '(orld anr)
				`(orrd ,(open 'anr (list '(e g s t) (ex '(e g s t) `(iand ,(fst 'anr) (iand ,(fst (snd 'anr)) (Lsyl lfsRanOn (iand ,(snd (snd 'anr)) ,(snd (up 2))))))))))))
		(theorem F lfsAimHalts ((e u set)) #"e = lm_rt (lm_one u) mz -> lfsHalts e"
			`(orld (!! opsUse v (La1i ,one-u) (Lsyl lfcBackEnd (iand (La1i mEqId) ,(tr 'anl `(sylc xPairEq ,refl (sylc xPairEq ,(sym 'anr) ,refl))))))))
		(theorem F lfsPartGoes ((x c u k z e w y set))
			#"((lfsMove x c /\ lfpAim (lm_one u) c) /\ lfsWaits k x u z) /\ ((iterEdge x y lfmFree /\ lfcS k y w) /\ lfmToward e z) -> lfsAfter e w"
			(open '(Lsyl anr (Lsyl anl anl))
				(list '(e1)
					(open `(Lsyl lfsGoesUse (iand ,(snd (fst (fst (fst (up 1))))) (iand (iand (Lsyl lfsAimHalts ,(fst 'anr)) ,(snd 'anr)) ,(fst (fst (snd (up 1)))))))
						(list '(e2 c2)
							`(Lsyl lfsReaches (iand ,(snd (snd (up 2)))
								(Lsyl lfsInPart (iand (iand ,(snd 'anr) ,(snd (fst (snd (up 2)))))
									(iand ,(ex '(e1) `(iand ,(fst (at 2 1)) (Lsyl lfsTowardE (iand ,(snd (fst 'anr)) ,(fst (fst 'anr))))))
										(Lsyl lfsWaitsOn (iand ,(snd (fst (up 2))) ,(fst (fst (snd (up 2))))))))))))))))
		# at the end of the part
		(def F local lfsReady ((K X T U class) (dummy b set)) wff (str "E. b ((X = lm_rt b mz /\\ T = lm_rt b K) /\\ (" (same 0 'b '(lm_one U)) " /\\ " (tidy 7 'b) "))"))
		(theorem F lfsAtEnd ((k x t c u set)) #"((lfsMine x c /\ lfpAim (lm_one u) c) /\ lfcS k x t) /\ lfcEnd x -> lfsReady k x t u"
			(open `(Lsyl lfsGives (iand (iand (Lmpd (orld (orld anr)) ,(fst (fst 'anl))) anr) ,(snd (fst 'anl))))
				(list '(b) (ex '(b) `(iand (iand ,(fst 'anr) (Lsyl lfcAtEnd (iand (iand (La1i lfcOfTo) ,(snd (fst (up 1)))) ,(fst 'anr)))) ,(snd 'anr))))))
		(theorem F lfsReadyBehind ((k x t z u set)) #"lfsReady k x t u /\ lfsBehind k u z -> lfsOwn t z"
			(open 'anl (list '(b) `(Lsyl lfsBehindOwn (iand (iand ,(snd 'anr) ,(snd (fst 'anr))) ,(snd (up 1)))))))
		(theorem F lfsReadyNo ((k x t z u set)) #"(lfsReady k x t u /\ lfsLooks k x z) /\ lfsStill t -> mz = u1"
			(open (fst 'anl)
				(list '(b)
					(open (snd (fst (up 1)))
						(list '(e g s s1)
							(open `(Lsyl lfzOneOf ,(snd (at 2 1)))
								(list '(v)
									`(!! opsUse r (La1i ,(tset '(12 e . g))) (!! opsUse w (La1i ,(num-set 0))
										,(note
											(tr (snd (fst (at 5 1)))
												`(sylc xPairEq ,refl (sylc xPairEq ,(fst (at 3 1))
														,(tr (fst (fst (at 4 1))) `(sylc xPairEq (sylc xPairEq ,refl (sylc xPairEq ,(sym (at 2 1)) ,refl)) ,refl)))))
											(let ((no (λ (d p) (never `(Lsyl lfsLookNo (iand ,(at (+ d 1) 1) ,p))))))
												(cases* (snd (up 6))
													(cases* 'anr
														(no 2 '(orld (orld anr)))
														`(sylc absurd anr (Lsyl (!! lfsLookSteps v r s) (iand ,(at 3 1)
																(mpbird (Lsyl lfcLooksC (iand ,(at 5 1) (iand ,(at 4 1) (iand ,refl ,refl)))) ,(snd (fst (at 7 1))))))))
													(cases* 'anr (no 2 '(orld (orrd anr))) (no 2 '(orrd anr)))))))))))))))
		(theorem F lfsPartMine ((x c u k t z set)) #"((lfsMine x c /\ lfpAim (lm_one u) c) /\ (lfcS k x t /\ lfsWaits k x u z)) /\ lfsStill t -> lfsOwn t z"
			(cases* '(La1i (! em (lfcEnd x)))
				(note `(Lsyl lfsAtEnd (iand (iand ,(fst (fst (up 1))) ,(fst (snd (fst (up 1))))) anr))
					(cases* (snd (snd (fst (up 2))))
						'(Lsyl lfsReadyBehind (iand (Lsyl anr anl) anr))
						(never `(Lsyl lfsReadyNo (iand (iand ,(at 2 1) anr) ,(snd (up 3)))))))
				(note `(Lsyl lfsStillOf (iand (iand ,(fst (snd (fst (up 1)))) anr) ,(snd (up 1))))
					`(sylc absurd ,(at 2 1) (Lsyl lfsStillEnds (iand (iand (Lmpd anr ,(fst (fst (fst (up 2))))) anr) ,(snd (fst (fst (up 2))))))))))
		# what looked goes on with the value
		(define F (add-tidy F 'lfsTidyOne '((b v set)) (str (tidy 7 'b) " /\\ b = lm_one v -> " (tidy 0 'v)) '(through lfyOfList)))
		(theorem F lfsRanFrom ((e g x y set)) #"lfsRan e g x /\ y = lm_ev e g mz -> io_chain y lfmFree x"
			(open 'anl
				(list '(y1 x1) `(mpbid (bitrd (Lsyl ioRC (Lsyl (bi1i mSetEq) ,(snd (fst 'anr)))) (Lsyl lfmFromC (Lsyl (bi1i mSetEq) ,(tr (fst (fst 'anr)) (sym (snd (up 1))))))) ,(snd 'anr)))))
		(theorem F lfsNoBad ((s z u set)) (str (same 6 's 'z) " /\\ lfpAim (lm_one u) z -> ~ lfpBad s")
			`(!! opsUse v (La1i ,one-u)
				(Lsyl lfpPartial (iand (La1i (ax_mp lfvPlaces (ax_mp lfwMatches ian)))
					(Lsyl lfkStops (iand (Lsyl lfpAimed (mpbird (Lsyl lfpAimC (iand anr (La1i (ax_mp mEqId (bi1i mSetEq))))) ,(snd 'anl))) ,(fst 'anl)))))))
		(theorem F lfsLooked ((k x t u z w set)) (str "(lfsReady k x t u /\\ lfsLooks k x z) /\\ (iterEdge t w lfmFree /\\ ~ lfcWakes t w) -> " "lfsOwn w z")
			(open (fst 'anl)
				(list '(b)
					(open (snd (fst (up 1)))
						(list '(e g s s1)
							`(!! opsUse r (La1i ,(tset '(12 e . g)))
								,(open `(Lsyl lfpTold (iand (iand
												,(tr (snd (fst (at 3 1))) `(sylc xPairEq ,refl (sylc xPairEq ,refl ,(tr (fst (fst (at 2 1))) `(sylc xPairEq (sylc xPairEq ,refl (sylc xPairEq ,(sym 'anr) ,refl)) ,refl)))))
												,(fst (snd (up 3)))) ,(snd (snd (up 3)))))
									(list '(v)
										(open `(Lsyl lfpPlaced (iand (La1i lfvPlaces) (iand ,(snd (fst (snd (at 3 1)))) ,(snd 'anr))))
											(list '(u3)
												(open `(Lsyl lfpSusRuns (Lsyl lfrOfSus (mpbid ,(same-on (at 3 1) refl) ,(fst 'anr))))
													(list '(x2 z2)
														`(iand
															(Lmpd (Lsyl lfpOnes (iand ,(fst (fst (at 3 1)))
																,(cases*
																	`(Lsyl lfpRightOne (iand (iand ,(snd (fst 'anr)) ,(snd 'anr))
																		(iand ,(fst (fst (at 6 1))) (Lsyl lfsRanFrom (iand ,(snd (snd (at 5 1))) ,(fst (fst 'anr)))))))
																	'anr
																	`(sylc absurd (Lsyl lfsNoBad (iand ,(snd (fst (at 2 1))) ,(snd (at 2 1)))) anr))))
																,(snd (at 2 1)))
															(Lsyl lfyLookedAt (iand (iand ,(snd (at 3 1)) ,(at 4 1))
																(iand (Lsyl lfsTidyOne (iand ,(snd (snd (at 6 1))) ,(fst (fst (at 3 1))))) ,(fst (fst (snd (at 5 1))))))))))))))))))))
		(theorem F lfsPartStep ((x c u k t z e w set))
			#"((lfsMove x c /\ lfpAim (lm_one u) c) /\ (lfcS k x t /\ lfsWaits k x u z)) /\ ((lfsHalts e /\ lfmToward e z) /\ iterEdge t w lfmFree) -> lfsAfter e w"
			(let ((moves (λ (d) (fst (fst (fst (up d)))))) (aims (λ (d) (snd (fst (fst (up d)))))) (behind (λ (d) (fst (snd (fst (up d)))))) (waits (λ (d) (snd (snd (fst (up d))))))
						(goal (λ (d) (fst (snd (up d))))) (edge (λ (d) (snd (snd (up d))))))
				(cases* `(Lsyl lfmOneBack (iand ,(behind 0) ,(edge 0)))
					(open 'anr
						(list '(y) `(Lsyl lfsPartGoes (iand (iand (iand ,(moves 2) ,(aims 2)) ,(waits 2)) (iand anr ,(snd (goal 2)))))))
					(note `(Lsyl lfsAtEnd (iand (iand (iand ,(snd (fst (moves 1))) ,(aims 1)) ,(behind 1))
								,(open (fst 'anr) (list '(a) `(Lsyl lfcBackEnd (iand (La1i mEqId) ,(fst 'anr)))))))
						(cases* (waits 2)
							`(Lsyl lfsOwnSteps (iand (iand (Lsyl lfsReadyBehind (iand ,(at 2 1) anr)) ,(goal 3)) ,(edge 3)))
							`(Lsyl lfsReaches (iand ,(snd (goal 3)) (Lsyl lfsInOwn (Lsyl lfsLooked (iand (iand ,(at 2 1) anr) (iand ,(edge 3) (Lsyl lfpOffNo ,(at 3 1)))))))))))))
		# so for all
		(theorem F lfsPartMove ((t z set)) #"lfsPartOf t z -> lfsMove t z"
			(open 'Lid
				(list '(x c u k)
					(note `(iand (iand ,(fst (fst 'anr)) (Lsyl lfsAimOut ,(fst (snd 'anr)))) (iand ,(snd (fst 'anr)) ,(snd (snd 'anr))))
						`(iand
							(iand (Lsyl lfsInPart (iand (iand ,(fst (fst (fst (fst 'anr)))) ,(fst (snd 'anr))) (iand ,(snd (fst 'anr)) ,(snd (snd 'anr)))))
								(exp (Lsyl lfsPartMine (iand (iand (iand ,(snd (fst (fst (fst (snd 'anl))))) ,(snd (fst (snd 'anl)))) ,(snd (snd 'anl))) anr))))
							(!! iald e (!! iald w (exp (Lsyl lfsPartStep (iand ,(snd 'anl) anr))))))))))
		(theorem F lfsMoveAll ((X class)) #"sx_ind lfsRule X -> X e. lfsMovers"
			`(!! sx_indInd2 i y z1 (exp (Lsyl lfsMoverIn (!! iald t (!! iald z (exp
				(Lsyl (eor lfsOwnMove lfsPartMove) (Lsyl (!! lfsRowOf z1) (iand (iand ,(fst 'anl) (Lsyl (bi1i lfsRowAt) ,(snd 'anl))) anr))))))))))
		(theorem F lfsMoves1 ((t z set)) #"lfsStands t z -> lfsMove t z" '(Lsyl lfsMoveUse lfsMoveAll))
		# T goes on as the eager run does, and stands for Z by itself where it does no quiet step
		(theorem F lfsStep ((t z e w set)) #"(lfsStands t z /\ (lfsHalts e /\ lfmToward e z)) /\ iterEdge t w lfmFree -> lfsAfter e w"
			`(Lsyl lfsGoesUse (iand (Lsyl anr (Lsyl lfsMoves1 ,(fst 'anl))) (iand ,(snd 'anl) anr))))
		(theorem F lfsStops ((t z set)) #"lfsStands t z /\ lfsStill t -> lfsOwn t z" '(Lmpd anr (Lsyl anr (Lsyl anl (Lsyl lfsMoves1 anl)))))
	))
