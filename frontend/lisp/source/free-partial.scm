# What an expression gives in a free run, if that run ends, is what stands for the value that the eager run gives
(define-library (frontend lisp source free-partial)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core form) def-text)
		(frontend sx text terms)
		(only (frontend sx source tac) tset inst)
		(only (frontend lisp source fine) add-theorem add-lifted fine show)
		(only (frontend lisp source keeps) add-decided)
		(only (frontend lisp source free-relation) same add-related)
		(prefix (only (frontend lisp source free-ends) F) frontend/lisp/source/free-ends:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/source/free-partial"))
		(import-unit F frontend/lisp/source/free-ends:F)

		# -- A step of the free machine is 1 of its own or 1 with a suspension
		(theorem F lfpKinds ((s t set)) #"lfrFreeP s t -> (~ lf_early s /\ lfcMoves s t) \/ lfcLazy s t"
			(open 'Lid
				(list '(e1)
					(cases* (snd 'anr)
						`(orld (iand ,(fst 'anr) (!! xPut e xSetS (iand ,(tr 'anr (fst (at 3 1))) (mpbird (Lsyl lfcOwnC anr) ,(snd (at 2 1)))))))
						`(orrd (Lsyl lfcOutLazy ,(snd 'anr)))))))

		# -- What is related to the state before such a step
		(def F local lfpEnd ((A S class) (dummy b set)) wff (str "E. b (S = lm_rt b mz /\\ " (same 0 'A 'b) ")"))
		(def F local lfpRt ((A K S class) (dummy b l set)) wff (str "E. b E. l (S = lm_rt b l /\\ (" (same 0 'A 'b) " /\\ " (same 4 'K 'l) "))"))
		(define F (add-related F 'lfpRtOf '((s z a k set)) (str (same 6 's 'z) " /\\ s = lm_rt a k -> lfpRt a k z")))
		(theorem F lfpEndOf ((s z a set)) (str (same 6 's 'z) " /\\ s = lm_rt a mz -> lfpEnd a z")
			(gets 0 (list (list 'k `(La1i ,(num-set 0))))
				(open `(Lsyl lfpRtOf (iand ,(fst (up 1)) ,(tr (snd (up 1)) `(sylc xPairEq ,refl (sylc xPairEq ,refl ,(sym (at 1 1)))))))
					(list '(b l)
						(ex '(b) `(iand
								,(tr (fst 'anr) `(sylc xPairEq ,refl (sylc xPairEq ,refl (Lsyl lfrOfKont0 (mpbid (Lsyl sx_indCong (sylc xPairEq ,refl (sylc xPairEq ,(at 2 1) ,refl))) ,(snd (snd 'anr)))))))
								,(fst (snd 'anr))))))))
		(def F local lfpPass ((S Z T class) (dummy a b g h k l set)) wff
			(str "E. a E. b E. g E. k E. h E. l (((S = lm_ev (lm_arg a b) g k /\\ T = lm_ev b g (pr (lm_kRest (lf_sus a g)) k)) /\\ Z = lm_ev (lm_arg a b) h l) /\\ "
				"((" (fine 3 'a) " /\\ " (fine 3 'b) ") /\\ (" (same 1 'g 'h) " /\\ " (same 4 'k 'l) ")))"))
		(define F (add-related F 'lfpPassOf '((s z t set)) (str (same 6 's 'z) " /\\ lfcPasses s t -> lfpPass s z t") '(through lfBySeq lfByArg)))
		(define F
			(add-related F 'lfpPassedAt '((a b g h k l v x t w set))
				(str "(((" (fine 3 'a) " /\\ " (fine 3 'b) ") /\\ (" (same 1 'g 'h) " /\\ " (same 4 'k 'l) ")) /\\ " (same 0 'x 'v)
					") /\\ (t = lm_ev b g (pr (lm_kRest x) k) /\\ w = lm_ev b h (pr (lm_kRest v) l)) -> " (same 6 't 'w))))
		(theorem F lfpPassed ((a b g h k l v t w set))
			(str "(((" (fine 3 'a) " /\\ " (fine 3 'b) ") /\\ (" (same 1 'g 'h) " /\\ " (same 4 'k 'l) ")) /\\ ((lfrGives a h v /\\ lfrStops a g) /\\ " (fine 0 'v)
				")) /\\ (t = lm_ev b g (pr (lm_kRest (lf_sus a g)) k) /\\ w = lm_ev b h (pr (lm_kRest v) l)) -> " (same 6 't 'w))
			(let ((ab (fst (fst 'anl))) (gives (snd 'anl)))
				`(!! opsUse x (La1i ,(tset '(12 a . g)))
					(Lsyl lfpPassedAt (iand
						(iand ,(fst (fst (up 1)))
							(mpbird (Lsyl sx_indCong (sylc xPairEq ,refl (sylc xPairEq ,(at 1 1) ,refl)))
								(Lsyl lfrInSus (iand (iand (iand ,(down (fst ab)) ,(down (snd gives))) ,(down (fst gives))) ,(down (fst (snd (fst 'anl))))))))
						(iand ,(tr (fst (snd (up 1))) `(sylc xPairEq ,refl (sylc xPairEq ,refl (sylc xPairEq ,refl (sylc xPairEq (sylc xPairEq ,refl ,(sym (at 1 1))) ,refl)))))
							,(snd (snd (up 1)))))))))
		(def F local lfpWake ((Z T class) (dummy e g k l v set)) wff
			(str "E. e E. g E. k E. v E. l ((T = lm_ev e g k /\\ Z = lm_rt (lm_one v) l) /\\ (lfrLikeSus e g v /\\ " (same 4 'k 'l) "))"))
		(define F (add-related F 'lfpWakeOf '((s z t set)) (str (same 6 's 'z) " /\\ lfcWakes s t -> lfpWake z t")))
		(define F
			(add-related F 'lfpWoken '((a k v l y z set)) (str "(" (same 0 'a '(lm_one v)) " /\\ " (same 4 'k 'l) ") /\\ (y = lm_rt a k /\\ z = lm_rt (lm_one v) l) -> " (same 6 'y 'z))))
		# no such step from a state in which a look waits, and what is related to an end is one
		(define (from-rules x like) (str "(A. z1 (z1 es. j1 -> z1 ec. sxuOf lfrRule) /\\ lfrStep j1 x1) /\\ x1 = " x " -> " like))
		(define rules '(lfrGives lfrStops (same lfrGivesC lfrStopsC lfrIsRecC lfPlainC)))
		(define (add-from u name ns k x y like)
			(let ((from (string->symbol (str name "From"))))
				(add-theorem
					(add-theorem u from (list (append ns '(x1 j1 set)) '(bound z1 set)) (from-rules (str "pr " (list-ref '("mz" "u1" "u2" "(Tb1 u1)" "u4" "(Tb1 u2)" "(Tb0 (Tb1 u1))") k) " (pr " (show x) " " (show y) ")") like)
						`(:steps (by decide ,@rules)))
					name (list (append ns '(set))) (str (same k x y) " -> " like)
					`(!! sxuInv x1 j1 z1 lfrMono (Lsyl (!! ,from z1) (iand (iand ,(fst 'anl) (Lsyl (bi1i lfrStepAt) ,(snd 'anl))) anr))))))
		(define F (add-from F 'lfpNoLook '(r t y) 5 '(lf_kLook r t) 'y "mz = u1"))
		(define F (add-from F 'lfpKontL '(y) 4 'y 'mz "y = mz"))
		(def F local lfpLeft ((Y B L class) (dummy a k set)) wff (str "E. a E. k (Y = lm_rt a k /\\ (" (same 0 'a 'B) " /\\ " (same 4 'k 'L) "))"))
		(define F (add-from F 'lfpRtL '(y b l) 6 'y '(lm_rt b l) "lfpLeft y b l"))
		(define (same-on a b) `(Lsyl sx_indCong (sylc xPairEq ,refl (sylc xPairEq ,a ,b))))
		(theorem F lfpEndL ((s z v set)) (str (same 6 's 'z) " /\\ z = lm_rt v mz -> lfcEnd s")
			(gets 0 (list (list 'l `(La1i ,(num-set 0))))
				(open `(Lsyl lfpRtL (mpbid ,(same-on refl (tr (snd (up 1)) `(sylc xPairEq ,refl (sylc xPairEq ,refl ,(sym (at 1 1)))))) ,(fst (up 1))))
					(list '(a k)
						`(Lsyl lfcBackEnd (iand (La1i mEqId)
							,(tr (fst 'anr) `(sylc xPairEq ,refl (sylc xPairEq ,refl (Lsyl lfpKontL (mpbid ,(same-on refl (at 2 1)) ,(snd (snd 'anr)))))))))))))
		(theorem F lfpNoTold ((s z t set)) (str (same 6 's 'z) " /\\ lfcTold s t -> mz = u1")
			(open 'anr
				(list '(r u v)
					(let ((frame (tset '((8 r . u) . 0))) (d (tset '(8 r . u))))
						`(!! opsUse d (La1i ,d) (!! opsUse n (La1i ,(num-set 0)) (!! opsUse a (La1i ,(tset '(2 v 0 . 0))) (!! opsUse k (La1i (xSetP (! xSetS d) (! xSetS n)))
							,(open `(Lsyl lfpRtOf (iand ,(fst (up 5)) ,(tr (fst (at 5 1)) `(sylc xPairEq ,refl (sylc xPairEq ,(sym (at 5 4)) ,(tr `(sylc xPairEq ,(sym (at 5 2)) ,(sym (at 5 3))) (sym (at 5 5))))))))
								(list '(b l)
									(open `(Lsyl lfrOfKont (mpbid ,(same-on (at 6 5) refl) ,(snd (snd 'anr))))
										(list '(d1 l1) `(Lsyl lfpNoLook (mpbid ,(same-on (at 7 2) refl) ,(fst (snd 'anr))))))))))))))))
		(theorem F lfpEnded ((s v t set)) #"s = lm_rt v mz /\ lfcMoves s t -> mz = u1" (proof (by decide lm_binds lm_isList)))
		(theorem F lfpNoStart ((s a b g k set)) #"s = lm_ev (lm_arg a b) g k /\ lf_early s -> mz = u1" (proof (by decide lf_inList)))
		(theorem F lfpSome ((t v set)) #"t = lm_rt (lm_one v) mz /\ t = mz -> mz = u1" (proof (by decide)))

		# -- Steps down, to a state or to a part of it
		(theorem F lfpFarOf ((R class) (x t y set)) #"iterEdge x t R /\ io_chain t R y -> lfmFar R x y"
			'(!! xPut v (! xSetS t) (iand (mpbird (Lsyl edgeR (Lsyl (bi1i mSetEq) anr)) (Lsyl anl anl)) (mpbird (Lsyl lfmFromC (Lsyl (bi1i mSetEq) anr)) (Lsyl anr anl)))))
		(theorem F lfpFar1 ((s t set)) #"iterEdge s t lfmFree -> lfmFar (lfmDown lfmFree) s t"
			'(Lsyl lfpFarOf (iand (Lsyl lfmDownIn (iand Lid (orld (La1i mEqId)))) (La1i (ax_mp mEqId ioR0)))))
		(theorem F lfpFarPart ((k s t x set)) #"iterEdge s t lfmFree /\ lfcS k x t -> lfmFar (lfmDown lfmFree) s x"
			`(Lsyl lfpFarOf (iand
					(Lsyl lfmDownIn (iand anl (orrd (!! xPut x1 xSetS (!! xPut y1 xSetS (!! xPut k1 (! xSetS k)
									(iand (iand ,(at 3 1) ,(at 3 2)) (mpbird (Lsyl lfcSC (iand anr (iand ,(at 3 1) ,(at 3 2)))) ,(snd (up 3))))))))))
					(La1i (ax_mp mEqId ioR0)))))
		(theorem F lfpDowns ((s y set)) #"io_chain s lfmFree y -> io_chain s (lfmDown lfmFree) y"
			'(!! lfmChainMore v w (Lsyl lfmDownIn (iand Lid (orld (La1i mEqId))))))
		(theorem F lfpFarOn ((s t y set)) #"iterEdge s t lfmFree /\ io_chain t lfmFree y -> lfmFar (lfmDown lfmFree) s y"
			'(Lsyl lfpFarOf (iand (Lsyl lfmDownIn (iand anl (orld (La1i mEqId)))) (Lsyl lfpDowns anr))))

		# -- What waits, K, behind an expression alone, x: a run to the end gives a value first, unless nothing waits
		(def F local lfpAlone ((K A class) (x set) (dummy c set)) wff #"K = mz /\ E. c (c = lm_rt A mz /\ io_chain x lfmFree c)")
		(def F local lfpThen ((K class) (x t y set) (dummy b c u w set)) wff
			#"E. b E. c E. u E. w (((c = lm_rt b mz /\ u = lm_rt b K) /\ (io_chain x lfmFree c /\ io_chain t lfmFree u)) /\ ((iterEdge u w lfmFree /\ ~ lfcWakes u w) /\ io_chain w lfmFree y))")
		(theorem F lfpEndIn ((k a b l set)) #"lm_rt a k = lm_rt b l -> a = b /\ k = l"
			(let ((is `(xInjD ,(num-set 1) (xSetP xSetS xSetS) ,(num-set 1) (xSetP xSetS xSetS) Lid))) (let ((in `(xInjD xSetS xSetS xSetS xSetS ,(snd is)))) `(iand ,(fst in) ,(snd in)))))
		(theorem F lfpEndSame ((w v set)) #"lm_rt w mz = lm_rt v mz -> w = v"
			`(Lsyl anl (xInjD xSetS ,(num-set 0) xSetS ,(num-set 0) (Lsyl anr (xInjD ,(num-set 1) (xSetP xSetS ,(num-set 0)) ,(num-set 1) (xSetP xSetS ,(num-set 0)) Lid)))))
		(theorem F lfpOffNo ((k x y w set)) #"lfmOff k x y w -> ~ lfcWakes y w" (with-dummies (d1) 'anr))
		(theorem F lfpAloneK ((k a class) (x set)) #"lfpAlone k a x -> k = mz" (with-dummies (d1) 'anl))
		(theorem F lfpCuts ((k x t y a set)) #"lfcS k x t /\ (y = lm_rt a mz /\ io_chain t lfmFree y) -> lfpAlone k a x \/ lfpThen k x t y"
			(cases* `(Lsyl lfmCutChain (iand anl ,(snd 'anr)))
				(open 'anr
					(list '(c)
						(open `(Lsyl lfmEndOf(iand ,(snd 'anr) (Lsyl lfcBackEnd (iand (La1i mEqId) ,(fst (snd (up 2)))))))
							(list '(b)
								(gets 0 (list (list 'n `(La1i ,(num-set 0))))
									(note `(Lsyl lfpEndIn ,(tr2 (tr (fst (snd (up 4))) `(sylc xPairEq ,refl (sylc xPairEq ,refl ,(sym (at 1 1)))))
												`(Lsyl lfcAtEnd (iand (iand (La1i lfcOfTo) ,(snd (at 3 1))) ,(at 3 2)))))
										`(orld (iand ,(tr (sym (snd 'anr)) (at 2 1))
											,(ex '(c) `(iand ,(tr (at 4 2) `(sylc xPairEq ,refl (sylc xPairEq ,(sym (fst 'anr)) ,refl))) ,(fst (at 4 1))))))))))))
				(open 'anr
					(list '(w)
						(open (fst 'anr)
							(list '(c u)
								(open (fst (snd (fst 'anr)))
									(list '(b)
										(open `(Lsyl lfmChainOn (iand (iand (La1i lfmFreeFrames) ,(fst (up 4))) ,(fst (fst (at 3 2)))))
											(list '(u1)
												(note (tr `(Lsyl lfcAtEnd (iand (iand (La1i lfcOfTo) ,(snd 'anr)) ,(fst (at 4 3)))) (sym (snd (at 4 3))))
													`(orrd ,(ex '(b c u w)
															`(iand
																(iand ,(at 5 3) (iand ,(fst (fst (at 5 2))) (mpbid (Lsyl ioRC (Lsyl (bi1i mSetEq) anr)) ,(fst (at 5 4)))))
																(iand (iand ,(snd (at 5 2)) (Lsyl lfpOffNo ,(snd (fst (at 5 2))))) ,(snd (at 5 1)))))))))))))))))
		# the step from there with the value is what looked, going on
		(def F local lfpTells ((R B S W class) (dummy v set)) wff #"E. v ((B = lm_one v /\ lfcHead v) /\ lf_looks R v S W)")
		(define waits "u = lm_rt b (pr (lf_kLook r s) mz)")
		(theorem F lfpWaitMoves ((u b r s w set)) (str waits " /\\ lfcMoves u w -> mz = u1") (proof (by decide lm_binds lm_isList)))
		(theorem F lfpWaitPasses ((u b r s w set)) (str waits " /\\ lfcPasses u w -> mz = u1") (proof (by decide)))
		(theorem F lfpWaitAsks ((u b r s w set)) (str waits " /\\ lfcAsks u w -> mz = u1") (proof (by decide lf_inCall lf_inAction)))
		(theorem F lfpWaitTold ((u b r s w set)) (str waits " /\\ lfcTold u w -> lfpTells r b s w") (proof (by decide lf_looks lfcHead (same lfcLooksC lfcHeadC))))
		(theorem F lfpTold ((u b r s w set)) (str "(" waits " /\\ iterEdge u w lfmFree) /\\ ~ lfcWakes u w -> lfpTells r b s w")
			(let ((is (λ (d) (fst (fst (up d))))) (never (λ (p) `(sylc absurd (La1i ,(ne 0 1)) ,p))))
				(cases* `(Lsyl lfpKinds (Lsyl anl (Lsyl (bi1i lfmFreeAt) ,(snd 'anl))))
					(never `(Lsyl lfpWaitMoves (iand ,(is 1) ,(snd 'anr))))
					(cases* 'anr
						(cases* 'anr
							(cases* 'anr (never `(Lsyl lfpWaitPasses (iand ,(is 4) anr))) `(sylc absurd ,(snd (up 4)) anr))
							(never `(Lsyl lfpWaitAsks (iand ,(is 3) anr))))
						`(Lsyl lfpWaitTold (iand ,(is 2) anr))))))

		# -- What is taken from the simulation, each as long as it isn't proved for all primitives. The machine's own steps from related states
		# go to related states; and a head form put where a suspension was looked at is right if it stands for the same value
		(def F local lfpMatch ((S Z W T class)) wff (str "(" (same 6 'S 'Z) " /\\ (lfcMoves Z W /\\ ~ W = mz)) /\\ (~ lf_early S /\\ (lfcMoves S T /\\ ~ T = mz)) -> " (same 6 'T 'W)))
		(def F local lfpMatches ((dummy s z w t set)) wff #"A. s A. z A. w A. t lfpMatch s z w t")
		(theorem F lfpMatchC ((S Z W T A B C D class)) #"S = A /\ (Z = B /\ (W = C /\ T = D)) -> (lfpMatch S Z W T <-> lfpMatch A B C D)" (proof (by congr)))
		(theorem F lfpMatched ((s z w t set))
			(str "lfpMatches /\\ ((" (same 6 's 'z) " /\\ iterEdge z w lfmEager) /\\ (~ lf_early s /\\ (lfcMoves s t /\\ ~ t = mz))) -> " (same 6 't 'w))
			(inst '(s1 z1 w1 t1) '(s z w t) 'anl
				(λ (p)
					`(Lmpd (iand (iand ,(fst (fst (snd (up 4)))) (Lsyl (bi1i lfmEagerAt) ,(snd (fst (snd (up 4)))))) ,(snd (snd (up 4))))
						(mpbid (Lsyl lfpMatchC (iand ,(at 4 1) (iand ,(at 4 2) (iand ,(at 4 3) ,(at 4 4))))) ,p)))))
		(def F local lfpPut ((R Z V T class) (dummy u set)) wff (str "E. u (" (same 0 'R 'u) " /\\ (" (same 0 'V 'u) " -> " (same 6 'T 'Z) "))"))
		(def F local lfpPlace ((R S Z V T class)) wff (str (same 6 'S 'Z) " /\\ lf_looks R V S T -> lfpPut R Z V T"))
		(def F local lfpPlaces ((dummy r s z v t set)) wff #"A. r A. s A. z A. v A. t lfpPlace r s z v t")
		(theorem F lfpPlaceC ((R S Z V T A B C D E class)) #"R = A /\ (S = B /\ (Z = C /\ (V = D /\ T = E))) -> (lfpPlace R S Z V T <-> lfpPlace A B C D E)" (proof (by congr)))
		(theorem F lfpPlaced ((r s z v t set)) (str "lfpPlaces /\\ (" (same 6 's 'z) " /\\ lf_looks r v s t) -> lfpPut r z v t")
			(inst '(r1 s1 z1 v1 t1) '(r s z v t) 'anl
				(λ (p) `(Lmpd ,(snd (up 5)) (mpbid (Lsyl lfpPlaceC (iand ,(at 5 1) (iand ,(at 5 2) (iand ,(at 5 3) (iand ,(at 5 4) ,(at 5 5)))))) ,p)))))

		# -- Eager states that go to a value V
		(def F local lfpAim ((V class) (z set) (dummy e set)) wff #"E. e (e = lm_rt V mz /\ lfmToward e z)")
		(define never (λ (p) `(sylc absurd (La1i ,(ne 0 1)) ,p)))
		(define ended (λ (p) `(Lsyl lfcBackEnd (iand (La1i mEqId) ,p))))
		(theorem F lfpAimEnd ((z w v set)) #"z = lm_rt w mz /\ lfpAim v z -> w = v"
			(open 'anr
				(list '(e)
					(cases* `(Lsyl lfmHead ,(snd (snd 'anr)))
						`(Lsyl lfpEndSame ,(tr2 (fst (up 2)) (tr (sym 'anr) (fst (at 2 1)))))
						(open 'anr (list '(u) (never `(Lsyl lfmEndStuck (iand ,(ended (fst (up 3))) ,(fst 'anr))))))))))
		(theorem F lfpOnC ((R class) (a b set)) #"a =s b -> (run_endless R a <-> run_endless R b)" (with-dummies (d1 d2) '(!! exeqd z (aneq1d elemEq))))
		(def F local lfpLongs ((e set) (dummy v set)) class #"{v | lfmToward e v /\ run_endless lfmEager v}")
		(theorem F lfpLongAt ((e v set) (bound a b set)) #"v ec. lfpLongs e <-> lfmToward e v /\ run_endless lfmEager v" '(!! lvBeta a b (aneqd lfmTowardC lfpOnC)))
		(define long '(!! lfpLongAt a b))
		(theorem F lfpLongOn ((e v w set)) #"(lfcEnd e /\ v ec. lfpLongs e) /\ iterEdge v w lfmEager -> w ec. lfpLongs e"
			(note `(Lsyl (bi1i ,long) ,(snd 'anl))
				(open `(Lsyl lfmRunNext ,(snd 'anr))
					(list '(u)
						`(Lsyl (bi2i ,long)
							(iand (Lsyl lfmTowardOn (iand (iand ,(fst (fst (up 2))) ,(fst (at 2 1))) ,(snd (up 2))))
								(mpbid (Lsyl lfpOnC (Lsyl (bi1i mSetEq) (Lsyl lfmEagerOnce (iand ,(fst (fst (at 2 1))) (iand ,(fst 'anr) ,(snd (up 2))))))) ,(snd 'anr))))))))
		(theorem F lfpEnds ((e z set)) #"lfcEnd e /\ lfmToward e z -> ~ run_endless lfmEager z"
			`(Lsyl inot (exp
				,(open `(Lsyl lfmRunNext (Lsyl anr (Lsyl (bi1i ,long)
								(Lsyl (!! ioInd v w lfpLongOn) (iand (iand ,(fst 'anl) (Lsyl (bi2i ,long) (iand ,(snd 'anl) anr))) ,(snd (snd 'anl)))))))
						(list '(u) (never `(Lsyl lfmEndStuck (iand ,(fst (fst (up 1))) ,(fst 'anr)))))))))

		# -- The expression of a suspension alone, and with something behind it
		(define F
			(add-related F 'lfpStartAt '((e g h x z set)) (str "(" (fine 3 'e) " /\\ " (same 1 'g 'h) ") /\\ (x = lm_ev e g mz /\\ z = lm_ev e h mz) -> " (same 6 'x 'z))))
		(def F local lfpSusRun ((E G V class) (dummy x z set)) wff (str "E. x E. z ((x = lm_ev E G mz /\\ " (same 6 'x 'z) ") /\\ lfpAim (lm_one V) z)"))
		(theorem F lfpSusRuns ((e g v set)) #"lfrLikeSus e g v -> lfpSusRun e g v"
			(open 'Lid
				(list '(h)
					(open (fst (snd (fst 'anr)))
						(list '(s t)
							(cases* `(Lsyl lfmQuietEager ,(snd 'anr))
								(never `(Lsyl lfpSome (iand ,(snd (fst (at 2 1))) anr)))
								`(!! xPut x ,(tset '(0 e g . 0))
									,(note `(Lsyl lfpStartAt (iand (iand ,(fst (fst (fst (at 4 1)))) ,(snd (at 4 1))) (iand anr ,(fst (fst (at 4 2))))))
											(ex '(s) `(iand (iand ,(at 5 4) anr) ,(ex '(t) `(iand ,(snd (fst (at 5 2))) (iand (Lsyl lfrRight6 (Lsyl lfrRightAll anr)) ,(at 5 3))))))))))))))
		(theorem F lfpEvAt ((e g k x t set)) #"x = lm_ev e g mz /\ t = lm_ev e g k -> lfcS k x t"
			`(mpbird (Lsyl lfcSC (iand ,refl Lid)) (La1i (ax_mp mEqId lfmEvAt))))

		# -- S is bad if it stands for an eager state that goes to V, and itself has a run to the end with an A that doesn't stand for V.
		# Each step of that run leaves something bad after S: a state, or a part of it. If S has no endless run, nothing is bad
		(define (bad s from) (str "((" (same 6 s 'z) " /\\ lfpAim v z) /\\ (y = lm_rt a mz /\\ io_chain " from " lfmFree y)) /\\ ~ " (same 0 'a 'v)))
		(def F local lfpBad ((s set) (dummy z v y a set)) wff (str "E. z E. v E. y E. a (" (bad 's "s") ")"))
		(def F local lfpMore ((s set) (dummy t set)) wff #"E. t (lfmFar (lfmDown lfmFree) s t /\ lfpBad t)")
		(theorem F lfpAimC ((v w class) (y z set)) #"v = w /\ y =s z -> (lfpAim v y <-> lfpAim w z)"
			`(!! exeqd e (aneqd (Lsyl Teqeq2 (sylc xPairEq ,refl (sylc xPairEq anl ,refl))) (Lsyl lfmTowardC anr))))
		(theorem F lfpRight ((s z v y a set)) (str "(" (same 6 's 'z) " /\\ lfpAim v z) /\\ (y = lm_rt a mz /\\ io_chain s lfmFree y) -> " (same 0 'a 'v) " \\/ lfpBad s")
			(cases* `(La1i (! em (sx_ind (lfrRule) (pr (mz) (pr (cv a) (cv v))))))
				'(orld anr)
				`(orrd (!! xPut z1 (! xSetS z) (!! xPut v1 (! xSetS v) (!! xPut y1 (! xSetS y) (!! xPut a1 (! xSetS a)
								(iand
									(iand (iand (mpbird ,(same-on refl (at 4 1)) ,(fst (fst (up 5)))) (mpbird (Lsyl lfpAimC (iand ,(at 4 2) (Lsyl (bi1i mSetEq) ,(at 4 1)))) ,(snd (fst (up 5)))))
										(iand ,(tr (at 4 3) (tr (fst (snd (up 5))) `(sylc xPairEq ,refl (sylc xPairEq ,(sym (at 4 4)) ,refl))))
											(mpbird (Lsyl ioRC (Lsyl (bi1i mSetEq) ,(at 4 3))) ,(snd (snd (up 5))))))
									(mpbird (noteqd ,(same-on (at 4 4) (at 4 2))) ,(at 5 1))))))))))
		(theorem F lfpBadC ((s t set)) #"s =s t -> (lfpBad s <-> lfpBad t)"
			`(!! exeqd z (!! exeqd v (!! exeqd y (!! exeqd a (aneq1d (aneqd (aneq1d ,(same-on '(bi2i mSetEq) refl)) (aneq2d lfmFromC))))))))
		(theorem F lfpBadOf ((s z v y a set)) (str (bad 's "s") " -> lfpBad s")
			(cases* '(Lsyl lfpRight anl) '(sylc absurd (Lsyl anr anl) anr) 'anr))
		(theorem F lfpMoreOf ((s t set)) #"lfmFar (lfmDown lfmFree) s t /\ lfpBad t -> lfpMore s"
			`(!! xPut t1 (! xSetS t) (iand
				,(open (fst (up 1)) (list '(v) (ex '(v) `(iand ,(fst 'anr) (mpbird (Lsyl ioRC (Lsyl (bi1i mSetEq) ,(at 2 1))) ,(snd 'anr))))))
				(mpbird (Lsyl lfpBadC (Lsyl (bi1i mSetEq) anr)) ,(snd (up 1))))))
		(theorem F lfpChainOf ((R class) (x y set)) #"lfmFar R x y -> io_chain x R y"
			(open 'Lid (list '(v) `(Lsyl lfmTrans (iand (Lsyl ioRS (iand (La1i (ax_mp mEqId ioR0)) ,(fst 'anr))) ,(snd 'anr))))))
		(theorem F lfpAimOn ((v z w set)) #"lfpAim v z /\ lfmFar lfmEager z w -> lfpAim v w"
			(open 'anl (list '(e) (ex '(e) `(iand ,(fst 'anr) (Lsyl lfmStillTo (iand (iand ,(ended (fst 'anr)) ,(snd 'anr)) (Lsyl lfpChainOf ,(snd (up 1))))))))))
		(theorem F lfpAimNext ((v z set)) #"lfpAim v z -> z = lm_rt v mz \/ lfmSteps lfmEager z"
			(open 'Lid
				(list '(e)
					(cases* `(Lsyl lfmHead ,(snd (snd 'anr)))
						`(orld ,(tr (sym 'anr) (fst (at 2 1))))
						(open 'anr (list '(w) `(orrd ,(ex '(w) (fst 'anr)))))))))
		# the premises of the 4 cases, D facts behind them: 2 of the case itself, what is bad of S, the step from S to T
		(define (case-of p q) (str "((" p " /\\ " q ") /\\ (" (bad 's "t") ")) /\\ iterEdge s t lfmFree -> lfpMore s"))
		(define (p-1 d) (fst (fst (fst (up d)))))
		(define (p-2 d) (snd (fst (fst (up d)))))
		(define (of-bad d) (snd (fst (up d))))
		(define (related d) (fst (fst (fst (of-bad d)))))
		(define (aims d) (snd (fst (fst (of-bad d)))))
		(define (y-is d) (fst (snd (fst (of-bad d)))))
		(define (y-from d) (snd (snd (fst (of-bad d)))))
		(define (differ d) (snd (of-bad d)))
		(define (edge d) (snd (up d)))
		(define (more far rel aim is from differ) `(Lsyl lfpMoreOf (iand ,far (Lsyl lfpBadOf (iand (iand (iand ,rel ,aim) (iand ,is ,from)) ,differ)))))
		(theorem F lfpOwn ((s t z v y a set)) (case-of "lfpMatches" "(~ lf_early s /\\ (lfcMoves s t /\\ ~ t = mz))")
			(cases* `(Lsyl lfpAimNext ,(aims 0))
				(open `(Lsyl lfpEndL (iand ,(related 1) anr))
					(list '(b) (never `(Lsyl lfpEnded (iand anr ,(fst (snd (p-2 2))))))))
				(open 'anr
					(list '(w)
						(more `(Lsyl lfpFar1 ,(edge 2))
							`(Lsyl lfpMatched (iand ,(p-1 2) (iand (iand ,(related 2) anr) ,(p-2 2))))
							`(Lsyl lfpAimOn (iand ,(aims 2) (Lsyl lfpFarOf (iand anr (La1i (ax_mp mEqId ioR0))))))
							(y-is 2) (y-from 2) (differ 2))))))

		# a new suspension of a is right: the free machine may also evaluate a at once, and it has no endless run
		(theorem F lfpFreeOf ((s t set)) #"~ lf_early s /\ lfcMoves s t -> lfrFreeP s t"
			(open 'anr
				(list '(e1) `(!! xPut e xSetS (iand ,(tr 'anr (fst (at 2 1))) (mpbird (Lsyl lfcGoC anr) (orld (iand ,(fst (up 2)) ,(snd (at 2 1))))))))))
		(theorem F lfpDownRuns ((R class) (x set)) #"run_endless R x -> run_endless (lfmDown R) x"
			(open '(Lsyl lfmOutRuns Lid) (list '(z) `(Lsyl (!! lfmToRuns z) (iand ,(fst 'anr) (Lsyl lfmDownOn ,(snd 'anr)))))))
		(theorem F lfpStops ((a b g k s set)) #"~ run_endless (lfmDown lfmFree) s /\ s = lm_ev (lm_arg a b) g k -> lfrStops a g"
			`(!! iald x (exp (sylc con3
						(exp (!! opsUse j (La1i ,(tset '((2 b . g) . k))) (!! opsUse u (La1i ,(tset '(0 a g (2 b . g) . k)))
									,(note
											`(mpbird (Lsyl lfcSC (iand ,refl (iand ,(at 4 1) ,(tr (at 4 4) `(sylc xPairEq ,refl (sylc xPairEq ,refl (sylc xPairEq ,refl ,(sym (at 4 3)))))))))
												(La1i (ax_mp mEqId lfmEvAt)))
											`(Lsyl lfpDownRuns (Lsyl lfmPrepend (iand
														(Lsyl (bi2i lfmFreeAt) (iand
																(Lsyl lfpFreeOf (iand (Lsyl inot (exp ,(never `(Lsyl lfpNoStart (iand ,(snd (up 6)) anr)))))
																		(Lsyl lfmArgStarts (iand ,(snd (up 5)) ,(at 5 4)))))
																(Lsyl lfmNotDone anr)))
														(Lsyl lfmBehindRuns (iand (iand (La1i lfmFreeFrames) anr) (Lsyl lfmFreeRuns ,(at 5 2)))))))))))
						,(fst (up 1))))))
		(define F (add-decided F 'lfpFineRest '((w b h u l set)) (str (fine 6 'w) " /\\ w = lm_ev b h (pr (lm_kRest u) l) -> " (fine 0 'u))))
		(theorem F lfpAimed ((v z set)) #"lfpAim v z -> lfmOk z /\ ~ run_endless lfmEager z"
			(open 'Lid (list '(e) (note (ended (fst 'anr)) `(iand (Lsyl lfmOkTo (iand anr ,(snd (at 2 1)))) (Lsyl lfpEnds (iand anr ,(snd (at 2 1)))))))))
		(theorem F lfpAimFine ((v z set)) (str "lfpAim v z -> " (fine 6 'z)) (open 'Lid (list '(e) (fst (snd 'anr)))))
		(theorem F lfpPassing ((s t z v y a set)) (case-of "~ run_endless (lfmDown lfmFree) s" "lfcPasses s t")
			(open `(Lsyl lfpPassOf (iand ,(related 0) ,(p-2 0)))
				(list '(c b g k h l)
					(open `(Lsyl lfmArg (iand (Lsyl lfpAimed ,(aims 1)) ,(snd (fst 'anr))))
						(list '(u x x1 w)
							(note `(Lsyl lfpAimOn (iand ,(aims 2) ,(snd (snd 'anr))))
								(more `(Lsyl lfpFar1 ,(edge 3))
									`(Lsyl lfpPassed
										(iand
											(iand ,(snd (at 3 1))
												(iand (iand ,(ex '(x x1) `(iand ,(fst (fst (at 3 2))) (Lsyl lfmEagerQuiet ,(snd (fst (at 3 2)))))) (Lsyl lfpStops (iand ,(p-1 3) ,(fst (fst (fst (at 3 1)))))))
													(Lsyl lfpFineRest (iand (Lsyl lfpAimFine anr) ,(fst (snd (at 3 2)))))))
											(iand ,(snd (fst (fst (at 3 1)))) ,(fst (snd (at 3 2))))))
									'anr (y-is 3) (y-from 3) (differ 3))))))))

		# a suspension that was given back
		(theorem F lfpPartOf ((k s t x set)) #"(iterEdge s t lfmFree /\ lfcS k x t) /\ lfpBad x -> lfpMore s" '(Lsyl lfpMoreOf (anim1 lfpFarPart)))
		(theorem F lfpNothing ((k l set)) (str "k = mz /\\ " (same 4 'k 'l) " -> l = mz") `(Lsyl lfrOfKont0 (mpbid ,(same-on 'anl refl) anr)))
		(define F
			(add-related F 'lfpOnes '((b v w set)) (str "b = lm_one v /\\ " (same 0 'b '(lm_one w)) " -> " (same 0 'v 'w))))
		(define one-u (tset '(2 u 0 . 0)))
		(theorem F lfpRightOne ((s z u y a set))
			(str "(" (same 6 's 'z) " /\\ lfpAim (lm_one u) z) /\\ (y = lm_rt a mz /\\ io_chain s lfmFree y) -> " (same 0 'a '(lm_one u)) " \\/ lfpBad s")
			`(!! opsUse q (La1i ,one-u)
				(mpbid (oreqd ,(same-on refl (at 1 1)) biidd)
					(Lsyl lfpRight (iand (iand ,(fst (fst (up 1))) (mpbird (Lsyl lfpAimC (iand ,(at 1 1) (La1i (ax_mp mEqId (bi1i mSetEq))))) ,(snd (fst (up 1))))) ,(snd (up 1)))))))
		(theorem F lfpAimEndOne ((z u v set)) #"z = lm_rt (lm_one u) mz /\ lfpAim v z -> lm_one u = v"
			`(!! opsUse q (La1i ,one-u)
				,(tr (sym 'anr) `(Lsyl lfpAimEnd (iand ,(tr (fst (up 1)) `(sylc xPairEq ,refl (sylc xPairEq ,(sym 'anr) ,refl))) ,(snd (up 1)))))))
		(theorem F lfpWaking ((s t z v y a set)) (case-of "mz = mz" "lfcWakes s t")
			(open `(Lsyl lfpWakeOf (iand ,(related 0) ,(p-2 0)))
				(list '(c g k u l)
					(open `(Lsyl lfpSusRuns ,(fst (snd 'anr)))
						(list '(x z1)
							(note `(Lsyl lfpEvAt (iand ,(fst (fst 'anr)) ,(fst (fst (at 2 1)))))
								(cases* `(Lsyl lfpCuts (iand anr (iand ,(y-is 3) ,(y-from 3))))
									(open (snd 'anr)
										(list '(c1)
											(cases* `(Lsyl lfpRightOne (iand (iand ,(snd (fst (at 5 2))) ,(snd (at 5 2))) anr))
												`(sylc absurd ,(differ 6)
													(mpbid ,(same-on refl `(Lsyl lfpAimEndOne (iand
																	,(tr (snd (fst (at 6 1))) `(sylc xPairEq ,refl (sylc xPairEq ,refl (Lsyl lfpNothing (iand (Lsyl lfpAloneK ,(at 6 4)) ,(snd (snd (at 6 1))))))))
																	,(aims 6))))
														anr))
												`(Lsyl lfpPartOf (iand (iand ,(edge 6) ,(at 6 3)) anr)))))
									(open 'anr
										(list '(b c1 u1 w)
											(cases* `(Lsyl lfpRightOne (iand (iand ,(snd (fst (at 5 2))) ,(snd (at 5 2))) (iand ,(fst (fst (fst 'anr))) ,(fst (snd (fst 'anr))))))
												(more `(Lsyl lfpFarOn (iand ,(edge 6) ,(snd (snd (fst (at 6 5))))))
													`(Lsyl lfpWoken (iand (iand anr ,(snd (snd (at 6 1)))) (iand ,(snd (fst (fst (at 6 5)))) ,(snd (fst (at 6 1))))))
													(aims 6) (y-is 6) `(Lsyl lfpChainOf (Lsyl lfpFarOf (iand ,(fst (fst (snd (at 6 5)))) ,(snd (snd (at 6 5)))))) (differ 6))
												`(Lsyl lfpPartOf (iand (iand ,(edge 6) ,(at 6 3)) anr))))))))))))

		# a suspension that is looked at
		(theorem F lfpAsking ((s t z v y a set)) (case-of "lfpPlaces" "lfcAsks s t")
			(open (p-2 0)
				(list '(c g u0)
					`(!! opsUse k (La1i ,(tset '((8 (12 c . g) . s) . 0))) (!! opsUse x (La1i ,(tset '(0 c g . 0))) (!! opsUse r (La1i ,(tset '(12 c . g)))
						,(note `(Lsyl lfpEvAt (iand ,(at 4 3) ,(tr (snd (at 4 1)) `(sylc xPairEq ,refl (sylc xPairEq ,refl (sylc xPairEq ,refl ,(sym (at 4 2))))))))
							(cases* `(Lsyl lfpCuts (iand anr (iand ,(y-is 5) ,(y-from 5))))
								`(sylc absurd (La1i (xPairNe ,(tset '(8 (12 c . g) . s)))) ,(tr2 (at 6 2) '(Lsyl lfpAloneK anr)))
								(open 'anr
									(list '(b c1 u1 w)
										(open `(Lsyl lfpTold (iand (iand
														,(tr (snd (fst (fst 'anr))) `(sylc xPairEq ,refl (sylc xPairEq ,refl ,(tr (at 7 2) `(sylc xPairEq (sylc xPairEq ,refl (sylc xPairEq ,(sym (at 7 4)) ,refl)) ,refl)))))
														,(fst (fst (snd 'anr)))) ,(snd (fst (snd 'anr)))))
											(list '(u2)
												(open `(Lsyl lfpPlaced (iand ,(p-1 8) (iand ,(related 8) ,(snd 'anr))))
													(list '(u3)
														(open `(Lsyl lfpSusRuns (Lsyl lfrOfSus (mpbid ,(same-on (at 9 4) refl) ,(fst 'anr))))
															(list '(x2 z1)
																(cases* `(Lsyl lfpRightOne (iand
																				(iand (mpbid ,(same-on (tr (fst (fst 'anr)) (sym (at 10 3))) refl) ,(snd (fst 'anr))) ,(snd 'anr))
																				(iand ,(fst (fst (fst (at 10 7)))) ,(fst (snd (fst (at 10 7)))))))
																	(more
																		`(Lsyl lfpFarOn (iand ,(edge 11) (Lsyl ioRS (iand ,(snd (snd (fst (at 11 7)))) ,(fst (fst (snd (at 11 7))))))))
																		`(Lmpd (Lsyl lfpOnes (iand ,(fst (fst (at 11 8))) anr)) ,(snd (at 11 9)))
																		(aims 11) (y-is 11) (snd (snd (at 11 7))) (differ 11))
																	`(Lsyl lfpPartOf (iand (iand ,(edge 11) ,(at 11 5)) anr)))))))))))))))))))

		(theorem F lfpBadStep ((s set)) #"((lfpMatches /\ lfpPlaces) /\ ~ run_endless (lfmDown lfmFree) s) /\ lfpBad s -> lfpMore s"
			(open 'anr
				(list '(z v y a)
					(cases* `(Lsyl lfmHead ,(snd (snd (fst 'anr))))
						(open `(Lsyl lfpEndOf (iand ,(fst (fst (fst (at 2 1)))) ,(tr (sym 'anr) (fst (snd (fst (at 2 1)))))))
							(list '(b) `(sylc absurd ,(snd (at 3 1)) (mpbid ,(same-on refl `(Lsyl lfpAimEnd (iand ,(fst 'anr) ,(snd (fst (fst (at 3 1))))))) ,(snd 'anr)))))
						(open 'anr
							(list '(t)
								(let
									((goes
											(λ (name d p q)
												(let ((is-bad (at (+ 3 d) 1)) (step (at (+ 3 d) 3)))
													`(Lsyl ,name (iand (iand (iand ,p ,q) (iand (iand ,(fst (fst is-bad)) (iand ,(fst (snd (fst is-bad))) ,(snd step))) ,(snd is-bad))) ,(fst step))))))
										(given (λ (d) (fst (up (+ 3 d))))))
									(cases* `(Lsyl lfpKinds (Lsyl anl (Lsyl (bi1i lfmFreeAt) ,(fst 'anr))))
										(goes 'lfpOwn 1 (fst (fst (given 1))) `(iand ,(fst 'anr) (iand ,(snd 'anr) (Lsyl anr (Lsyl (bi1i lfmFreeAt) ,(fst (at 4 3)))))))
										(cases* 'anr
											(cases* 'anr
												(cases* 'anr (goes 'lfpPassing 4 (snd (given 4)) 'anr) (goes 'lfpWaking 4 '(La1i mEqId) 'anr))
												(goes 'lfpAsking 3 (snd (fst (given 3))) 'anr))
											(never `(Lsyl lfpNoTold (iand ,(fst (fst (fst (at 5 1)))) anr))))))))))))
		(def F local lfpWorse ((dummy v set)) class #"{v | ~ run_endless (lfmDown lfmFree) v /\ lfpBad v}")
		(theorem F lfpWorseAt ((v set) (bound a b set)) #"v ec. lfpWorse <-> ~ run_endless (lfmDown lfmFree) v /\ lfpBad v" '(!! lvBeta a b (aneqd (noteqd lfpOnC) lfpBadC)))
		(define worse '(!! lfpWorseAt a b))
		(def F local lfpStopsAll ((R class) (dummy v set)) class #"{v | ~ run_endless R v}")
		(theorem F lfpStopsAt ((R class) (v set) (bound a b set)) #"v ec. lfpStopsAll R <-> ~ run_endless R v" '(!! lvBeta a b (noteqd lfpOnC)))
		(define stops '(!! lfpStopsAt a b))
		(theorem F lfpStaysOn ((R class) (v w set)) #"~ run_endless R v /\ iterEdge v w R -> ~ run_endless R w"
			`(sylc con3 (exp (Lsyl lfmPrepend (iand ,(snd (up 1)) anr))) anl))
		(theorem F lfpStays ((R class) (x y set)) #"~ run_endless R x /\ lfmFar R x y -> ~ run_endless R y"
			`(Lsyl (bi1i ,stops)
				(Lsyl (!! ioInd v w (Lsyl (bi2i ,stops) (Lsyl lfpStaysOn (iand (Lsyl (bi1i ,stops) ,(snd 'anl)) anr))))
					(iand (iand (La1i tru) (Lsyl (bi2i ,stops) anl)) (Lsyl lfpChainOf anr)))))
		(theorem F lfpWorseOn () #"lfpMatches /\ lfpPlaces -> lfmAllFar (lfmDown lfmFree) lfpWorse"
			`(!! iald c (exp ,(note `(Lsyl (bi1i ,worse) anr)
						(open `(Lsyl lfpBadStep (iand (iand ,(fst (up 1)) ,(fst 'anr)) ,(snd 'anr)))
							(list '(t) (ex '(t) `(iand (Lsyl (bi2i ,worse) (iand (Lsyl lfpStays (iand ,(fst (at 2 1)) ,(fst 'anr))) ,(snd 'anr))) ,(fst 'anr)))))))))
		# so what a run gives that ends is right
		(theorem F lfpPartial ((s set)) #"(lfpMatches /\ lfpPlaces) /\ ~ run_endless lfmFree s -> ~ lfpBad s"
			`(Lsyl inot (exp ,(note `(sylc con3 (exp (Lsyl lfmDescend (iand (La1i lfmFreeFrames) anr))) ,(snd (up 1)))
						`(sylc absurd anr (Lsyl lfmEndless (iand (Lsyl (bi2i ,worse) (iand anr ,(at 2 1))) (Lsyl lfpWorseOn ,(fst (up 2))))))))))
	))
