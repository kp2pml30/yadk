# What an expression gives in a free run, if that run ends, is what stands for the value that the eager run gives
(define-library (frontend lisp source free-partial)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core form) def-text)
		(frontend sx text terms)
		(only (frontend sx source tac) tset inst)
		(only (frontend lisp source fine) add-theorem add-lifted fine show)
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
	))
