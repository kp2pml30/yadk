# A datum all of whose parts are good, for the induction: a code needs that of parts of parts
(define-library (frontend lisp push halves)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(frontend sx text terms)
		(only (frontend lisp push opens) mp*)
		(only (frontend lisp push ops) use-all)
		(prefix (only (frontend lisp push shapes) F) frontend/lisp/push/shapes:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/halves"))
		(import-unit F frontend/lisp/push/shapes:F)

		# -- The set C has the parts of each of its data, which are good
		(def F local lczHalf ((C X A R class)) wff #"X = sx_ldPair A R -> A e. C /\ R e. C")
		(def F local lczHalves ((C X class) (dummy a r set)) wff #"A. a A. r lczHalf C X a r")
		(def F local lczPart ((C X class)) wff #"lpc_good X /\ lczHalves C X")
		(def F local lczOne ((C X class)) wff #"X e. C -> lczPart C X")
		(def F local lczClosed ((C class) (dummy x set)) wff #"A. x lczOne C x")
		(def F local lczWith ((D C class)) wff #"D e. C /\ lczClosed C")
		(def F local lczAll ((D class) (dummy c set)) wff #"E. c lczWith D c")
		(theorem F lczGoodC ((X Y class)) #"X = Y -> (lpc_good X <-> lpc_good Y)" (proof (by congr)))
		(theorem F lczHalfC ((C X A R B S class)) #"A = B /\ R = S -> (lczHalf C X A R <-> lczHalf C X B S)" (proof (by congr)))
		(theorem F lczHalvesAt ((C X class) (a r set)) #"lczHalves C X -> lczHalf C X a r" (use-all '(a1 r1) '(a r) 'lczHalfC))
		(theorem F lczHalvesC ((C X Y class)) #"X = Y -> (lczHalves C X <-> lczHalves C Y)" (proof (by congr)))
		(theorem F lczPartC ((C X Y class)) #"X = Y -> (lczPart C X <-> lczPart C Y)" '(aneqd lczGoodC lczHalvesC))
		(theorem F lczOneC ((C X Y class)) #"X = Y -> (lczOne C X <-> lczOne C Y)" '(imeqd (ibid xElL (Lsyl xElL (opsSym Lid))) lczPartC))
		(theorem F lczClosedAt ((C class) (x set)) #"lczClosed C -> lczOne C x" (use-all '(x1) '(x) 'lczOneC))
		(theorem F lczWithC ((D C B class)) #"C = B -> (lczWith D C <-> lczWith D B)" (proof (by congr (same lczGoodC))))
		(theorem F lczAllC ((D E class)) #"D = E -> (lczAll D <-> lczAll E)" (proof (by congr)))
		(theorem F lczOut ((D class) (bound c set)) #"lczAll D -> E. c lczWith D c" 'Lid)
		(theorem F lczBack ((D class) (bound c set)) #"E. c lczWith D c -> lczAll D" 'Lid)
		(theorem F lczIn ((D C class) (hc #"xSet C")) #"lczWith D C -> lczAll D"
			`(!! opsUse c1 (La1i hc) (Lsyl (!! lczBack c1) ,(ex '(c1) '(mpbird (Lsyl lczWithC anr) anl)))))

		# -- What such a datum gives
		(define set-c '(xSetN pZeroNat))
		(theorem F lczGood ((D class)) #"xSet D /\ lczAll D -> lpc_good D"
			(open '(Lsyl (!! lczOut c1) anr)
				(list '(c1)
					`(!! opsUse x1 ,(down (fst 'Lid))
						(mpbid (Lsyl lczGoodC anr)
							,(fst `(Lmpd (sylc xElL ,(sym 'anr) ,(fst (snd 'anl))) (Lsyl lczClosedAt ,(snd (snd 'anl))))))))))
		(theorem F lczHalvesOf ((A R class)) #"(xSet A /\ xSet R) /\ lczAll (sx_ldPair A R) -> lczAll A /\ lczAll R"
			(open '(Lsyl (!! lczOut c1) anr)
				(list '(c1)
					(gets 0 `((a1 ,(fst (fst 'anl))) (r1 ,(snd (fst 'anl))) (x1 ,(mp* 'sx_ldPair_set (fst (fst 'anl)) (snd (fst 'anl)))))
						(let* ((with (snd (up 3))) (part `(Lmpd (sylc xElL ,(sym (at 3 3)) ,(fst with)) (Lsyl lczClosedAt ,(snd with))))
								(halves `(Lmpd ,(tr (at 3 3) (mp* 'sx_ldPair_eq (sym (at 3 1)) (sym (at 3 2)))) (Lsyl lczHalvesAt ,(snd part))))
								(back (λ (eq p) `(Lsyl (!! lczBack c1) ,(ex '(c1) `(iand (sylc xElL ,eq ,p) ,(snd with)))))))
							`(iand ,(back (at 3 1) (fst halves)) ,(back (at 3 2) (snd halves))))))))

		# -- An atom, and a pair of 2 of them
		(theorem F lczAtomWith ((D class) (hd #"xSet D")) #"lpc_good D /\ ~ sx_head D = sym_ldPair -> lczWith D (lt_add mz D)"
			`(iand (Lsyl (bi2i (lnAddAt hd)) (orrd ,refl))
				(!! iald x1 (exp ,(cases* '(Lsyl (bi1i (lnAddAt xSetS)) anr)
					'(sylc absurd (La1i lnNot0) anr)
					`(iand (mpbird (Lsyl lczGoodC anr) ,(fst (up 2)))
						(!! iald a1 (!! iald r1 (exp (sylc absurd ,(snd (up 3)) ,(tr `(Lsyl sx_headEq ,(tr (sym 'anlr) 'anr)) '(La1i sx_headNode))))))))))))
		(theorem F lczAtom((D class) (hd #"xSet D")) #"lpc_good D /\ ~ sx_head D = sym_ldPair -> lczAll D"
			`(Lsyl (lczIn (lnAddSet ,set-c hd)) (lczAtomWith hd)))
		(def F local lczSub ((A B class) (dummy y set)) wff #"A. y (y e. A -> y e. B)")
		(def F local lczSubOne ((A B X class)) wff #"X e. A -> X e. B")
		(theorem F lczSubOneC ((A B X Y class)) #"X = Y -> (lczSubOne A B X <-> lczSubOne A B Y)" (proof (by congr)))
		(theorem F lczSubAt ((A B class) (y set)) #"lczSub A B -> lczSubOne A B y" (use-all '(y1) '(y) 'lczSubOneC))
		(theorem F lczGrow ((A B X class)) #"lczSub A B /\ lczPart A X -> lczPart B X"
			`(iand ,(fst 'anr)
				(!! iald a1 (!! iald r1 (exp
					,(let ((halves `(Lmpd anr (Lsyl lczHalvesAt ,(snd (snd 'anl))))) (sub `(Lsyl lczSubAt ,(fst 'anl))))
						`(iand (Lmpd ,(fst halves) ,sub) (Lmpd ,(snd halves) ,sub))))))))
		(theorem F lczPairWith ((A B class) (c d set) (ha #"xSet A") (hb #"xSet B"))
			#"lpc_good (sx_ldPair A B) /\ (lczWith A c /\ lczWith B d) -> lczWith (sx_ldPair A B) (lt_add (lt_both c d) (sx_ldPair A B))"
			(let* ((pair-set '(ax_mp hb (ax_mp ha sx_ldPair_set))) (in (λ (h set p) `(Lsyl (bi2i (lnAddAt ,h)) (orld (Lsyl (bi2i (lnBothAt ,set)) ,p)))))
					(old (λ (side with) `(Lsyl lczGrow (iand (!! iald y1 (exp ,(in 'xSetS 'xSetS `(,side anr)))) (Lmpd anr (Lsyl lczClosedAt ,(snd (with (up 3))))))))))
				`(iand (Lsyl (bi2i (lnAddAt ,pair-set)) (orrd ,refl))
					(!! iald x1 (exp ,(cases* '(Lsyl (bi1i (lnAddAt xSetS)) anr)
						(cases* '(Lsyl (bi1i (lnBothAt xSetS)) anr)
							(old 'orld (λ (p) (fst (snd p)))) (old 'orrd (λ (p) (snd (snd p)))))
						`(iand (mpbird (Lsyl lczGoodC anr) ,(fst (up 2)))
							(!! iald a1 (!! iald r1 (exp
								,(let* ((eq (tr (sym 'anlr) 'anr)) (withs (snd (up 3))))
									`(iand ,(in 'xSetS 'xSetS `(orld (sylc xElL (Lsyl sx_ldPair_inj1 ,eq) ,(fst (fst withs)))))
										,(in 'xSetS 'xSetS `(orrd (sylc xElL (Lsyl sx_ldPair_inj2 ,eq) ,(fst (snd withs)))))))))))))))))
		(theorem F lczPair ((A B class) (ha #"xSet A") (hb #"xSet B")) #"lpc_good (sx_ldPair A B) /\ (lczAll A /\ lczAll B) -> lczAll (sx_ldPair A B)"
			(open `(Lsyl (!! lczOut c1) ,(fst 'anr))
				(list '(c1)
					(open `(Lsyl (!! lczOut d1) ,(down (snd 'anr)))
						(list '(d1)
							`(Lsyl (lczIn (lnAddSet (lnBothSet xSetS xSetS) (ax_mp hb (ax_mp ha sx_ldPair_set))))
								(Lsyl (lczPairWith ha hb) (iand ,(fst (up 2)) (iand ,(at 2 1) ,(at 2 2))))))))))
		))
