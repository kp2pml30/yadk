# A call in the dialect: when it goes on, when it is an error, and what the store has of what is called and of the arguments
(define-library (frontend lisp lower proof applied)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp lower proof ops) at-all)
		(only (frontend lisp lower proof into) callee-text)
		(prefix (only (frontend lisp push steps) F) frontend/lisp/push/steps:)
		(prefix (only (frontend lisp push ops) F) frontend/lisp/push/ops:)
		(prefix (only (frontend lisp lower proof into) F) frontend/lisp/lower/proof/into:)
		(prefix (only (frontend lisp lower proof tests) F) frontend/lisp/lower/proof/tests:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/applied"))
		(import-unit F frontend/lisp/push/steps:F)
		(import-unit F frontend/lisp/push/ops:F)
		(import-unit F frontend/lisp/lower/proof/into:F)
		(import-unit F frontend/lisp/lower/proof/tests:F)
		(define V 'xSetS)
		(define nil (tset '(0 . 0)))
		(define decided '(:steps (by decide)))
		(define call "s = lm_ap v a k")
		(define clo "v = lm_clo q b r g")

		# -- The dialect

		(theorem F lzHandsCall ((s v a k set)) (str call " -> ll_hands s") decided)
		(theorem F pub lz_callStops ((Q O P class) (s v a k set)) (str call " -> lz_mayStop (ll_step Q O P) s") '(Lsyl lz_mayStopAt (orrd lzHandsCall)))
		(theorem F lzCallGoesE ((Q O P S class) (bound e t set)) #"ll_goes Q O P S -> E. e E. t ll_go Q O P S e t" 'Lid)
		(define (no-step never) `(Lsyl lz_mayFailAt (iand (Lsyl lzHandsCall anl) (Lsyl inot (exp ,(uses '(e t) '(Lsyl (!! lzCallGoesE e t) anr) never))))))
		(theorem F lzFailNoProc ((Q O P class) (s v a k set) (bound e t set)) (str call " /\\ ~ lp_isProc v -> lz_mayFail (ll_step Q O P) s")
			(no-step `(sylc absurd ,(snd (up 2)) (Lsyl lptPrimOut (iand ,(fst (up 2)) anr)))))
		(theorem F pub lz_failNoProc ((Q O P class) (s v a k set)) (str call " /\\ ~ lp_isProc v -> lz_mayFail (ll_step Q O P) s") (named 'lzFailNoProc))
		(theorem F lzCallC ((V W class) (a k set)) #"V = W -> lm_ap V a k = lm_ap W a k" (proof (by congr)))
		(theorem F lzCallIs ((A class) (s v a k set)) (str call " /\\ v = A -> s = lm_ap A a k") '(mEqTrd anl (Lsyl lzCallC anr)))
		(theorem F lzEnterE ((P T N B R G A K class) (bound c h j set))
			(flat #"lpt_enter P T N B R G A K -> E. c E. h E. j ((ll_takes A N c /\ ll_within R G h) /\
				(ll_enters P B (ll_entry (lm_pair (ll_args c) h) K) j /\ T = ll_run (ll_entry (lm_pair (ll_args c) h) K) j))") 'Lid)
		(define miscount (str "(" call " /\\ " clo ") /\\ ~ lz_fits a q -> lz_mayFail (ll_step Q O P) s"))
		(def F lz_fits ((A Q class) (dummy c set)) wff "E. c ll_takes A Q c")
		(theorem F lzFitsE ((A Q class) (bound c set)) "lz_fits A Q -> E. c ll_takes A Q c" 'Lid)
		(theorem F lzFitsI ((A Q class) (bound c set)) "ll_takes A Q c -> lz_fits A Q" (ex '(c) 'Lid))
		(theorem F lzFailCount((Q O P class) (s v a k q b r g set) (bound c e t h j set)) miscount
			`(Lsyl lz_mayFailAt (iand (Lsyl lzHandsCall ,(fst 'anl)) (Lsyl inot (exp ,(uses '(e t) '(Lsyl (!! lzCallGoesE e t) anr)
				`(sylc absurd ,(snd (up 2)) ,(uses '(c h j) `(Lsyl (!! lzEnterE c h j) (Lsyl anr (Lsyl lptEnterOut (iand (Lsyl lzCallIs ,(fst (up 2))) anr))))
					`(Lsyl (!! lzFitsI c) ,(fst (fst 'anr)))))))))))
		(theorem F pub lz_failCount ((Q O P class) (s v a k q b r g set)) miscount (named 'lzFailCount))

		(define entry "(ll_entry (lm_pair (ll_args c) h) k)")
		(define ENTRY
			`(ax_mp (iani (ax_mp (iani ,(num 0) (iani ,(num 0) ,(pS (pS (num 4) (num 0)) (tset '(2 (0 . c) . h))))) skvSetSet) (iani ,(num 1) ,(pS (pS (num 5) (num 0)) V))) skvSetSet))
		(define RUN (pS (num 0) ENTRY V))
		(define step-text (str "(" call " /\\ " clo ") /\\ ((ll_takes a q c /\\ ll_within r g h) /\\ ll_enters P b " entry " j) -> pr s (pr mz (ll_run " entry " j)) e. ll_step Q O P"))
		(theorem F lzCallStepC ((M T class) (s e t set)) #"e = mz /\ t = T -> (pr s (pr e t) e. M <-> pr s (pr mz T) e. M)" (proof (by congr)))
		(theorem F lzCallStepOf ((Q O P class) (s v a k q b r g c h j set) (bound e t set)) step-text
			(wits `((e ,(num 0)) (t ,RUN))
				`(mpbid (Lsyl lzCallStepC (iand ,(at 2 1) ,(at 2 2))) (Lsyl lzStepIn (Lsyl lptEnterIn
					(iand (iand (Lsyl lzCallIs ,(fst (up 2))) ,(at 2 1)) (iand ,(pth (up 2) 'anr 'anl) (iand ,(pth (up 2) 'anr 'anr) ,(at 2 2)))))))))
		(theorem F lzCallStep ((Q O P class) (s v a k q b r g c h j set)) step-text (named 'lzCallStepOf))

		# -- What a call takes

		(define count "((q = ll_count e m /\\ (pNat m /\\ (e = mz \\/ e = u1))) /\\ paLT (pAdd (pMul u2 m) e) word_mod64)")
		(theorem F lzMissArith ((M N D C class)) #"((pNat M /\ pNat N) /\ (pNat D /\ pNat C)) /\ (pAdd M D = N /\ pAdd N C = M) -> ~ paLT M N /\ ~ paLT N M" (proof (by lia :cert (((1 1)) ((0 1))))))
		(theorem F lzFewArith ((M N D class)) #"((pNat M /\ pNat N) /\ pNat D) /\ pAdd M D = N -> ~ paLT N M" (proof (by lia :cert ((0 1)))))
		(theorem F lzUnderNilOf ((a n m set) (bound d u set)) #"ll_drop a n lm_nil /\ ll_drop a m lm_nil -> E. d (pAdd m d = n /\ ll_drop lm_nil d lm_nil)"
			`(!! opsUse u (La1i ,nil) ,(map-ex '(d) `(Lsyl (!! ll_dropUnder d) (iand ,(fst 'anl) (mpbird (Lsyl ldrDropC (iand ,refl (iand ,refl anr))) ,(snd 'anl))))
				`(iand ,(fst 'anr) (mpbid (Lsyl ldrDropC (iand ,(at 2 1) (iand ,refl ,refl))) ,(snd 'anr))))))
		(theorem F lzTakesOnce ((a m n set) (bound d c u set)) #"ll_drop a m lm_nil /\ ll_drop a n lm_nil -> m = n"
			(uses '(d) `(Lsyl (!! lzUnderNilOf d u) (iand anr anl))
				(uses '(c) `(Lsyl (!! lzUnderNilOf c u) (iand ,(fst 'anl) ,(snd 'anl)))
					(let* ((nat (λ (l p) `(Lsyl (ltkNatAt ,l ,V ,nil) ,p))) (both `(iand ,(nat V (fst (up 2))) ,(nat V (snd (up 2))))))
						`(Lsyl lzEqual (iand ,both (Lsyl lzMissArith (iand (iand ,both (iand ,(nat nil (snd (at 2 1))) ,(nat nil (snd 'anr)))) (iand ,(fst (at 2 1)) ,(fst 'anr))))))))))
		(theorem F lzTakesOf ((A Q R class) (c set)) #"Q = R -> (ll_takes A Q c <-> ll_takes A R c)" (proof (by congr)))
		(theorem F lzCountAs ((E M N class)) #"E = mz /\ M = N -> ll_count E M = ll_count mz N" (proof (by congr)))
		(define miss (str "(" count " /\\ ll_drop a n lm_nil) /\\ ((e = mz /\\ ~ m = n) \\/ paLT n m) -> ~ lz_fits a q"))
		(theorem F lzMiss ((a q e m n set) (bound c t d d1 u set)) miss
			`(Lsyl inot (exp
				,(uses '(c) '(Lsyl (!! lzFitsE c) anr)
					(uses '(t) `(Lsyl (!! ll_takesCount t) (mpbid (Lsyl lzTakesOf ,(pth (up 2) 'anl 'anl 'anl 'anl)) anr))
						(split (snd (up 3))
							`(sylc absurd ,(snd 'anr) (Lsyl (!! lzTakesOnce d d1 u) (iand
								(mpbid (Lsyl ldrDropC (iand ,refl (iand ,refl (Lmpd ,(fst 'anr) ,(snd (at 2 1)))))) ,(fst (at 2 1)))
								,(pth (up 4) 'anl 'anr))))
							(uses '(d) `(Lsyl (!! ll_dropUnder d) (iand ,(pth (up 4) 'anl 'anr) ,(fst (at 2 1))))
								`(sylc absurd (Lsyl lzFewArith (iand
									(iand (iand ,(pth (up 5) 'anl 'anl 'anl 'anr 'anl) (Lsyl (ltkNatAt ,V ,V ,nil) ,(pth (up 5) 'anl 'anr))) (Lsyl (ltkNatAt ,V ,V ,nil) ,(snd 'anr)))
									,(fst 'anr))) ,(at 2 1)))))))))
		(theorem F lz_miss ((a q e m n set)) miss (named 'lzMiss))
		(theorem F lz_takesAll ((a q e m n set)) (str "(q = ll_count e m /\\ (e = mz /\\ m = n)) /\\ ll_drop a n lm_nil -> ll_takes a q a")
			`(mpbird (Lsyl lptTakesC (iand ,refl (iand (mEqTrd ,(fst 'anl) (Lsyl lzCountAs ,(snd 'anl))) ,refl))) (Lsyl ll_takesFixed anr)))

		# -- The bodies of the closures

		(define starts (λ (u z w k)
			(str "((ll_enters W b (ll_entry (lm_pair (ll_args c) h) " k ") i /\\ (lz_world U Y C L x " u " " z " /\\ (lz_env Y C x y (lm_pair (ll_args c) h) /\\ lz_cont Y C x " w " " k "))) -> "
				"lz_goes U I T P Y C L x " u " (lz_anys3 " w " " z " y) j (ll_run (ll_entry (lm_pair (ll_args c) h) " k ") i))")))
		(define starts-text (str "A. x A. y A. c A. h A. i A. u A. z A. w A. k " (starts "u" "z" "w" "k")))
		(def F local lzBodyRuns ((U I T P Y C L W class) (j b set) (dummy x y c h i u z w k set)) wff starts-text)
		(define bodies-text (λ (goes) (str "A. b A. q (pr (lz_ofBody b) q e. C -> E. j (skv_is P q (pr lz_types3 j) /\\ " goes "))")))
		(def F lz_bodies ((U I T P Y C L W class) (dummy b q j x y c h i u z w k set)) wff (bodies-text starts-text))
		(theorem F lzBodiesE ((U I T P Y C L W class) (bound b q j set)) (str "lz_bodies U I T P Y C L W -> " (bodies-text "lzBodyRuns U I T P Y C L W j b")) 'Lid)
		(theorem F lzStartsOf ((U I T P Y C L W class) (j b set) (bound x y c h i u z w k set)) (str "lzBodyRuns U I T P Y C L W j b -> " (starts "u" "z" "w" "k"))
			(all-of '(x y c h i u z w k) 'Lid))
		(theorem F lzStartsC ((U I T P Y C L W class) (j b x y c h i u z w k u1 z1 w1 k1 set))
			(str "(u1 = u /\\ z1 = z) /\\ (w1 = w /\\ k1 = k) -> (" (starts "u1" "z1" "w1" "k1") " <-> " (starts "u" "z" "w" "k") ")") (proof (by congr)))
		(theorem F lzStartsAt ((U I T P Y C L W class) (j b u z w k set) (bound x y c h i u1 z1 w1 k1 set)) (str "lzBodyRuns U I T P Y C L W j b -> " (starts "u" "z" "w" "k"))
			(wits `((u1 ,V) (z1 ,V) (w1 ,V) (k1 ,V))
				`(mpbid (Lsyl lzStartsC (iand (iand ,(at 4 1) ,(at 4 2)) (iand ,(at 4 3) ,(at 4 4)))) (Lsyl (!! lzStartsOf x y c h i u1 z1 w1 k1) ,(up 4)))))
		(define body-of-b (λ (b q) (str "(pr (lz_ofBody " b ") " q " e. C -> E. j (skv_is P " q " (pr lz_types3 j) /\\ lzBodyRuns U I T P Y C L W j " b "))")))
		(theorem F lzBodyC ((U I T P Y C L W class) (b q b1 q1 set) (bound j set)) (str "b1 = b /\\ q1 = q -> (" (body-of-b "b1" "q1") " <-> " (body-of-b "b" "q") ")") (proof (by congr)))
		(theorem F lzBodyAt ((U I T P Y C L W class) (b q set) (bound j b1 q1 set)) (str "lz_bodies U I T P Y C L W -> " (body-of-b "b" "q"))
			(wits `((b1 ,V) (q1 ,V)) `(mpbid ,(at-all 2 'lzBodyC 1 2) ,(all-of '(b1 q1) `(Lsyl (!! lzBodiesE b1 q1 j) ,(up 2))))))
		(define entered (λ (b q) (str "(pr (lz_ofBody " b ") " q " e. C -> E. i ll_enters W " b " (ll_entry mz mz) i)")))
		(theorem F lzEnteredC ((C W class) (b q b1 q1 set) (bound i set)) (str "b1 = b /\\ q1 = q -> (" (entered "b1" "q1") " <-> " (entered "b" "q") ")") (proof (by congr)))
		(theorem F lzEnteredE ((C W class) (bound b q t k set))
			(str "lz_entered C W -> A. b A. q (pr (lz_ofBody b) q e. C -> E. k ll_enters W b (ll_entry mz mz) k) /\\ "
				"A. b A. t A. q (pr (lz_ofBlock b t) q e. C -> pNat b /\\ E. k pr b (pr t k) e. W)") 'Lid)
		(theorem F lzEnteredAt ((C W class) (b q set) (bound i b1 q1 t set)) (str "lz_entered C W -> " (entered "b" "q"))
			(wits `((b1 ,V) (q1 ,V)) `(mpbid ,(at-all 2 'lzEnteredC 1 2) ,(all-of '(b1 q1) `(Lsyl anl (Lsyl (!! lzEnteredE b1 q1 t i) ,(up 2)))))))
		(theorem F lzEntersC ((W D E class) (b i set)) #"yb_types D = yb_types E -> (ll_enters W b D i <-> ll_enters W b E i)" (proof (by congr)))
		(theorem F lzEntersAs ((W class) (b c h k i set)) (str "ll_enters W b (ll_entry mz mz) i -> ll_enters W b " entry " i")
			`(mpbid (Lsyl lzEntersC (mEqTrd (La1i (lpoEntryTypes ,(num 0) ,(num 0))) (opsSym (La1i (lpoEntryTypes ,(tset '(2 (0 . c) . h)) ,V))))) Lid))

		# -- A closure in the store can be entered

		(define (in-text name rel) (str name " Y C H X P W -> E. a (lz_slot H X P a /\\ " rel " Y C H a W)"))
		(theorem F lzCallEnvIn ((Y C H X P W class) (bound a set)) (in-text "lz_envIn" "lz_env") 'Lid)
		(theorem F lzCallCodeIn ((C H X P B class) (bound a set)) #"lz_codeIn C H X P B -> E. a (lz_slot H X P a /\ lz_code C B a)" 'Lid)
		(theorem F lzCallCode ((C B Z class) (bound q set)) #"lz_code C B Z -> E. q (pr B q e. C /\ Z = yo_ofCode lz_sig q)" 'Lid)
		(theorem F lzCalleeOf ((U I T P Y C L B M F W Z E K A N class) (bound z y q j h x k c set)) (str callee-text " -> lz_callee U I T P Y C L B M F W Z E K A N") 'Lid)
		(theorem F lzCalledC ((Y C H V W class) (f set)) #"V = W -> (lz_rep Y C H f V <-> lz_rep Y C H f W)" (proof (by congr)))
		(define can-enter (str "((lz_bodies U I T P Y C L W /\\ lz_entered C W) /\\ lz_quiet T (ll_step Q O W)) /\\ ((" call " /\\ " clo ") /\\ lz_rep Y C H f v) -> "
				"lz_callee U I T P Y C L H u f w z k s a q"))
		(theorem F lzCanEnter ((U I T P Y C L H Q O W class) (s v a k q b r g f w z u set) (bound h y0 q0 z0 j0 i0 x0 k0 c0 u1 z1 w1 k1 set)) can-enter
			(let ((base (λ (d . path) (apply pth (cons (up d) path)))))
				(uses '(h) `(Lsyl anr (Lsyl (!! lz_closureAt h) (mpbid (Lsyl lzCalledC ,(base 0 'anr 'anl 'anr)) ,(base 0 'anr 'anr))))
					(uses '(y0) `(Lsyl (!! lzCallCodeIn y0) (Lsyl anr (Lsyl anl (Lsyl (!! lz_closureAt h) (mpbid (Lsyl lzCalledC ,(base 1 'anr 'anl 'anr)) ,(base 1 'anr 'anr))))))
						(uses '(q0) `(Lsyl (!! lzCallCode q0) ,(snd 'anr))
							(uses '(z0) `(Lsyl (!! lzCallEnvIn z0) ,(snd (at 3 1)))
								(uses '(j0) `(Lmpd ,(fst (at 4 3)) (Lsyl (!! lzBodyAt j0 u1 z1) ,(base 4 'anl 'anl 'anl)))
									(uses '(i0) `(Lmpd ,(fst (at 5 3)) (Lsyl (!! lzEnteredAt i0 u1 z1 w1) ,(base 5 'anl 'anl 'anr)))
										`(Lsyl (!! lzCalleeOf z0 y0 q0 j0 h x0 k0 c0) ,(ex '(z0 y0 q0 j0 h)
											`(iand (iand ,(at 6 4) (iand (iand ,(fst (at 6 2)) ,(snd (at 6 3))) ,(fst (at 6 5))))
												(!! iald x0 (!! iald k0 (!! iald c0 (exp
													(Lsyl (lz_goesOn ,V ,RUN)
														(iand
															(iand ,(base 7 'anl 'anr)
																(Lsyl lzCallStep (iand ,(base 7 'anr 'anl) (iand (iand ,(fst 'anr) ,(fst (at 7 1))) (Lsyl lzEntersAs ,(at 7 6))))))
															(Lmpd (iand (Lsyl lzEntersAs ,(at 7 6)) ,(snd 'anr)) (Lsyl (!! lzStartsAt x0 k0 c0 h i0 u1 z1 w1 k1) ,(snd (at 7 5)))))))))))))))))))))
		(theorem F lz_canEnter ((U I T P Y C L H Q O W class) (s v a k q b r g f w z u set)) can-enter (named 'lzCanEnter))
))
