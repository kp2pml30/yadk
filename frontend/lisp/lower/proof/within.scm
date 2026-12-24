# A body of the dialect and what the pass makes of it, up to an end or a new object
(define-library (frontend lisp lower proof within)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(only (frontend sx source tac) tset)
		(only (frontend sx text terms) eqs)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp push over) over-classes)
		(only (frontend lisp lower proof ops) at-all)
		(prefix (only (frontend lisp lower proof ops) F) frontend/lisp/lower/proof/ops:)
		(prefix (only (frontend lisp lower proof names) F) frontend/lisp/lower/proof/names:)
		(prefix (only (frontend lisp lower proof forms) F) frontend/lisp/lower/proof/forms:))
	(export F by-form step-of)
	(begin
		(define F (unit "frontend/lisp/lower/proof/within"))
		(import-unit F frontend/lisp/lower/proof/ops:F)
		(import-unit F frontend/lisp/lower/proof/names:F)
		(import-unit F frontend/lisp/lower/proof/forms:F)
		(define V 'xSetS)
		(define P3 (pS V V V))

		(def F lz_quiet ((T M class) (dummy s t g set)) wff #"A. s A. t A. g (pr s (pr mz t) e. M -> pr (pr s (pr g g)) (pr mz (pr t (pr g g))) e. T)")
		(def F lz_hasStep ((I T M class) (dummy s g h y set)) wff #"A. s A. g A. h (skr_reach I T (pr s (pr g g)) h -> s = mz \/ E. y pr s y e. M)")
		(def F lz_follows ((I T M class)) wff #"lz_quiet T M /\ lz_hasStep I T M")
		(def F local lzNext ((M S class) (dummy y set)) wff #"E. y pr S y e. M")
		(theorem F lzNextE ((M S class) (bound y set)) #"lzNext M S -> E. y pr S y e. M" 'Lid)
		(theorem F lzHasStepAt ((I T M class) (bound s g h set))
			#"lz_follows I T M -> skr_reach I T (pr s (pr g g)) h -> s = mz \/ lzNext M s" (all-of '(s g h) 'anr))
		(theorem F lzFollowsAt ((I T M class) (bound s t g set))
			#"lz_follows I T M /\ pr s (pr mz t) e. M -> pr (pr s (pr g g)) (pr mz (pr t (pr g g))) e. T" `(Lmpd anr ,(all-of '(s t g) '(Lsyl anl anl))))

		# -- The steps of the dialect
		(def F local lzSays ((E class) (dummy m n set)) wff #"E. m E. n (bytes_seq m n /\ E = lm_err m)")
		(def F local lzDoes ((Q O P S E T class)) wff
			(flat #"(ll_go Q O P S E T \/ ((ll_hands S /\ ~ ll_goes Q O P S) /\ (lzSays E /\ T = mz))) \/
				(ll_goes Q O P S \/ ll_hands S) /\ (E = lm_gaveUp /\ T = mz)"))
		(def F local lzStep ((Q O P S Y class) (dummy e t set)) wff #"E. e E. t (Y = pr e t /\ lzDoes Q O P S e t)")
		(theorem F lzStepE ((Q O P S Y class) (bound e t set)) #"lzStep Q O P S Y -> E. e E. t (Y = pr e t /\ lzDoes Q O P S e t)" 'Lid)
		(theorem F lzStepSame ((Q O P S Y T Z class)) #"S = T /\ Y = Z -> (lzStep Q O P S Y <-> lzStep Q O P T Z)" (proof (by congr)))
		(theorem F lzDoesC ((Q O P S E T F U class)) #"E = F /\ T = U -> (lzDoes Q O P S E T <-> lzDoes Q O P S F U)" (proof (by congr)))
		(theorem F lzStepAt ((Q O P class) (s y set)) #"iterEdge s y (ll_step Q O P) <-> lzStep Q O P s y"
			(with-dummies (d1 d2 d3 d4) `(!! relationAt a1 b1 (exp (Lsyl lzStepSame (iand ,(eqs 'anl) ,(eqs 'anr)))))))
		(theorem F lzStepIn ((Q O P class) (s e t set)) #"ll_go Q O P s e t -> pr s (pr e t) e. ll_step Q O P"
			(wits `((y1 ,(pS V V)) (e1 ,V) (t1 ,V))
				`(mpbid (Lsyl skrElL (Lsyl xEq2 ,(at 3 1))) (Lsyl (bi1i xEdge) (Lsyl (bi2i lzStepAt)
					,(ex '(e1 t1)
						`(iand (mEqTrd ,(at 3 1) (opsSym ,(cong2 (at 3 2) (at 3 3))))
							(mpbird ,(at-all 3 'lzDoesC 2 3) (orld (orld ,(up 3)))))))))))
		(theorem F lzNoHands ((s d k set)) #"s = ll_run d k /\ ll_hands s -> mz = u1" (proof (by decide)))
		(theorem F lzRunGoes ((Q O P class) (s d k y set)) #"s = ll_run d k /\ pr s y e. ll_step Q O P -> ll_goes Q O P s"
			(let ((never (λ (d p) `(sylc absurd (La1i ,(ne 0 1)) (Lsyl lzNoHands (iand ,(fst (up d)) ,p))))))
				(uses '(e1 t1) `(Lsyl (!! lzStepE e1 t1) (Lsyl (bi1i lzStepAt) (Lsyl (bi2i xEdge) anr)))
					(split (snd 'anr)
						(split 'anr
							(ex '(e1 t1) 'anr)
							(never 3 (fst (fst 'anr))))
						(split (fst 'anr) 'anr (never 3 'anr))))))

		# -- A run where the dialect takes the step that it has
		(theorem F lzReached ((Q wff) (I T S R A B class) (bound h set) (go #"Q /\ skr_reach I T B h -> skr_safe I T S R A B")) #"Q -> skr_safe I T S R A B"
			(with-dummies (d1) '(!! iald h (exp (Lmpd anr (Lsyl (!! eal h) go))))))
		(theorem F lzReachedRun ((Q wff) (I T P R H M G K B class) (bound h set) (go #"Q /\ skr_reach I T B h -> skr_run I T P R H M G K B"))
			#"Q -> skr_run I T P R H M G K B"
			`(exp (!! lzReached h (Lmpd ,(snd 'anl) (Lsyl go (iand ,(fst 'anl) anr))))))
		(theorem F lzSilentC ((M class) (s t g h set)) #"h = g -> (pr (pr s (pr g h)) (pr mz (pr t (pr g h))) e. M <-> pr (pr s (pr g g)) (pr mz (pr t (pr g g))) e. M)"
			(proof (by congr)))
		(theorem F lzSilent ((E M class) (bound s t g h set)) #"pr s (pr mz t) e. M -> pr (pr s (pr g g)) (pr mz (pr t (pr g g))) e. lz_callStep E M"
			`(!! opsUse h (La1i ,V) (mpbid (Lsyl lzSilentC anr) (!! lz_callSilent s t g h))))
		(theorem F pub lz_quietCalls ((E M class)) #"lz_quiet (lz_callStep E M) M" '(!! ax_gen s (!! ax_gen t (!! ax_gen g (!! lzSilent s t g h)))))
		(theorem F lzQuietC ((M class) (s e t set)) #"e = mz -> (pr s (pr e t) e. M <-> pr s (pr mz t) e. M)" (proof (by congr)))
		(theorem F lzRunOfC ((D J K class)) #"J = K -> ll_run D J = ll_run D K" (proof (by congr)))
		(theorem F lzMidC ((S T class) (g set)) #"S = T -> pr S (pr g g) = pr T (pr g g)" (proof (by congr)))
		# the step is there, but not taken yet
		(theorem F lzBySeen ((bound d g s e t h y set) (Q (wff d g)) (I T A O W P R H M G J K class) (hK #"xSet K")
				(has #"Q -> lz_follows I T (ll_step A O W)")
				(go #"(Q /\ s = ll_run d K) /\ ll_go A O W s e t -> skr_run I T P R H M G J (pr s (pr g g))"))
			#"Q -> skr_run I T P R H M G J (pr (ll_run d K) (pr g g))"
			`(!! opsUse k (La1i hK) (!! opsUse s (La1i ,(pS (num 0) V 'hK))
				(mpbid (Lsyl lzRunC (Lsyl lzMidC anr))
					(!! lzReachedRun h
						,(split `(Lmpd anr (Lsyl (!! lzHasStepAt s g h) (Lsyl has ,(up 3))))
							`(sylc absurd (La1i (xPairNe ,(num 0))) (mEqTrd (opsSym ,(at 4 2)) anr))
							(uses '(y) '(Lsyl (!! lzNextE y) anr)
								(uses '(e t) `(Lsyl lzRunGoes (iand (mEqTrd ,(at 5 2) (Lsyl lzRunOfC (opsSym ,(at 5 1)))) anr))
									`(Lsyl go (iand (iand ,(up 6) ,(at 6 2)) anr))))))))))
		(theorem F lzTakes ((bound s e t g set) (I T A O W P R H M G J class))
			(flat #"(lz_follows I T (ll_step A O W) /\ ll_go A O W s e t) /\ (e = mz /\ skr_run I T P R H M G J (pr t (pr g g))) ->
				skr_run I T P R H M G J (pr s (pr g g))")
			`(lzRunAhead ,P3 ,P3
				(Lsyl (!! lzFollowsAt s t g) (iand ,(fst 'anl) (mpbid (Lsyl lzQuietC ,(fst 'anr)) (Lsyl lzStepIn ,(snd 'anl)))))
				,(snd 'anr)))
		(theorem F lzByStep ((bound d g s e t h y set) (Q (wff d g)) (I T A O W P R H M G J K class) (hK #"xSet K")
				(has #"Q -> lz_follows I T (ll_step A O W)")
				(go #"(Q /\ s = ll_run d K) /\ ll_go A O W s e t -> e = mz /\ skr_run I T P R H M G J (pr t (pr g g))"))
			#"Q -> skr_run I T P R H M G J (pr (ll_run d K) (pr g g))"
			`(!! lzBySeen d g s e t h y hK has (Lsyl (!! lzTakes s e t g) (iand (iand (Lsyl has ,(up 2)) anr) go))))

		# -- Bodies
		(def F lz_runs ((U I T P R Y C L N S K J class) (dummy h m z e d g set)) wff
			(flat #"A. h A. m A. z A. e A. d A. g (lz_world U Y C L h m z /\ (lz_named Y C h d N e /\ (skv_is e u2 (pr yo_any z) /\ lz_typed S e N)) ->
				skr_run I T P R h m e J (pr (ll_run d K) (pr g g)))"))
		(define (runs-at h m z e d g)
			(str "lz_world U Y C L " h " " m " " z " /\\ (lz_named Y C " h " " d " N " e " /\\ (skv_is " e " u2 (pr yo_any " z ") /\\ lz_typed S " e " N)) -> "
				"skr_run I T P R " h " " m " " e " J (pr (ll_run " d " K) (pr " g " " g "))"))
		(theorem F lzRunsOf ((U I T P R Y C L N S K J class) (bound h m z e d g set)) (str "lz_runs U I T P R Y C L N S K J -> (" (runs-at "h" "m" "z" "e" "d" "g") ")")
			(all-of '(h m z e d g) 'Lid))
		(theorem F lzRunsC ((U I T P R Y C L N S K J H M Z E D G class) (h m z e d g set))
			(str "h = H /\\ (m = M /\\ (z = Z /\\ (e = E /\\ (d = D /\\ g = G)))) -> ((" (runs-at "h" "m" "z" "e" "d" "g") ") <-> (" (runs-at "H" "M" "Z" "E" "D" "G") "))")
			(proof (by congr)))
		(theorem F lzRunsAt ((U I T P R Y C L N S K J H M Z E D G class)
				(hH #"xSet H") (hM #"xSet M") (hZ #"xSet Z") (hE #"xSet E") (hD #"xSet D") (hG #"xSet G"))
			(str "lz_runs U I T P R Y C L N S K J -> (" (runs-at "H" "M" "Z" "E" "D" "G") ")")
			(wits '((h hH) (m hM) (z hZ) (e hE) (d hD) (g hG))
				`(mpbid ,(at-all 6 'lzRunsC 1 2 3 4 5 6) (Lsyl (!! lzRunsOf h m z e d g) ,(up 6)))))
		(theorem F lzWorldC ((Y C H Z V X class) (i v set)) #"i = V /\ v = X -> (lz_repIn Y C H Z i v <-> lz_repIn Y C H Z V X)" (proof (by congr)))
		(theorem F lzInSlotC ((L V X class) (i v set)) #"i = V /\ v = X -> (pr i v e. L <-> pr V X e. L)" (proof (by congr)))
		(def F local lzConstants ((Y C H L Z class) (dummy i v set)) wff #"A. i A. v (pr i v e. L -> lz_repIn Y C H Z i v)")
		(theorem F lzConstantsOf ((Y C H L Z class) (bound i v set)) #"lzConstants Y C H L Z -> pr i v e. L -> lz_repIn Y C H Z i v" (all-of '(i v) 'Lid))
		(def F local lzBuffers ((U H M Z class) (dummy u set)) wff #"E. u (pr M u e. U /\ lz_word H Z u)")
		(theorem F lzWorldE ((U Y C L H M Z class)) #"lz_world U Y C L H M Z -> (lz_storeOnce H /\ lz_storeOk H) /\ (lzBuffers U H M Z /\ lzConstants Y C H L Z)" 'Lid)
		(theorem F lzConstantAt ((U Y C L H M Z V X class) (hV #"xSet V") (hX #"xSet X")) #"lz_world U Y C L H M Z /\ pr V X e. L -> lz_repIn Y C H Z V X"
			(wits '((i hV) (v hX))
				`(mpbid ,(at-all 2 'lzWorldC 1 2) (Lmpd (mpbird ,(at-all 2 'lzInSlotC 1 2) ,(snd (up 2)))
					(Lsyl (!! lzConstantsOf i v) ,(snd (snd `(Lsyl lzWorldE ,(fst (up 2))))))))))

		# -- What the dialect's step is, for each form
		(define (step-of form to) (str "s = ll_run d (" form ") /\\ ll_go A O W s e t -> e = mz /\\ " to))
		(define F (fold (over-classes '(A O W)) F
			(list (list 'lz_constStep '(s e t d x v j) (step-of "yb_let x (ll_const v) j" "t = ll_run (yb_set d x (pr ll_value v)) j")))))

		# G -> lz_runs of a body, a set by SET, whose step STEP tells of. HAS: G -> lz_follows. GO is the run from the state t1 after it,
		# where 3 facts are behind G /\ (world /\ (names /\ (rt /\ types))), the last one what STEP says
		(define (by-form set has step go)
			`(!! iald h (!! iald m (!! iald z (!! iald e (!! iald d (!! iald g (exp
				(!! lzByStep d g s e1 t1 h1 y ,set (Lsyl ,has anl) ,(note `(Lsyl ,step (iand ,(snd 'anl) anr)) `(iand ,(fst 'anr) ,go)))))))))))

		# -- The program's side
		(define next `(ax_mp ldrAddSet skvSucSet))
		(define ANY (pS (num 2) (num 0)))
		(define VALUE (pS (num 3) (num 0)))
		(theorem F lzNotFree ((N class)) #"pNat N -> ~ u2 = lz_free N" (proof (by lia :cert (lt ()))))
		(theorem F lzNotNext ((N class)) #"pNat N -> ~ u2 = ms (lz_free N)" (proof (by lia :cert (lt ()))))
		(theorem F lzFreeOk ((N class)) #"pNat N -> ~ paLT (lz_free N) (lz_free N)" (proof (by lia)))
		(theorem F lzNextOk ((N class)) #"pNat N -> ~ paLT (ms (lz_free N)) (lz_free N)" (proof (by lia)))
		(theorem F pub lz_constRuns ((U I T A O W P R Y C L N S K J V X class)
				(hN #"xSet N") (hK #"xSet K") (hJ #"xSet J") (hV #"xSet V") (hX #"xSet X"))
			(flat #"(lz_follows I T (ll_step A O W) /\ (pNat N /\ (yb_bits u40 V /\ pr V X e. L))) /\ lz_runs U I T P R Y C L (ms N) (yb_set S N yo_any) K J ->
				lz_runs U I T P R Y C L N S (yb_let N (ll_const X) K) (yb_let (ms (lz_free N)) (yb_const u40 V) (yb_let (lz_free N) (yo_readSlot u2 (ms (lz_free N))) J))")
			(let* ((base (λ (d p) `(Lsyl ,p ,(up d))))
					(nat (λ (d) (base d (pth 'anl 'anl 'anr 'anl)))) (world (λ (d) (base d (pth 'anr 'anl)))) (named (λ (d) (base d (pth 'anr 'anr 'anl))))
					(value (pS VALUE 'hX)) (word (pS (pS (num 0) (num 64)) 'hV))
					(env1 `(ax_mp (iani ,V (iani ,next ,word)) skvSetSet)) (env2 `(ax_mp (iani ,env1 (iani ldrAddSet ,(pS ANY V))) skvSetSet))
					(read (pS (num 10) (num 6) (num 2) next))
					(is-rt (λ (d) `(Lsyl skv_there (iand (Lsyl lzNotNext ,(nat d)) ,(base d (pth 'anr 'anr 'anr 'anl))))))
					(kept `(Lsyl lz_keepsSet (iand (iand ,(nat 5) (Lsyl lzFreeOk ,(nat 5)))
						(Lsyl lz_keepsSet (iand (iand ,(nat 5) (Lsyl lzNextOk ,(nat 5))) (La1i lz_keepsAll))))))
					(here `(La1i (ax_mp (iani ldrAddSet ,(pS ANY V)) skv_here))))
				(by-form (pS (num 5) 'hN (pS (num 15) (num 0) 'hX) 'hK) (pth 'anl 'anl) `(lz_constStepAt ,V ,V ,V ,V hN hX hK)
							`(mpbird (Lsyl lzRunC (Lsyl lzMidC ,(snd 'anr)))
								(skr_sets
									(skr_let ,next ,(pS (num 0) (num 0) (num 64) 'hV) ,(pS (num 5) 'ldrAddSet read 'hJ)
										(iand (Lsyl (skv_opConst ,(num 64)) (iand anr ,(base 4 (pth 'anl 'anl 'anr 'anr 'anl)))) (La1i (xPairNe ,(pS (num 0) (num 64)))))
										,(uses '(a) `(Lsyl (lzConstantAt hV hX) (iand ,(world 4) ,(base 4 (pth 'anl 'anl 'anr 'anr 'anr))))
											`(skr_let ldrAddSet ,read hJ
												(iand
													(Lsyl (lz_opSlot ,(num 2) ,next hV)
														(iand (iand ,(at 5 4) (Lsyl ,(pth 'anl) (Lsyl lzWorldE ,(world 5))))
															(iand (iand ,(is-rt 5) (La1i (ax_mp (iani ,next ,word) skv_here))) ,(fst 'anr))))
													(La1i (xPairNe ,ANY)))
												(Lmpd
													(iand ,(world 5)
														(iand
															(Lsyl (lz_namedMore ,VALUE hX)
																(iand (iand (iand ,(named 5) ,(nat 5)) ,kept)
																	(Lsyl lz_nameAny (iand ,here (orld (iand ,refl ,(snd 'anr)))))))
															(iand
																(Lsyl skv_there (iand (Lsyl lzNotFree ,(nat 5)) ,(is-rt 5)))
																(Lsyl (lz_typedMore ,ANY ,V) (iand (iand ,(nat 5) ,kept) (iand ,(base 5 (pth 'anr 'anr 'anr 'anr)) ,here))))))
													(Lsyl (lzRunsAt ,V ,V ,V ,env2 (ax_mp (iani ,V (iani hN ,value)) skvSetSet) ,V) ,(base 5 (pth 'anl 'anr))))))))))))
		))
