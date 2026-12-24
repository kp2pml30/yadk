# How a block starts: the names that it is entered with, in the variables of its body
(define-library (frontend lisp lower proof fronts)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) BV64 ANY look enter)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp push over) over-classes)
		(prefix (only (frontend lisp lower proof fill) F) frontend/lisp/lower/proof/fill:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/fronts"))
		(import-unit F frontend/lisp/lower/proof/fill:F)
		(define V 'xSetS)
		(define TV (pS V V))
		(define anyV (pS ANY V))
		(define VALUE (pS (num 3) (num 0)))
		(define next '(ax_mp xSetS skvSucSet))
		(define (set-of env n v) `(ax_mp (iani ,env (iani ,n ,v)) skvSetSet))

		(def F lz_allAny ((S V class) (dummy x t set)) wff #"A. x A. t (pr x t e. S <-> paLT x V /\ t = yo_any)")
		(define (load-at n k) (str "(yb_let (lz_free V) (yb_const u40 " n ") (yb_let (lz_free " n ") (yo_readSlot u1 (lz_free V)) " k "))"))
		(def F lz_loadRow ((V E I T class) (dummy n k set)) wff
			(str "E. n ((T = pr n E /\\ n = V) \\/ E. k ((T = pr n " (load-at "n" "k") " /\\ paLT n V) /\\ pr (ms n) k e. I))"))
		(def F lz_loadRule ((V E class) (dummy i y set)) class #"relationClass i y (lz_loadRow V E i y)")
		(def F lz_loads ((V E I J class)) wff #"sx_ind (lz_loadRule V E) (pr I J)")

		# -- A continuation has 1 type and 1 value for each of its names from 1 on, by the rows that say what is in its slots
		(def F local lzSoleName ((D P class) (dummy t v set)) wff #"E. t E. v lzFirst D P t v")
		(theorem F lzSoleNameE ((D P class) (bound t v set)) #"lzSoleName D P -> E. t E. v lzFirst D P t v" 'Lid)
		(theorem F lzSoleNameI ((D P class) (bound t v set)) #"E. t E. v lzFirst D P t v -> lzSoleName D P" 'Lid)
		(theorem F lzSoleNameC ((D P Q class)) #"P = Q -> (lzSoleName D P <-> lzSoleName D Q)" (proof (by congr)))
		(theorem F lzFirstC ((D P T V S W class)) #"T = S /\ V = W -> (lzFirst D P T V <-> lzFirst D P S W)" (proof (by congr)))
		(theorem F lzSoleNameOf ((D P class) (t v set)) #"lzFirst D P t v -> lzSoleName D P"
			`(Lsyl (!! lzSoleNameI t1 v1) ,(put-as 't1 V (put-as 'v1 V `(mpbird (Lsyl lzFirstC (iand ,(at 2 1) ,(at 2 2))) ,(up 2))))))
		(theorem F lzFirstHas ((D P class) (t v set)) #"lzFirst D P t v -> pr P (pr t v) e. D"
			`(!! opsUse w1 (La1i ,TV) (mpbid (Lsyl lzValueAtC anr) (mpbird (Lsyl (!! lzFirstOf w1) anl) anr))))
		(define known #"paLT q P \/ (pNat q /\ lzSoleName D q)")
		(def F local lzNamesFrom ((D P class) (dummy q w set)) wff (str "A. q A. w (pr q w e. D -> " known ")"))
		(theorem F lzNamesFromI ((D P class) (bound q w set)) (str "A. q A. w (pr q w e. D -> " known ") -> lzNamesFrom D P") 'Lid)
		(theorem F lzNamesFromE ((D P class) (bound q w set)) (str "lzNamesFrom D P -> pr q w e. D -> " known) (all-of '(q w) 'Lid))
		(theorem F lzKnownC ((D P class) (p q set)) (str #"p = q -> ((paLT p P \/ (pNat p /\ lzSoleName D p)) <-> (" known "))") (proof (by congr)))
		(theorem F lzNamesFromAt ((D P class) (q w set)) (str #"lzNamesFrom D P /\ pr q w e. D -> " known)
			(wits `((q1 ,V) (w1 ,V))
				`(mpbid (Lsyl lzKnownC ,(at 2 1))
					(Lmpd (mpbird (Lsyl lzEntryC (iand ,(at 2 1) ,(at 2 2))) ,(snd (up 2))) (Lsyl (!! lzNamesFromE q1 w1) ,(fst (up 2)))))))
		(theorem F lzNamesHere ((D P class) (bound q w set)) #"lzNone D P -> lzNamesFrom D P"
			`(Lsyl (!! lzNamesFromI q w) (!! iald q (!! iald w (exp (casesd (exp (orld anr))
				(exp (Lsyl (!! lzNoneNot q1 w1 ,V ,V) (iand ,(fst 'anl) (iand ,(snd 'anl) anr))))))))))
		(theorem F lzNamesBefore ((D class) (p t v set) (bound q w set)) #"(pNat p /\ lzFirst D p t v) /\ lzNamesFrom D (ms p) -> lzNamesFrom D p"
			(let ((nat-p (λ (d) (fst (fst (up d))))))
				`(Lsyl (!! lzNamesFromI q w) (!! iald q (!! iald w (exp
					,(split '(Lmpd anr (Lsyl (!! lzNamesFromE q w) anlr))
						(note `(Lsyl lzUnderNat (iand ,(nat-p 2) anr))
							`(casesd
								(exp (orrd (iand ,(at 2 1) (mpbird (Lsyl lzSoleNameC anr) (Lsyl lzSoleNameOf ,(snd (fst (up 4))))))))
								(exp (orld (Lsyl lzLastOr (iand (iand ,(nat-p 4) ,(at 2 1)) (iand ,(at 3 1) anr)))))))
						'(orrd anr))))))))

		(def F local lzNamesGoal ((U class) (dummy x p d set)) wff #"A. x A. p A. d (U = lz_mNames x p d -> pNat p -> lzNamesFrom d p)")
		(theorem F lzNamesGoalI ((U class) (bound x p d set)) #"A. x A. p A. d (U = lz_mNames x p d -> pNat p -> lzNamesFrom d p) -> lzNamesGoal U" 'Lid)
		(theorem F lzNamesGoalE ((U class) (bound x p d set)) #"lzNamesGoal U -> U = lz_mNames x p d -> pNat p -> lzNamesFrom d p" (all-of '(x p d) 'Lid))
		(theorem F lzNamesGoalC ((U W class)) #"U = W -> (lzNamesGoal U <-> lzNamesGoal W)" (proof (by congr)))
		(theorem F lzNamesTermC ((X Y P Q D E class)) #"X = Y /\ (P = Q /\ D = E) -> lz_mNames X P D = lz_mNames Y Q E" (proof (by congr)))
		(theorem F lzNamesFromC ((D E P Q class)) #"D = E /\ P = Q -> (lzNamesFrom D P <-> lzNamesFrom E Q)" (proof (by congr)))
		(define (names-set p) `(xSetP ,(num 4) (xSetP (xSetP ,V ,p) ,V)))
		(theorem F lzNamesGoalOf ((P class) (x d set) (bound x1 p1 d1 t v set) (hP #"xSet P")) #"lz_mNames x P d e. {t | lzNamesGoal t} /\ pNat P -> lzNamesFrom d P"
			(wits `((x1 ,V) (p1 hP) (d1 ,V))
				`(mpbid (Lsyl lzNamesFromC (iand ,(at 3 3) ,(at 3 2)))
					(Lmpd (mpbird (Lsyl bNatCong ,(at 3 2)) ,(snd (up 3)))
						(Lmpd (opsSym (Lsyl lzNamesTermC (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))))
							(Lsyl (!! lzNamesGoalE x1 p1 d1) (Lsyl (!! sx_abE t v lzNamesGoalC) ,(fst (up 3)))))))))
		(theorem F lzRowCases ((Y C H I T class))
			#"lzRow Y C H I T -> (lz_valueRow Y C H I T \/ lz_envRow C H I T) \/ (lz_contRow C H I T \/ lz_partRow H I T)" 'Lid)
		(theorem F lzRowOfNames ((Y C H I class) (y x p d set)) #"lzRow Y C H I y /\ y = lz_mNames x p d -> lz_partRow H I (lz_mNames x p d)"
			(let ((no (λ (rule) `(Lsyl ,rule (iand anr ,(snd (up 2)))))))
				(split '(Lsyl lzRowCases anl)
					(split 'anr (no 'lzValueNoNames) (no 'lzEnvNoNames))
					(split 'anr (no 'lzContNoNames) `(mpbid (Lsyl lzPartC ,(snd (up 2))) anr)))))
		(theorem F lzNamesInduct ((Y C H U class) (bound i y z x p d t v q w x1 p1 d1 v1 a1 t1 z1 t2 v2 z2 set))
			#"sx_ind (lz_repRule Y C H) U -> U e. {t | lzNamesGoal t}"
			`(!! sx_indInd2 i y z (exp (Lsyl (bi2i (ax_mp mEqId (!! indBeta t lzNamesGoalC))) (Lsyl (!! lzNamesGoalI x p d) (!! iald x (!! iald p (!! iald d (exp (exp
				,(split `(Lsyl (!! lzNamesRow x1 p1 d1 v1 a1 t1 z1) (Lsyl lzRowOfNames (iand (Lsyl (bi1i lzRowAt) ,(snd (up 2))) ,(at 2 1))))
					'(Lsyl (!! lzNamesHere q w) anr)
					(uses '(v2 t2 z2) '(Lsyl (!! lzOneNameE v2 t2 z2) anr)
						`(Lsyl (!! lzNamesBefore q w) (iand (iand ,(at 4 2) ,(fst 'anr))
							(Lsyl (!! lzNamesGoalOf x1 p1 d1 t v ,next) (iand
								(Lsyl (!! lzFillMember z ,(names-set next)) (iand ,(fst (up 4)) ,(snd (fst (snd 'anr)))))
								(Lsyl pSuccNat ,(at 4 2))))))))))))))))))
		(theorem F lzRightC ((A B N class)) #"A = B -> (paLT N A <-> paLT N B)" (proof (by congr)))
		(theorem F lzUnderOneNat ((q set)) #"paLT q u1 -> pNat q" `(Lsyl lzUnderNat (iand (La1i ,(bkM-nat 0)) (mpbird (Lsyl lzRightC (La1i skxOne)) Lid))))
		(define cont-text #"(pNat b /\ lz_cont Y C H x (pr b d))")
		(theorem F lzNamesOfCont ((Y C H class) (x b d set) (bound i y z x3 p3 d3 t v q w x1 p1 d1 v1 a1 t1 z1 t2 v2 z2 set)) (str cont-text " -> lzNamesFrom d u1")
			`(Lsyl (!! lzNamesGoalOf x1 p1 d1 t v ,(num 1)) (iand
				(Lsyl (!! lzNamesInduct i y z x3 p3 d3 t v q w x1 p1 d1 v1 a1 t1 z1 t2 v2 z2) (Lsyl lz_knownAt (Lsyl anr lzBlockIs)))
				(La1i ,(bkM-nat 1)))))
		(theorem F lzNamesOfContAll ((Y C H class) (x b d set)) (str cont-text " -> lzNamesFrom d u1")
			'(!! lzNamesOfCont i y z x3 p3 d3 t v q w x1 p1 d1 v1 a1 t1 z1 t2 v2 z2))
		(theorem F lzNameOnce ((Y C H class) (x b d q set)) (str cont-text #" /\ (~ q = mz /\ lzHasName d q) -> pNat q /\ lzSoleName d q")
			(uses '(w1) `(Lsyl (!! lzHasNameE w1) ,(snd 'anr))
				(split `(Lsyl lzNamesFromAt (iand (Lsyl lzNamesOfContAll ,(fst (up 1))) anr))
					(note '(Lsyl lzUnderOneNat anr)
						`(sylc absurd (Lsyl ordZeroLeast anr) (Lsyl lzFirstSlot (iand (iand anr ,(fst (snd (up 3)))) anlr))))
					'anr)))

		# -- The names that the block of a continuation wants
		(def F local lzWanted ((D X class) (dummy t set)) wff #"E. t pr X t e. lz_wants D")
		(theorem F lzWantedE ((D class) (x set) (bound t s set)) #"lzWanted D x -> E. t E. s pr x (pr t s) e. ll_resume D mz" '(!! eximi t (bi1i (!! skvTypesAt s))))
		(theorem F lzWantedIn ((D class) (x set) (bound t s set)) #"E. t E. s pr x (pr t s) e. ll_resume D mz -> lzWanted D x" '(!! eximi t (bi2i (!! skvTypesAt s))))
		(theorem F lzTypedC1 ((D T S A B class) (x set)) #"T = A /\ S = B -> (pr x (pr T S) e. D <-> pr x (pr A B) e. D)" (proof (by congr)))
		(theorem F lzWantedI ((D T S class) (x set) (hT #"xSet T") (hS #"xSet S")) #"pr x (pr T S) e. ll_resume D mz -> lzWanted D x"
			`(Lsyl (!! lzWantedIn t1 s1) ,(put-as 't1 'hT (put-as 's1 'hS `(mpbird (Lsyl lzTypedC1 (iand ,(at 2 1) ,(at 2 2))) ,(up 2))))))
		(theorem F lzResumeAt ((D U W class) (x set) (hW #"xSet W")) #"pr x W e. ll_resume D U <-> (x = mz /\ W = pr ll_value U \/ ~ x = mz /\ pr x W e. D)" '(lzSetAt hW))
		(def F local lzBelow ((D V class) (dummy x t set)) wff #"A. x (paLT x V <-> E. t pr x t e. lz_wants D)")
		(theorem F lzBelowOf ((D V class) (bound x set)) #"lzBelow D V -> (paLT x V <-> lzWanted D x)" (all-of '(x) 'Lid))
		(define below-text (str #"(lzBelow d V /\ " cont-text ")"))
		(theorem F lzTakenRest ((Y C H V W class) (x b d set) (bound p t v s w set) (hW #"xSet W")) (str below-text " -> lzTaken (ll_resume d W) V")
			`(!! iald p (bitrd (Lsyl (!! lzBelowOf p) anl) (ibid
				(exp ,(uses '(t s) '(Lsyl (!! lzWantedE t s) anr)
					(split `(Lsyl (bi1i (lzResumeAt ,TV)) anr)
						`(Lsyl (lzHasNameI ,(pS VALUE 'hW)) (Lsyl (bi2i (lzResumeAt ,(pS VALUE 'hW))) (orld (iand ,(fst 'anr) ,refl))))
						`(Lsyl (lzHasNameI ,TV) (Lsyl (bi2i (lzResumeAt ,TV)) (orrd anr))))))
				(exp ,(uses '(w) '(Lsyl (!! lzHasNameE w) anr)
					(split `(Lsyl (bi1i (lzResumeAt ,V)) anr)
						`(Lsyl (lzWantedI ,VALUE ,(num 0)) (Lsyl (bi2i (lzResumeAt ,(pS VALUE (num 0)))) (orld (iand ,(fst 'anr) ,refl))))
						(uses '(t v) `(Lsyl (!! lzSoleNameE t v) ,(snd `(Lsyl lzNameOnce (iand ,(snd (up 3)) (iand ,(fst 'anr) (Lsyl (lzHasNameI ,V) ,(snd 'anr)))))))
							`(Lsyl (lzWantedI ,V ,V) (Lsyl (bi2i (lzResumeAt ,TV)) (orrd (iand ,(fst (at 2 1)) (Lsyl lzFirstHas anr)))))))))))))

		(def F local lzHeld ((Y C H X D P class) (dummy t v set)) wff #"E. t E. v (lzFirst D P t v /\ lz_typedIn Y C H X P t v)")
		(theorem F lzHeldE ((Y C H X D P class) (bound t v set)) #"lzHeld Y C H X D P -> E. t E. v (lzFirst D P t v /\ lz_typedIn Y C H X P t v)" 'Lid)
		(theorem F lzHeldI ((Y C H X D P class) (bound t v set)) #"E. t E. v (lzFirst D P t v /\ lz_typedIn Y C H X P t v) -> lzHeld Y C H X D P" 'Lid)
		(theorem F lzHeldC ((Y C H X D P Q class)) #"P = Q -> (lzHeld Y C H X D P <-> lzHeld Y C H X D Q)" (proof (by congr)))
		(def F local lzAllHeld ((Y C H X D V class) (dummy p set)) wff #"A. p ((pNat p /\ ~ p = mz) /\ paLT p V -> lzHeld Y C H X D p)")
		(theorem F lzSlotNoC ((p q set) (V class)) #"p = q -> ((pNat p /\ ~ p = mz) /\ paLT p V <-> (pNat q /\ ~ q = mz) /\ paLT q V)" (proof (by congr)))
		(theorem F lzAllHeldOf ((Y C H X D V class) (bound p set)) #"lzAllHeld Y C H X D V -> (pNat p /\ ~ p = mz) /\ paLT p V -> lzHeld Y C H X D p" (all-of '(p) 'Lid))
		(theorem F lzAllHeldAt ((Y C H X D V class) (n set)) #"lzAllHeld Y C H X D V /\ ((pNat n /\ ~ n = mz) /\ paLT n V) -> lzHeld Y C H X D n"
			(wits `((p1 ,V)) `(mpbid (Lsyl lzHeldC anr) (Lmpd (mpbird (Lsyl lzSlotNoC anr) ,(snd 'anl)) (Lsyl (!! lzAllHeldOf p1) ,(fst 'anl))))))
		(theorem F lzRestHeld ((Y C H V class) (x b d set) (bound p t v r s set)) (str below-text " -> lzAllHeld Y C H x d V")
			`(!! iald p (exp ,(uses '(r s) `(Lsyl (!! lzWantedE r s) (mpbid (Lsyl (!! lzBelowOf p) ,(fst 'anl)) ,(snd 'anr)))
				(split `(Lsyl (bi1i (lzResumeAt ,TV)) anr)
					`(sylc absurd ,(snd (fst (at 3 1))) ,(fst 'anr))
					`(Lsyl (!! lzHeldI t v) ,(map-ex '(t v)
						`(Lsyl (!! lzSoleNameE t v) ,(snd `(Lsyl lzNameOnce (iand ,(snd (up 3)) (iand ,(fst 'anr) (Lsyl (lzHasNameI ,TV) ,(snd 'anr)))))))
						`(iand anr (Lsyl lz_nameAt (iand (iand ,(snd (up 4)) ,(fst (at 4 1))) (Lsyl lzFirstHas anr)))))))))))

		# -- The environment while the slots are read
		(def F local lzTypeOk ((Y C H Z T V class)) wff #"T = ll_value /\ lz_rep Y C H Z V \/ (T = ll_env /\ lz_env Y C H Z V \/ T = ll_cont /\ lz_cont Y C H Z V)")
		(theorem F lzTypedSlot ((Y C H X P T V class) (bound z set)) #"lz_typedIn Y C H X P T V -> E. z (lz_slot H X P z /\ lzTypeOk Y C H z T V)" 'Lid)
		(define any-text #"skv_is G (lz_free P) (pr yo_any z) /\ lzTypeOk Y C H z T V")
		(def F local lzAnyAt ((Y C H G P T V class) (dummy z set)) wff (str "E. z (" any-text ")"))
		(theorem F lzAnyAtE ((Y C H G P T V class) (bound z set)) (str "lzAnyAt Y C H G P T V -> E. z (" any-text ")") 'Lid)
		(theorem F lzAnyHereC ((Y C H G P T V class) (y z set)) (str #"y = z -> (skv_is G (lz_free P) (pr yo_any y) /\ lzTypeOk Y C H y T V <-> " any-text ")") (proof (by congr)))
		(theorem F lzAnyAtIn ((Y C H G P T V class) (bound z set)) (str "E. z (" any-text ") -> lzAnyAt Y C H G P T V") 'Lid)
		(theorem F lzAnyAtI ((Y C H G P T V class) (z set)) (str any-text " -> lzAnyAt Y C H G P T V")
			`(Lsyl (!! lzAnyAtIn y1) ,(put-as 'y1 V '(mpbird (Lsyl lzAnyHereC anr) anl))))
		(def F local lzGot ((Y C H D G P class) (dummy t v set)) wff #"E. t E. v (lzFirst D P t v /\ lzAnyAt Y C H G P t v)")
		(theorem F lzGotE ((Y C H D G P class) (bound t v set)) #"lzGot Y C H D G P -> E. t E. v (lzFirst D P t v /\ lzAnyAt Y C H G P t v)" 'Lid)
		(theorem F lzGotIn ((Y C H D G P class) (bound t v set)) #"E. t E. v (lzFirst D P t v /\ lzAnyAt Y C H G P t v) -> lzGot Y C H D G P" 'Lid)
		(theorem F lzGotHereC ((Y C H D G P class) (t v s w set)) #"t = s /\ v = w -> (lzFirst D P t v /\ lzAnyAt Y C H G P t v <-> lzFirst D P s w /\ lzAnyAt Y C H G P s w)" (proof (by congr)))
		(theorem F lzGotI ((Y C H D G P class) (t v set)) #"lzFirst D P t v /\ lzAnyAt Y C H G P t v -> lzGot Y C H D G P"
			`(Lsyl (!! lzGotIn t1 v1) ,(put-as 't1 V (put-as 'v1 V `(mpbird (Lsyl lzGotHereC (iand ,(at 2 1) ,(at 2 2))) ,(up 2))))))
		(theorem F lzGotC ((Y C H D G P Q class)) #"P = Q -> (lzGot Y C H D G P <-> lzGot Y C H D G Q)" (proof (by congr)))
		(theorem F lzGotKept ((Y C H D G E N class) (p set)) #"(lz_keeps G E N /\ paLT p N) /\ lzGot Y C H D G p -> lzGot Y C H D E p"
			(uses '(t1 v1) '(Lsyl (!! lzGotE t1 v1) anr)
				(uses '(z1) `(Lsyl (!! lzAnyAtE z1) ,(snd 'anr))
					`(Lsyl lzGotI (iand ,(fst (at 2 1)) (Lsyl lzAnyAtI (iand (Lsyl (lzKeepsAt ,V ,anyV) (iand ,(fst (up 2)) ,(fst 'anr))) ,(snd 'anr))))))))
		(define got-text #"A. p ((pNat p /\ ~ p = mz) /\ paLT p N -> lzGot Y C H D G p)")
		(define first-text #"(skv_is G u1 (pr yo_any X) /\ (skv_is G u2 (pr yo_any Z) /\ skv_is G (lz_free mz) (pr yo_any E)))")
		# X is the object of the continuation, E what comes back
		(def F local lzLoaded ((Y C H X Z E D G N class) (dummy p set)) wff (str first-text #" /\ " got-text))
		(theorem F lzLoadedE ((Y C H X Z E D G N class) (bound p set)) (str "lzLoaded Y C H X Z E D G N -> " first-text #" /\ " got-text) 'Lid)
		(theorem F lzLoadedI ((Y C H X Z E D G N class) (bound p set)) (str first-text #" /\ " got-text " -> lzLoaded Y C H X Z E D G N") 'Lid)
		(theorem F lzLoadedOf ((Y C H X Z E D G N class) (bound p set)) #"lzLoaded Y C H X Z E D G N -> (pNat p /\ ~ p = mz) /\ paLT p N -> lzGot Y C H D G p"
			(all-of '(p) '(Lsyl anr (!! lzLoadedE p))))
		(theorem F lzLoadedFirst ((Y C H X Z E D G N class)) (str "lzLoaded Y C H X Z E D G N -> " first-text) '(Lsyl anl (!! lzLoadedE p1)))
		(theorem F lzOneNotFree ((N class)) #"pNat N -> ~ u1 = lz_free N" (proof (by lia :cert (lt ()))))
		(theorem F lzPosUnder ((N class)) #"pNat N /\ ~ N = mz -> paLT mz N"
			`(casesd (exp anr) (exp (sylc absurd ,(snd 'anl) (Lsyl lzEqual (iand (iand ,(fst 'anl) (La1i ,(bkM-nat 0))) (iand (Lsyl ordZeroLeast ,(fst 'anl)) anr)))))))
		(theorem F lzFreeOver ((N V class)) #"(pNat N /\ pNat V) /\ paLT N V -> ~ paLT (lz_free V) (lz_free N)" (proof (by lia :cert ((0 1)))))
		(theorem F lzLoadedMore ((Y C H X Z E D G V class) (n a t v w set) (bound p set) (hE #"xSet E"))
			(flat #"((((pNat n /\ ~ n = mz) /\ (pNat V /\ paLT n V)) /\ lzLoaded Y C H X Z E D G n) /\ (lzFirst D n t v /\ lzTypeOk Y C H a t v)) ->
				lzLoaded Y C H X Z E D (yb_set (yb_set G (lz_free V) (pr (yb_bv u40) w)) (lz_free n) (pr yo_any a)) (ms n)")
			(let* ((nat-n (λ (d) (pth (up d) 'anl 'anl 'anl 'anl))) (nat-v (λ (d) (pth (up d) 'anl 'anl 'anr 'anl)))
					(first (λ path (apply pth (cons '(Lsyl lzLoadedFirst anlr) path))))
					(kept (λ (d) `(Lsyl lz_keepsSet (iand (iand ,(nat-n d) (Lsyl lzFreeOk ,(nat-n d)))
						(Lsyl lz_keepsSet (iand (iand ,(nat-n d) (Lsyl lzFreeOver (iand (iand ,(nat-n d) ,(nat-v d)) ,(pth (up d) 'anl 'anl 'anr 'anr)))) (La1i lz_keepsAll)))))))
					(past (λ (rule p) `(Lsyl skv_there (iand (Lsyl ,rule ,(nat-n 0)) (Lsyl skv_there (iand (Lsyl ,rule ,(nat-v 0)) ,p)))))))
				`(Lsyl (!! lzLoadedI p) (iand
					(iand ,(past 'lzOneNotFree (first 'anl)) (iand ,(past 'lzNotFree (first 'anr 'anl))
						(Lsyl (lzKeepsAt ,(num 0) ,(pS ANY 'hE)) (iand (iand ,(kept 0) (Lsyl lzPosUnder ,(pth 'anl 'anl 'anl))) ,(first 'anr 'anr)))))
					(!! iald p (exp (casesd
						(exp (mpbird (Lsyl lzGotC anr) (Lsyl lzGotI (iand ,(fst (snd (up 2)))
							(Lsyl lzAnyAtI (iand (La1i (ax_mp (iani ldrAddSet ,anyV) skv_here)) ,(snd (snd (up 2)))))))))
						(exp ,(note `(Lsyl lzLastOr (iand (iand ,(nat-n 2) ,(fst (fst (at 2 1)))) (iand ,(snd (at 2 1)) anr)))
							`(Lsyl lzGotKept (iand (iand ,(kept 3) anr)
								(Lmpd (iand ,(fst (at 3 1)) anr) (Lsyl (!! lzLoadedOf p) ,(snd (fst (up 3))))))))))))))))

		# -- The induction over the reads
		(define run-args "I T P R H M B Y C X Z E D")
		(define for-all #"A. g (lzLoaded Y C H X Z E D g J -> skr_run I T P R H M g L B)")
		(def F local lzLoadsAt ((I T P R H M B Y C X Z E D J L class) (dummy g set)) wff for-all)
		(theorem F lzLoadsAtI ((I T P R H M B Y C X Z E D J L class) (bound g set)) (str for-all " -> lzLoadsAt " run-args " J L") 'Lid)
		(theorem F lzLoadsAtE ((I T P R H M B Y C X Z E D J L class) (bound g set))
			(str "lzLoadsAt " run-args " J L -> lzLoaded Y C H X Z E D g J -> skr_run I T P R H M g L B") (all-of '(g) 'Lid))
		(theorem F lzLoadsAtC ((I T P R H M B Y C X Z E D J L J2 L2 class)) (str #"J = J2 /\ L = L2 -> (lzLoadsAt " run-args " J L <-> lzLoadsAt " run-args " J2 L2)") (proof (by congr)))
		(theorem F lzLoadedC ((Y C H X Z E D G G2 N N2 class)) #"G = G2 /\ N = N2 -> (lzLoaded Y C H X Z E D G N <-> lzLoaded Y C H X Z E D G2 N2)" (proof (by congr)))
		(theorem F lzRunEnvC ((I T P R H M G G2 L B class)) #"G = G2 -> (skr_run I T P R H M G L B <-> skr_run I T P R H M G2 L B)" (proof (by congr)))
		(theorem F lzLoadsUse ((I T P R H M B Y C X Z E D J L W class) (hW #"xSet W"))
			(str "lzLoadsAt " run-args #" J L /\ lzLoaded Y C H X Z E D W J -> skr_run I T P R H M W L B")
			(wits '((g1 hW)) `(mpbid (Lsyl lzRunEnvC anr)
				(Lmpd (mpbird (Lsyl lzLoadedC (iand anr ,refl)) ,(snd 'anl)) (Lsyl (!! lzLoadsAtE g1) ,(fst 'anl))))))
		(theorem F lzLoadsEnd ((Q wff) (I T P R H M B Y C X Z E D V F2 class) (n set) (bound g set)
				(go #"Q /\ lzLoaded Y C H X Z E D g V -> skr_run I T P R H M g F2 B"))
			(str #"Q /\ n = V -> lzLoadsAt " run-args " n F2")
			`(Lsyl (!! lzLoadsAtI g) (!! iald g (exp (Lsyl go (iand ,(fst 'anl) (mpbid (Lsyl lzLoadedC (iand ,refl ,(snd 'anl))) anr)))))))
		(theorem F lzLoadsNext ((Q wff) (U L I T P R H M B Y C X Z E D V class) (n k set) (bound g t v a p set) (hE #"xSet E")
				(is #"Q -> (lz_world U Y C L H M Z /\ (pNat V /\ paLT V word_mod64)) /\ lzAllHeld Y C H X D V"))
			(str #"Q /\ ((~ n = mz /\ paLT n V) /\ lzLoadsAt " run-args " (ms n) k) -> lzLoadsAt " run-args " n " (load-at "n" "k"))
			(let* ((st (λ (d . path) (apply pth `((Lsyl is (Lsyl anl ,(up d))) ,@path)))) (nat-v (λ (d) (st d 'anl 'anr 'anl)))
					(under (λ (d) (pth (up d) 'anr 'anl 'anr)))
					(nat-n (λ (d) `(Lsyl lzUnderNat (iand ,(nat-v d) (Lsyl lzUnderNext ,(under d))))))
					(not-0 (λ (d) (pth (up d) 'anr 'anl 'anl)))
					(word (pS BV64 V)) (env1 (set-of V 'ldrAddSet word)) (env2 (set-of env1 'ldrAddSet anyV))
					(read (pS (num 10) (num 6) (num 1) 'ldrAddSet)))
				`(Lsyl (!! lzLoadsAtI g) (!! iald g (exp
					,(uses '(t v) `(Lsyl (!! lzHeldE t v) (Lsyl lzAllHeldAt (iand ,(st 1 'anr) (iand (iand ,(nat-n 1) ,(not-0 1)) ,(under 1)))))
						(uses '(a) `(Lsyl (!! lzTypedSlot a) ,(snd 'anr))
							`(skr_sets
								(skr_let ldrAddSet ,(pS (num 0) (num 0) (num 64) V) ,(pS (num 5) 'ldrAddSet read V)
									(iand (Lsyl (skv_opConst ,(num 64)) (iand anr
										(Lsyl lzBitsUnder (iand (iand ,(nat-n 4) ,(nat-v 4)) (iand ,(under 4) ,(st 4 'anl 'anr 'anr)))))) (La1i (xPairNe ,BV64)))
									(skr_let ldrAddSet ,read ,V
										(iand
											(Lsyl (lz_opSlot ,(num 1) ldrAddSet ,V)
												(iand (iand anr (Lsyl anl (Lsyl lzWorldE ,(st 4 'anl 'anl))))
													(iand
														(iand (Lsyl skv_there (iand (Lsyl lzOneNotFree ,(nat-v 4)) (Lsyl anl (Lsyl lzLoadedFirst ,(at 4 1)))))
															(La1i (ax_mp (iani ldrAddSet ,word) skv_here)))
														,(fst (at 4 3)))))
											(La1i (xPairNe ,ANY)))
										(Lsyl (lzLoadsUse ,env2) (iand ,(pth (up 4) 'anr 'anr)
											(Lsyl (!! lzLoadedMore p hE)
												(iand (iand (iand (iand ,(nat-n 4) ,(not-0 4)) (iand ,(nat-v 4) ,(under 4))) ,(at 4 1))
													(iand ,(fst (at 4 2)) ,(snd (at 4 3)))))))))))))))))
		(theorem F lzLoadRowC ((V E class) (i j y x set)) #"i = j /\ y = x -> (lz_loadRow V E i y <-> lz_loadRow V E j x)" (proof (by congr)))
		(define (eqs p) (list 'Lsyl '(bi2i mSetEq) p))
		(theorem F lzLoadEdge ((V E class) (i y set)) #"iterEdge i y (lz_loadRule V E) <-> lz_loadRow V E i y"
			`(!! relationAt i1 y1 @ exp @ Lsyl lzLoadRowC (iand ,(eqs 'anl) ,(eqs 'anr))))
		(define step-text (str "E. k ((T = pr N " (load-at "N" "k") #" /\ paLT N V) /\ pr (ms N) k e. I)"))
		(def F local lzLoadStep ((V I T N class) (dummy k set)) wff step-text)
		(theorem F lzLoadStepE ((V I T N class) (bound k set)) (str "lzLoadStep V I T N -> " step-text) 'Lid)
		(theorem F lzLoadRowE ((V E I T class) (bound n set)) #"lz_loadRow V E I T -> E. n ((T = pr n E /\ n = V) \/ lzLoadStep V I T n)" 'Lid)
		(define goal-text (str "A. n A. l (W = pr n l -> Q -> ~ n = mz -> lzLoadsAt " run-args " n l)"))
		(def F local lzLoadGoal ((Q wff) (I T P R H M B Y C X Z E D W class) (dummy n l set)) wff goal-text)
		(theorem F lzLoadGoalI ((Q wff) (I T P R H M B Y C X Z E D W class) (bound n l set)) (str goal-text " -> lzLoadGoal Q " run-args " W") 'Lid)
		(theorem F lzLoadGoalE ((Q wff) (I T P R H M B Y C X Z E D W class) (bound n l set))
			(str "lzLoadGoal Q " run-args " W -> W = pr n l -> Q -> ~ n = mz -> lzLoadsAt " run-args " n l") (all-of '(n l) 'Lid))
		(theorem F lzLoadGoalC ((Q wff) (I T P R H M B Y C X Z E D W W2 class)) (str "W = W2 -> (lzLoadGoal Q " run-args " W <-> lzLoadGoal Q " run-args " W2)") (proof (by congr)))
		(define goals (str "{t | lzLoadGoal Q " run-args " t}"))
		(theorem F lzSameZero ((A B class)) #"A = B -> (~ A = mz <-> ~ B = mz)" (proof (by congr)))
		(theorem F lzLoadGoalOf ((Q wff) (I T P R H M B Y C X Z E D J L class) (bound n l t v set) (hJ #"xSet J") (hL #"xSet L"))
			(str "pr J L e. " goals #" /\ (Q /\ ~ J = mz) -> lzLoadsAt " run-args " J L")
			(wits '((n hJ) (l hL))
				`(mpbid (Lsyl lzLoadsAtC (iand ,(at 2 1) ,(at 2 2)))
					(Lmpd (mpbird (Lsyl lzSameZero ,(at 2 1)) ,(snd (snd (up 2)))) (Lmpd ,(fst (snd (up 2))) (Lmpd (opsSym ,(cong2 (at 2 1) (at 2 2)))
						(Lsyl (!! lzLoadGoalE n l) (Lsyl (!! sx_abE t v lzLoadGoalC) ,(fst (up 2))))))))))
		(define load-set (pS (num 5) 'ldrAddSet (pS (num 0) (num 0) (num 64) V) (pS (num 5) 'ldrAddSet (pS (num 10) (num 6) (num 1) 'ldrAddSet) V)))
		(theorem F lzLoadInduct ((Q wff) (U L I T P R H M B Y C X Z E D V F2 W class) (bound g n l k i y z t v a p n1 set)
				(hE #"xSet E") (hF #"xSet F2") (is #"Q -> (lz_world U Y C L H M Z /\ (pNat V /\ paLT V word_mod64)) /\ lzAllHeld Y C H X D V")
				(go #"Q /\ lzLoaded Y C H X Z E D g V -> skr_run I T P R H M g F2 B"))
			(str "sx_ind (lz_loadRule V F2) W -> W e. " goals)
			(let ((at-goal (λ (d set eq p) `(mpbid (Lsyl lzLoadsAtC (xInjD ,V ,set ,V ,V (mEqTrd (opsSym ,eq) ,(at d 1)))) ,p))))
				`(!! sx_indInd2 i y z (exp (Lsyl (bi2i (ax_mp mEqId (!! indBeta t lzLoadGoalC))) (Lsyl (!! lzLoadGoalI n l) (!! iald n (!! iald l (exp (exp (exp
					,(uses '(n1) `(Lsyl (!! lzLoadRowE n1) (Lsyl (bi1i lzLoadEdge) ,(snd (up 3))))
						(split 'anr
							(at-goal 5 'hF (fst 'anr) `(Lsyl (!! lzLoadsEnd g go) (iand ,(at 5 2) ,(snd 'anr))))
							(uses '(k) '(Lsyl (!! lzLoadStepE k) anr)
								(let ((not-0 `(mpbird (Lsyl lzSameZero ,(fst `(xInjD ,V ,load-set ,V ,V (mEqTrd (opsSym ,(fst (fst 'anr))) ,(at 6 1))))) ,(at 6 3))))
									(at-goal 6 load-set (fst (fst 'anr))
										`(Lsyl (!! lzLoadsNext g t v a p hE is) (iand ,(at 6 2) (iand (iand ,not-0 ,(snd (fst 'anr)))
											(Lsyl (!! lzLoadGoalOf n l t v ,next ,V) (iand
												(Lsyl (!! lzFillMember z ,(pS next V)) (iand ,(fst (up 6)) ,(snd 'anr)))
												(iand ,(at 6 2) (Lsyl pPeano1 (Lsyl lzUnderNat (iand ,(pth `(Lsyl is ,(at 6 2)) 'anl 'anr 'anl) (Lsyl lzUnderNext ,(snd (fst 'anr))))))))))))))))))))))))))))
		(theorem F lzLoadsRun ((Q wff) (U L I T P R H M B Y C X Z E D V F2 J G class) (bound g n l k i y z t v a p n1 set)
				(hE #"xSet E") (hF #"xSet F2") (hJ #"xSet J") (hG #"xSet G")
				(is #"Q -> (lz_world U Y C L H M Z /\ (pNat V /\ paLT V word_mod64)) /\ lzAllHeld Y C H X D V")
				(go #"Q /\ lzLoaded Y C H X Z E D g V -> skr_run I T P R H M g F2 B") (st#"Q -> lz_loads V F2 u1 J /\ lzLoaded Y C H X Z E D G u1"))
			#"Q -> skr_run I T P R H M G J B"
			`(Lsyl (lzLoadsUse hG) (iand
				(Lsyl (!! lzLoadGoalOf n l t v ,(num 1) hJ) (iand
					(Lsyl (!! lzLoadInduct g n l k i y z t v a p n1 hE hF is go) (Lsyl anl st)) (iand Lid (La1i ,(ne 1 0)))))
				(Lsyl anr st))))

		# -- The types: all names are in objects
		(def F local lzAnyName ((G P class) (dummy z set)) wff #"E. z skv_is G (lz_free P) (pr yo_any z)")
		(theorem F lzAnyNameE ((G P class) (bound z set)) #"lzAnyName G P -> E. z skv_is G (lz_free P) (pr yo_any z)" 'Lid)
		(theorem F lzAnyNameIn ((G P class) (bound z set)) #"E. z skv_is G (lz_free P) (pr yo_any z) -> lzAnyName G P" 'Lid)
		(theorem F lzAnyOneC ((G P class) (y z set)) #"y = z -> (skv_is G P (pr yo_any y) <-> skv_is G P (pr yo_any z))" (proof (by congr)))
		(theorem F lzAnyNameI ((G P class) (z set)) #"skv_is G (lz_free P) (pr yo_any z) -> lzAnyName G P"
			`(Lsyl (!! lzAnyNameIn y1) ,(put-as 'y1 V '(mpbird (Lsyl lzAnyOneC anr) anl))))
		(theorem F lzAnyNameC ((G P Q class)) #"P = Q -> (lzAnyName G P <-> lzAnyName G Q)" (proof (by congr)))
		(theorem F lzAllAnyOf ((S V class) (bound x t set)) #"lz_allAny S V -> (pr x t e. S <-> paLT x V /\ t = yo_any)" (all-of '(x t) 'Lid))
		(theorem F lzAnyIs ((S V class) (bound x t set)) #"lz_allAny S V /\ paLT x V -> skv_is S x yo_any"
			`(iand (La1i (iani ,V ,ANY)) (!! iald t (bitrd (Lsyl (!! lzAllAnyOf x t) anl) (ibid (exp ,(snd 'anr)) (exp (iand ,(snd 'anl) anr)))))))
		(def F local lzAnyNames ((G V class) (dummy p set)) wff #"A. p (paLT p V -> lzAnyName G p)")
		(theorem F lzAnyNamesOf ((G V class) (bound p set)) #"lzAnyNames G V -> paLT p V -> lzAnyName G p" (all-of '(p) 'Lid))
		(theorem F lzTypedAll ((S G V class) (bound x t z set)) #"lz_allAny S V /\ lzAnyNames G V -> lz_typed S G V"
			`(Lsyl (!! lzTypedI x t) (iand
				(!! iald x (exp ,(uses '(z) `(Lsyl (!! lzAnyNameE z) (Lmpd anr (Lsyl (!! lzAnyNamesOf x) ,(snd 'anl))))
					`(Lsyl (lzHasTypeI ,ANY ,V) (iand (Lsyl (!! lzAnyIs x t) (iand ,(fst (up 2)) ,(at 2 1))) anr)))))
				(!! iald x (!! iald t (exp (Lsyl anl (mpbid (Lsyl (!! lzAllAnyOf x t) ,(fst 'anl)) anr))))))))

		# -- The names behind a continuation
		(theorem F lzSingleRest ((Y C H class) (x b d w set) (bound p u t v s set)) (str cont-text " -> lz_single (ll_resume d w)")
			`(Lsyl (!! lzSingleI p u t v) (!! iald p (!! iald u (exp ,(split `(Lsyl (bi1i (lzResumeAt ,V)) anr)
				(put-as 't VALUE (put-as 'v V
					`(Lsyl (!! lzOneI s) (!! iald s (bitrd (Lsyl lzSetHere ,(fst (at 3 1))) (Lsyl lzEqRight (opsSym ,(cong2 (at 3 2) (at 3 3)))))))))
				(map-ex '(t v) `(Lsyl (!! lzSoleNameE t v) ,(snd `(Lsyl lzNameOnce (iand ,(up 2) (iand ,(fst 'anr) (Lsyl (lzHasNameI ,V) ,(snd 'anr)))))))
					`(Lsyl (!! lzOneI s) (!! iald s (bitrd (Lsyl lzSetThere ,(fst (at 2 1))) (Lsyl (!! lzFirstOf s) anr)))))))))))
		(define after-text (str "(" below-text #" /\ lz_rep Y C H y w) /\ lzLoaded Y C H x Z y d g V"))
		(define taken-here '(Lsyl (!! lzTakenRest q1 t4 v4 s4 w4 xSetS) (Lsyl anl anl)))
		(theorem F lzEachRest ((Y C H Z V class) (x b d w y g set) (bound p t v s t1 v1 z w1 q1 t4 v4 s4 w4 set)) (str after-text " -> lzEach Y C H (ll_resume d w) g")
			`(!! iald p (!! iald t (!! iald v (exp ,(split `(Lsyl (bi1i (lzResumeAt ,TV)) anr)
				`(mpbird (Lsyl lzNameIsC (iand ,(fst 'anr) (xInjD ,V ,V ,VALUE ,V ,(snd 'anr))))
					(Lsyl lz_nameAny (iand ,(pth `(Lsyl lzLoadedFirst ,(snd (up 2))) 'anr 'anr) (orld (iand ,refl ,(snd (fst (up 2))))))))
				(uses '(t1 v1)
					`(Lsyl (!! lzGotE t1 v1) (Lmpd
						(iand (iand ,(fst `(Lsyl lzNameOnce (iand ,(snd (fst (fst (up 2)))) (iand ,(fst 'anr) (Lsyl (lzHasNameI ,TV) ,(snd 'anr)))))) ,(fst 'anr))
							(mpbird (Lsyl lzTakenAt (Lsyl ,taken-here ,(up 2))) (Lsyl (lzHasNameI ,TV) ,(at 2 1))))
						(Lsyl (!! lzLoadedOf p) ,(snd (up 2)))))
					(uses '(z) `(Lsyl (!! lzAnyAtE z) ,(snd 'anr))
						`(mpbird (Lsyl lzNameIsC (iand ,refl (xInjD ,V ,V ,V ,V (Lsyl (!! lzFirstIs w1 ,TV) (iand ,(fst (at 2 1)) ,(snd (at 3 1)))))))
							(Lsyl lz_nameAny anr))))))))))
		(theorem F lzNamedRest ((Y C H Z V class) (x b d w y g set) (bound p t v s t1 v1 z w1 q1 t4 v4 s4 w4 u set)) (str after-text " -> lz_named Y C H (ll_resume d w) V g")
			`(Lsyl lzNamedI (iand (Lsyl (!! lzSingleRest p u t v s) (Lsyl anr (Lsyl anl anl))) (iand ,taken-here (!! lzEachRest p t v s t1 v1 z w1 q1 t4 v4 s4 w4)))))
		(theorem F lzAnyRest ((Y C H X Z D G V class) (y set) (bound p t v z set)) #"pNat V /\ lzLoaded Y C H X Z y D G V -> lzAnyNames G V"
			`(!! iald p (exp (casesd
				(exp (mpbird (Lsyl lzAnyNameC anr) (Lsyl lzAnyNameI ,(pth `(Lsyl lzLoadedFirst ,(snd (up 2))) 'anr 'anr))))
				(exp ,(uses '(t v) `(Lsyl (!! lzGotE t v) (Lmpd
						(iand (iand (Lsyl lzUnderNat (iand ,(fst (up 2)) (Lsyl lzUnderNext ,(at 2 1)))) anr) ,(at 2 1)) (Lsyl (!! lzLoadedOf p) ,(snd (up 2)))))
					(uses '(z) `(Lsyl (!! lzAnyAtE z) ,(snd 'anr)) `(Lsyl lzAnyNameI ,(fst 'anr)))))))))

		# -- The parameters
		(define vals3 (map (λ (_) (cons ANY `(La1i ,V))) '(1 2 3)))
		(define anys3 `(skxFromSet (skxConsSet ,anyV (skxConsSet ,anyV (skxConsSet ,anyV ,(num 0))))))
		(theorem F lzFreeZero () #"pAdd mz (Tb1 u1) = Tb1 u1" (proof (by lia)))
		(theorem F lzFreeOne () #"pAdd (ms mz) (Tb1 u1) = u4" (proof (by lia)))
		(theorem F lzIsAtC ((G N M V class)) #"N = M -> (skv_is G N V <-> skv_is G M V)" (proof (by congr)))
		(theorem F lzAnysAt ((A B C set)) #"T. -> skv_is (lz_anys3 A B C) u1 (pr yo_any A) /\ (skv_is (lz_anys3 A B C) u2 (pr yo_any B) /\ skv_is (lz_anys3 A B C) (Tb1 u1) (pr yo_any C))"
			(let ((env (enter vals3))) `(iand ,(look env 1) (iand ,(look env 2) ,(look env 3)))))
		(theorem F lzLoadedStart ((Y C H D class) (x z y set) (bound p set)) #"T. -> lzLoaded Y C H x z y D (lz_anys3 x z y) u1"
			`(Lsyl (!! lzLoadedI p) (iand
				(iand ,(fst 'lzAnysAt) (iand ,(pth 'lzAnysAt 'anr 'anl) (mpbird (Lsyl lzIsAtC (La1i lzFreeZero)) ,(pth 'lzAnysAt 'anr 'anr))))
				(!! iald p (exp (sylc absurd (Lsyl ordZeroLeast ,(pth 'anr 'anl 'anl)) (Lsyl lzFirstSlot anr)))))))

		# -- The rest behind a continuation
		(define rest-text
			(flat #"((lz_allAny S V /\ lz_runs U I T P R Y C L V S K f) /\ (lz_loads V f u1 j /\ ((pNat V /\ ~ V = mz) /\ paLT V word_mod64))) /\
				((lz_world U Y C L h m z /\ lz_rep Y C h x w) /\ ((pNat b /\ lz_cont Y C h q (pr b d)) /\ lzBelow d V)) ->
					skr_run I T P R h m (lz_anys3 q z x) j (pr (ll_run (ll_resume d w) K) (pr c c))"))
		(theorem F lzRestRun ((U I T P R Y C L V S K class) (f j h m z x w b q d c set)
				(bound g n l k i y z3 t v a p n1 s w3 t1 v1 z1 w1 q1 t4 v4 s4 w4 u set)) rest-text
			(let* ((below (λ (d) `(iand ,(pth (up d) 'anr 'anr 'anr) ,(pth (up d) 'anr 'anr 'anl)))) (nat-v (pth 'anl 'anr 'anr 'anl 'anl))
					(names `(iand (iand ,(below 1) ,(pth 'anl 'anr 'anl 'anr)) anr)))
				`(!! lzLoadsRun g n l k i y z3 t v a p n1 ,V ,V ,V ,anys3
					(iand (iand ,(pth 'anr 'anl 'anl) (iand ,nat-v ,(pth 'anl 'anr 'anr 'anr))) (Lsyl (!! lzRestHeld p t v s w3) ,(below 0)))
					(Lmpd
						(iand ,(pth 'anl 'anr 'anl 'anl)
							(iand (Lsyl (!! lzNamedRest p t v s t1 v1 z1 w1 q1 t4 v4 s4 w4 u) ,names)
								(iand ,(pth '(Lsyl lzLoadedFirst anr) 'anr 'anl)
									(Lsyl (!! lzTypedAll p t z1) (iand ,(pth 'anl 'anl 'anl 'anl) (Lsyl (!! lzAnyRest p t v z1) (iand (Lsyl ,nat-v anl) anr)))))))
						(Lsyl (lzRunsAt ,V ,V ,V ,V ,(set-of V (num 0) (pS VALUE V)) ,V) ,(pth 'anl 'anl 'anl 'anr)))
					(iand ,(pth 'anl 'anr 'anl) (Lsyl (!! lzLoadedStart p) (La1i tru))))))

		# -- The body of a lambda
		(theorem F lzNotUnderZero ((x set)) #"~ paLT x mz"
			`(ax_mp (Lsyl ordZeroLeast (Lsyl lzUnderNat (iand (La1i ,(bkM-nat 0)) lzUnderNext))) inot))
		(theorem F lzNamedNone ((Y C H G class) (bound x w t v u set)) #"T. -> lz_named Y C H mz mz G"
			`(Lsyl lzNamedI (iand
				(Lsyl (!! lzSingleI x w t v) (!! iald x (!! iald w (exp (sylc absurd (La1i skvNoMz) anr)))))
				(iand
					(!! iald x (ibid (exp (sylc absurd (La1i lzNotUnderZero) anr)) (exp ,(uses '(v) '(Lsyl (!! lzHasNameE v) anr) '(sylc absurd (La1i skvNoMz) anr)))))
					(!! iald x (!! iald t (!! iald v (exp (sylc absurd (La1i skvNoMz) anr)))))))))
		(theorem F lzNamedC ((Y C H D A B W N M G class)) #"A = B /\ N = M -> (lz_named Y C H (yb_set D A W) N G <-> lz_named Y C H (yb_set D B W) M G)" (proof (by congr)))
		(theorem F lzNamedBody ((Y C H G class) (x e q d set) (bound x1 w1 t1 v1 u1a set))
			(flat #"(skv_is G (lz_free mz) (pr yo_any x) /\ lz_env Y C H x e) /\ (skv_is G u4 (pr yo_any q) /\ lz_cont Y C H q d) -> lz_named Y C H (ll_entry e d) u2 G")
			(let ((more (λ (set old nat is) `(Lsyl (lz_namedMore ,set ,V) (iand (iand (iand ,old (La1i ,nat)) (La1i lz_keepsAll)) (Lsyl lz_nameAny ,is))))))
				`(mpbid (Lsyl lzNamedC (iand (La1i skxOne) (La1i skxTwo)))
					,(more (pS (num 5) (num 0))
						(more (pS (num 4) (num 0)) '(Lsyl (!! lzNamedNone x1 w1 t1 v1 u1a) (La1i tru)) (bkM-nat 0) `(iand ,(fst 'anl) (orrd (orld (iand ,refl ,(snd 'anl))))))
						`(ax_mp ,(bkM-nat 0) pSuccNat)
						`(iand (mpbird (Lsyl lzIsAtC (La1i lzFreeOne)) ,(fst 'anr)) (orrd (orrd (iand ,refl ,(snd 'anr)))))))))
		(theorem F lzTwoNames ((p set)) #"paLT p u2 -> p = mz \/ p = ms mz"
			(let ((one `(ax_mp ,(bkM-nat 0) pSuccNat)))
				(note `(mpbird (Lsyl lzRightC (La1i skxTwo)) Lid)
					(note `(Lsyl lzUnderNat (iand (La1i ,one) anr))
						`(casesd (exp (orrd anr))
							(exp ,(note `(Lsyl lzLastOr (iand (iand (La1i ,one) ,(at 3 2)) (iand ,(at 3 1) anr)))
								`(casesd (exp (orld anr))
									(exp (sylc absurd (La1i lzNotUnderZero) (Lsyl lzLastOr (iand (iand (La1i ,(bkM-nat 0)) ,(at 5 2)) (iand ,(at 5 4) anr)))))))))))))
		(theorem F lzAnyBody ((G class) (x q set) (bound p set)) #"skv_is G (lz_free mz) (pr yo_any x) /\ skv_is G u4 (pr yo_any q) -> lzAnyNames G u2"
			`(!! iald p (exp ,(split '(Lsyl lzTwoNames anr)
				`(mpbird (Lsyl lzAnyNameC anr) (Lsyl lzAnyNameI ,(fst (up 2))))
				`(mpbird (Lsyl lzAnyNameC anr) (Lsyl lzAnyNameI (mpbird (Lsyl lzIsAtC (La1i lzFreeOne)) ,(snd (up 2)))))))))
		(define body-text
			(flat #"(lz_allAny S u2 /\ lz_runs U I T P R Y C L u2 S K j) /\ (lz_world U Y C L h m z /\ (lz_env Y C h x e /\ lz_cont Y C h q d)) ->
				skr_run I T P R h m (lz_anys3 q z x) (yb_let u4 (yo_toAny u1) j) (pr (ll_run (ll_entry e d) K) (pr c c))"))
		(theorem F lzBodyRun ((U I T P R Y C L S K class) (j h m z x e q d c set) (bound x1 w1 t1 v1 u1a p t z1 set)) body-text
			(let* ((par (λ path (apply pth (cons '(Lsyl lzAnysAt (La1i tru)) path)))) (past (λ (k p) `(Lsyl skv_there (iand (La1i ,(ne k 4)) ,p))))
					(env `(mpbird (Lsyl lzIsAtC (La1i lzFreeZero)) ,(past 3 (par 'anr 'anr)))) (cont `(La1i (ax_mp (iani ,(num 4) ,anyV) skv_here))))
				`(skr_sets (skr_let ,(num 4) ,(pS (num 10) (num 0) (num 1)) ,V
					(iand (Lsyl (skv_opOfAny ,(num 1) ,V) (iand anr ,(par 'anl))) (La1i (xPairNe ,ANY)))
					(Lmpd
						(iand ,(pth 'anl 'anr 'anl)
							(iand (Lsyl (!! lzNamedBody x1 w1 t1 v1 u1a) (iand (iand ,env ,(pth 'anl 'anr 'anr 'anl)) (iand ,cont ,(pth 'anl 'anr 'anr 'anr))))
								(iand ,(past 2 (par 'anr 'anl))
									(Lsyl (!! lzTypedAll p t z1) (iand ,(pth 'anl 'anl 'anl) (Lsyl (!! lzAnyBody p) (iand ,env ,cont)))))))
						(Lsyl (lzRunsAt ,V ,V ,V ,(set-of anys3 (num 4) anyV)
							,(set-of (set-of (num 0) (num 0) (pS (pS (num 4) (num 0)) V)) (num 1) (pS (pS (num 5) (num 0)) V)) ,V) ,(pth 'anl 'anl 'anr)))))))
		(theorem F lzBodyStart ((U I T P R Y C L S K class) (j h m z x e q d c set)) body-text '(!! lzBodyRun x1 w1 t1 v1 u1a p t z1))
		(theorem F lzRestStart ((U I T P R Y C L V S K class) (f j h m z x w b q d c set)) rest-text
			'(!! lzRestRun g n l k i y z3 t v a p n1 s w3 t1 v1 z1 w1 q1 t4 v4 s4 w4 u))
		(define F (fold (over-classes '(U I T P R Y C L S K)) F (list (list 'lzBodyStart '(j h m z x e q d c) body-text))))
		(define F (fold (over-classes '(U I T P R Y C L V S K)) F (list (list 'lzRestStart '(f j h m z x w b q d c) rest-text))))
		(theorem F pub lz_bodyStarts ((U I T P R Y C L S K J H M Z X E Q D class) (bound g set) (hJ #"xSet J") (hH #"xSet H") (hM #"xSet M") (hZ #"xSet Z")
				(hX #"xSet X") (hE #"xSet E") (hQ #"xSet Q") (hD #"xSet D"))
			(flat #"(lz_allAny S u2 /\ lz_runs U I T P R Y C L u2 S K J) /\ (lz_world U Y C L H M Z /\ (lz_env Y C H X E /\ lz_cont Y C H Q D)) ->
				skr_run I T P R H M (lz_anys3 Q Z X) (yb_let u4 (yo_toAny u1) J) (pr (ll_run (ll_entry E D) K) (pr g g))")
			`(lzBodyStartAt hJ hH hM hZ hX hE hQ hD ,V))
		(theorem F pub lz_restStarts ((U I T P R Y C L V S K F J H M Z X W B Q D class) (bound g x t set) (hF #"xSet F") (hJ #"xSet J") (hH #"xSet H")
				(hM #"xSet M") (hZ #"xSet Z") (hX #"xSet X") (hW #"xSet W") (hB #"xSet B") (hQ #"xSet Q") (hD #"xSet D"))
			(flat #"((lz_allAny S V /\ lz_runs U I T P R Y C L V S K F) /\ (lz_loads V F u1 J /\ ((pNat V /\ ~ V = mz) /\ paLT V word_mod64))) /\
				((lz_world U Y C L H M Z /\ lz_rep Y C H X W) /\ ((pNat B /\ lz_cont Y C H Q (pr B D)) /\ A. x (paLT x V <-> E. t pr x t e. lz_wants D))) ->
					skr_run I T P R H M (lz_anys3 Q Z X) J (pr (ll_run (ll_resume D W) K) (pr g g))")
			`(lzRestStartAt hF hJ hH hM hZ hX hW hB hQ hD ,V))
		))
