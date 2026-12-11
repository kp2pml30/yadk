# Transpiled once from R2.2-zf.3/sound/safety.mm1 at b4bcc39179ce; this is the source
(define-library (R2.2-zf.3 sound safety)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.2-zf.3 sound nat) F) R2.2-zf.3/sound/nat:)
		(only (R0.2b library logic) foldl)
		(only (R2.2-zf.3 core cong) ws-cc ws-cw)
		(only (R2.2-zf.3 run step) ws-ne)
		(only (R2.2-zf.3 validation validation) ws-cat ws-exps ws-proj ws-upto))
	(export F ws-sf-c ws-sf-h ws-sf-lmpds ws-sf-fin ws-sf-stk ws-sf-eords ws-sf-g ws-sf-t ws-sf-case ws-sf-form ws-sf-run ws-sf-elims)
	(begin
		(define F (unit "R2.2-zf.3/sound/safety"))
		(import-unit F R2.2-zf.3/sound/nat:F)
		(theorem F ws_sfTagRun ((S C K V L F U Mem class)) #"S = ws_run C K V L F U Mem -> ws_fst S = mz"
			'(mEqTrd ws_fstEq (La1i ws_fstPr)))
		(theorem F ws_sfTagOk ((S K Mem class)) #"S = ws_ok K Mem -> ws_fst S = ms mz"
			'(mEqTrd ws_fstEq (La1i ws_fstPr)))
		(theorem F ws_sfTagBudget ((S Mem class)) #"S = ws_budget Mem -> ws_fst S = ms (ms mz)"
			'(mEqTrd ws_fstEq (La1i ws_fstPr)))
		(theorem F ws_sfTagBounds ((S Mem class)) #"S = ws_bounds Mem -> ws_fst S = ms (ms (ms mz))"
			'(mEqTrd ws_fstEq (La1i ws_fstPr)))
		(theorem F ws_sfNotBadTag ((S T X class) (h #"~ T = ms (ms (ms (ms mz)))"))
			#"ws_fst S = T -> ~ S = ws_bad X"
			'(mtd (La1i h) @ exp @ mEqTrd (Lsyl Teqcom anl) @ mEqTrd (Lsyl ws_fstEq anr) (La1i ws_fstPr)))
		(theorem F ws_sfNe0 () #"~ mz = ms (ms (ms (ms mz)))"
			(mm1-proof (mm1-focus (tac-bind (mm1-refine (list 'mt 'Teqcom (ws-ne 4 0))) mm1-refine-value))))
		(theorem F ws_sfNe1 () #"~ ms mz = ms (ms (ms (ms mz)))"
			(mm1-proof (mm1-focus (tac-bind (mm1-refine (list 'mt 'Teqcom (ws-ne 4 1))) mm1-refine-value))))
		(theorem F ws_sfNe2 () #"~ ms (ms mz) = ms (ms (ms (ms mz)))"
			(mm1-proof (mm1-focus (tac-bind (mm1-refine (list 'mt 'Teqcom (ws-ne 4 2))) mm1-refine-value))))
		(theorem F ws_sfNe3 () #"~ ms (ms (ms mz)) = ms (ms (ms (ms mz)))"
			(mm1-proof (mm1-focus (tac-bind (mm1-refine (list 'mt 'Teqcom (ws-ne 4 3))) mm1-refine-value))))
		# A well-typed state is never the malformed outcome
		(theorem F pub ws_notBad ((M Root S X class)) #"ws_sty M Root S -> ~ S = ws_bad X"
			'(eori
				(eori
					(eori
						(eori
							(!! eex k @ !! eex v @ !! eex u @ !! eex m @ Lsyl (ws_sfNotBadTag ws_sfNe0) @ Lsyl
								ws_sfTagRun an4l)
							(!! eex k @ !! eex v @ !! eex u @ !! eex m @ Lsyl (ws_sfNotBadTag ws_sfNe0) @ Lsyl
								ws_sfTagRun anll))
						(!! eex c @ !! eex k @ !! eex v @ !! eex ls @ !! eex fs @ !! eex u @ !! eex m @ !! eex
							l @ !! eex r @ !! eex g @ !! eex z @ !! eex a @ Lsyl (ws_sfNotBadTag ws_sfNe0) @
							Lsyl ws_sfTagRun an3l))
					(!! eex k @ !! eex m @ Lsyl (ws_sfNotBadTag ws_sfNe1) @ Lsyl ws_sfTagOk anll))
				(!! eex m @ Lsyl
					(eori (Lsyl (ws_sfNotBadTag ws_sfNe2) ws_sfTagBudget)
						(Lsyl (ws_sfNotBadTag ws_sfNe3) ws_sfTagBounds)) anl)))
		(theorem F ws_sfStepRun ((M B S C K V L F U Mem class))
			#"S = ws_run C K V L F U Mem -> ws_step M B S (ws_next M B S)"
			'(iand (mpbird ws_liveCong (La1i ws_runLive)) (La1i mEqId)))
		(theorem F ws_sfPrEqd ((G wff) (A B C D class) (h1 #"G -> A = C") (h2 #"G -> B = D"))
			#"G -> ws_pr A B = ws_pr C D"
			'(Lmpd h2 (Lsyl ws_prEq h1)))
		(theorem F ws_sfStkCong ((A K J class)) #"K = J -> (ws_stk A K <-> ws_stk A J)"
			(mm1-proof (tac-bind (ws-cw '(ws_stk A K) 'K) (lambda (%v1) (fresh %v1)))))
		(theorem F ws_sfOkEx ((S Root K Mem class) (bound k m set))
			#"ws_isSet K -> ws_isSet Mem -> S = ws_ok K Mem /\ ws_stk Root K -> E. k E. m (S = ws_ok k m /\ ws_stk Root k)"
			'(exp @ exp @ Lmpd anll @ eximd @ exp @ Lmpd (Lsyl anlr anl) @ eximd @ exp @ iand
				(mEqTrd (Lsyl anl @ Lsyl anr anll) @ ws_sfPrEqd (La1i mEqId) @ ws_sfPrEqd (Lsyl Teqcom anlr)
					(Lsyl Teqcom anr)) (mpbird (Lsyl ws_sfStkCong anlr) (Lsyl anr @ Lsyl anr anll))))
		(theorem F ws_sfTrapCong ((S A B class))
			#"A = B -> ((S = ws_budget A \/ S = ws_bounds A) <-> (S = ws_budget B \/ S = ws_bounds B))"
			(mm1-proof
				(tac-bind (ws-cw '(or (wceq S (ws_budget A)) (wceq S (ws_bounds A))) 'A)
					(lambda (%v2) (fresh %v2)))))
		(theorem F ws_sfTrapEx ((S Mem class) (bound m set))
			#"ws_isSet Mem -> S = ws_budget Mem \/ S = ws_bounds Mem -> E. m (S = ws_budget m \/ S = ws_bounds m)"
			'(exp @ Lmpd anl @ eximd @ exp @ mpbird (Lsyl ws_sfTrapCong anr) (Lsyl anr anl)))
		# Progress: a well-typed state steps, or is a success with `Root`-typed results, or a trap
		(theorem F pub ws_progress ((M B Root S class) (bound k m set))
			#"ws_sty M Root S -> ws_step M B S (ws_next M B S) \/ (E. k E. m (S = ws_ok k m /\ ws_stk Root k)) \/ (E. m (S = ws_budget m \/ S = ws_bounds m))"
			'(eori
				(eori
					(eori
						(eori
							(!! eex k1 @ !! eex v @ !! eex u @ !! eex m1 @ Lsyl orl @ Lsyl orl @ Lsyl
								ws_sfStepRun an4l)
							(!! eex k1 @ !! eex v @ !! eex u @ !! eex m1 @ Lsyl orl @ Lsyl orl @ Lsyl
								ws_sfStepRun anll))
						(!! eex c @ !! eex k1 @ !! eex v @ !! eex ls @ !! eex fs @ !! eex u @ !! eex m1 @ !!
							eex l @ !! eex r @ !! eex g @ !! eex z @ !! eex a @ Lsyl orl @ Lsyl orl @ Lsyl
							ws_sfStepRun an3l))
					(!! eex k1 @ !! eex m1 @ Lsyl orl @ Lsyl orr @ Lsyl (ws_sfOkEx ws_setSet ws_setSet) anl))
				(!! eex m1 @ Lsyl orr @ Lsyl (ws_sfTrapEx ws_setSet) anl)))
		(theorem F ws_sfSetCong ((A B class)) #"A = B -> (ws_isSet A <-> ws_isSet B)"
			(mm1-proof (tac-bind (ws-cw '(ws_isSet A) 'A) (lambda (%v3) (fresh %v3)))))
		(theorem F ws_sfStyEq ((M Root S T class)) #"S = T -> (ws_sty M Root S <-> ws_sty M Root T)"
			(mm1-proof (tac-bind (ws-cw '(ws_sty M Root S) 'S) (lambda (%v4) (fresh %v4)))))
		(theorem F ws_sfJdgP ((G C D A Z P class))
			#"ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_jdg G C D A Z P))))) = P"
			'(mEqTr
				(ws_sndEq @ mEqTr (ws_sndEq @ mEqTr (ws_sndEq @ mEqTr (ws_sndEq ws_sndPr) ws_sndPr) ws_sndPr)
					ws_sndPr) ws_sndPr))
		(theorem F ws_sfSnd5 ((J class))
			#"ws_isSet J -> ws_isSet (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd J)))))"
			'(Lsyl ws_sndSet @ Lsyl ws_sndSet @ Lsyl ws_sndSet @ Lsyl ws_sndSet ws_sndSet))
		(theorem F ws_sfSetEq ((A B class)) #"A = B -> ws_isSet A -> ws_isSet B"
			'(Lsyl bi1 ws_sfSetCong))
		(theorem F ws_sfNextTo ((M B Root S T class))
			#"S = T -> ws_sty M Root (ws_next M B T) -> ws_sty M Root (ws_next M B S)"
			'(Lsyl bi2 (Lsyl ws_sfStyEq ws_nextCong)))
		(theorem F ws_sfStkCongA ((A B K class)) #"A = B -> (ws_stk A K <-> ws_stk B K)"
			(mm1-proof (tac-bind (ws-cw '(ws_stk A K) 'A) (lambda (%v5) (fresh %v5)))))
		(theorem F ws_sfRunCode ((C C2 K W Ls Fs U Mem class))
			#"C = C2 -> ws_run C K W Ls Fs U Mem = ws_run C2 K W Ls Fs U Mem"
			(mm1-proof (tac-bind (ws-cc '(ws_run C K W Ls Fs U Mem) 'C) (lambda (%v6) (fresh %v6)))))
		(theorem F ws_sfInstd ((G wff) (O V O2 V2 Bc class) (h1 #"G -> O = O2") (h2 #"G -> V = V2"))
			#"G -> ws_cons (ws_inst O V) Bc = ws_cons (ws_inst O2 V2) Bc"
			'(ws_sfPrEqd (ws_sfPrEqd h1 h2) (La1i mEqId)))
		(theorem F ws_sfDerCong ((F L R G C D A Z P P2 class))
			#"P = P2 -> (ws_der F L R (ws_jdg G C D A Z P) <-> ws_der F L R (ws_jdg G C D A Z P2))"
			(mm1-proof (tac-bind (ws-cw '(ws_der F L R (ws_jdg G C D A Z P)) 'P) (lambda (%v7) (fresh %v7)))))
		# The peak of a derived judgment is a set
		(theorem F ws_sfDerSet ((F L R G C D A Z P class)) #"ws_der F L R (ws_jdg G C D A Z P) -> ws_isSet P"
			(fresh
				'(!! eex t @ Lsyl
					(!! eex i @ !! eex r @ Lsyl (bi1i (ws_sfSetCong ws_sfJdgP)) @ Lsyl ws_sfSnd5 @ mpbid
						(Lsyl ws_sfSetCong anr) (La1i (ws_fstSet (! ws_setSet r)))) anr)))
		(theorem F ws_sfExDer ((F L R G C D A Z Q class) (bound q set))
			#"ws_isSet Q -> ws_der F L R (ws_jdg G C D A Z Q) -> E. q ws_der F L R (ws_jdg G C D A Z q)"
			'(!! eex a @ exp @ ! put q a _ _ @ exp @ mpbird
				(Lsyl ws_sfDerCong @ mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl anl anr)) (Lsyl anr anr)))
		(define (ws-sf-c j n) (list 'Lsyl (ws-proj j n) 'anr))
		(define (ws-sf-h k) (ws-proj k 6))
		(define (ws-sf-lmpds args acc)
			(if (null? args) acc (ws-sf-lmpds (cdr args) (list 'Lmpd (car args) acc))))
		(define (ws-sf-fin ceq leaf args)
			(let* ((re (list 'Lsyl 'ws_sfRunCode ceq)))
				(ws-exps 6
					(list 'Lmpd (ws-sf-lmpds args (list 'Lsyl leaf (list 'sylc 'ws_sfSetEq re (ws-sf-h 1))))
						(list 'Lsyl 'ws_sfNextTo re)))))
		(define (ws-sf-stk popd)
			(list 'mpbid (list 'Lsyl 'ws_sfStkCongA (list 'Lsyl 'ws_popdLive popd)) (ws-sf-h 3)))
		(define (ws-sf-eords ds) (foldl (cdr ds) (car ds) (lambda (acc d) (list 'eord acc d))))
		# Any non-control instruction: the 18 `ws_effect` cases
		(theorem F pub ws_pSimple ((M B Root L R G Z W Ls Fs Mem Kr K N U Bc O V Fl U0 class))
			#"ws_isSet (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem) -> ws_simple M Root L R G Z W Ls Fs Mem Kr K N U Bc -> ws_effect (ws_funcs M) L G O V N U Fl -> ws_sty M Root (ws_next M B (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem))"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(mm1-refine
							(list 'exp
								(ws-sf-eords (map (lambda (x) (list 'sylc x 'anl 'anr)) '(ws_pC32 ws_pC64 ws_pA32 ws_pA64 ws_pS32 ws_pS64 ws_pE32 ws_pE64 ws_pZ32 ws_pZ64 ws_pGet ws_pSet ws_pBrIf ws_pCall ws_pLoad ws_pStore ws_pSize ws_pGrow)))))
						mm1-refine-value))))
		(theorem F ws_sfCaseEnd ((M B Root L R G Z W Ls Fs Mem C A Kr U0 Kt P class))
			#"ws_isSet (ws_run C Kr W Ls Fs U0 Mem) -> ws_guest M Root L R G Z W Ls Fs Mem -> ws_stk A Kr -> ws_tys Z -> ws_tys Kt -> (C = mz /\ ws_popd mz A Z bytes_empty /\ P = ws_height mz (ws_len A)) -> ws_sty M Root (ws_next M B (ws_run C Kr W Ls Fs U0 Mem))"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(mm1-refine
							(ws-sf-fin (ws-sf-c 1 3) 'ws_pEnd
								(list (ws-sf-h 2) (list 'mpbid (list 'Lsyl 'ws_sfStkCongA (list 'mEqTrd (list 'Lsyl 'ws_popdLive (ws-sf-c 2 3)) (list 'Lsyl 'ws_appEmptyR (list 'Lsyl 'ws_tysSeq (ws-sf-h 4))))) (ws-sf-h 3)))))
						mm1-refine-value))))
		(theorem F ws_sfCaseSimple ((M B Root L R G Z W Ls Fs Mem C A Kr U0 Kt P O V Bc N U Q Fl class))
			#"ws_isSet (ws_run C Kr W Ls Fs U0 Mem) -> ws_guest M Root L R G Z W Ls Fs Mem -> ws_stk A Kr -> ws_tys Z -> ws_tys Kt -> (C = ws_cons (ws_inst O V) Bc /\ ws_effect (ws_funcs M) L G O V N U Fl /\ ws_popd mz A N Kt /\ ws_der (ws_funcs M) L R (ws_jdg G Bc mz (ws_app U Kt) Z Q) /\ P = ws_max (ws_height mz (ws_len A)) Q) -> ws_sty M Root (ws_next M B (ws_run C Kr W Ls Fs U0 Mem))"
			(fresh
				(ws-sf-fin (ws-sf-c 1 5) 'ws_pSimple
					(list
						(list 'iand
							(list 'iand (list 'iand (ws-sf-h 2) (ws-sf-stk (ws-sf-c 3 5))) (ws-sf-h 5))
							(list 'sylc 'ws_sfExDer (list 'Lsyl 'ws_sfDerSet (ws-sf-c 4 5)) (ws-sf-c 4 5)))
						(ws-sf-c 2 5)))))
		(theorem F ws_sfCaseRet ((M B Root L R G Z W Ls Fs Mem C A Kr U0 Kt P O V Bc Q class))
			#"ws_isSet (ws_run C Kr W Ls Fs U0 Mem) -> ws_guest M Root L R G Z W Ls Fs Mem -> ws_stk A Kr -> ws_tys Z -> ws_tys Kt -> (C = ws_cons (ws_inst O V) Bc /\ O = ws_tRet /\ V = mz /\ ws_popd mz A R Kt /\ ws_der (ws_funcs M) L R (ws_jdg G Bc (ms mz) bytes_empty Z Q) /\ P = ws_max (ws_height mz (ws_len A)) Q) -> ws_sty M Root (ws_next M B (ws_run C Kr W Ls Fs U0 Mem))"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(mm1-refine
							(ws-sf-fin
								(list 'mEqTrd (ws-sf-c 1 6) (list 'ws_sfInstd (ws-sf-c 2 6) '(La1i mEqId)))
								'ws_pRet (list (ws-sf-h 2) (ws-sf-stk (ws-sf-c 4 6)) (ws-sf-h 5))))
						mm1-refine-value))))
		(theorem F ws_sfCaseBr ((M B Root L R G Z W Ls Fs Mem C A Kr U0 Kt P O V Bc Q Fl class))
			#"ws_isSet (ws_run C Kr W Ls Fs U0 Mem) -> ws_guest M Root L R G Z W Ls Fs Mem -> ws_stk A Kr -> ws_tys Z -> ws_tys Kt -> (C = ws_cons (ws_inst O V) Bc /\ O = ws_tBr /\ ws_nth G V Fl /\ ws_popd mz A Fl Kt /\ ws_der (ws_funcs M) L R (ws_jdg G Bc (ms mz) bytes_empty Z Q) /\ P = ws_max (ws_height mz (ws_len A)) Q) -> ws_sty M Root (ws_next M B (ws_run C Kr W Ls Fs U0 Mem))"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(mm1-refine
							(ws-sf-fin
								(list 'mEqTrd (ws-sf-c 1 6) (list 'ws_sfInstd (ws-sf-c 2 6) '(La1i mEqId)))
								'ws_pBr (list (ws-sf-h 2) (ws-sf-c 3 6) (ws-sf-stk (ws-sf-c 4 6)) (ws-sf-h 5))))
						mm1-refine-value))))
		(theorem F ws_sfCaseTail ((M B Root L R G Z W Ls Fs Mem C A Kr U0 Kt P O V Bc Q Fl class))
			#"ws_isSet (ws_run C Kr W Ls Fs U0 Mem) -> ws_guest M Root L R G Z W Ls Fs Mem -> ws_stk A Kr -> ws_tys Z -> ws_tys Kt -> (C = ws_cons (ws_inst O V) Bc /\ O = ws_tTail /\ ws_nth (ws_funcs M) V Fl /\ ws_rev (ws_results Fl) = R /\ ws_popd mz A (ws_rev (ws_params Fl)) Kt /\ ws_der (ws_funcs M) L R (ws_jdg G Bc (ms mz) bytes_empty Z Q) /\ P = ws_max (ws_height mz (ws_len A)) Q) -> ws_sty M Root (ws_next M B (ws_run C Kr W Ls Fs U0 Mem))"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(mm1-refine
							(ws-sf-fin
								(list 'mEqTrd (ws-sf-c 1 7) (list 'ws_sfInstd (ws-sf-c 2 7) '(La1i mEqId)))
								'ws_pTail
								(list (ws-sf-h 2) (ws-sf-c 3 7) (ws-sf-c 4 7) (ws-sf-stk (ws-sf-c 5 7)) (ws-sf-h 5))))
						mm1-refine-value))))
		(theorem F ws_sfCaseBlock ((M B Root L R G Z W Ls Fs Mem C A Kr U0 Kt P O V Bc N U Q H Fl class))
			#"ws_isSet (ws_run C Kr W Ls Fs U0 Mem) -> ws_guest M Root L R G Z W Ls Fs Mem -> ws_stk A Kr -> ws_tys Z -> ws_tys Kt -> (C = ws_cons (ws_inst O V) Bc /\ O = ws_tBlock /\ V = ws_pr (ws_pr N U) Fl /\ ws_tys N /\ ws_tys U /\ ws_popd mz A (ws_rev N) Kt /\ ws_der (ws_funcs M) L R (ws_jdg (seq_cons (ws_rev U) G) Fl mz (ws_rev N) (ws_rev U) H) /\ ws_der (ws_funcs M) L R (ws_jdg G Bc mz (ws_app (ws_rev U) Kt) Z Q) /\ P = ws_max (ws_height mz (ws_max (ws_len A) (pAdd (ws_len Kt) H))) Q) -> ws_sty M Root (ws_next M B (ws_run C Kr W Ls Fs U0 Mem))"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(mm1-refine
							(ws-sf-fin
								(list 'mEqTrd (ws-sf-c 1 9) (list 'ws_sfInstd (ws-sf-c 2 9) (ws-sf-c 3 9)))
								'ws_pBlock
								(list (ws-sf-h 2) (ws-sf-c 4 9) (ws-sf-c 5 9) (ws-sf-stk (ws-sf-c 6 9)) (ws-sf-h 5) (ws-sf-c 7 9) (ws-sf-c 8 9))))
						mm1-refine-value))))
		(theorem F ws_sfCaseLoop ((M B Root L R G Z W Ls Fs Mem C A Kr U0 Kt P O V Bc N U Q H Fl class))
			#"ws_isSet (ws_run C Kr W Ls Fs U0 Mem) -> ws_guest M Root L R G Z W Ls Fs Mem -> ws_stk A Kr -> ws_tys Z -> ws_tys Kt -> (C = ws_cons (ws_inst O V) Bc /\ O = ws_tLoop /\ V = ws_pr (ws_pr N U) Fl /\ ws_tys N /\ ws_tys U /\ ws_popd mz A (ws_rev N) Kt /\ ws_der (ws_funcs M) L R (ws_jdg (seq_cons (ws_rev N) G) Fl mz (ws_rev N) (ws_rev U) H) /\ ws_der (ws_funcs M) L R (ws_jdg G Bc mz (ws_app (ws_rev U) Kt) Z Q) /\ P = ws_max (ws_height mz (ws_max (ws_len A) (pAdd (ws_len Kt) H))) Q) -> ws_sty M Root (ws_next M B (ws_run C Kr W Ls Fs U0 Mem))"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(mm1-refine
							(ws-sf-fin
								(list 'mEqTrd (ws-sf-c 1 9) (list 'ws_sfInstd (ws-sf-c 2 9) (ws-sf-c 3 9)))
								'ws_pLoop
								(list (ws-sf-h 2) (ws-sf-c 4 9) (ws-sf-c 5 9) (ws-sf-stk (ws-sf-c 6 9)) (ws-sf-h 5) (ws-sf-c 7 9) (ws-sf-c 8 9))))
						mm1-refine-value))))
		(theorem F ws_sfCaseIf ((M B Root L R G Z W Ls Fs Mem C A Kr U0 Kt P O V Bc N U Q H J Fl class))
			#"ws_isSet (ws_run C Kr W Ls Fs U0 Mem) -> ws_guest M Root L R G Z W Ls Fs Mem -> ws_stk A Kr -> ws_tys Z -> ws_tys Kt -> (C = ws_cons (ws_inst O V) Bc /\ O = ws_tIf /\ V = ws_pr (ws_pr N U) Fl /\ ws_tys N /\ ws_tys U /\ ws_popd mz A (seq_cons mz (ws_rev N)) Kt /\ ws_der (ws_funcs M) L R (ws_jdg (seq_cons (ws_rev U) G) (ws_fst Fl) mz (ws_rev N) (ws_rev U) H) /\ ws_der (ws_funcs M) L R (ws_jdg (seq_cons (ws_rev U) G) (ws_snd Fl) mz (ws_rev N) (ws_rev U) J) /\ ws_der (ws_funcs M) L R (ws_jdg G Bc mz (ws_app (ws_rev U) Kt) Z Q) /\ P = ws_max (ws_height mz (ws_max (ws_len A) (pAdd (ws_len Kt) (ws_max H J)))) Q) -> ws_sty M Root (ws_next M B (ws_run C Kr W Ls Fs U0 Mem))"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(mm1-refine
							(ws-sf-fin
								(list 'mEqTrd (ws-sf-c 1 10) (list 'ws_sfInstd (ws-sf-c 2 10) (ws-sf-c 3 10)))
								'ws_pIf
								(list (ws-sf-h 2) (ws-sf-c 4 10) (ws-sf-c 5 10) (ws-sf-stk (ws-sf-c 6 10)) (ws-sf-h 5) (ws-sf-c 7 10) (ws-sf-c 8 10) (ws-sf-c 9 10))))
						mm1-refine-value))))
		(define (ws-sf-g k) (list 'Lsyl (ws-proj k 4) 'anl))
		(define (ws-sf-t k) (list 'Lsyl (ws-proj k 3) '(Lsyl anl anr)))
		(define (ws-sf-case x)
			(ws-sf-lmpds (list (ws-sf-g 2) (ws-sf-g 4) (ws-sf-t 2) (ws-sf-t 3)) (list 'Lsyl x (ws-sf-g 1))))
		# A running function whose code is a derived judgment steps to a typed state
		(theorem F ws_sfDer ((M B Root L R G Z W Ls Fs Mem C A Kr U0 P class))
			#"ws_isSet (ws_run C Kr W Ls Fs U0 Mem) -> ws_guest M Root L R G Z W Ls Fs Mem -> ws_der (ws_funcs M) L R (ws_jdg G C mz A Z P) -> ws_stk A Kr -> ws_sty M Root (ws_next M B (ws_run C Kr W Ls Fs U0 Mem))"
			(fresh
				(list 'exp
					(list 'exp
						(list 'exp
							(list 'Lmpd (list 'Lsyl 'ws_derInv (ws-proj 3 4))
								(list '!! 'opsElim 'x (list 'exp (list 'Lmpd '(Lsyl anr anr) (ws-sf-eords (map ws-sf-case '(ws_sfCaseEnd ws_sfCaseSimple ws_sfCaseRet ws_sfCaseBr ws_sfCaseTail ws_sfCaseBlock ws_sfCaseLoop ws_sfCaseIf))))))))))))
		(define (ws-sf-form n leaf mid)
			(let*
				((re (list 'Lsyl 'ws_sfRunCode (list 'Lsyl (ws-proj 1 n) 'anr)))
					(stk
						(list 'mpbid (list 'Lsyl 'ws_sfStkCongA (list 'Lsyl (ws-proj (- n 1) n) 'anr))
							(list 'Lsyl (ws-proj 4 4) 'anl))))
				(list 'exp
					(list 'Lmpd
						(ws-sf-lmpds
							(ws-cat (cons (list 'Lsyl (ws-proj 2 4) 'anl) mid)
								(list stk (list 'Lsyl (ws-proj n n) 'anr)))
							(list 'Lsyl leaf (list 'sylc 'ws_sfSetEq re (list 'Lsyl (ws-proj 1 4) 'anl))))
						(list 'Lsyl 'ws_sfNextTo re)))))
		# A running function steps to a typed state
		(theorem F ws_sfGuest ((M B Root L R G Z W Ls Fs Mem C A Kr U0 class))
			#"ws_isSet (ws_run C Kr W Ls Fs U0 Mem) -> ws_guest M Root L R G Z W Ls Fs Mem -> ws_ctype (ws_funcs M) L R G C A Z -> ws_stk A Kr -> ws_sty M Root (ws_next M B (ws_run C Kr W Ls Fs U0 Mem))"
			(fresh
				(list 'exp
					(list 'exp
						(list 'exp
							(list 'Lmpd (ws-proj 3 4)
								(list 'eord (list 'eord (list '!! 'opsElim 'p (list 'exp (ws-sf-lmpds (list (list 'Lsyl (ws-proj 2 4) 'anl) 'anr (list 'Lsyl (ws-proj 4 4) 'anl)) (list 'Lsyl 'ws_sfDer (list 'Lsyl (ws-proj 1 4) 'anl))))) (list '!! 'opsElim 'd (list '!! 'opsElim 'x (list '!! 'opsElim 'f (list '!! 'opsElim 'k (ws-sf-form 4 'ws_pBr (list (list 'Lsyl (ws-proj 2 4) 'anr)))))))) (list '!! 'opsElim 'x (list '!! 'opsElim 'k (ws-sf-form 3 'ws_pRet '()))))))))))
		(theorem F ws_sfTerm ((M B Root S class))
			#"~ ws_live S -> ws_sty M Root S -> ws_sty M Root (ws_next M B S)"
			'(exp @ mpbird (Lsyl ws_sfStyEq @ Lsyl ws_ifF anl) anr))
		(define (ws-sf-run n leaf args)
			(let* ((e (list 'Lsyl (ws-proj 1 n) 'anr)))
				(list 'exp
					(list 'Lmpd
						(ws-sf-lmpds (map (lambda (j) (list 'Lsyl (ws-proj j n) 'anr)) args)
							(list 'Lsyl leaf (list 'sylc 'ws_sfSetEq e '(Lsyl anl anl))))
						(list 'Lsyl 'ws_sfNextTo e)))))
		(define (ws-sf-elims vs p) (if (null? vs) p (list '!! 'opsElim (car vs) (ws-sf-elims (cdr vs) p))))
		# Preservation: a step from a well-typed state of a validated module gives a well-typed state
		(theorem F pub ws_preservation ((M B Root S class))
			#"ws_isSet S -> ws_sty M Root S -> ws_sty M Root (ws_next M B S)"
			(fresh
				(list 'exp
					(list 'Lmpd 'anr
						(ws-sf-eords
							(list (ws-sf-elims '(k v u m) (ws-sf-run 5 'ws_pRootCall '(2 3 4 5)))
								(ws-sf-elims '(k v u m) (ws-sf-run 3 'ws_pRootEnd '(2 3)))
								(ws-sf-elims '(c k v ls fs u m l r g z a) (ws-sf-run 4 'ws_sfGuest '(2 3 4)))
								(ws-sf-elims '(k m) '(exp (Lmpd (Lsyl anr anl) (Lsyl ws_sfTerm (mtbird (Lsyl ws_liveCong (Lsyl anll anr)) (La1i ws_okNotLive))))))
								(ws-sf-elims '(m) '(exp (Lmpd (Lsyl anr anl) (Lsyl ws_sfTerm (Lsyl (eori (mtbird ws_liveCong (La1i ws_budgetNotLive)) (mtbird ws_liveCong (La1i ws_boundsNotLive))) (Lsyl anl anr))))))))))))
		(theorem F ws_sfStepNext ((M B S T class)) #"ws_step M B S T -> T = ws_next M B S"
			'anr)
		(theorem F pub ws_preserveStep ((M B Root S T class))
			#"ws_isSet S -> ws_sty M Root S -> ws_step M B S T -> ws_sty M Root T"
			'(exp @ exp @ mpbird (Lsyl ws_sfStyEq @ Lsyl ws_sfStepNext anr) @ Lmpd (Lsyl anr anl) @ Lsyl
				ws_preservation (Lsyl anl anl)))
		(theorem F ws_sfSetZ () #"ws_isSet mz"
			'(ws_natSet pZeroNat))
		(theorem F ws_sfSetCall () #"ws_isSet ws_tCall"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(mm1-refine
							(list 'ws_natSet
								(foldl (ws-upto 0 16) 'pZeroNat (lambda (acc i) (list 'pSuccNat acc)))))
						mm1-refine-value))))
		(theorem F ws_sfSetE () #"ws_isSet bytes_empty"
			'(ws_seqSet (! seq_emptySeq seq_univ)))
		(theorem F ws_sfNatCong ((A B class)) #"A = B -> (pNat A <-> pNat B)"
			(mm1-proof (tac-bind (ws-cw '(pNat A) 'A) (lambda (%v8) (fresh %v8)))))
		(theorem F ws_sfMemSet ((Mem class)) #"ws_memOk Mem -> ws_isSet (ws_mBytes Mem)"
			'(Lsyl ws_seqSet (bi1i seq_bytes)))
		# The initial memory of a validated module whose data fits satisfies the invariant
		(theorem F ws_sfBootMem ((M class))
			#"ws_valid M -> ws_fits M -> ws_memInv M (ws_memory (ws_pages M) (ws_image (ws_data M) (ws_memSize M)))"
			(mm1-proof
				(mm1-focus
					(letrec ((v (lambda (k) (list 'Lsyl (ws-proj k 6) 'anl))))
						(let ((pn (list 'sylc 'ws_leNat (v 2) (list 'sylc 'ws_leNat (v 3) '(La1i tu10000)))))
							(tac-bind
								(fresh (list 'exp (list 'iand (list 'iand (list 'Lmpd (v 4) (list '!! 'opsElim 'n (list 'exp (list 'Lmpd '(Lsyl anr anl) (list 'Lmpd (list 'Lsyl pn 'anl) '(Lsyl ws_memOkBoot anr)))))) (list 'mpbird '(La1i (ws_sfNatCong ws_getMPages)) pn)) (list 'mpbird '(La1i (ws_leCong ws_getMPages mEqId)) (v 2)))))
								mm1-refine-value))))))
		# Booting a validated module whose data fits, on arguments typed by function 0's parameters
		(theorem F pub ws_bootTyped ((M Args class))
			#"ws_valid M -> ws_fits M -> ws_stk (ws_rev (ws_params (ws_f0 M))) Args -> ws_sty M (ws_rev (ws_results (ws_f0 M))) (ws_boot M Args)"
			(mm1-proof
				(mm1-focus
					(let ((mi '(sylc ws_sfBootMem anll anlr)))
						(letrec ((p (lambda (a b) (list 'sylc 'ws_prSet a b))))
							(let ((sz '(La1i ws_sfSetZ)))
								(let ((mem (p (list 'Lsyl 'ws_natSet (list 'mpbid '(La1i (ws_sfNatCong ws_getMPages)) (list 'Lsyl (ws-proj 2 3) mi))) (list 'mpbid '(La1i (ws_sfSetCong ws_getMBytes)) (list 'Lsyl 'ws_sfMemSet (list 'Lsyl (ws-proj 1 3) mi)))))) (let ((run (p sz (p (p (p '(La1i ws_sfSetCall) sz) sz) (p '(Lsyl ws_stkSet anr) (p '(La1i ws_sfSetE) (p sz (p sz (p sz mem))))))))) (tac-bind (mm1-refine (list 'exp (list 'exp (list 'mpbird '(Lsyl ws_sfStyEq (Lsyl ws_ifT anlr)) (ws-sf-lmpds (list 'anll 'anr '(La1i mEqId) mi) (list 'Lsyl 'ws_styRootCall run)))))) mm1-refine-value)))))))))
		# Pairs `(n, v)` with `v` well typed, the invariant of the run fold
		(def F local ws_sfInv ((M Root class) (dummy a b set)) class #"relationClass a b (ws_sty M Root b)")
		(theorem F ws_sfInvAt ((M Root class) (n v set)) #"iterEdge n v (ws_sfInv M Root) <-> ws_sty M Root v"
			(fresh '(relationAt @ exp @ Lsyl ws_sfStyEq (Lsyl (bi2i mSetEq) anr))))
		(theorem F ws_sfStable ((M B Root class) (s set))
			#"ws_sty M Root s -> foldStable s (ws_edge M B) (ws_sfInv M Root)"
			(fresh
				'(iand (!! iald e @ a1d @ Lsyl (bi2i ws_sfInvAt) Lid)
					(La1i @ !! ax_gen n @ !! ax_gen m @ !! ax_gen v @ !! ax_gen w @ exp @ exp @ Lsyl
						(bi2i ws_sfInvAt) @ Lmpd (Lsyl (bi1i ws_edgeAt) anr) @ Lmpd
						(Lsyl (bi1i ws_sfInvAt) anll) @ La1i (ws_preserveStep (! ws_setSet v))))))
		# Type safety: every state of every finite run from the boot of a validated module is well typed
		(theorem F pub ws_runTyped ((M B Args N S class))
			#"ws_valid M -> ws_fits M -> ws_stk (ws_rev (ws_params (ws_f0 M))) Args -> ws_steps M B N (ws_boot M Args) S -> ws_sty M (ws_rev (ws_results (ws_f0 M))) S"
			(mm1-proof
				(mm1-focus
					(let ((body (lambda (k) (list 'Lsyl (ws-proj k 5) 'anr))))
						(let
							((st (list 'mpbird (list 'Lsyl 'ws_sfStyEq (body 1)) '(Lsyl (Lmpd anr (sylc ws_bootTyped anll anlr)) anl))))
							(tac-bind
								(fresh (list 'exp (list 'exp (list '!! 'ws_runE 's 't 'k (list 'mpbid (list 'Lsyl 'ws_sfStyEq (body 2)) (list 'Lsyl '(bi1i ws_sfInvAt) (list 'sylc 'foldInduction (list 'Lsyl 'ws_sfStable st) (body 5))))))))
								mm1-refine-value))))))
		# Type safety: no state of a finite run is malformed, and each steps or is a typed success or a trap
		(theorem F pub ws_typeSafety ((M B Args N S X class) (bound k m set))
			#"ws_valid M -> ws_fits M -> ws_stk (ws_rev (ws_params (ws_f0 M))) Args -> ws_steps M B N (ws_boot M Args) S -> ~ S = ws_bad X /\ (ws_step M B S (ws_next M B S) \/ (E. k E. m (S = ws_ok k m /\ ws_stk (ws_rev (ws_results (ws_f0 M))) k)) \/ (E. m (S = ws_budget m \/ S = ws_bounds m)))"
			'(exp @ exp @ exp @ Lsyl (iand ws_notBad ws_progress) @ Lmpd anr @ Lmpd anlr @ Lmpd anllr @ Lsyl
				ws_runTyped an3l))
		(theorem F ws_sfMemInvCong ((M A B class)) #"A = B -> (ws_memInv M A <-> ws_memInv M B)"
			(mm1-proof (tac-bind (ws-cw '(ws_memInv M A) 'A) (lambda (%v9) (fresh %v9)))))
		(theorem F ws_sfMemCong ((S T class)) #"S = T -> ws_mem S = ws_mem T"
			(mm1-proof (tac-bind (ws-cc '(ws_mem S) 'S) (lambda (%v10) (fresh %v10)))))
		(theorem F ws_sfMemOf ((S C K V L F U Mem class)) #"S = ws_run C K V L F U Mem -> ws_mem S = Mem"
			'(mEqTrd ws_sfMemCong (La1i ws_getMem)))
		(theorem F ws_sfMemLive ((M Root S class)) #"ws_sty M Root S -> ws_live S -> ws_memInv M (ws_mem S)"
			'(eori
				(eori
					(eori
						(eori
							(!! eex k @ !! eex v @ !! eex u @ !! eex m @ a1d @ mpbird
								(Lsyl ws_sfMemInvCong (Lsyl ws_sfMemOf an4l)) anr)
							(!! eex k @ !! eex v @ !! eex u @ !! eex m @ a1d @ mpbird
								(Lsyl ws_sfMemInvCong (Lsyl ws_sfMemOf anll)) anr))
						(!! eex c @ !! eex k @ !! eex v @ !! eex ls @ !! eex fs @ !! eex u @ !! eex m @ !! eex
							l @ !! eex r @ !! eex g @ !! eex z @ !! eex a @ a1d @ mpbird
							(Lsyl ws_sfMemInvCong (Lsyl ws_sfMemOf an3l)) (Lsyl anr anllr)))
					(!! eex k @ !! eex m @ Lsyl absurd @ mtbird (Lsyl ws_liveCong anll) (La1i ws_okNotLive)))
				(!! eex m @ Lsyl absurd @ Lsyl
					(eori (mtbird ws_liveCong (La1i ws_budgetNotLive))
						(mtbird ws_liveCong (La1i ws_boundsNotLive))) anl)))
		(theorem F ws_sfOkClash ((K Mem T class) (P wff) (h #"~ ms mz = T")) #"ws_fst (ws_ok K Mem) = T -> P"
			'(Lsyl (absurd h) (mEqTrd (La1i (Teqcom ws_fstPr)) Lid)))
		(theorem F ws_sfNe10 () #"~ ms mz = mz"
			(mm1-proof (mm1-focus (tac-bind (mm1-refine (ws-ne 1 0)) mm1-refine-value))))
		(theorem F ws_sfNe12 () #"~ ms mz = ms (ms mz)"
			(mm1-proof (mm1-focus (tac-bind (mm1-refine (list 'mt 'Teqcom (ws-ne 2 1))) mm1-refine-value))))
		(theorem F ws_sfNe13 () #"~ ms mz = ms (ms (ms mz))"
			(mm1-proof (mm1-focus (tac-bind (mm1-refine (list 'mt 'Teqcom (ws-ne 3 1))) mm1-refine-value))))
		(theorem F ws_sfMemOk ((M Root K Mem class)) #"ws_sty M Root (ws_ok K Mem) -> ws_memInv M Mem"
			'(eori
				(eori
					(eori
						(eori
							(!! eex k @ !! eex v @ !! eex u @ !! eex m @ Lsyl (ws_sfOkClash ws_sfNe10)
								(Lsyl ws_sfTagRun an4l))
							(!! eex k @ !! eex v @ !! eex u @ !! eex m @ Lsyl (ws_sfOkClash ws_sfNe10)
								(Lsyl ws_sfTagRun anll)))
						(!! eex c @ !! eex k @ !! eex v @ !! eex ls @ !! eex fs @ !! eex u @ !! eex m @ !! eex
							l @ !! eex r @ !! eex g @ !! eex z @ !! eex a @ Lsyl (ws_sfOkClash ws_sfNe10)
							(Lsyl ws_sfTagRun an3l)))
					(!! eex k @ !! eex m @ mpbird
						(Lsyl ws_sfMemInvCong (Lsyl anr (Lsyl ws_prInj (Lsyl anr (Lsyl ws_prInj anll))))) anr))
				(!! eex m @ Lsyl
					(eori (Lsyl (ws_sfOkClash ws_sfNe12) ws_sfTagBudget)
						(Lsyl (ws_sfOkClash ws_sfNe13) ws_sfTagBounds)) anl)))
		# The memory instance keeps exactly `pages * 65536` octets on every run, with pages within the maximum
		(theorem F pub ws_runMem ((M B Args N S class))
			#"ws_valid M -> ws_fits M -> ws_stk (ws_rev (ws_params (ws_f0 M))) Args -> ws_steps M B N (ws_boot M Args) S -> ws_live S -> ws_memInv M (ws_mem S)"
			'(exp @ exp @ exp @ Lsyl ws_sfMemLive @ Lmpd anr @ Lmpd anlr @ Lmpd anllr @ Lsyl ws_runTyped an3l))
		(theorem F pub ws_runMemEnd ((M B Args N K Mem class))
			#"ws_valid M -> ws_fits M -> ws_stk (ws_rev (ws_params (ws_f0 M))) Args -> ws_steps M B N (ws_boot M Args) (ws_ok K Mem) -> ws_memInv M Mem"
			'(exp @ exp @ exp @ Lsyl ws_sfMemOk @ Lmpd anr @ Lmpd anlr @ Lmpd anllr @ Lsyl ws_runTyped an3l))
		(theorem F ws_sfMemSeq ((Mem class))
			#"ws_memOk Mem -> seq_of (ws_mBytes Mem) (pMul (ws_mPages Mem) ws_page) seq_univ"
			(fresh '(sylc seq_widen (bi1i seq_bytes) (La1i @ !! ax_gen x @ La1i (! seq_univAt x)))))
		(theorem F ws_sfStackCong ((S T class)) #"S = T -> ws_stack S = ws_stack T"
			(mm1-proof (tac-bind (ws-cc '(ws_stack S) 'S) (lambda (%v11) (fresh %v11)))))
		(theorem F ws_sfSeqN ((S N N2 V class)) #"N = N2 -> (seq_of S N V <-> seq_of S N2 V)"
			(mm1-proof (tac-bind (ws-cw '(seq_of S N V) 'N) (lambda (%v12) (fresh %v12)))))
		(theorem F ws_sfSeqK ((K K2 class))
			#"K = K2 -> (seq_of K (ws_len K) seq_univ <-> seq_of K2 (ws_len K2) seq_univ)"
			(mm1-proof (tac-bind (ws-cw '(seq_of K (ws_len K) seq_univ) 'K) (lambda (%v13) (fresh %v13)))))
		(theorem F ws_sfStkSeq ((A K class)) #"ws_stk A K -> seq_of K (ws_len K) seq_univ"
			'(mpbird (Lsyl ws_sfSeqN ws_stkLen) ws_stkSeq))
		(theorem F ws_sfStackTo ((S C K V L F U Mem A class))
			#"S = ws_run C K V L F U Mem -> ws_stk A K -> seq_of (ws_stack S) (ws_len (ws_stack S)) seq_univ"
			'(exp @ mpbird (Lsyl ws_sfSeqK @ mEqTrd (Lsyl ws_sfStackCong anl) (La1i ws_getStack))
				(Lsyl ws_sfStkSeq anr)))
		# The operand stack of a live well-typed state is a sequence
		(theorem F ws_sfStackSeq ((M Root S class))
			#"ws_sty M Root S -> ws_live S -> seq_of (ws_stack S) (ws_len (ws_stack S)) seq_univ"
			'(eori
				(eori
					(eori
						(eori
							(!! eex k @ !! eex v @ !! eex u @ !! eex m @ a1d @ sylc ws_sfStackTo an4l
								(Lsyl anr anll))
							(!! eex k @ !! eex v @ !! eex u @ !! eex m @ a1d @ sylc ws_sfStackTo anll anlr))
						(!! eex c @ !! eex k @ !! eex v @ !! eex ls @ !! eex fs @ !! eex u @ !! eex m @ !! eex
							l @ !! eex r @ !! eex g @ !! eex z @ !! eex a @ a1d @ sylc ws_sfStackTo an3l anr))
					(!! eex k @ !! eex m @ Lsyl absurd @ mtbird (Lsyl ws_liveCong anll) (La1i ws_okNotLive)))
				(!! eex m @ Lsyl absurd @ Lsyl
					(eori (mtbird ws_liveCong (La1i ws_budgetNotLive))
						(mtbird ws_liveCong (La1i ws_boundsNotLive))) anl)))
		(theorem F ws_sfAtCong ((S T class) (i b set)) #"S = T -> (bytes_at S i b <-> bytes_at T i b)"
			(mm1-proof (tac-bind (ws-cw '(bytes_at S i b) 'S) (lambda (%v14) (fresh %v14)))))
		(theorem F ws_sfAt0 ((S X T N V class) (h #"seq_of S N V") (hx #"ws_isSet X") (e #"S = seq_cons X T"))
			#"ws_at S mz = X"
			(fresh
				'(ax_mp (ws_natSet pZeroNat) @ !! eex i @ Lmpd (La1i hx) @ Lcom12 @ !! eex x @ Lcom12 @ exp @
					mEqTrd
					(sylc (ws_atVal h)
						(Lsyl (bi2i (ws_sfAtCong e)) @ Lsyl bytes_catL @ Lsyl (bi2i bytes_oneAt) @ iand anl
							anr) anl) anr)))
		# Zero fill on every run: when a reachable state grows the memory by `D` pages within the maximum, the
		# `D * 65536` new octets of the next state read 0
		(theorem F pub ws_runGrowZero
			((M B Args N S I Rc D K J class) (hv #"ws_valid M") (hf #"ws_fits M")
				(ha #"ws_stk (ws_rev (ws_params (ws_f0 M))) Args") (hs #"ws_steps M B N (ws_boot M Args) S")
				(hl #"ws_live S") (hc #"ws_code S = ws_cons (ws_inst ws_tGrow I) Rc")
				(hk #"ws_stack S = seq_cons D K") (hd #"pNat D")
				(hm #"ws_le (pAdd (ws_mPages (ws_mem S)) D) (ws_maxPages M)") (hj #"pNat J")
				(lt #"paLT J (pMul D ws_page)"))
			#"ws_at (ws_mBytes (ws_mem (ws_next M B S))) (pAdd (pMul (ws_mPages (ws_mem S)) ws_page) J) = mz"
			(let* ((v0 '(ws_sfAt0 (ws_sfStackSeq (ws_runTyped hv hf ha hs) hl) (ws_natSet hd) hk)))
				`(mEqTr
					(ws_atEq
						(ws_sndEq
							(mEqTr
								(ws_sfMemCong (mEqTr (ws_doGrow hl hc) (mEqTr (ws_ifF (mtbir (Teqeq1 hk) (ws_consNe (ws_natSet hd)))) (ws_ifT (mpbir (ws_leCong (pAddEq mEqId ,v0) mEqId) hm)))))
								(mEqTr ws_getMem (ws_grownEq mEqId ,v0)))) mEqId)
					(ws_grownNew (ws_sfMemSeq (anll (ws_runMem hv hf ha hs hl))) hd hj mEqId lt))))))
