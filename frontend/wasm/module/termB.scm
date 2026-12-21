# Transpiled once from R3.1.3/fg/termB.mm1 at 53d8059; this is the source
(define-library (frontend wasm module termB)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (frontend wasm module termA) F) frontend/wasm/module/termA:)
		(rename (only (frontend wasm tactic rules) top-cw) (top-cw ws-cw))
		(only (model yair irTyping) irt-app irt-pj irt-up))
	(export F fgt-p)
	(begin
		(define F (unit "frontend/wasm/module/termB"))
		(import-unit F frontend/wasm/module/termA:F)
		# Source progress, the inductions: outer on the remaining length `J` of the given WASM run (states at index `K` with
		# `K + J = N`), inner on the phase rank of the tracked configuration inside one WASM step
		# Every configuration of rank `N` tracked for `S` and reachable from `c0` reaches the exit
		(def F local fgt_inner ((M B D S R class) (c0 bit set) (N class) (dummy d set)) wff
			#"A. d (fg_rk d N -> fg_in M B D S d -> yReach (ir_machine word_V (fe_prog M)) c0 d -> fgt_goal M R c0 bit)")
		(def F local fgt_ih ((M B D S R N0 class) (c0 bit set) (dummy r set)) wff
			#"A. r (pNat r -> ms r = N0 -> fgt_inner M B D S R c0 bit r)")
		# States at index `k` of the run with `J` steps left
		(def F local fgt_outer ((M B D Args R N J class) (c0 bit set) (dummy k n s set)) wff
			#"A. k A. s (pNat k -> pAdd k J = N -> ws_iter M B k (ws_boot M Args) s -> A. n (pNat n -> fgt_inner M B D s R c0 bit n))")
		(define (fgt-p n i k) (irt-up k (irt-pj n i)))
		(theorem F fgt_innerN ((M B D S R N N2 class) (c0 bit set))
			#"N = N2 -> (fgt_inner M B D S R c0 bit N <-> fgt_inner M B D S R c0 bit N2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (ws-cw '(fgt_inner M B D S R c0 bit N) 'N))))
		(theorem F fgt_innerS ((M B D S S2 R N class) (c0 bit set))
			#"S = S2 -> (fgt_inner M B D S R c0 bit N <-> fgt_inner M B D S2 R c0 bit N)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30 aux31 aux32 aux33 aux34 aux35 aux36 aux37) (ws-cw '(fgt_inner M B D S R c0 bit N) 'S))))
		(theorem F fgt_outerJ ((M B D Args R N J J2 class) (c0 bit set))
			#"J = J2 -> (fgt_outer M B D Args R N J c0 bit <-> fgt_outer M B D Args R N J2 c0 bit)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (ws-cw '(fgt_outer M B D Args R N J c0 bit) 'J))))
		(theorem F fgt_runEx ((Pc Dm class) (d set) (bound o set)) #"~ yBad Pc Dm d -> E. o yRun Pc d o"
			'(Lsyl dne (con3 orr)))
		(theorem F fgt_resD ((M K class) (a b set)) #"a =s b -> (fe_res M K a <-> fe_res M K b)"
			'(!! exeqd v @ !! exeqd sp @ !! exeqd fp @ !! exeqd cp @ !! exeqd u @ !! exeqd w @ aneq1d @
				Lsyl Teqeq1 (bi2i mSetEq)))
		# The goal at a configuration given as a free variable
		(theorem F fgt_goalRe ((M R class) (c0 bit x set) (bound o set))
			#"yReach (ir_machine word_V (fe_prog M)) c0 x -> yRun (ir_machine word_V (fe_prog M)) x o -> yExit word_V o bit -> (bit = mz -> fe_res M R x) -> fgt_goal M R c0 bit"
			(mm1-proof
				(let* ((cx '(Lsyl (bi1i mSetEq) anr)))
					(refine
						`(exp
							(exp
								(exp (!! fgl_fEx1 aux1 (La1i ws_setSet) (Lsyl (!! iex o) (iand (iand (iand (mpbird (Lsyl reachCongR ,cx) (Lsyl ,(irt-pj 4 1) anl)) (mpbird (Lsyl runCongC ,cx) (Lsyl ,(irt-pj 4 2) anl))) (Lsyl ,(irt-pj 4 3) anl)) (exp (mpbird (Lsyl fgt_resD (Lsyl ,cx anl)) (Lmpd anr (Lsyl ,(irt-pj 4 4) anll))))))))))))))
		# A jump inside the step: the target has the next lower rank, the inner hypothesis applies
		(theorem F fgt_cSameAt ((M B D S R N0 class) (c0 bit d set) (bound e r r2 set))
			#"fgt_ih M B D S R N0 c0 bit -> fg_rk d N0 -> fg_in M B D S e -> yReach (ir_machine word_V (fe_prog M)) c0 e -> pNat r -> fg_rk e r -> fg_rk e r2 -> fg_rk d (ms r2) -> fgt_goal M R c0 bit"
			(mm1-proof
				(let* ((p (lambda (i) (irt-pj 8 i))))
					(let*
						((eq
								(list 'mEqTrd (list 'Tsuceqd (list 'opsSym (list 'sylc 'fgt_rkFun (p 7) (p 6)))) (list 'opsSym (list 'sylc 'fgt_rkFun (p 2) (p 8))))))
						(refine
							`(exp
								(exp (exp (exp (exp (exp (exp (Lmpd ,(p 4) (Lmpd ,(p 3) (Lmpd ,(p 6) (Lsyl (!! eal e) (Lmpd ,eq (Lmpd ,(p 5) (Lsyl (!! eal r) ,(p 1))))))))))))))))))))
		(theorem F fgt_cSame ((M B D S R N0 class) (c0 bit d set) (bound e set))
			#"fg_hyp M B D -> fgt_ih M B D S R N0 c0 bit -> fg_rk d N0 -> fg_in M B D S e -> fg_dn e d -> yReach (ir_machine word_V (fe_prog M)) c0 e -> fgt_goal M R c0 bit"
			`(exp @ exp @ exp @ exp @ exp @ Lmpd (sylc fgt_rkIn ,(irt-pj 6 1) ,(irt-pj 6 4)) @ !! sem_eexd aux1 @
				exp @ Lmpd (Lsyl ,(irt-pj 6 5) anl) @ !! sem_eexd aux2 @ exp
				,(irt-app 'fgt_cSameAt (fgt-p 6 2 2) (fgt-p 6 3 2) (fgt-p 6 4 2) (fgt-p 6 6 2)
					'(Lsyl anl (Lsyl anr anl)) '(Lsyl anr (Lsyl anr anl)) '(Lsyl anl anr) '(Lsyl anr anr))))
		# Instances of the outer hypothesis at class index and state
		(theorem F fgt_outerAt ((M B D Args R N J K S class) (c0 bit set) (bound n set))
			#"fgt_outer M B D Args R N J c0 bit -> ws_isSet K -> ws_isSet S -> pNat K -> pAdd K J = N -> ws_iter M B K (ws_boot M Args) S -> pNat n -> fgt_inner M B D S R c0 bit n"
			(mm1-proof
				(let* ((p (lambda (i) (fgt-p 7 i 2))) (kK '(Lsyl anr anl)) (sS 'anr))
					(refine
						`(exp
							(exp
								(exp (exp (exp (exp (Lmpd ,(irt-pj 7 2) (!! sem_eexd k (exp (Lmpd (Lsyl ,(irt-pj 7 3) anl) (!! sem_eexd s (exp (mpbid (Lsyl fgt_innerS ,sS) (Lmpd ,(p 7) (Lsyl (!! eal n) (Lmpd (mpbird (bitrd (Lsyl fgt_iterK ,kK) (Lsyl fgt_iterT ,sS)) ,(p 6)) (Lmpd (mEqTrd (Lsyl Taddeq1 ,kK) ,(p 5)) (Lmpd (mpbird (Lsyl bNatCong ,kK) ,(p 4)) (Lsyl (!! eal s) (Lsyl (!! eal k) ,(p 1)))))))))))))))))))))))))
		# A jump to the successor state: the outer hypothesis applies one index later
		(theorem F fgt_cNext ((M B D Args R N J K S class) (c0 bit set) (bound e set))
			#"fg_hyp M B D -> pNat K -> pNat J -> pAdd K (ms J) = N -> ws_iter M B K (ws_boot M Args) S -> fgt_outer M B D Args R N J c0 bit -> fg_in M B D (ws_next M B S) e -> yReach (ir_machine word_V (fe_prog M)) c0 e -> fgt_goal M R c0 bit"
			(mm1-proof
				(let* ((p (lambda (i) (fgt-p 8 i 1))))
					(let* ((il (list 'Lsyl 'fgo_inLive (p 7))))
						(let*
							((inner (irt-app 'fgt_outerAt (p 6) (list 'Lsyl 'ws_natSet (list 'Lsyl 'pSuccNat (p 2))) (list 'Lsyl 'anl il) (list 'Lsyl 'pSuccNat (p 2)) (list 'mEqTrd (list 'DaddS1 (p 2) (p 3)) (list 'mEqTrd (list 'opsSym (list 'DaddS2 (p 2) (p 3))) (p 4))) (list 'sylc 'ws_iterSucc (p 5) (list 'Lsyl 'anl il)) '(Lsyl anl anr))))
							(refine
								`(exp (exp (exp (exp (exp (exp (exp (Lmpd (sylc fgt_rkIn ,(irt-pj 8 1) ,(irt-pj 8 7)) (!! sem_eexd aux1 (exp (Lmpd ,(p 8) (Lmpd ,(p 7) (Lmpd (Lsyl anr anr) (Lsyl (!! eal e) ,inner))))))))))))))))))))
		# One configuration of the inner induction: take its outcome and follow the jump or exit
		(theorem F fgt_core ((M B D Args R N T J K S N0 class) (c0 bit set) (bound d set))
			#"fg_hyp M B D -> ws_iter M B N (ws_boot M Args) T -> fgt_end R T bit -> pNat K -> pNat J -> pAdd K (ms J) = N -> ws_iter M B K (ws_boot M Args) S -> fgt_outer M B D Args R N J c0 bit -> fgt_ih M B D S R N0 c0 bit -> fg_rk d N0 -> fg_in M B D S d -> yReach (ir_machine word_V (fe_prog M)) c0 d -> fgt_goal M R c0 bit"
			(mm1-proof
				(let*
					((ok (list 'sylc 'fgo_okIn (irt-pj 12 1) (irt-pj 12 11)))
						(p (lambda (i k) (fgt-p 12 i k))))
					(let*
						((reach
								`(sylc fe_reachStep ,(p 12 2) (Lsyl (!! iex o) (iand (Lsyl anr anl) (Lsyl anl anr))))))
						(let*
							((bj (list 'exp (list 'Lmpd 'anr (list 'Lsyl (list '!! 'sem_eexd 'e (list 'exp (list 'Lmpd '(Lsyl anr anr) (list 'eord (list 'exp (irt-app 'fgt_cSame (p 1 3) (p 9 3) (p 10 3) '(Lsyl anl anr) '(Lsyl anr anr) (list 'Lsyl reach 'anl))) (list 'exp (irt-app 'fgt_cNext (p 1 3) (p 4 3) (p 5 3) (p 6 3) (p 7 3) (p 8 3) 'anr (list 'Lsyl reach 'anl))))))) 'anl))))
								(be1 (list 'exp (irt-app 'fgt_leaf1 (p 4 2) (p 7 2) (p 5 2) (p 6 2) (p 2 2) (p 3 2) '(Lsyl anr anr) (p 12 2) '(Lsyl anr anl) '(Lsyl anl anr))))
								(be0 (list 'exp (list 'Lmpd '(Lsyl anr anr) (list 'Lsyl (list '!! 'sem_eexd 'k (list '!! 'sem_eexd 'm (list 'exp (irt-app 'fgt_leaf0 (p 4 3) (p 7 3) (p 5 3) (p 6 3) (p 2 3) (p 3 3) '(Lsyl anl anr) '(Lsyl anr anr) (p 12 3) '(Lsyl anr (Lsyl anl anl)) '(Lsyl anr anl))))) '(iand anl (Lsyl anl anr)))))))
							(with-dummies (aux1 aux2 aux3 aux4)
								(list 'exp (list 'exp (list 'exp (list 'exp (list 'exp (list 'exp (list 'exp (list 'exp (list 'exp (list 'exp (list 'exp (list 'Lmpd (list 'Lsyl 'fgt_runEx (list 'Lsyl 'anl ok)) (list '!! 'sem_eexd 'o (list 'exp (list 'Lmpd (list 'Lmpd 'anr (list 'Lsyl '(!! eal o) (list 'Lsyl 'anr (list 'Lsyl ok 'anl)))) (list 'eord (list 'eord bj be1) be0))))))))))))))))))))))
		(theorem F fgt_innerAt ((M B D Args R N T J K S N0 class) (c0 bit set))
			#"fg_hyp M B D -> ws_iter M B N (ws_boot M Args) T -> fgt_end R T bit -> pNat K -> pNat J -> pAdd K (ms J) = N -> ws_iter M B K (ws_boot M Args) S -> fgt_outer M B D Args R N J c0 bit -> fgt_ih M B D S R N0 c0 bit -> fgt_inner M B D S R c0 bit N0"
			(mm1-proof
				(let* ((p (lambda (i) (fgt-p 9 i 3))))
					(refine
						`(exp
							(exp
								(exp (exp (exp (exp (exp (exp (!! iald d (exp (exp (exp ,(irt-app 'fgt_core (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7) (p 8) (p 9) '(Lsyl anr (Lsyl anl anl)) '(Lsyl anr anl) 'anr)))))))))))))))))
		# Inner induction on the rank
		(theorem F fgt_innerAll ((M B D Args R N T J K S Nn class) (c0 bit set))
			#"fg_hyp M B D -> ws_iter M B N (ws_boot M Args) T -> fgt_end R T bit -> pNat K -> pNat J -> pAdd K (ms J) = N -> ws_iter M B K (ws_boot M Args) S -> fgt_outer M B D Args R N J c0 bit -> pNat Nn -> fgt_inner M B D S R c0 bit Nn"
			(mm1-proof
				(let* ((b (lambda (i) (irt-pj 8 i))) (s (lambda (i) (fgt-p 8 i 2))))
					(refine
						`(exp
							(exp
								(exp (exp (exp (exp (exp (!! interpIndD aux1 aux2 fgt_innerN fgt_innerN fgt_innerN fgt_innerN ,(irt-app 'fgt_innerAt (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8) '(!! iald r (exp (exp (sylc absurd (Lsyl pPeano1 (Lsyl anr anl)) anr))))) (exp ,(irt-app 'fgt_innerAt (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) `(!! iald r (exp (exp (mpbird (Lsyl fgt_innerN (mpbid (sylc pPeano2 (Lsyl anr anl) ,(irt-up 3 'anr)) anr)) ,(irt-up 2 'anr)))))))))))))))))))
		# Outer induction on the steps left
		(theorem F fgt_outerBase ((M B D Args R N T class) (c0 bit set))
			#"fg_hyp M B D -> ws_iter M B N (ws_boot M Args) T -> fgt_end R T bit -> fgt_outer M B D Args R N mz c0 bit"
			(mm1-proof
				(let* ((pk (irt-up 6 'anr)) (add (irt-up 5 'anr)) (it (irt-up 4 'anr)) (in '(Lsyl anr anl)))
					(let* ((kN (list 'mEqTrd (list 'opsSym (list 'Dadd02 pk)) add)))
						(let*
							((ts (list 'sylc 'ws_iterUnique (fgt-p 3 2 7) (list 'mpbid (list 'Lsyl 'fgt_iterK kN) it))))
							(refine
								`(exp (exp (!! iald k (!! iald s (exp (exp (exp (!! iald n (exp (!! iald d (exp (exp (exp (sylc absurd (Lsyl fgt_endNL ,(fgt-p 3 3 7)) (mpbird (Lsyl fgt_liveC ,ts) (Lsyl anr (Lsyl fgo_inLive ,in)))))))))))))))))))))))
		(theorem F fgt_outerStep ((M B D Args R N T J class) (c0 bit set))
			#"fg_hyp M B D -> ws_iter M B N (ws_boot M Args) T -> fgt_end R T bit -> pNat J -> fgt_outer M B D Args R N J c0 bit -> fgt_outer M B D Args R N (ms J) c0 bit"
			(mm1-proof
				(let* ((p (lambda (i) (fgt-p 5 i 3))))
					(refine
						`(exp
							(exp
								(exp (exp (!! iald k (!! iald s (exp (exp (exp (!! iald n ,(irt-app 'fgt_innerAll (p 1) (p 2) (p 3) (irt-up 2 'anr) (p 4) '(Lsyl anr anl) 'anr (p 5))))))))))))))))
		(theorem F fgt_outerAll ((M B D Args R N T J class) (c0 bit set))
			#"fg_hyp M B D -> ws_iter M B N (ws_boot M Args) T -> fgt_end R T bit -> pNat J -> fgt_outer M B D Args R N J c0 bit"
			`(exp @ exp @ !! interpIndD aux1 aux2 fgt_outerJ fgt_outerJ fgt_outerJ fgt_outerJ
				,(irt-app 'fgt_outerBase (irt-pj 3 1) (irt-pj 3 2) (irt-pj 3 3))
				(exp
					,(irt-app 'fgt_outerStep (fgt-p 3 1 2) (fgt-p 3 2 2) (fgt-p 3 3 2) '(Lsyl anr anl)
						'anr))))
		# From the host entry: boot traps at once, or its first configuration starts the outer induction at index 0
		(theorem F fgt_entry ((M B D Args R N T class) (c0 w bit set))
			#"fg_hyp M B D -> fg_stk (ws_params (fe_fn M mz)) Args -> fe_world word_V (fe_prog M) B w -> fe_mentry M Args c0 w -> ws_iter M B N (ws_boot M Args) T -> pNat N -> fgt_end R T bit -> fgt_goal M R c0 bit"
			(mm1-proof
				(let*
					((en (irt-app 'fg_okEntry (irt-pj 7 1) (irt-pj 7 2) (irt-pj 7 3) (irt-pj 7 4)))
						(p (lambda (i k) (fgt-p 7 i k))))
					(let*
						((inb '(Lsyl orl (Lsyl orl (Lsyl orl (Lsyl anr anr)))))
							(reach
								'(sylc fe_reachStep (La1i reachRefl) (Lsyl (!! iex o) (iand (Lsyl anr anl) (Lsyl anl anr))))))
						(let*
							((inner (irt-app 'fgt_outerAt (irt-app 'fgt_outerAll (p 1 3) (p 5 3) (p 7 3) (p 6 3)) '(La1i (ws_natSet pZeroNat)) (list 'Lsyl 'anl (list 'Lsyl 'fgo_inLive (list 'Lsyl inb 'anl))) '(La1i pZeroNat) (list 'Dadd01 (p 6 3)) (list 'Lsyl 'ws_iterZero (list 'Lsyl 'anl (list 'Lsyl 'fgo_inLive (list 'Lsyl inb 'anl)))) '(Lsyl anl anr)))
								(bb '(Lsyl anr anr)))
							(let*
								((tb (irt-app 'fgt_tEq (list 'mpbird (list 'noteqd (list 'Lsyl 'fgt_liveC bb)) '(La1i ws_boundsNotLive)) '(La1i pZeroNat) (list 'Lsyl 'ws_iterZero (list 'mpbird (list 'Lsyl 'fgt_setC bb) '(La1i (ws_prSet (ws_natSet (pSuccNat (pSuccNat (pSuccNat pZeroNat)))) (ws_natSet pZeroNat))))) (p 6 2) (list 'mpbird (list 'Lsyl 'fgt_iterK (list 'Dadd01 (p 6 2))) (p 5 2)))))
								(with-dummies (aux1 aux2 aux3) `(exp (exp (exp (exp (exp (exp (Lmpd (Lsyl fgt_runEx (Lsyl anl ,en)) (!! sem_eexd o (exp (Lmpd (Lmpd anr (Lsyl (!! eal o) (Lsyl anr (Lsyl ,en anl)))) (eord (exp (Lmpd anr (Lsyl (!! sem_eexd e (exp (Lmpd (sylc fgt_rkIn ,(p 1 2) ,inb) (!! sem_eexd r (exp (Lmpd (Lsyl ,reach anl) (Lmpd (Lsyl ,inb anl) (Lmpd (Lsyl anr anr) (Lsyl (!! eal e) ,inner))))))))) anl))) (exp (Lmpd ,(p 7 2) (eord (exp (Lmpd (Lsyl anr anr) (Lsyl (sem_eexd (exp (sylc absurd (La1i fgt_okBounds) (mEqTrd (sylc Teqtr3 anr (Lsyl ,tb anl)) (Lsyl ,bb anl))))) anl))) (exp ,(irt-app 'fgt_goalRe '(La1i reachRefl) '(Lsyl anr (Lsyl anl anl)) '(sylc fgt_exit1 (Lsyl anl anr) (Lsyl anl (Lsyl anr anl))) '(exp (sylc absurd (La1i fgt_u1Ne) (sylc Teqtr3 (Lsyl anl (Lsyl anr anl)) anr))))))))))))))))))))))))))))
