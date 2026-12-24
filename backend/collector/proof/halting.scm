# The output comes to its end if the program does, by the premises of the simulation
(define-library (backend collector proof halting)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(backend object proof tac)
		(only (backend object proof simtac) V mps)
		(only (model yair link run) nil-set)
		(prefix (only (backend collector proof joined) F) backend/collector/proof/joined:)
		(prefix (only (backend amd64-bootstrap proof sim halts) F) backend/amd64-bootstrap/proof/sim/halts:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/halting"))
		(import-unit F backend/collector/proof/joined:F)
		(import-unit F backend/amd64-bootstrap/proof/sim/halts:F)
		(define (set-eq p) `(Lsyl (bi1i mSetEq) ,p))
		(define (sym p) `(opsSym ,p))
		# BODY with the 1st part of P, an E. X, added to the context
		(define (use-ex x p body) `(Lmpd ,p (Lcom12 (!! eex ,x (Lcom12 (exp ,body))))))
		(define silent-step `(sylc xElL (Lsyl xEq2 (Lsyl xEq1 ,(sym 'anr))) anlr))

		# --States that are sure to come to X
		(def F local cgsv_onward ((S X class) (a set) (dummy d set)) wff "A. d (iterEdge a d (abp_simQuiet S X) -> abp_simSure S X d)")
		(theorem F cgsv_onwardE ((S X class) (a d set)) #"cgsv_onward S X a /\ iterEdge a d (abp_simQuiet S X) -> abp_simSure S X d"
			(named '(imp (!! get d1 (bi1d (imeqd edgeR ahhSureC))))))
		(theorem F cgsv_sureOn ((S X class) (a set)) #"(a ec. X \/ abp_simLive S a) /\ cgsv_onward S X a -> abp_simSure S X a"
			(named `(iand
				(!! iald c1 (exp (Lmpd (Lsyl (!! ylHead t1) anr) (eord
					(exp (mpbird (Lsyl (oreqd xClel ahhLiveC) ,(set-eq 'anr)) (Lsyl anl anll)))
					(Lcom12 (!! eex t1 (Lcom12 (exp (Lsyl ahhSureE (iand (Lsyl cgsv_onwardE (iand (Lsyl anr anll) anrl)) anrr))))))))))
				(Lsyl (!! hlBackward y1) (!! iald y1 (exp ,(snd '(Lsyl cgsv_onwardE (iand anlr anr)))))))))
		(theorem F cgsv_sureNow ((S X class) (a set)) "a ec. X -> abp_simSure S X a"
			(named `(Lsyl cgsv_sureOn (iand orl (!! iald d1 (exp (sylc absurd ,(fst '(Lsyl (bi1i ahhQuietAt) anr)) anl)))))))

		# --By steps that are the only ones
		(theorem F cgsv_onlyStep ((S class) (a b d set)) #"iterEdge a b (obl_det S) /\ pr a (pr mz d) e. S -> d = b"
			(named `(!! opsUse e (La1i ,nil-set) ,(snd `(Lsyl obl_detOnly (iand anll ,silent-step))))))
		(theorem F cgsv_onlyLive ((S class) (a b set)) "iterEdge a b (obl_det S) -> abp_simLive S a"
			(named `(iand obl_detNoUb (!! iald e1 (!! iald d1 (exp ,(fst '(Lsyl obl_detOnly Lid))))))))
		(theorem F cgsv_sureBack ((S X class) (a b set)) #"iterEdge a b (obl_det S) /\ abp_simSure S X b -> abp_simSure S X a"
			(named `(Lsyl cgsv_sureOn (iand (orrd (Lsyl cgsv_onlyLive anl)) (!! iald d1 (exp
				(mpbird (Lsyl ahhSureC ,(set-eq `(Lsyl cgsv_onlyStep (iand anll ,(snd '(Lsyl (bi1i ahhQuietAt) anr)))))) anlr)))))))
		(def F local cgsv_back ((S X class) (a set) (dummy v set)) class "{v | abp_simSure S X v -> abp_simSure S X a}")
		(theorem F cgsv_backAt ((S X class) (a b set)) "b ec. cgsv_back S X a <-> (abp_simSure S X b -> abp_simSure S X a)"
			(named '(!! mBeta v1 (imeq1d ahhSureC))))
		(theorem F cgsv_backStep ((S X class) (a set) (bound v w set))
			#"(T. /\ v ec. cgsv_back S X a) /\ iterEdge v w (obl_det S) -> w ec. cgsv_back S X a"
			'(Lsyl (bi2i cgsv_backAt) (exp (Lmpd (Lsyl cgsv_sureBack (iand anlr anr)) (Lsyl (bi1i cgsv_backAt) (Lsyl anr anll))))))
		(theorem F cgsv_sureRuns ((S X class) (a b set)) "obl_runs S a b -> abp_simSure S X b -> abp_simSure S X a"
			(named '(!! opsUse n Lid (Lsyl (bi1i cgsv_backAt) (Lsyl (!! xReach v w cgsv_backStep)
				(iand (iand (La1i tru) (Lsyl (bi2i cgsv_backAt) (La1i Lid))) anr))))))

		# --To the states that T relates to B, which is Q
		(theorem F cgsv_sureExpand ((S T class) (c b q set)) #"pr c b e. obl_expand S T /\ q = b -> abp_simSure S (abp_simTo T q) c"
			(named (use-ex 'a1 '(Lsyl (bi1i (!! obl_expandAt a1)) anl)
				`(Lmpd (Lsyl cgsv_sureNow (Lsyl (bi2i ahhToAt) (sylc xElL (Lsyl xEq2 ,(sym 'anlr)) anrr))) (Lsyl cgsv_sureRuns anrl)))))
		(theorem F cgsv_ahead ((S1 S2 T class) (c d set)) "pr c d e. obl_expand S1 T -> abp_simAhead S1 S2 T c d"
			(named `(!! xPut q ,V (iand (Lsyl abp_simSilent0 anr) (orld (Lsyl cgsv_sureExpand Lid))))))
		(theorem F cgsv_waitsStep ((S T class) (a b set) (bound e c set))
			#"cgm_waits S T a b -> pr a (pr e c) e. S -> e = mz /\ pr c b e. obl_expand S T"
			(named '(Lsyl (!! eal c) (Lsyl (!! eal e) (Lsyl anr (!! cgm_waitsIs e c p))))))
		(theorem F cgsv_waitsNext ((S T class) (a b set) (bound d set)) #"cgm_waits S T a b /\ pr a (pr mz d) e. S -> pr d b e. obl_expand S T"
			(named `(!! opsUse e (La1i ,nil-set) ,(snd `(Lmpd ,silent-step (Lsyl (!! cgsv_waitsStep e d) anll))))))
		(theorem F cgsv_sureWaits ((S T class) (a b q w set)) #"(obl_runs S a w /\ cgm_waits S T w b) /\ q = b -> abp_simSure S (abp_simTo T q) a"
			(named `(Lmpd
				(Lsyl cgsv_sureOn (iand
					(orrd (iand (Lsyl cgm_waitsUb anlr) (!! iald e1 (!! iald d1 (exp ,(fst '(Lmpd anr (Lsyl (!! cgsv_waitsStep e1 d1) (Lsyl anr anll)))))))))
					(!! iald d1 (exp (Lsyl cgsv_sureExpand (iand
						(Lsyl (!! cgsv_waitsNext d1) (iand (Lsyl anr anll) ,(snd '(Lsyl (bi1i ahhQuietAt) anr)))) anlr))))))
				(Lsyl cgsv_sureRuns anll))))

		# --The simulation
		(define out "(yb_step P D)")
		(define source "(yo_step Q)")
		(theorem F cgsv_begins ((G wff) (P D Q T class) (bound a b c e m w set) (st #"G -> E. b b ec. yo_start Q /\ E. a a ec. yb_start P")
				(la #"G -> a ec. yb_start P /\ b ec. yo_start Q -> E. w (obl_runs (yb_step P D) a w /\ (~ run_ub (yb_step P D) w /\ A. e A. c (pr w (pr e c) e. yb_step P D -> e = mz /\ pr c b e. obl_expand (yb_step P D) T)))"))
			(string-append #"G -> m ec. yb_start P -> E. b (b ec. yo_start Q /\ abp_simAhead " out " " source " T m b)")
			(named `(exp (!! opsUse a (La1i ,V) (Lmpd (Lsyl anl (Lsyl st anll)) (!! eximd b (exp (iand anr
				,(use-ex 'w (mps 'la (up 3) `(iand (mpbird (Lsyl xClel ,(set-eq (at 3 2))) ,(at 3 1)) anr))
					`(!! xPut q ,V (iand (Lsyl abp_simSilent0 anr) (orld
						(mpbid (Lsyl ahhSureC ,(set-eq (at 5 2))) (Lsyl cgsv_sureWaits (iand anlr anr)))))))))))))))
		(theorem F cgsv_stuck ((G wff) (P D Q T class) (bound b c d e m t set) (en "G -> pr m b e. T -> b = mz -> m = mz")
				(me #"G -> pr m b e. T -> pr b t e. yo_step Q -> ~ run_ub (yb_step P D) m /\ A. e A. c (pr m (pr e c) e. yb_step P D -> E. d (pr b (pr e d) e. yo_step Q /\ pr c d e. obl_expand (yb_step P D) T))"))
			(string-append "G -> pr m b e. T -> run_ub " out " m -> run_ub " source " b")
			(named `(exp (exp (Lsyl (!! cgm_stuckAt m b t en) (iand (iand anl (Lsyl cgm_ubNeOf anr))
				(mtd (Lsyl notnot1 anr) (Lcom12 (!! eex t (Lcom12 (exp ,(fst (mps 'me (up 3) (at 3 1) 'anr)))))))))))))
		(theorem F cgsv_moves ((G wff) (P D Q T class) (bound b c d e m t set) (en "G -> pr m b e. T -> b = mz -> m = mz")
				(me #"G -> pr m b e. T -> pr b t e. yo_step Q -> ~ run_ub (yb_step P D) m /\ A. e A. c (pr m (pr e c) e. yb_step P D -> E. d (pr b (pr e d) e. yo_step Q /\ pr c d e. obl_expand (yb_step P D) T))"))
			(string-append "G -> pr m b e. T -> pr m (pr e c) e. " out " -> E. d (pr b (pr e d) e. " source #" /\ abp_simAhead " out " " source #" T c d) \/ run_ub " source " b")
			(named `(exp (exp (casesda
				(imp (Lcom12 (!! eex t (Lcom12 (exp (orld
					(Lmpd (Lmpd ,(at 3 2) (Lsyl (!! eal c) (Lsyl (!! eal e) ,(snd (mps 'me (up 3) (at 3 1) 'anr)))))
						(La1i (!! eximi d (iand anl (Lsyl cgsv_ahead anr)))))))))))
				(orrd (Lsyl (!! cgm_stuckAt m b t en) (iand (iand anll (Lsyl obl_stepNe anlr)) anr))))))))
		(theorem F pub cgm_joinedHalts ((G wff) (P D Q T H class) (bound a b c d e m t w set) (nil "mz e. H")
				(st #"G -> E. b b ec. yo_start Q /\ E. a a ec. yb_start P")
				(la #"G -> a ec. yb_start P /\ b ec. yo_start Q -> E. w (obl_runs (yb_step P D) a w /\ (~ run_ub (yb_step P D) w /\ A. e A. c (pr w (pr e c) e. yb_step P D -> e = mz /\ pr c b e. obl_expand (yb_step P D) T)))")
				(en "G -> pr m b e. T -> b = mz -> m = mz")
				(me #"G -> pr m b e. T -> pr b t e. yo_step Q -> ~ run_ub (yb_step P D) m /\ A. e A. c (pr m (pr e c) e. yb_step P D -> E. d (pr b (pr e d) e. yo_step Q /\ pr c d e. obl_expand (yb_step P D) T))")
				(halts "G -> yl_halts (yo_start Q) (yo_step Q) H"))
			"G -> yl_halts (yb_start P) (yb_step P D) H"
			'(!! abp_simHalts m b c d e nil (!! cgsv_begins a b c e m w st la) (!! cgsv_stuck b c d e m t en me) (!! cgsv_moves b c d e m t en me) halts))
		))
