# The simulation from what holds at the start and at each related state
(define-library (backend collector proof joined)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(prefix (only (backend object proof runs) F) backend/object/proof/runs:)
		(prefix (only (model yair bottom low) F) model/yair/bottom/low:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/joined"))
		(import-unit F backend/object/proof/runs:F)
		(import-unit F model/yair/bottom/low:F)
		(define str string-append)

		# --The relation, and before it the states that wait for an answer
		# its first part is `~ run_ub S A`, which is on sets only
		(def F local cgm_waits ((S T A B class) (dummy e c p set)) wff
			#"~ (~ A = mz /\ ~ E. p pr A p e. S) /\ A. e A. c (pr A (pr e c) e. S -> e = mz /\ pr c B e. obl_expand S T)")
		(define F (congr-lemmas F '((cgm_waits 4 #t))))
		(define also-is #"pr a b e. T \/ cgm_waits S T a b")
		(def F local cgm_also ((S T class) (dummy a b set)) class (str "relationClass a b (" also-is ")"))
		(define (also-congr a b) `(oreqd (Lsyl obl_elL (sylc xPairEq ,a ,b)) ,(congr 'congr_cgm_waits same same a b)))
		(theorem F cgm_alsoI ((S T class) (a b set) (bound a1 b1 set)) (str also-is " -> pr a b e. cgm_also S T")
			`(Lsyl (!! xRelI a1 b1 ,V ,V) (!! xPut a1 ,V (!! xPut b1 ,V (iand (iand anlr anr) (mpbird ,(also-congr 'anlr 'anr) ,(up 2)))))))
		(theorem F cgm_alsoE ((S T class) (a b set) (bound a1 b1 set)) (str "pr a b e. cgm_also S T -> " also-is)
			`(Lsyl (!! eex a1 (!! eex b1 (mpbid ,(also-congr 'anll 'anlr) anr))) (!! xRelE a1 b1 ,V ,V)))
		(theorem F cgm_alsoEnds ((S T class) (c b set)) "pr c b e. obl_expand S T -> pr c b e. obl_expand S (cgm_also S T)"
			(named '(!! obl_moreEnds a (Lsyl (!! cgm_alsoI a1 b1) orl))))
		(theorem F cgm_waitsIs ((S T A B class) (bound e c p set))
			#"cgm_waits S T A B -> ~ (~ A = mz /\ ~ E. p pr A p e. S) /\ A. e A. c (pr A (pr e c) e. S -> e = mz /\ pr c B e. obl_expand S T)" 'Lid)
		(theorem F cgm_waitsAt ((S T class) (a b set) (bound e c set)) "cgm_waits S T a b -> pr a (pr e c) e. S -> e = mz /\\ pr c b e. obl_expand S (cgm_also S T)"
			(named '(syl6 (iand anl (Lsyl cgm_alsoEnds anr)) (Lsyl (!! eal c) (Lsyl (!! eal e) (Lsyl anr (!! cgm_waitsIs e c p)))))))

		(define out "(yb_step P D)")
		(define source "(yo_step Q)")
		(define related (str "(cgm_also " out " T)"))
		(theorem F cgm_begins ((G wff) (P D Q T class) (bound a b c e w set)
				(st #"G -> E. b b ec. yo_start Q /\ E. a a ec. yb_start P")
				(la #"G -> a ec. yb_start P /\ b ec. yo_start Q -> E. w (obl_runs (yb_step P D) a w /\ (~ run_ub (yb_step P D) w /\ A. e A. c (pr w (pr e c) e. yb_step P D -> e = mz /\ pr c b e. obl_expand (yb_step P D) T)))"))
			(str "G -> a ec. yb_start P -> E. b (b ec. yo_start Q /\\ pr a b e. obl_expand " out " " related ")")
			(named `(exp (Lmpd (Lsyl anl (Lsyl st anl)) (!! eximd b (exp (iand anr
				(Lsyl (bi2i (!! obl_expandAt w)) (Lmpd ,(mps 'la (up 2) '(iand anlr anr)) (La1i (!! eximi w (iand anl (Lsyl (!! cgm_alsoI a1 b1) (orrd anr))))))))))))))
		(theorem F cgm_ubNe ((S class) (a set) (bound p set)) #"~ a = mz /\ ~ E. p pr a p e. S -> ~ a = mz" 'anl)
		(theorem F cgm_ubNeOf ((S class) (a set)) "run_ub S a -> ~ a = mz" (named '(!! cgm_ubNe p)))
		(theorem F cgm_waitsUb ((S T class) (a b set)) "cgm_waits S T a b -> ~ run_ub S a" (named '(Lsyl anl (!! cgm_waitsIs e c p))))
		# the program is stuck where it has no step, as it is not at its end
		(theorem F cgm_stuckAt ((G wff) (Q T class)(bound m b p set) (en "G -> pr m b e. T -> b = mz -> m = mz"))
			(str "((G /\\ pr m b e. T) /\\ ~ m = mz) /\\ ~ E. p pr b p e. " source " -> run_ub " source " b")
			`(iand (mtd anlr (exp ,(mps 'en (up 4) (snd (up 3)) 'anr))) anr))
		(theorem F cgm_stuck ((G wff) (P D Q T class) (bound b c d e m t set) (en "G -> pr m b e. T -> b = mz -> m = mz")
				(me #"G -> pr m b e. T -> pr b t e. yo_step Q -> ~ run_ub (yb_step P D) m /\ A. e A. c (pr m (pr e c) e. yb_step P D -> E. d (pr b (pr e d) e. yo_step Q /\ pr c d e. obl_expand (yb_step P D) T))"))
			(str "G -> pr m b e. " related " -> run_ub " out " m -> run_ub " source " b")
			(named `(exp (exp (Lmpd (Lsyl (!! cgm_alsoE a1 b1) anlr) (eord
				(exp (Lsyl (!! cgm_stuckAt m b t en) (iand (iand (iand ,(up 3) anr) (Lsyl cgm_ubNeOf anlr))
					(mtd (Lsyl notnot1 anlr) (Lcom12 (!! eex t (Lcom12 (exp (Lsyl anl ,(mps 'me (up 4) (snd (up 1)) 'anr))))))))))
				(exp (sylc absurd (Lsyl cgm_waitsUb anr) anlr))))))))
		(theorem F cgm_moves ((G wff) (P D Q T class) (bound b c d e m t set) (en "G -> pr m b e. T -> b = mz -> m = mz")
				(me #"G -> pr m b e. T -> pr b t e. yo_step Q -> ~ run_ub (yb_step P D) m /\ A. e A. c (pr m (pr e c) e. yb_step P D -> E. d (pr b (pr e d) e. yo_step Q /\ pr c d e. obl_expand (yb_step P D) T))"))
			(str "G -> pr m b e. " related " -> pr m (pr e c) e. " out " -> (e = mz /\\ pr c b e. obl_expand " out " " related
				" \\/ E. d (pr b (pr e d) e. " source " /\\ pr c d e. obl_expand " out " " related ")) \\/ run_ub " source " b")
			(named `(exp (exp (Lmpd (Lsyl (!! cgm_alsoE a1 b1) anlr) (eord
				(exp (casesda
					(imp (Lcom12 (!! eex t (Lcom12 (exp ,(dis 1 3
						`(Lmpd (Lmpd ,(at 4 2) (Lsyl (!! eal c) (Lsyl (!! eal e) (Lsyl anr ,(mps 'me (up 4) (snd (up 1)) 'anr)))))
							(La1i (!! eximi d (iand anl (Lsyl cgm_alsoEnds anr)))))))))))
					(orrd (Lsyl (!! cgm_stuckAt m b t en) (iand (iand (iand ,(up 4) anlr) (Lsyl obl_stepNe ,(at 4 2))) anr)))))
				(exp ,(dis 0 3 (mps '(!! cgm_waitsAt e c) 'anr 'anlr)))))))))
		(theorem F pub cgm_joined ((G wff) (P D Q T class) (bound a b c d e m t w set)
				(st #"G -> E. b b ec. yo_start Q /\ E. a a ec. yb_start P")
				(la #"G -> a ec. yb_start P /\ b ec. yo_start Q -> E. w (obl_runs (yb_step P D) a w /\ (~ run_ub (yb_step P D) w /\ A. e A. c (pr w (pr e c) e. yb_step P D -> e = mz /\ pr c b e. obl_expand (yb_step P D) T)))")
				(en "G -> pr m b e. T -> b = mz -> m = mz")
				(me #"G -> pr m b e. T -> pr b t e. yo_step Q -> ~ run_ub (yb_step P D) m /\ A. e A. c (pr m (pr e c) e. yb_step P D -> E. d (pr b (pr e d) e. yo_step Q /\ pr c d e. obl_expand (yb_step P D) T))"))
			(str "G -> refines (traces (yb_start P) " out ") (yo_traces Q)")
			'(!! obl_simRefines a b c d e m (exp (Lsyl (Lsyl anr st) anl)) (!! cgm_begins a b c e w st la) (!! cgm_stuck b c d e m t en me) (!! cgm_moves b c d e m t en me)))

		# --All layouts
		(theorem F cgm_lowAt ((C P class) (h set) (bound l set))
			#"h ec. yb_lowTraces C P <-> E. l ((yb_layout P l /\ yb_low C l) /\ h ec. traces (yb_start P) (yb_step P l))"
			'(!! mBeta x (!! exeqd l (aneq2d seq_elCong))))
		(theorem F pub cgm_lowRuns ((G wff) (C P T class) (bound l set)
				(ru #"G /\ (yb_layout P l /\ yb_low C l) -> refines (traces (yb_start P) (yb_step P l)) T"))
				#"G /\ E. l (yb_layout P l /\ yb_low C l) -> refines (yb_lowTraces C P) T"
			(named `(iand
				(imp (Lcom12 (!! eex l (Lcom12 (exp (exp (Lmpd (Lmpd anr (Lsyl anl (Lsyl ru anl)))
					(Lcom12 (Lsyl (!! eex x (Lcom12 (exp (Lsyl (bi2i (!! df_clel x)) (Lsyl (!! iex x) (iand anrl
						(Lsyl (bi2i (!! cgm_lowAt l)) (Lsyl (!! iex l) (iand (Lsyl anr anll) anrr))))))))) (bi1i (!! df_clel x)))))))))))
				(Lsyl (!! iald h (exp (Lmpd (Lsyl (bi1i (!! cgm_lowAt l)) anr) (!! opsElim l (exp
					(Lmpd anrr (Lsyl (!! eal h) (Lsyl anr (Lsyl ru (iand anll anrl)))))))))) anl))))
		))
