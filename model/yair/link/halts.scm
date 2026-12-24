(define-library (model yair link halts)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(model yair link tac)
		(only (model yair link step) V vars inj iands)
		(only (model yair link rel) wait-set row-set at-set ans-set ans-end or-in with-body)
		(only (model yair link run) nil-set set-eq)
		(prefix (only (model yair link ends) F) model/yair/link/ends:)
		(prefix (only (model yair link notrap) F) model/yair/link/notrap:)
		(prefix (only (model follow) F) model/follow:))
	(export F)
	(begin
		(define F (unit "model/yair/link/halts"))
		(import-unit F model/yair/link/ends:F)
		(import-unit F model/yair/link/notrap:F)
		(import-unit F model/follow:F)
		(define (str . xs) (foldr string-append "" xs))

		# Held runs
		(def F local hlIn ((H class) (y set) (dummy t l set)) wff #"E. t E. l (y = pr t l /\ l ec. H)")
		(theorem F hlHeldAt ((S H class) (v w set)) #"iterEdge v w (yl_held S H) <-> iterEdge v w (run_step S) /\ hlIn H w"
			(named '(!! relationAt x y (exp (aneqd (bitrd (Lsyl edgeL anl) (Lsyl edgeR anr)) (Lsyl (!! exeqd t (!! exeqd l (aneq1d (Lsyl Teqeq1 (bi2i mSetEq))))) anr))))))
		(theorem F hlEndC ((R class) (a b set)) #"a =s b -> (run_endless R a <-> run_endless R b)" (named '(!! exeqd z (aneq1d elemEq))))
		(def F local hlEnds ((I S H class) (dummy a x set)) wff #"A. a A. x (a ec. I /\ x = pr a mz -> ~ run_endless (yl_held S H) x)")
		(theorem F hlEndsE ((I S H class) (a x set)) #"hlEnds I S H -> a ec. I /\ x = pr a mz -> ~ run_endless (yl_held S H) x"
			(named '(Lsyl (!! get x1 (bi1d (imeqd (aneq2d (Lsyl Teqeq1 (bi2i mSetEq))) (noteqd hlEndC))))
				(!! get a1 (bi1d (!! aleqd x1 (imeq1d (aneqd xClel (Lsyl Teqeq2 (Lsyl xEq1 (bi2i mSetEq)))))))))))
		(theorem F hlHaltsE ((I S H class) (a x set)) #"yl_halts I S H -> a ec. I /\ x = pr a mz -> ~ run_endless (yl_held S H) x"
			(named '(Lsyl hlEndsE (!! alimi a1 (!! alimi x1 (syl6 anl Lid))))))
		# A safe machine is defined in all states of its runs
		(def F local hlUR ((I S class) (dummy y s l set)) class #"{y | E. s E. l (y = pr s l /\ ylUR I S s l)}")
		(theorem F hlURAt ((I S class) (y set) (bound s l set)) #"y ec. hlUR I S <-> E. s E. l (y = pr s l /\ ylUR I S s l)" '(!! mBeta y1 (!! exeqd s (!! exeqd l (aneq1d (Lsyl Teqeq1 (bi2i mSetEq)))))))
		(theorem F hlURS ((I S H class) (bound v w set)) #"(yl_safe I S /\ v ec. hlUR I S) /\ iterEdge v w (yl_held S H) -> w ec. hlUR I S"
			(named (el `(Lsyl (bi1i (!! hlURAt s l)) ,(snd 'anl)) (el-ex '(s l) (leaf
				(uses '(e t k) `(Lsyl (!! ylRunE e t k) (iand (iand (Lsyl ylURok (iand ,(fst (fst (up 1))) ,(snd 'anr))) ,(fst 'anr)) ,(fst `(Lsyl (bi1i hlHeldAt) ,(snd (up 1))))))
					`(Lsyl (bi2i (!! hlURAt t k)) ,(ex '(t k) `(iand ,(fst 'anr) (Lsyl ylURS (iand (iand ,(snd (at 2 1)) ,(fst (snd 'anr))) ,(snd (snd 'anr)))))))))))))
		(theorem F hlURIn ((I S class) (a x set)) #"a ec. I /\ x = pr a mz -> x ec. hlUR I S"
			(named `(Lsyl (bi2i (!! hlURAt s l)) ,(put-as 's V (put-as 'l nil-set
				`(iand (mEqTrd ,(snd (up 2)) ,(cong2 `(opsSym ,(at 2 1)) '(opsSym anr)))
					(mpbird (Lsyl congr_ylUR ,(iands same same (at 2 1) 'anr)) (Lsyl ylURI ,(fst (up 2))))))))))
		(theorem F hlFine ((I S H class) (a x y s l set)) #"(yl_safe I S /\ (a ec. I /\ x = pr a mz)) /\ (io_chain x (yl_held S H) y /\ y = pr s l) -> ~ run_ub S s"
			(named (uses '(s1 l1) `(Lsyl (bi1i (!! hlURAt s1 l1)) (Lsyl (!! ioInd v w hlURS) (iand (iand ,(fst 'anl) (Lsyl hlURIn ,(snd 'anl))) ,(fst 'anr))))
				`(mpbird (noteqd (Lsyl ylUbC ,(fst (inj V V V V (tr2 (snd (snd (up 1))) (fst 'anr)))))) (Lsyl ylURok (iand ,(fst (fst (up 1))) ,(snd 'anr)))))))
		(theorem F hlHalts ((I S H class) (bound a x set) (safe #"yl_safe I S") (ends #"a ec. I /\ x = pr a mz -> ~ run_endless (yl_held S H) x")) #"yl_halts I S H"
			(named '(!! ax_gen a (!! ax_gen x (iand ends (!! iald y (!! iald s (!! iald l (exp (Lsyl hlFine (iand (iand (La1i safe) anl) anr)))))))))))

		# The members of a set in a class that the steps do not leave
		(def F local hlCut ((z set) (C class) (dummy y set)) class #"{y | y es. z /\ y ec. C}")
		(theorem F hlCutAt ((z y set) (C class)) #"y ec. hlCut z C <-> y es. z /\ y ec. C" (named '(!! mBeta x1 (aneqd elemEq xClel))))
		(def F local hlCutOn ((z y set) (C R class) (dummy w set)) wff #"E. w (w ec. hlCut z C /\ iterEdge y w R)")
		(theorem F hlCutOnI ((z y w set) (C R class)) #"w ec. hlCut z C /\ iterEdge y w R -> hlCutOn z y C R"
			(named (put-as 'w1 V `(iand (mpbird (Lsyl xClel ,(set-eq 'anr)) ,(fst 'anl)) (mpbird (Lsyl edgeR ,(set-eq 'anr)) ,(snd 'anl))))))
		(theorem F hlKeepOn ((G wff) (R S C class) (x z set) (bound v w set) (step #"(G /\ v ec. C) /\ iterEdge v w R -> w ec. C /\ iterEdge v w S"))
			#"(G /\ run_on R z) /\ (x es. z /\ x ec. C) -> run_endless S x"
			(named `(Lsyl (!! run_endlessIn v w1) (iand (Lsyl (bi2i hlCutAt) anr)
				(!! iald v (exp ,(note '(Lsyl (bi1i hlCutAt) anr)
					(uses '(w) `(Lmpd ,(fst 'anr) ,(all-of '(v) (snd (fst (up 2)))))
						(note `(Lsyl step (iand (iand ,(fst (fst (up 3))) ,(snd (at 3 2))) ,(snd 'anr)))
							`(Lsyl hlCutOnI (iand (Lsyl (bi2i hlCutAt) (iand ,(fst (at 4 3)) ,(fst 'anr))) ,(snd 'anr))))))))))))
		(theorem F hlKeep ((G wff) (R S C class) (x set) (bound v w set) (step #"(G /\ v ec. C) /\ iterEdge v w R -> w ec. C /\ iterEdge v w S"))
			#"G /\ (x ec. C /\ run_endless R x) -> run_endless S x"
			(named (uses '(z) (snd 'anr) `(Lsyl (!! hlKeepOn v w step) (iand (iand ,(fst 'anl) ,(snd 'anr)) (iand ,(fst 'anr) ,(fst (snd 'anl))))))))

		# What comes before a run that never stops, and after its start
		(theorem F hlOnAt ((R class) (z y set) (bound w set)) #"run_on R z /\ y es. z -> E. w (w es. z /\ iterEdge y w R)"
			(named '(imp (!! get y1 (bi1d (imeqd elemEq (!! exeqd w (aneq2d edgeL))))))))
		(theorem F hlOnward ((R class) (x set) (bound y z set)) #"run_endless R x -> E. y (iterEdge x y R /\ run_endless R y)"
			(named (uses '(z) 'Lid (uses '(w1) `(Lsyl (!! hlOnAt w1) (iand ,(snd 'anr) ,(fst 'anr)))
				(put-as 'y V `(iand (mpbird (Lsyl edgeR ,(set-eq 'anr)) ,(snd (at 2 1)))
					(mpbird (Lsyl hlEndC ,(set-eq 'anr)) ,(ex '(z) `(iand ,(fst (at 2 1)) ,(snd (at 3 1)))))))))))
		(theorem F hlBackward ((R class) (x set) (bound y set)) #"A. y (iterEdge x y R -> ~ run_endless R y) -> ~ run_endless R x"
			(named `(Lsyl inot (exp ,(uses '(y1) '(Lsyl (!! hlOnward y1 z1) anr)
				`(sylc absurd (Lmpd ,(fst 'anr) (Lsyl (!! get y (bi1d (imeqd edgeR (noteqd hlEndC)))) ,(up 2))) ,(snd 'anr)))))))
		(def F local hlPre ((R class) (dummy u w set)) class #"{u | E. w (iterEdge u w R /\ run_endless R w)}")
		(theorem F hlPreAt ((R class) (u set) (bound w set)) #"u ec. hlPre R <-> E. w (iterEdge u w R /\ run_endless R w)" (named '(!! mBeta x1 (!! exeqd w (aneq1d edgeL)))))
		(theorem F hlCons ((R class) (x y set)) #"iterEdge x y R /\ run_endless R y -> run_endless R x"
			(named `(Lsyl (!! run_endlessIn u v) (iand
				(Lsyl (bi2i (!! hlPreAt w)) ,(put-as 'w V `(iand (mpbird (Lsyl edgeR ,(set-eq 'anr)) ,(fst 'anl)) (mpbird (Lsyl hlEndC ,(set-eq 'anr)) ,(snd 'anl)))))
				(La1i (!! ax_gen u (Lsyl (!! eximi v (iand (Lsyl (bi2i (!! hlPreAt w)) (Lsyl (!! hlOnward w z1) anr)) anl)) (bi1i (!! hlPreAt v)))))))))
		(def F local hlEvery ((dummy x set)) class #"{x | T.}")
		(theorem F hlEveryAt ((x set)) #"x ec. hlEvery" (named '(ax_mp tru (bi2i (!! mBeta x1 (La1i Lbiid))))))
		(theorem F hlMore ((T H Z class) (x set) (bound v w set)) #"run_endless (yl_off (yl_held T H) Z) x -> run_endless (yl_off (run_step T) Z) x"
			(named `(Lmpd (iand (La1i tru) (iand (La1i hlEveryAt) Lid)) (La1i (!! hlKeep v w (iand (La1i hlEveryAt)
				,(note '(Lsyl (bi1i ylOffAt) anr) `(Lsyl (bi2i ylOffAt) (iand ,(fst `(Lsyl (bi1i hlHeldAt) ,(fst 'anr))) ,(snd 'anr))))))))))

		# More names in the interface
		(define GIVEN "(ylWide P N X Q R M Y O S /\\ yl_safe (yl_start P N) (yl_step P N X Q R))")
		(define wide '(La1i (iani (iani part (iani names start)) safe)))
		(theorem F hlNarrow ((P N X Q R M Y O S H class) (bound v w set))
			(str "(" GIVEN " /\\ v ec. ylWJ P N X Q R) /\\ iterEdge v w (yl_held (yl_step P M Y O S) H) -> w ec. ylWJ P N X Q R /\\ iterEdge v w (yl_held (yl_step P N X Q R) H)")
			(named (note '(Lsyl (bi1i hlHeldAt) anr)
				`(iand (Lsyl (!! ylWJS v w) (iand ,(fst (up 1)) ,(fst 'anr)))
					(Lsyl (bi2i hlHeldAt) (iand
						,(el `(Lsyl (bi1i (!! ylWJAt s l)) ,(snd (fst (up 1)))) (el-ex '(s l) (leaf
							(let ((ok `(iand (iand ,(fst (fst (fst (up 2)))) ,(snd (snd 'anr))) (Lsyl ylURok (iand ,(snd (fst (fst (up 2)))) ,(fst (snd 'anr)))))))
								(uses '(e t k) `(Lsyl (!! ylRunE e t k) (iand (iand (Lsyl ylLiveOk ,ok) ,(fst 'anr)) ,(fst (at 2 1))))
									`(Lsyl ylRunI (iand
										(iand ,(fst `(Lsyl ylLiveTo (iand ,(list 'Lsyl ok 'anl) ,(fst (snd 'anr))))) ,(snd (snd 'anr)))
										(iand ,(fst (at 2 1)) ,(fst 'anr)))))))))
						,(snd 'anr)))))))
		(theorem F hlWideIn ((P N X Q R M Y O S class) (a x set)) #"ylWide P N X Q R M Y O S /\ (a ec. yl_start P M /\ x = pr a mz) -> x ec. ylWJ P N X Q R"
			(named (note `(Lsyl ylStartOf (iand anl ,(fst 'anr)))
				`(Lsyl (bi2i (!! ylWJAt s l)) ,(put-as 's V (put-as 'l nil-set
					`(iand (mEqTrd ,(snd (snd (up 3))) ,(cong2 `(opsSym ,(at 3 2)) '(opsSym anr)))
						(iand (mpbird (Lsyl congr_ylUR ,(iands same same (at 3 2) 'anr)) (Lsyl ylURI ,(fst (at 3 1))))
							(mpbird (Lsyl congr_ylLive ,(at 3 2)) ,(snd (at 3 1)))))))))))
		(theorem F pub yl_haltsWiden ((P N X Q R M Y O S H class) (bound b s c k set) (part #"yl_part N X Q R M Y O S") (names #"A. b A. s A. c (pr b (pr s c) e. M -> ~ yl_has P b)")
				(start #"E. k pr mz (pr mz k) e. P") (safe #"yl_safe (yl_start P N) (yl_step P N X Q R)") (halts #"yl_halts (yl_start P N) (yl_step P N X Q R) H"))
			#"yl_halts (yl_start P M) (yl_step P M Y O S) H"
			(named `(!! hlHalts a x (!! yl_widenSafe b s c k part names start safe)
				(inotda (sylc absurd
					(Lmpd (iand ,(fst `(Lsyl ylStartOf (iand ,(fst wide) ,(fst 'anl)))) ,(snd 'anl)) (La1i (ax_mp halts hlHaltsE)))
					(Lsyl (!! hlKeep v w hlNarrow) (iand ,wide (iand (Lsyl hlWideIn (iand ,(fst wide) anl)) anr))))))))

		# Assumptions about the outside
		(def F yl_early ((H class) (dummy x l set)) wff #"mz e. H /\ A. x A. l (pr x l e. H -> l ec. H)")
		(theorem F pub yl_earlyAll ((bound l set)) #"yl_early {l | T.}"
			(named (let ((all '(ax_mp tru (bi2i (!! mBeta l (La1i Lbiid))))))
				`(iani (ax_mp tru ,(wits `((z1 ,nil-set)) `(Lsyl (!! ylMemR z1) (iand anr (La1i ,all))))) (!! ax_gen x (!! ax_gen k (La1i ,all)))))))
		(theorem F hlUptoAt ((h l set)) #"l ec. yl_upto h <-> io_chain l io_adds h" (named '(!! mBeta x1 ylChainL)))
		(theorem F pub yl_earlyUpto ((h set) (bound z set)) #"z = mz /\ io_chain z io_adds h -> yl_early (yl_upto h)"
			(named `(iand (Lsyl (!! ylMemR z) (iand anl (Lsyl (bi2i hlUptoAt) anr)))
				(!! iald x (!! iald l (exp ,(wits `((k ,(vars 2)))
					`(Lsyl (bi2i hlUptoAt) (Lsyl ylCons (iand (Lsyl (bi2i (!! ioAddAt e)) ,(put-as 'e V `(mEqTrd ,(at 2 1) (Lsyl xEq1 (opsSym anr)))))
						(Lsyl (bi1i hlUptoAt) (Lsyl ylMem (iand anr ,(snd (up 1)))))))))))))))

		(define fits '(ax_mp links (Lsyl anl (Lsyl anl anl))))
		(define names `(!! ax_gen b (!! ax_gen s (!! ax_gen c (ax_mp ,fits ylNamesOf)))))
		(define start `(ax_mp ,fits ,(snd (snd '(bi1i (!! ylFitsAt b s c k))))))

		# The link. An endless run of the linked program gives one of the client: `hlA` relates the states between calls, `hlW` the
		# client that waits to a call that returns, `hlB` to the answer
		(def F yl_above ((K H G class) (dummy u l set)) wff #"A. u A. l (pr u l e. K /\ l ec. H -> u ec. G)")
		(define UST "(yl_start P1 (yl_or N1 N))")
		(define UP "(yl_upStep P1 N1 X1 Q1 R1 N X Q R)")
		(define LO "(yl_loStep P1 P2 N X Q R)")
		(define ANS "(yl_answers (yl_lo P1 P2 N) R1 K c h m g q)")
		(define ALL "P1 P2 N1 X1 Q1 R1 N X Q R K H")
		(define GIVE (str "((ylLinks P1 P2 N1 X1 Q1 R1 N X Q R K /\\ yl_safe " UST " " UP ") /\\ ((yl_returns (yl_lo P1 P2 N) " LO " P2 N1 Q1 R1 K H /\\ yl_owns K Q1 mz) /\\ yl_above K H G))"))
		(define (links p) (fst p))
		(define (names-in p) (fst (fst (fst p))))
		(define (events-in p) (fst (fst (snd (fst (fst p))))))
		(define (keeps-in p) (snd (fst (snd (fst (fst p))))))
		(define (safe-in p) (snd (fst p)))
		(define (returns-in p) (fst (fst (snd p))))
		(define (owns-in p) (snd (fst (snd p))))
		(define (above-in p) (snd (snd p)))
		(def F local hlA ((P1 P2 N1 X1 Q1 R1 N X Q R K H class) (v y set) (dummy t u s l set)) wff
			(str "E. t E. u E. s E. l ((v = pr t u /\\ y = pr s l) /\\ (((ylUR " UST " " UP " t u /\\ pr u l e. K) /\\ l ec. H) /\\ yl_rel P2 N1 N t s))"))
		(def F local hlW ((P1 P2 N1 X1 Q1 R1 N X Q R K H class) (v y set) (dummy h m g c w q set)) wff
			(str "E. h E. m E. g E. c E. w E. q ((ylCall N1 X1 h m g w c /\\ ylUR " UST " " UP " w q) /\\ (v = pr w q /\\ ~ run_endless (yl_off (yl_held " LO " H) " ANS ") y))"))
		(def F local hlB ((P1 P2 N1 X1 Q1 R1 N X Q R K H class) (v y set) (dummy h m g c w q set)) wff
			(str "E. h E. m E. g E. c E. w E. q ((ylCall N1 X1 h m g w c /\\ ylUR " UST " " UP " w q) /\\ (v = pr w q /\\ (y ec. " ANS " /\\ hlIn H y)))"))
		(def F local hlToA ((P1 P2 N1 X1 Q1 R1 N X Q R K H G class) (v y set) (dummy w set)) wff (str "E. w (iterEdge v w (yl_held " UP " G) /\\ hlA " ALL " w y)"))
		(def F local hlToW ((P1 P2 N1 X1 Q1 R1 N X Q R K H G class) (v y set) (dummy w set)) wff (str "E. w (iterEdge v w (yl_held " UP " G) /\\ hlW " ALL " w y)"))
		(define PARAMS '(P1 P2 N1 X1 Q1 R1 N X Q R K H G class))

		(theorem F hlAboveE ((K H G class) (bound u l set)) #"yl_above K H G -> pr u l e. K /\ l ec. H -> u ec. G" (named (all-of '(u l) 'Lid)))
		(theorem F hlInI ((H class) (y t l set)) #"y = pr t l /\ l ec. H -> hlIn H y"
			(named (put-as 't1 V (put-as 'l1 V `(iand (mEqTrd ,(fst (up 2)) ,(cong2 `(opsSym ,(at 2 1)) '(opsSym anr))) (mpbird (Lsyl xClel ,(set-eq 'anr)) ,(snd (up 2))))))))
		(theorem F hlInE ((H class) (y t l set)) #"hlIn H y /\ y = pr t l -> l ec. H"
			(named (uses '(t1 l1) 'anl `(mpbid (Lsyl xClel ,(set-eq (snd (inj V V V V (tr2 (fst 'anr) (snd (up 1))))))) ,(snd 'anr)))))
		(theorem F hlEndOn ((R S class) (x set)) #"R = S -> (run_endless R x <-> run_endless S x)" (proof (by congr)))
		(theorem F hlOffOn ((R A B class)) #"A = B -> yl_off R A = yl_off R B" (proof (by congr)))

		# The set z of a run that goes on, and a run off Z that does not
		(def F local hlFrom ((R Z class) (z y set) (dummy p set)) class #"{p | p es. z /\ io_chain y (yl_off R Z) p}")
		(theorem F hlFromAt ((R Z class) (z y p set)) #"p ec. hlFrom R Z z y <-> p es. z /\ io_chain y (yl_off R Z) p" (named '(!! mBeta x1 (aneqd elemEq ioRC))))
		(def F local hlMeets ((R Z class) (z y set) (dummy p set)) wff #"E. p ((p es. z /\ io_chain y (yl_off R Z) p) /\ p ec. Z)")
		(theorem F hlReach ((R Z class) (z y set)) #"(run_on R z /\ y es. z) /\ ~ run_endless (yl_off R Z) y -> hlMeets R Z z y"
			(named `(casesd (exp anr) (exp (sylc absurd ,(snd 'anl)
				(Lsyl (!! run_endlessIn v w1) (iand (Lsyl (bi2i hlFromAt) (iand ,(snd (fst 'anl)) (Lsyl ioR0 ,same)))
					(!! iald v (exp ,(note '(Lsyl (bi1i hlFromAt) anr)
						(uses '(w) `(Lmpd ,(fst 'anr) ,(all-of '(v) (fst (fst (fst (up 2))))))
							(put-as 'w1 V
								(note `(Lsyl (bi2i ylOffAt) (iand ,(snd (at 4 3)) (inotda (sylc absurd ,(snd (up 5)) (Lsyl (!! iex v) (iand ,(at 5 2) anr))))))
									`(iand (Lsyl (bi2i hlFromAt) (iand (mpbird (Lsyl elemEq ,(set-eq (at 5 4))) ,(fst (at 5 3)))
											(Lsyl ioRS (iand ,(snd (at 5 2)) (mpbird (Lsyl edgeR ,(set-eq (at 5 4))) anr)))))
										(mpbird (Lsyl edgeR ,(set-eq (at 5 4))) anr)))))))))))))))
		(def F local hlIns ((H class) (dummy y set)) class #"{y | hlIn H y}")
		(theorem F hlInC ((H class) (a b set)) #"a =s b -> (hlIn H a <-> hlIn H b)" (named '(!! exeqd t (!! exeqd l (aneq1d (Lsyl Teqeq1 (bi2i mSetEq)))))))
		(theorem F hlInsAt ((H class) (y set)) #"y ec. hlIns H <-> hlIn H y" (named '(!! mBeta x1 hlInC)))
		(theorem F hlInsS ((T H Z class) (bound v w set)) #"(T. /\ v ec. hlIns H) /\ iterEdge v w (yl_off (yl_held T H) Z) -> w ec. hlIns H"
			`(Lsyl (bi2i hlInsAt) ,(snd `(Lsyl (bi1i hlHeldAt) ,(fst '(Lsyl (bi1i ylOffAt) anr))))))
		(theorem F hlInTo ((T H Z class) (y p set)) #"hlIn H y /\ io_chain y (yl_off (yl_held T H) Z) p -> hlIn H p"
			(named '(Lsyl (bi1i hlInsAt) (Lsyl (!! ioInd v w hlInsS) (iand (iand (La1i tru) (Lsyl (bi2i hlInsAt) anl)) anr)))))

		(theorem F hlReturnsE ((P T P2 N Q R K H class) (bound b c h m g j e u l s x set))
			#"yl_returns P T P2 N Q R K H -> (((pr b (pr (yb_types g) c) e. N /\ (yl_fun g /\ yo_enters P2 b g j)) /\ (pr c (pr (yl_at h m g) e) e. Q /\ yl_ready P R c (pr h m) g)) /\ pr u l e. K) /\ (s = yo_state h m g j /\ x = pr s l) -> ~ run_endless (yl_off (yl_held T H) (yl_answers P R K c h m g (pr e u))) x"
			(named (all-of '(b c h m g j e u l s x) 'Lid)))

		# A call
		(theorem F hlEnter ((P1 P2 N1 X1 Q1 R1 N X Q R K H G class) (t v set) (bound s u l y set))
			(str "(" GIVE " /\\ ((ylUR " UST " " UP " t u /\\ pr u l e. K) /\\ l ec. H)) /\\ (yl_enter P2 N1 t s /\\ (v = pr t u /\\ y = pr s l)) -> hlToW " ALL " G v y")
			(let* ((lk (λ (d) (fst (fst (up d))))) (ur (λ (d) (fst (fst (snd (fst (up d))))))) (uk (λ (d) (snd (fst (snd (fst (up d))))))) (lh (λ (d) (snd (snd (fst (up d))))))
					(vy (λ (d) (snd (snd (up d))))))
				(named (el (fst 'anr) (el-ex '(h m g b d j) (leaf
					(let ((fun (λ (n) (fst (snd (at n 1))))) (row (λ (n) (fst (snd (snd (at n 1)))))) (enters (λ (n) (snd (snd (snd (at n 1)))))))
						(uses '(e w c)
							`(Lsyl (!! ylCallE e w c)
								(iand (iand (iand ,(names-in (lk 1)) ,(fun 1)) ,(row 1)) (iand ,(fst (fst 'anr)) (Lsyl ylURok (iand ,(safe-in (lk 1)) ,(ur 1))))))
							(note `(Lsyl (ylEvQ ,at-set) ,(snd (fst (snd 'anr))))
								(wits `((q ,(vars 2)))
									(note `(Lsyl ylNotLow (Lmpd ,(at 4 3) (Lsyl (!! ylEventsE e) ,(events-in (lk 4)))))
										(note `(Lsyl ylURS (iand (iand ,(ur 5) ,(fst (at 5 2))) (orrd (iand anr ,(at 5 4)))))
											(put-as 'z (vars 2)
												(let ((call (λ (n) (snd (at n 2)))))
													`(iand
														(Lsyl (bi2i hlHeldAt) (iand
															(Lsyl ylRunI (iand (iand ,(fst (at 7 2)) (orrd (iand ,(at 7 5) ,(at 7 4)))) (iand ,(fst (vy 7)) anr)))
															(Lsyl hlInI (iand anr (Lmpd
																(iand (sylc xElL (Lsyl xEq1 (opsSym ,(at 7 4))) (Lsyl (ylOwnsE ,V) (iand ,(owns-in (lk 7)) (iand ,(uk 7) (Lsyl (ylEvQ ,at-set) ,(snd (fst (snd (at 7 2))))))))) ,(lh 7))
																(Lsyl (!! hlAboveE q l) ,(above-in (lk 7))))))))
														,(ex '(h m g c w q)
															`(iand
																(iand (iand ,(fun 7) ,(ex '(b) `(iand ,(fst (fst (call 7))) ,(snd (call 7))))) ,(at 7 6))
																(iand anr
																	(mpbird (noteqd (Lsyl hlEndOn (Lsyl hlOffOn (Lsyl congr_yl_answers ,(iands same same same same same same same (at 7 4))))))
																		(Lmpd
																			(iand
																				(iand
																					(iand (iand ,(fst (fst (call 7))) (iand ,(fun 7) ,(enters 7)))
																						(iand ,(snd (fst (call 7)))
																							(Lsyl ylCallReady (iand (iand ,(names-in (lk 7)) (Lsyl ylURok (iand ,(safe-in (lk 7)) ,(at 7 6)))) ,(snd (call 7))))))
																					,(uk 7))
																				(iand ,(snd (fst (at 7 1))) ,(snd (vy 7))))
																			(Lsyl (!! hlReturnsE b c h m g j e u l s y) ,(returns-in (lk 7)))))))))))))))))))))))
		# A step between calls
		(theorem F hlNext ((P1 P2 N1 X1 Q1 R1 N X Q R K H G class) (v set) (bound y z set))
			(str "(" GIVE " /\\ hlA " ALL " v y) /\\ iterEdge y z (yl_held " LO " H) -> hlToA " ALL " G v z \\/ hlToW " ALL " G v y")
			(let*
				((lk (λ (d) (fst (fst (up d))))) (edge (λ (d) `(Lsyl (bi1i hlHeldAt) ,(snd (up d))))) (v-is (λ (d) (fst (fst (at d 1))))) (y-is (λ (d) (snd (fst (at d 1)))))
					(cx (λ (d) (fst (snd (at d 1))))) (ur (λ (d) (fst (fst (cx d))))) (uk (λ (d) (snd (fst (cx d))))) (rel (λ (d) (snd (snd (at d 1)))))
					(enter (λ (d) `(orrd (Lsyl (!! hlEnter s u l y) (iand (iand ,(lk d) ,(cx d)) (iand anr ,(fst (at d 1))))))))
					# the pair of o and U in depth D, where HOW is the case of the event, KIN and OLD the pairs of K after and before
					(go (λ (d u how old-in kin)
						(put-as 'w2 (vars 2) `(iand
							(Lsyl (bi2i hlHeldAt) (iand
								(Lsyl ylRunI (iand (iand ,(fst (at (+ d 1) 6)) ,(list 'Lsyl how 'anl)) (iand ,(v-is (+ d 1)) anr)))
								(Lsyl hlInI (iand anr (Lmpd ,(list 'Lsyl old-in 'anl) (Lsyl (!! hlAboveE ,u k) ,(above-in (lk (+ d 1)))))))))
							,(ex `(o ,u r k) `(iand (iand anr ,(fst (at (+ d 1) 4)))
								(iand (iand (iand (Lsyl ylURS (iand (iand ,(ur (+ d 1)) ,(fst (at (+ d 1) 6))) ,(list 'Lsyl how 'anl))) ,(list 'Lsyl kin 'anl)) ,(snd (list 'Lsyl old-in 'anl)))
									,(snd (at (+ d 1) 6)))))))))
					(in-h (λ (d) `(Lsyl hlInE (iand ,(snd (edge d)) ,(fst (at d 4)))))))
				(named (el (snd 'anl) (el-ex '(t u s l) (leaf
					(note `(Lsyl ylURok (iand ,(safe-in (lk 1)) ,(ur 1)))
						(el `(Lsyl yl_relGo (iand (iand ,(names-in (lk 2)) ,(rel 2)) anr)) (el-or
							(leaf (enter 3))
							(leaf (uses '(e r k) `(Lsyl (!! ylRunE e r k) (iand (iand anr ,(y-is 3)) ,(fst (edge 3))))
								(el `(Lsyl (!! yl_relTo o) (iand (iand (iand ,(names-in (lk 4)) ,(rel 4)) ,(at 4 2)) ,(fst (snd 'anr)))) (el-or
									(leaf (enter 5))
									(el-and (el-ex '(o) (leaf
										`(orld ,(split (snd (snd (at 6 4)))
											(let ((kin `(sylc xElL (Lsyl xEq2 (opsSym ,(snd 'anr))) ,(uk 7))))
												(go 7 'u `(orld (iand ,(fst 'anr) ,same)) `(iand ,kin ,(in-h 7)) kin))
											(wits `((q ,(vars 2)))
												(let ((kin `(sylc xElL (opsSym ,(cong2 'anr (snd (at 8 7))))
														(Lmpd (inotda (sylc absurd (Lmpd anr (Lsyl (!! ylEventsE e) ,(events-in (lk 9)))) ,(at 9 5)))
															(sylc (!! ylKeepE u l e) ,(keeps-in (lk 8)) ,(uk 8))))))
													(go 8 'q `(orrd (iand ,(fst (at 8 7)) anr)) `(iand ,kin ,(in-h 8)) kin)))))))))))))))))))))
		(theorem F hlAIn ((P1 P2 N1 X1 Q1 R1 N X Q R K H class) (v y set)) (str "hlA " ALL " v y -> hlIn H y")
			(named (el 'Lid (el-ex '(t u s l) (leaf `(Lsyl hlInI (iand ,(snd (fst 'anr)) ,(snd (fst (snd 'anr))))))))))

		# The call returns
		(def F local hlToB ((P1 P2 N1 X1 Q1 R1 N X Q R K H class) (z w set) (dummy p set)) wff (str "E. p (p es. z /\\ hlB " ALL " w p)"))
		(theorem F hlBack ((P1 P2 N1 X1 Q1 R1 N X Q R K H class) (z w y set))
			(str "((run_on (yl_held " LO " H) z /\\ y es. z) /\\ hlIn H y) /\\ hlW " ALL " w y -> hlToB " ALL " z w")
			(named (el 'anr (el-ex '(h m g c w1 q) (leaf
				(uses '(p) `(Lsyl hlReach (iand ,(fst (fst (up 1))) ,(snd (snd 'anr))))
					(ex '(p) `(iand ,(fst (fst 'anr)) ,(ex '(h m g c w1 q)
						`(iand ,(fst (at 2 1)) (iand ,(fst (snd (at 2 1))) (iand ,(snd 'anr) (Lsyl hlInTo (iand ,(snd (fst (up 2))) ,(snd (fst 'anr))))))))))))))))
		(theorem F hlAnswer ((P1 P2 N1 X1 Q1 R1 N X Q R K H G class) (v y set))
			(str GIVE " /\\ hlB " ALL " v y -> hlToA " ALL " G v y")
			(let ((lk (λ (d) (fst (up d)))) (ur (λ (d) (snd (fst (at d 1))))))
				(named (el 'anr (el-ex '(h m g c w q) (leaf (el `(Lsyl (bi1i (!! ylAnswersAt f j i n a r l)) ,(fst (snd (snd 'anr)))) (el-ex '(f j i n a r l) (leaf
					(el (fst (fst (at 2 1))) (el-and (el-ex '(b) (leaf
						(let ((ans (λ (n) (snd (fst (at n 2))))))
							(split (snd 'anr)
								`(Lmpd (Lsyl (yoHasI ,ans-end) ,(ans 5)) (sylc ylOwnR ,(fst (snd (snd (names-in (lk 5))))) ,(snd 'anr)))
								(wits `((k ,wait-set))
									(let ((state (with-body (at 6 5) '(opsSym anr))))
										(uses '(o)
											`(Lsyl (!! ylAnsUp h m g b c j i n a o)
												(iand
													(iand (iand ,(names-in (lk 6)) ,(at 6 3))
														(iand (iand anr ,(or-in 'orld row-set (fst (at 6 4))))
															(Lsyl ylWaitReady (iand (iand ,(names-in (lk 6)) (Lsyl ylURok (iand ,(safe-in (lk 6)) ,(ur 6)))) (iand ,state anr)))))
													(iand ,(or-in 'orld ans-set (ans 6)) ,(fst (snd (at 6 2))))))
											(wits `((u ,(vars 2)))
												(put-as 'z (vars 2)
													(note `(iand (iand (sylc xElL (Lsyl xEq1 (opsSym ,(list 'Lsyl state (up 3)))) ,(fst (at 9 7)))
																(orrd (iand (Lsyl ylNotLow (Lmpd (Lsyl (ylEvR ,at-set ,(pS V at-set)) ,(ans 9)) (Lsyl (!! ylEventsE f) ,(events-in (lk 9))))) ,(at 9 8))))
															(iand (sylc xElL (Lsyl xEq1 (opsSym ,(at 9 8))) ,(snd (snd (at 9 2))))
																(Lsyl hlInE (iand ,(snd (snd (snd (at 9 1)))) ,(fst (fst (at 9 2)))))))
														`(iand
															(Lsyl (bi2i hlHeldAt) (iand
																(Lsyl ylRunI (iand ,(fst 'anr) (iand ,(fst (snd (at 10 1))) ,(at 10 9))))
																(Lsyl hlInI (iand ,(at 10 9) (Lmpd ,(snd 'anr) (Lsyl (!! hlAboveE u l) ,(above-in (lk 10))))))))
															,(ex '(o u r l)
																`(iand (iand ,(at 10 9) ,(fst (fst (at 10 2))))
																	(iand (iand (iand (Lsyl ylURS (iand (iand ,(ur 10) ,(fst (fst 'anr))) ,(snd (fst 'anr)))) ,(fst (snd 'anr))) ,(snd (snd 'anr)))
																		,(snd (at 10 7)))))))))))))))))))))))))))
		(theorem F hlAC ((P1 P2 N1 X1 Q1 R1 N X Q R K H class) (a b v y set)) (str "a =s v -> b =s y -> (hlA " ALL " a b <-> hlA " ALL " v y)")
			(named '(exp (!! exeqd t (!! exeqd u (!! exeqd s (!! exeqd l (aneq1d (aneqd (Lsyl Teqeq1 (Lsyl (bi2i mSetEq) anl)) (Lsyl Teqeq1 (Lsyl (bi2i mSetEq) anr)))))))))))
		(theorem F hlBC ((P1 P2 N1 X1 Q1 R1 N X Q R K H class) (a b v y set)) (str "a =s v -> b =s y -> (hlB " ALL " a b <-> hlB " ALL " v y)")
			(named '(exp (!! exeqd h (!! exeqd m (!! exeqd g (!! exeqd c (!! exeqd w (!! exeqd q (aneq2d (aneqd (Lsyl Teqeq1 (Lsyl (bi2i mSetEq) anl)) (Lsyl (aneqd xClel hlInC) anr))))))))))))
		(def F local hlJ ((P1 P2 N1 X1 Q1 R1 N X Q R K H class) (dummy v y set)) class (str "relationClass v y (hlA " ALL " v y \\/ hlB " ALL " v y)"))
		(theorem F hlJAt ((P1 P2 N1 X1 Q1 R1 N X Q R K H class) (v y set)) (str "iterEdge v y (hlJ " ALL ") <-> hlA " ALL " v y \\/ hlB " ALL " v y")
			(named '(!! relationAt a b (exp (oreqd (imp hlAC) (imp hlBC))))))
		(define STEP "E. w E. t ((t es. z /\\ iterEdge v w (yl_held (yl_upStep P1 N1 X1 Q1 R1 N X Q R) G)) /\\ iterEdge w t (hlJ P1 P2 N1 X1 Q1 R1 N X Q R K H))")
		(def F local hlGo ((P1 P2 N1 X1 Q1 R1 N X Q R K H G class) (z v set) (dummy w t set)) wff STEP)
		(theorem F hlGoI ((P1 P2 N1 X1 Q1 R1 N X Q R K H G class) (z v w t set))
			(str "(t es. z /\\ iterEdge v w (yl_held " UP " G)) /\\ iterEdge w t (hlJ " ALL ") -> hlGo " ALL " G z v")
			(named (put-as 'w1 V (put-as 't1 V `(iand
				(iand (mpbird (Lsyl elemEq ,(set-eq 'anr)) ,(fst (fst (up 2)))) (mpbird (Lsyl edgeR ,(set-eq (at 2 1))) ,(snd (fst (up 2)))))
				(mpbird (bitrd (Lsyl edgeL ,(set-eq (at 2 1))) (Lsyl edgeR ,(set-eq 'anr))) ,(snd (up 2))))))))
		(theorem F hlStepOf ((P1 P2 N1 X1 Q1 R1 N X Q R K H G class) (bound z v y set))
			(str "(" GIVE " /\\ run_on (yl_held " LO " H) z) /\\ (y es. z /\\ iterEdge v y (hlJ " ALL ")) -> hlGo " ALL " G z v")
			(named (split `(Lsyl (bi1i hlJAt) ,(snd 'anr))
				(uses '(t) `(Lmpd ,(fst (snd (up 1))) ,(all-of '(y) (snd (fst (up 1)))))
					(split `(Lsyl (!! hlNext y t) (iand (iand ,(fst (fst (up 2))) ,(at 2 1)) ,(snd 'anr)))
						(uses '(w) 'anr `(Lsyl hlGoI (iand (iand ,(fst (at 4 2)) ,(fst 'anr)) (Lsyl (bi2i hlJAt) (orld ,(snd 'anr))))))
						(uses '(w) 'anr (uses '(p) `(Lsyl hlBack (iand (iand (iand ,(snd (fst (up 4))) ,(fst (snd (up 4)))) (Lsyl hlAIn ,(at 4 1))) ,(snd 'anr)))
							`(Lsyl hlGoI (iand (iand ,(fst 'anr) ,(fst (at 5 4))) (Lsyl (bi2i hlJAt) (orrd ,(snd 'anr)))))))))
				(uses '(w) `(Lsyl hlAnswer (iand ,(fst (fst (up 1))) anr))
					`(Lsyl hlGoI (iand (iand ,(fst (snd (up 2))) ,(fst 'anr)) (Lsyl (bi2i hlJAt) (orld ,(snd 'anr)))))))))
		(theorem F hlStep ((P1 P2 N1 X1 Q1 R1 N X Q R K H G class) (bound z v y w t set))
			(str "(" GIVE " /\\ run_on (yl_held " LO " H) z) /\\ (y es. z /\\ iterEdge v y (hlJ " ALL ")) -> " STEP) 'hlStepOf)
		(theorem F hlStart ((P1 P2 N1 X1 Q1 R1 N X Q R K H class) (a x t v set))
			(str "((pr mz mz e. K /\\ mz e. H) /\\ (t ec. " UST " /\\ yl_rel P2 N1 N t a)) /\\ (x = pr a mz /\\ v = pr t mz) -> hlA " ALL " v x")
			(named (put-as 't1 V (put-as 'u1 nil-set (put-as 's1 V (put-as 'l1 nil-set
				`(iand
					(iand (mEqTrd ,(snd (snd (up 4))) ,(cong2 `(opsSym ,(at 4 1)) `(opsSym ,(at 4 2)))) (mEqTrd ,(fst (snd (up 4))) ,(cong2 `(opsSym ,(at 4 3)) `(opsSym ,(at 4 4)))))
					(iand
						(iand (iand
								(mpbird (Lsyl congr_ylUR ,(iands same same (at 4 1) (at 4 2))) (Lsyl ylURI ,(fst (snd (fst (up 4))))))
								(sylc xElL (opsSym ,(cong2 (at 4 2) (at 4 4))) ,(fst (fst (fst (up 4))))))
							(Lsyl ylMem (iand ,(at 4 4) ,(snd (fst (fst (up 4)))))))
						(mpbird (Lsyl congr_yl_rel ,(iands same same same (at 4 1) (at 4 3))) ,(snd (snd (fst (up 4)))))))))))))
		(theorem F hlCalls ((Q R C B class)) #"yl_owns (yl_rows Q R C B) Q mz" (named '(!! ax_gen u (!! ax_gen l (!! ax_gen e yl_rowsCall2)))))
		(theorem F hlReturnsK ((P T P2 N Q R J K H class)) #"J = K -> (yl_returns P T P2 N Q R J H <-> yl_returns P T P2 N Q R K H)" (proof (by congr)))
		(theorem F hlAboveK ((J K H G class)) #"J = K -> (yl_above J H G <-> yl_above K H G)" (proof (by congr)))
		(define given `(La1i (iani (iani (ylLinksOf links) (!! yl_widenSafe b s c k part ,names ,start safe)) (iani (iani returns hlCalls) above))))
		(theorem F pub yl_haltsRows ((P1 P2 N1 X1 Q1 R1 C1 B1 N X Q R M Y O S G H class) (links #"yl_linksRows P1 P2 N1 X1 Q1 R1 C1 B1 N X Q R")
				(part #"yl_part M Y O S (yl_or N1 N) (yl_or X1 X) (yl_or Q1 Q) (yl_or R1 R)") (safe #"yl_safe (yl_start P1 M) (yl_step P1 M Y O S)")
				(returns #"yl_returns (yl_lo P1 P2 N) (yl_loStep P1 P2 N X Q R) P2 N1 Q1 R1 (yl_rows Q1 R1 C1 B1) H")
				(early #"yl_early H") (above #"yl_above (yl_rows Q1 R1 C1 B1) H G") (halts #"yl_halts (yl_start P1 M) (yl_step P1 M Y O S) G"))
			#"yl_halts (yl_start (yl_or P1 P2) N) (yl_loStep P1 P2 N X Q R) H"
			(named `(!! hlHalts a x (yl_linkSafeRows links part safe) (inotda
				,(uses '(t) `(Lsyl (!! ylStartRel t) (iand (La1i (ax_mp links anl)) ,(fst 'anl)))
					(wits `((v ,(pS V nil-set)))
						`(sylc absurd
							(Lmpd (iand ,(fst (at 2 1)) anr) (La1i (ax_mp (!! yl_haltsWiden b s c k part ,names ,start safe halts) hlHaltsE)))
							(Lsyl (!! run_endlessSim z v1 y w t1 (!! hlStep z v1 y w t1)) (iand ,given
								(iand ,(snd (up 2)) (Lsyl (bi2i hlJAt) (orld (Lsyl hlStart (iand
									(iand (La1i (iani yl_rowsNil2 (ax_mp early anl))) ,(at 2 1)) (iand ,(snd (fst (up 2))) anr)))))))))))))))
		(theorem F pub yl_haltsLink ((P1 P2 N1 X1 Q1 R1 C1 N X Q R M Y O S G H class) (links #"yl_links P1 P2 N1 X1 Q1 R1 C1 N X Q R")
				(part #"yl_part M Y O S (yl_or N1 N) (yl_or X1 X) (yl_or Q1 Q) (yl_or R1 R)") (safe #"yl_safe (yl_start P1 M) (yl_step P1 M Y O S)")
				(returns #"yl_returns (yl_lo P1 P2 N) (yl_loStep P1 P2 N X Q R) P2 N1 Q1 R1 (yl_cause Q1 R1 C1) H")
				(early #"yl_early H") (above #"yl_above (yl_cause Q1 R1 C1) H G") (halts #"yl_halts (yl_start P1 M) (yl_step P1 M Y O S) G"))
			#"yl_halts (yl_start (yl_or P1 P2) N) (yl_loStep P1 P2 N X Q R) H"
			(named '(yl_haltsRows (ax_mp links (bi1i (!! yl_linksAre k))) part safe (ax_mp returns (bi1i (ax_mp yl_causeIs hlReturnsK))) early
				(ax_mp above (bi1i (ax_mp yl_causeIs hlAboveK))) halts)))
))
