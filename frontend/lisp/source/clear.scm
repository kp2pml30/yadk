# In every state of a run of a program that is a text each name has 1 value, and the tables leave a choice only to the platform
(define-library (frontend lisp source clear)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset meet clashed inst)
		(only (frontend lisp source fine) fine)
		(only (frontend lisp source keeps) add-decided)
		(prefix (only (frontend lisp source fine-text) F) frontend/lisp/source/fine-text:)
		(prefix (only (frontend lisp source one-run) F) frontend/lisp/source/one-run:)
		(prefix (only (frontend lisp source keeps) F) frontend/lisp/source/keeps:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/source/clear"))
		(import-unit F frontend/lisp/source/one-run:F)
		(import-unit F frontend/lisp/source/keeps:F)
		(import-unit F frontend/lisp/source/fine-text:F)

		# -- The rows of the 2 tables
		(theorem F lcRowUp ((n y a e v set)) #"(rwRow n y /\ y = pr a (pr e v)) /\ e = lm_gaveUp -> mz = u1" (proof (by decide lp_pure bytes_seq)))
		(theorem F lcOperationUp ((n y a e v set)) #"(rwOperation n y /\ y = pr a (pr e v)) /\ e = lm_gaveUp -> mz = u1" (proof (by decide bytes_seq io_starts finiteNat lp_gives lp_failed)))
		(theorem F lcOperationsAlike ((n y x a e v f w set)) #"(rwOperation n y /\ rwOperation n x) /\ (y = pr a (pr e v) /\ x = pr a (pr f w)) -> lm_alike e f"
			(proof (by decide bytes_seq io_starts finiteNat lp_gives lp_failed (through rwGivesName))))
		# Y, <a, <e, v>>, as an edge from n, D facts behind the one that <n, Y> is in the class, P; EDGES says what its edges are
		(define (edge edges d p) `(Lsyl (bi1i ,edges) (Lsyl (bi2i xEdge) (sylc xElL (sylc xPairEq ,refl ,(sym (at d d))) ,p))))
		(define triple '(La1i (xSetP xSetS (xSetP xSetS xSetS))))
		(define (goes-on edges up-row)
			`(!! opsUse y1 ,triple (Lsyl inot (exp (sylc absurd (La1i ,(ne 0 1)) (Lsyl ,up-row (iand (iand ,(down (edge edges 1 (up 1))) ,(at 2 1)) anr)))))))
		(theorem F lcPrimGoesOn ((n a e v set)) #"lm_row lp_table n a e v -> ~ e = lm_gaveUp" (goes-on 'rwRowAt 'lcRowUp))
		(theorem F lcOperationGoesOn ((n a e v set)) #"lm_row lp_operations n a e v -> ~ e = lm_gaveUp" (goes-on 'rwOperationAt 'lcOperationUp))
		(theorem F lcOperationAlike ((n a e v f w set)) #"lm_row lp_operations n a e v /\ lm_row lp_operations n a f w -> lm_alike e f"
			`(!! opsUse y1 ,triple (!! opsUse x1 ,triple
				(Lsyl lcOperationsAlike (iand (iand ,(down (edge 'rwOperationAt 1 (fst (up 1)))) ,(edge 'rwOperationAt 2 (snd (up 2)))) (iand ,(at 2 1) ,(at 2 2)))))))
		(define (all names p) (foldr (λ (x p) `(!! ax_gen ,x ,p)) p names))
		(theorem F lcTableClear () #"lm_clearTable lp_table"
			(all '(n a e v f w)
				'(iand (Lsyl lnEqual lp_tableOnce) (Lsyl lcPrimGoesOn anl))))
		(theorem F lcOperationsClear () #"lm_clearTable lp_operations"
			(all '(n a e v f w)
				`(iand
					(iand lcOperationAlike
						(exp (Lsyl lp_operationsOnce (iand ,(fst 'anl) (sylc xElL (sylc xPairEq ,refl (sylc xPairEq ,refl (sylc xPairEq ,(sym 'anr) ,refl))) ,(snd 'anl))))))
					(Lsyl lcOperationGoesOn anl))))
		(theorem F pub lm_tablesClear () #"lm_clearTable lp_table /\ lm_clearTable lp_operations" '(iani lcTableClear lcOperationsClear))

		# -- A fine state is clear
		(theorem F lcOneOf ((g x a b set)) (str (fine 1 'g) " /\\ (pr x a e. g /\\ pr x b e. g) -> a = b") '(Lsyl lfEnvOne (anim1 lfEnvFine)))
		(define F
			(add-decided F 'lcName '((s x g k a b set)) (str (fine 6 's) " /\\ (s = lm_ev (lm_var x) g k /\\ (pr x a e. g /\\ pr x b e. g)) -> a = b") '(through lcOneOf)))
		(theorem F lcClear ((s set)) (str (fine 6 's) " -> lm_clearName s")
			(foldr (λ (x p) `(!! iald ,x ,p)) '(exp lcName) '(x1 g1 k1 a1 b1)))

		# -- All states of a run are in Q, for a Q that a step does not leave
		(def F local lcOk ((Q V class) (dummy s h set)) wff #"E. s E. h (V = pr s h /\ s ec. Q)")
		(theorem F lcOkC ((Q V W class)) #"V = W -> (lcOk Q V <-> lcOk Q W)" (proof (by congr)))
		(def F local lcOks ((Q class) (dummy v set)) class #"{v | lcOk Q v}")
		(theorem F lcOksAt ((Q class) (v set)) #"v ec. lcOks Q <-> lcOk Q v" '(ax_mp mEqId (!! indBeta v1 lcOkC)))
		(theorem F lcOkOf ((Q class) (v s h set)) #"lcOk Q v /\ v = pr s h -> s ec. Q"
			(open 'anl
				(list '(s1 h1)
					`(mpbid (Lsyl xClel (Lsyl (bi1i mSetEq) ,(fst `(xInjD xSetS xSetS xSetS xSetS ,(tr2 (fst 'anr) (snd (up 1))))))) ,(snd 'anr)))))
		(theorem F lcRunStep ((P O Q class) (G wff) (v w set) (bound s e t set) (step #"s ec. Q /\ pr s (pr e t) e. lm_stepLimited P O -> t ec. Q"))
			#"(G /\ v ec. lcOks Q) /\ iterEdge v w (run_step (lm_stepLimited P O)) -> w ec. lcOks Q"
			(open '(Lsyl ioRunAt anr)
				(list '(s h t k)
					(note `(Lsyl lcOkOf (iand (Lsyl (bi1i lcOksAt) ,(snd (fst (up 1)))) ,(fst (fst 'anr))))
						(open (snd (at 2 1))
							(list '(e)
								(cases* 'anr
									`(Lsyl (bi2i lcOksAt) ,(ex '(t k) `(iand ,(snd (fst (at 4 1))) (Lsyl step (iand ,(at 4 2) ,(fst 'anr))))))
									`(sylc absurd (La1i lnNoUb) ,(fst 'anr)))))))))
		(theorem F lcAll ((P O Q class) (x y b h c k set) (bound s e t set) (step #"s ec. Q /\ pr s (pr e t) e. lm_stepLimited P O -> t ec. Q"))
			#"(x = pr b h /\ b ec. Q) /\ (lm_gets P O x y /\ y = pr c k) -> c ec. Q"
			`(Lsyl lcOkOf (iand
				(Lsyl (bi1i lcOksAt) (Lsyl (!! ioInd v w (!! lcRunStep s e t step))
					(iand (iand anl (Lsyl (bi2i lcOksAt) (Lsyl
							(!! xPut u (! xSetS b) (!! xPut j (! xSetS h) (iand ,(tr (fst (up 2)) `(sylc xPairEq ,(sym (at 2 1)) ,(sym (at 2 2))))
								(mpbird (Lsyl xClel (Lsyl (bi1i mSetEq) ,(at 2 1))) ,(snd (up 2))))))
							anl)))
						,(fst 'anr))))
				,(snd 'anr))))

		# -- All states of a run of a text are fine
		(def F local lcFines ((dummy s set)) class (str "{s | " (fine 6 's) "}"))
		(theorem F lcFinesAt ((s set)) (str "s ec. lcFines <-> " (fine 6 's)) `(ax_mp mEqId (!! indBeta v1 (Lsyl sx_indCong (sylc xPairEq ,refl Lid)))))
		(theorem F lcFineStep ((s e t set)) #"s ec. lcFines /\ pr s (pr e t) e. lm_stepLimited lp_table lp_operations -> t ec. lcFines"
			`(Lsyl (bi2i lcFinesAt)
				,(cases* '(Lsyl lnLimitedStep anr)
					(cases* 'anr
						`(Lsyl klGo (iand (Lsyl (bi1i lcFinesAt) ,(fst (up 2))) anr))
						(list 'Lsyl 'klDone (snd '(Lsyl (!! lnError m1) anr))))
					(list 'Lsyl 'klDone (snd (snd 'anr))))))
		(define F (add-decided F 'lcStart '((p s set)) (str (fine 3 'p) " /\\ s = lm_ev p mz (pr lm_kRun mz) -> " (fine 6 's))))
		(def F lm_textStart ((P H X class)) wff #"X = pr (lm_ev P mz (pr lm_kRun mz)) H")
		(theorem F pub lm_textClear ((i p x h set)) #"lm_text i p /\ lm_textStart p h x -> lm_allClear lp_table lp_operations x"
			`(!! opsUse b (La1i ,(tset '(0 p 0 (6 . 0) . 0)))
				(!! iald y1 (!! iald s1 (!! iald h1 (exp
					(Lsyl lcClear (Lsyl (bi1i lcFinesAt) (Lsyl (!! lcAll s e t lcFineStep)
						(iand
							(iand ,(tr (snd (up 2)) `(sylc xPairEq ,(sym (at 2 1)) ,refl))
								(Lsyl (bi2i lcFinesAt) (Lsyl lcStart (iand (Lsyl ltTextFine ,(fst (up 2))) ,(at 2 1)))))
							anr))))))))))
		(define clear '(iand (La1i lm_tablesClear) lm_textClear))
		(theorem F pub lm_textRuns ((i p x y z h set))
			#"lm_text i p /\ lm_textStart p h x -> lm_gets lp_table lp_operations x y /\ lm_gets lp_table lp_operations x z -> lm_oneRun lp_table lp_operations x y z"
			`(Lsyl lm_runsOnce ,clear))
		(theorem F pub lm_textEnds ((i p x y z h j k set))
			#"lm_text i p /\ lm_textStart p h x -> lm_gets lp_table lp_operations x y /\ lm_gets lp_table lp_operations x z -> y = pr mz j /\ z = pr mz k -> j = k \/ lm_part lp_table lp_operations x y z"
			`(Lsyl lm_endsOnce ,clear))

		# -- The history of a run only grows
		(def F local lcLog ((k set) (V class) (dummy s h set)) wff #"E. s E. h (V = pr s h /\ io_chain k io_adds h)")
		(theorem F lcLogC ((k set) (V W class)) #"V = W -> (lcLog k V <-> lcLog k W)" (proof (by congr)))
		(def F local lcLogs ((k set) (dummy v set)) class #"{v | lcLog k v}")
		(theorem F lcLogsAt ((k v set)) #"v ec. lcLogs k <-> lcLog k v" '(ax_mp mEqId (!! indBeta v1 lcLogC)))
		(theorem F lcLogOf ((k v h set) (S class) (hs #"xSet S")) #"v ec. lcLogs k /\ v = pr S h -> io_chain k io_adds h"
			(open '(Lsyl (bi1i lcLogsAt) anl)
				(list '(s1 h1) `(mpbid (Lsyl ioRC (Lsyl (bi1i mSetEq) ,(snd `(xInjD xSetS xSetS hs xSetS ,(tr2 (fst 'anr) (snd (up 1))))))) ,(snd 'anr)))))
		(theorem F lcLogNext ((k h l e set)) #"io_chain k io_adds h /\ l = pr e h -> io_chain k io_adds l"
			`(Lsyl ioRS (iand anl (Lsyl (bi2i (!! ioAddAt e1)) (!! xPut e1 xSetS ,(tr (down 'anr) `(sylc xPairEq ,(sym 'anr) ,refl)))))))
		(theorem F lcLogStep ((G wff) (S class) (k v w set)) #"(G /\ v ec. lcLogs k) /\ iterEdge v w (run_step S) -> w ec. lcLogs k"
			(open '(Lsyl ioRunAt anr)
				(list '(s h t l)
					(note `(Lsyl (lcLogOf xSetS) (iand ,(snd (fst (up 1))) ,(fst (fst 'anr))))
						(open (snd (at 2 1))
							(list '(e)
								`(Lsyl (bi2i lcLogsAt) ,(ex '(t l) `(iand ,(snd (fst (at 3 1)))
									,(cases* 'anr
										(cases* (snd 'anr) `(mpbird (Lsyl ioRC (Lsyl (bi1i mSetEq) ,(snd 'anr))) ,(at 5 2)) `(Lsyl lcLogNext (iand ,(at 5 2) ,(snd 'anr))))
										`(Lsyl lcLogNext (iand ,(at 4 2) ,(snd (snd 'anr))))))))))))))
		(theorem F lcGrows ((P O class) (x y t k j set)) #"(x = pr t k /\ lm_gets P O x y) /\ y = pr mz j -> io_chain k io_adds j"
			`(Lsyl (lcLogOf ,(num-set 0)) (iand
				(Lsyl (!! ioInd v w lcLogStep)
					(iand (iand (La1i tru) (Lsyl (bi2i lcLogsAt) (!! xPut s1 xSetS (!! xPut h1 xSetS
						(iand ,(tr (fst (fst (up 2))) `(sylc xPairEq ,(sym (at 2 1)) ,(sym 'anr))) (Lsyl ioR0 anr)))))) ,(snd 'anl)))
				anr)))

		# -- Runs that part have an error in them, or giving up, or another answer of the platform
		(def F lm_did ((H A class) (j set) (dummy x set)) wff #"E. x (x = pr A H /\ io_chain x io_adds j)")
		(def F lm_well ((j set) (dummy e m set)) wff #"~ E. e (io_has j e /\ (e = lm_gaveUp \/ E. m e = lm_err m))")
		(def F lm_answersAlike ((j k set) (dummy h a b set)) wff #"A. h A. a A. b ((lm_did h a j /\ lm_did h b k) /\ lm_alike a b -> a = b)")
		(define (real p) `(Lsyl inot (exp ,p)))
		(theorem F lcAlikeReal ((a b set)) #"lm_alike a b /\ (a = mz \/ b = mz) -> a = b" (proof (by decide)))
		(def F local lcIsErr ((a set) (dummy m set)) wff #"E. m a = lm_err m")
		(theorem F lcIsErrE ((a set) (bound m set)) #"lcIsErr a -> E. m a = lm_err m" 'Lid)
		(theorem F lcIsErrC ((a b set)) #"a = b -> (lcIsErr a <-> lcIsErr b)" (proof (by congr)))
		(theorem F lcWellE ((j set) (bound e set)) #"lm_well j -> ~ E. e (io_has j e /\ (e = lm_gaveUp \/ lcIsErr e))" 'Lid)
		(theorem F lcChoiceE ((P O class) (s a b set) (bound g w set))
			#"lm_choice P O s a b -> (lm_alike a b \/ (a = lm_gaveUp \/ b = lm_gaveUp)) \/ ~ E. g E. w lm_go P O s g w /\ (lcIsErr a /\ lcIsErr b)" 'Lid)
		(theorem F lcEndReal ((a set)) #"(a = lm_gaveUp \/ lcIsErr a) /\ a = mz -> mz = u1"
			(cases* 'anl (clashed (meet '(4 . 0) 0 (tr2 'anr (down 'anr)))) (open '(Lsyl (!! lcIsErrE m) anr) (list '(m) (clashed (meet '(1 . m) 0 (tr2 'anr (snd (up 2)))))))))
		(theorem F lcDid ((h a k j set)) #"(lnAdds a h k /\ ~ a = mz) /\ io_chain k io_adds j -> lm_did h a j"
			(cases* (fst 'anl)
				`(sylc absurd ,(snd (fst (up 1))) ,(fst 'anr))
				`(!! xPut x1 xSetS (iand ,(tr 'anr (snd (at 2 1))) (mpbird (!! exeqd n1 (Lsyl foldInit (Lsyl (bi1i mSetEq) anr))) ,(snd (up 2)))))))
		(theorem F lcDidE ((h a j set) (bound x set)) #"lm_did h a j -> E. x (x = pr a h /\ io_chain x io_adds j)" 'Lid)
		(theorem F lcBad ((h a j set) (Q wff)) #"lm_well j /\ (lm_did h a j /\ (a = lm_gaveUp \/ lcIsErr a)) -> Q"
			`(sylc absurd (Lsyl (!! lcWellE e1) anl) (!! xPut e1 xSetS
				(mpbird (aneqd (Lsyl ioHasC anr) (oreqd (Lsyl Teqeq1 anr) (Lsyl lcIsErrC anr)))
					(iand ,(down (open `(Lsyl (!! lcDidE x1) ,(fst 'anr)) (list '(x1)
						`(!! xPut k1 xSetS ,(ex '(x1) `(iand ,(tr (fst (at 2 1)) `(sylc xPairEq ,refl ,(sym 'anr))) ,(snd (at 2 1)))))))) ,(down (snd 'anr)))))))
		(theorem F lcAnswersC ((h a b n c d j k set))
			#"(h = n /\ a = c) /\ b = d -> (((lm_did h a j /\ lm_did h b k) /\ lm_alike a b -> a = b) <-> ((lm_did n c j /\ lm_did n d k) /\ lm_alike c d -> c = d))"
			(proof (by congr)))
		(theorem F lcAnswers ((h a b j k set)) #"lm_answersAlike j k -> ((lm_did h a j /\ lm_did h b k) /\ lm_alike a b -> a = b)"
			(inst '(h1 a1 b1) '(h a b) 'Lid (λ (p) `(mpbid (Lsyl lcAnswersC (iand (iand ,(at 3 1) ,(at 3 2)) ,(at 3 3))) ,p))))
		(theorem F lcSame ((P O class) (s h a k b l i j set))
			#"((lm_choice P O s a b /\ ~ a = b) /\ ((lnAdds a h k /\ io_chain k io_adds i) /\ (lnAdds b h l /\ io_chain l io_adds j))) /\ ((lm_well i /\ lm_well j) /\ lm_answersAlike i j) -> i = j"
			(lets
				((ne-ab (λ (d) (snd (fst (fst (up d)))))) (side (λ (d which) (which (snd (fst (up d))))))
					(did (λ (d which not0) `(Lsyl lcDid (iand (iand ,(fst (side d which)) ,not0) ,(snd (side d which))))))
					(not-alike (λ (which) (real `(sylc absurd ,(ne-ab 3) (Lsyl lcAlikeReal (iand ,(at 3 2) ,which))))))
					# the event of the run WHICH is IS, an end that is not well
					(bad (λ (d which is)
						`(Lsyl lcBad (iand ,(which (fst (snd (up d))))
							(iand ,(did d which (real `(sylc absurd (La1i ,(ne 0 1)) (Lsyl lcEndReal (iand ,(down is) anr))))) ,is))))))
				(cases* `(Lsyl (!! lcChoiceE g w) ,(fst (fst 'anl)))
					(cases* 'anr
						`(sylc absurd ,(ne-ab 2) (Lmpd (iand (iand ,(did 2 fst (not-alike '(orld anr))) ,(did 2 snd (not-alike '(orrd anr)))) anr) (Lsyl lcAnswers ,(snd (snd (up 2))))))
						(cases* 'anr (bad 3 fst '(orld anr)) (bad 3 snd '(orld anr))))
					(bad 1 fst `(orrd ,(fst (snd 'anr)))))))
		(theorem F pub lm_textSame ((i p x y z h j k set))
			#"lm_text i p /\ lm_textStart p h x -> lm_gets lp_table lp_operations x y /\ lm_gets lp_table lp_operations x z -> y = pr mz j /\ z = pr mz k -> (lm_well j /\ lm_well k) /\ lm_answersAlike j k -> j = k"
			`(exp (exp (exp
				,(cases* `(Lmpd ,(snd 'anl) (Lmpd ,(snd (fst 'anl)) (Lsyl lm_textEnds ,(fst (fst 'anl)))))
					'anr
					(open 'anr
						(list '(v1 p1 q1 s1 h1 a1 t1 b1 u1 k1 l1)
							(lets ((ends (snd (fst (up 2)))) (runs (fst (snd 'anr))) (by (snd (snd 'anr)))
									(side (λ (which) `(iand ,(snd (which by)) (Lsyl lcGrows (iand ,(which runs) ,(which ends)))))))
								`(Lsyl lcSame (iand (iand ,(snd (fst 'anr)) (iand ,(side fst) ,(side snd))) ,(snd (up 2))))))))))))
	))
