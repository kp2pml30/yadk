# Every state of a program that is a text is clear, but where `eq?` or `eqv?` is free
(define-library (frontend lisp source clear)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset inst)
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
		(def F lm_asksWell ((S class) (dummy x k set)) wff
			(str "A. x A. k ((S = lm_ap (lm_prim lp_eq) (lp_two x x) k -> lp_small x) /\\ "
				"(S = lm_ap (lm_prim lp_eqv) (lp_two x x) k -> lp_small x \\/ lp_isNum x))"))
		(def F lm_allAskWell ((x set) (dummy y s h set)) wff #"A. y A. s A. h (lm_gets lp_table x y /\ y = pr s h -> lm_asksWell s)")

		# -- 2 rows of the table for the same arguments
		(def F local lcWell ((N X Y class)) wff #"(N = lp_eq -> X = Y -> lp_small X) /\ (N = lp_eqv -> X = Y -> lp_small X \/ lp_isNum X)")
		(theorem F lcSameOnce ((v w x y set) (A wff)) #"(lp_same v x y A /\ lp_same w x y A) /\ (x = y -> A) -> v = w"
			(let ((no (λ (both none) `(sylc absurd (Lsyl anr ,none) (iand ,(snd both) (Lmpd ,(snd both) ,(snd (up 2))))))))
				(cases* (fst 'anl)
					(cases* (snd (fst (up 1))) (to (fst (at 2 1)) (fst (at 2 2))) (no (at 2 1) (at 2 2)))
					(cases* (snd (fst (up 1))) (no (at 2 2) (at 2 1)) (to (fst (at 2 1)) (fst (at 2 2)))))))
		(theorem F lcEqIs ((n x y v set)) #"n = lp_eq /\ lp_binary n x y v -> lp_same v x y (lp_small x)" (proof (by decide lp_same)))
		(theorem F lcEqvIs ((n x y v set)) #"n = lp_eqv /\ lp_binary n x y v -> lp_same v x y (lp_small x \/ lp_isNum x)" (proof (by decide lp_same)))
		(theorem F lcBinaryOnce ((n x y v w set)) #"(lp_binary n x y v /\ lp_binary n x y w) /\ lcWell n x y -> v = w"
			(let ((same (λ (is g well)
							`(Lsyl lcSameOnce (iand (iand (Lsyl ,is (iand anr ,(fst (fst g)))) (Lsyl ,is (iand anr ,(snd (fst g))))) (Lmpd anr ,(well (snd g))))))))
				(cases* '(La1i em) (same 'lcEqIs (up 1) fst)
					(cases* '(La1i em) (same 'lcEqvIs (up 2) snd) `(Lsyl rwBinaryFun (iand ,(fst (up 2)) (iand ,(at 2 1) anr)))))))
		(theorem F lcBindsC ((Q R A B G H J K class)) #"Q = R /\ (A = B /\ (G = H /\ J = K)) -> (lm_binds Q A G J <-> lm_binds R B H K)" (proof (by congr)))
		(theorem F lcRecordC ((X Y T U class)) #"X = Y /\ T = U -> (klIsRecord X T <-> klIsRecord Y U)" (proof (by congr)))
		(theorem F lcOneOf ((g x a b set)) (str (fine 1 'g) " /\\ (pr x a e. g /\\ pr x b e. g) -> a = b") '(Lsyl lfEnvOne (anim1 lfEnvFine)))
		(define F
			(add-decided F 'lcFieldsOnce '((n a v w set)) (str (fine 0 'a) " /\\ (klField n a v /\\ klField n a w) -> v = w") 'klIsRecord
				'(through lm_bindsOnce lcOneOf) '(same lcBindsC lcRecordC)))
		(define F
			(add-decided F 'lcUnaryFields '((n x a v w set)) "rwUnary n x v /\\ klField n a w -> mz = u1" 'rwIsPair 'rwIsSymbol 'lp_isInt 'lp_isProc 'klIsRecord 'lm_binds))
		(define F (add-decided F 'lcBinaryFields '((n x y a v w set)) "lp_binary n x y v /\\ klField n a w -> mz = u1" 'lp_same 'klIsRecord 'lm_binds))
		(define F (add-decided F 'lcArithFields '((n x y a v w set)) "lp_arith n x y v /\\ klField n a w -> mz = u1" 'lp_parts 'lp_num 'lp_divides 'lp_says 'lm_binds))
		(def F local lcAsks ((N A class) (dummy x y set)) wff #"A. x A. y (A = lp_two x y -> lcWell N x y)")
		(theorem F lcAsksC ((N M A B class)) #"N = M /\ A = B -> (lcAsks N A <-> lcAsks M B)" (proof (by congr)))
		(theorem F lcWellC ((N X Y Z W class)) #"X = Z /\ Y = W -> (lcWell N X Y <-> lcWell N Z W)" (proof (by congr)))
		(theorem F lcAsksAt ((n x y set)) #"lcAsks n (lp_two x y) -> lcWell n x y"
			(inst '(x1 y1) '(x y) 'Lid
				(λ (p) `(mpbid (Lsyl lcWellC (iand ,(at 2 1) ,(at 2 2))) (Lmpd ,(let ((is (λ (i) (sym (at 2 i))))) `(sylc xPairEq ,refl (sylc xPairEq ,(is 1) (sylc xPairEq ,refl (sylc xPairEq ,(is 2) ,refl))))) ,p)))))
		(theorem F lcUnaryC ((N X V M Y W class)) #"N = M /\ (X = Y /\ V = W) -> (rwUnary N X V <-> rwUnary M Y W)" (proof (by congr)))
		(theorem F lcBinaryC ((N X Y V M Z U W class)) #"N = M /\ (X = Z /\ (Y = U /\ V = W)) -> (lp_binary N X Y V <-> lp_binary M Z U W)" (proof (by congr)))
		(theorem F lcArithC ((N X Y V M Z U W class)) #"N = M /\ (X = Z /\ (Y = U /\ V = W)) -> (lp_arith N X Y V <-> lp_arith M Z U W)" (proof (by congr)))
		(define F
			(add-decided F 'lcRowOnce '((n a v w set)) (str "(" (fine 0 'a) " /\\ lcAsks n a) /\\ (klRow n a v /\\ klRow n a w) -> v = w")
				'(through rwUnaryOnce lcAsksAt lcBinaryOnce rwArithFun rwNotBoth lcFieldsOnce lcUnaryFields lcBinaryFields lcArithFields)
				'(same lcAsksC lcUnaryC lcBinaryC lcArithC)))

		# -- Rows with an event
		(define shapes '(rwIsPair rwIsSymbol lp_isInt lp_isProc klIsRecord lm_binds lp_same lp_says lp_parts lp_num lp_divides lp_octets lp_decodes word_below bytes_seq io_starts finiteNat))
		(define F (apply add-decided (ilist F 'lcPureEffect '((n a e v w set)) "klRow n a v /\\ lp_effect n a e w -> mz = u1" shapes)))
		(theorem F lcOctetsC ((L M S T class)) #"L = M /\ S = T -> (lp_octets L S <-> lp_octets M T)" (proof (by congr)))
		(theorem F lcDecodesC ((L M S T class)) #"L = M /\ S = T -> (lp_decodes L S <-> lp_decodes M T)" (proof (by congr)))
		(define F
			(add-decided F 'lcEventsAlike '((n a e v f w set)) "lp_effect n a e v /\\ lp_effect n a f w -> lm_alike e f" 'word_below 'bytes_seq 'io_starts
				'(through rwOctOnce rwCodeOnce) '(same lcOctetsC lcDecodesC)))
		(define F
			(add-decided F 'lcEventsOnce '((n a e v f w set)) "(lp_effect n a e v /\\ lp_effect n a f w) /\\ e = f -> v = w" 'word_below 'bytes_seq 'io_starts
				'(through rwOctOnce rwCodeOnce loOctOnce) '(same lcOctetsC lcDecodesC)))
		(theorem F lcPureOnce ((n a v w set)) (str "(" (fine 0 'a) " /\\ lcAsks n a) /\\ (lp_pure n a v /\\ lp_pure n a w) -> v = w")
			'(Lsyl lcRowOnce (anim2 (anim klRowOf klRowOf))))
		(theorem F lcPureNoEvent ((n a e v w set)) #"lp_pure n a v /\ lp_effect n a e w -> mz = u1" '(Lsyl lcPureEffect (anim1 klRowOf)))

		# -- A fine state is clear
		(define two-rows (str "((" (fine 0 'a) " /\\ lcAsks n a) /\\ (klEntry n y /\\ klEntry n z)) /\\ (y = pr a (pr e v) /\\ z = pr a (pr f w))"))
		(define (add-two u name stmt)
			(add-decided u name '((n a e v f w y z set)) stmt '(through lcPureOnce lcPureNoEvent lcEventsAlike lcEventsOnce)
				'(same klPureC klEffectC lcAsksC lcAlikeC)))
		(theorem F lcAlikeC ((E F D B class)) #"E = D /\ F = B -> (lm_alike E F <-> lm_alike D B)" (proof (by congr)))
		(define F (add-two F 'lcTwoAlike (str two-rows " -> lm_alike e f")))
		(define F (add-two F 'lcTwoOnce (str "(" two-rows ") /\\ e = f -> v = w")))
		(theorem F lcRows ((n a e v f w set))
			(str "(" (fine 0 'a) " /\\ lcAsks n a) /\\ (lm_row lp_table n a e v /\\ lm_row lp_table n a f w) -> lm_alike e f /\\ (e = f -> v = w)")
			(let ((entry (λ (p i) `(Lsyl (bi1i klEntryAt) (sylc xElL (sylc xPairEq ,refl ,(sym (at 2 i))) ,p)))) (triple '(La1i (xSetP xSetS (xSetP xSetS xSetS)))))
				`(!! opsUse y1 ,triple (!! opsUse z1 ,triple
					,(note `(iand (iand ,(fst (up 2)) (iand ,(entry (fst (snd (up 2))) 1) ,(entry (snd (snd (up 2))) 2))) (iand ,(at 2 1) ,(at 2 2)))
						'(iand (Lsyl lcTwoAlike anr) (exp (Lsyl lcTwoOnce (anim1 anr)))))))))
		(theorem F lcAsksC2 ((S X K Y L class))
			(let ((asks (λ (x k) (str "(S = lm_ap (lm_prim lp_eq) (lp_two " x " " x ") " k " -> lp_small " x ") /\\ (S = lm_ap (lm_prim lp_eqv) (lp_two " x " " x ") " k " -> lp_small " x " \\/ lp_isNum " x ")"))))
				(str "X = Y /\\ K = L -> ((" (asks "X" "K") ") <-> (" (asks "Y" "L") "))"))
			(proof (by congr)))
		(theorem F lcWellAt ((s x k set))
			#"lm_asksWell s -> (s = lm_ap (lm_prim lp_eq) (lp_two x x) k -> lp_small x) /\ (s = lm_ap (lm_prim lp_eqv) (lp_two x x) k -> lp_small x \/ lp_isNum x)"
			(inst '(x1 k1) '(x k) 'Lid (λ (p) `(mpbid (Lsyl lcAsksC2 (iand ,(at 2 1) ,(at 2 2))) ,p))))
		(theorem F lcAsksOf ((s n a k set)) #"lm_asksWell s /\ s = lm_ap (lm_prim n) a k -> lcAsks n a"
			(let ((is (tr (snd (up 3))
							`(sylc xPairEq ,refl (sylc xPairEq (sylc xPairEq ,refl ,(at 2 1))
								(sylc xPairEq ,(tr (at 3 1) `(sylc xPairEq ,refl (sylc xPairEq ,refl (sylc xPairEq ,refl (sylc xPairEq ,(sym 'anr) ,refl))))) ,refl))))))
				`(!! iald x1 (!! iald y1 (exp (iand
					(exp (exp (Lmpd ,is ,(fst `(Lsyl lcWellAt ,(fst (up 3)))))))
					(exp (exp (Lmpd ,is ,(snd `(Lsyl lcWellAt ,(fst (up 3)))))))))))))
		(define F
			(add-decided F 'lcName '((s x g k a b set)) (str (fine 6 's) " /\\ (s = lm_ev (lm_var x) g k /\\ (pr x a e. g /\\ pr x b e. g)) -> a = b") '(through lcOneOf)))
		(define F (add-decided F 'lcArguments '((s n a k set)) (str (fine 6 's) " /\\ s = lm_ap (lm_prim n) a k -> " (fine 0 'a))))
		(theorem F lcClear ((s set)) (str (fine 6 's) " /\\ lm_asksWell s -> lm_clear lp_table s")
			(let ((all (λ (names p) (foldr (λ (x p) `(!! iald ,x ,p)) `(exp ,p) names))))
				`(iand
					,(all '(x1 g1 k1 a1 b1) `(Lsyl lcName (anim1 anl)))
					,(all '(n1 a1 k1 e1 v1 f1 w1)
						`(Lsyl lcRows (iand
							(iand (Lsyl lcArguments (iand ,(fst 'anl) ,(fst 'anr))) (Lsyl lcAsksOf (iand ,(snd 'anl) ,(fst 'anr))))
							,(snd 'anr)))))))

		# -- All states of a run are in Q, for a Q that a step does not leave
		(def F local lcOk ((Q V class) (dummy s h set)) wff #"E. s E. h (V = pr s h /\ s ec. Q)")
		(theorem F lcOkC ((Q V W class)) #"V = W -> (lcOk Q V <-> lcOk Q W)" (proof (by congr)))
		(def F local lcOks ((Q class) (dummy v set)) class #"{v | lcOk Q v}")
		(theorem F lcOksAt ((Q class) (v set)) #"v ec. lcOks Q <-> lcOk Q v" '(ax_mp mEqId (!! indBeta v1 lcOkC)))
		(theorem F lcOkOf ((Q class) (v s h set)) #"lcOk Q v /\ v = pr s h -> s ec. Q"
			(open 'anl
				(list '(s1 h1)
					`(mpbid (Lsyl xClel (Lsyl (bi1i mSetEq) ,(fst `(xInjD xSetS xSetS xSetS xSetS ,(tr2 (fst 'anr) (snd (up 1))))))) ,(snd 'anr)))))
		(theorem F lcRunStep ((Q class) (G wff) (v w set) (bound s e t set) (step #"s ec. Q /\ pr s (pr e t) e. lm_step lp_table -> t ec. Q"))
			#"(G /\ v ec. lcOks Q) /\ iterEdge v w (run_step (lm_step lp_table)) -> w ec. lcOks Q"
			(open '(Lsyl ioRunAt anr)
				(list '(s h t k)
					(note `(Lsyl lcOkOf (iand (Lsyl (bi1i lcOksAt) ,(snd (fst (up 1)))) ,(fst (fst 'anr))))
						(open (snd (at 2 1))
							(list '(e)
								(cases* 'anr
									`(Lsyl (bi2i lcOksAt) ,(ex '(t k) `(iand ,(snd (fst (at 4 1))) (Lsyl step (iand ,(at 4 2) ,(fst 'anr))))))
									`(sylc absurd (La1i lm_noUb) ,(fst 'anr)))))))))
		(theorem F lcAll ((Q class) (x y b h c k set) (bound s e t set) (step #"s ec. Q /\ pr s (pr e t) e. lm_step lp_table -> t ec. Q"))
			#"(x = pr b h /\ b ec. Q) /\ (lm_gets lp_table x y /\ y = pr c k) -> c ec. Q"
			`(Lsyl lcOkOf (iand
				(Lsyl (bi1i lcOksAt) (Lsyl (!! ioInd v w (!! lcRunStep s e t step))
					(iand (iand anl (Lsyl (bi2i lcOksAt) (Lsyl
							(!! xPut u (! xSetS b) (!! xPut j (! xSetS h) (iand ,(tr (fst (up 2)) `(sylc xPairEq ,(sym (at 2 1)) ,(sym (at 2 2))))
								(mpbird (Lsyl xClel (Lsyl (bi1i mSetEq) ,(at 2 1))) ,(snd (up 2))))))
							anl)))
						,(fst 'anr))))
				,(snd 'anr))))

		# -- All states of a run are fine
		(def F local lcFines ((dummy s set)) class (str "{s | " (fine 6 's) "}"))
		(theorem F lcFinesAt ((s set)) (str "s ec. lcFines <-> " (fine 6 's)) `(ax_mp mEqId (!! indBeta v1 (Lsyl sx_indCong (sylc xPairEq ,refl Lid)))))
		(theorem F lcFineStep ((s e t set)) #"s ec. lcFines /\ pr s (pr e t) e. lm_step lp_table -> t ec. lcFines"
			'(Lsyl (bi2i lcFinesAt) (Lsyl klStep (anim1 (bi1i lcFinesAt)))))
		(define F
			(add-decided F 'lcStart '((p s set)) (str (fine 3 'p) " /\\ s = lm_ev p (yb_set mz mz lp_sys) mz -> " (fine 6 's))))
		(define start-env `(smSetSet ,(num-set 0) ,(tset '(0 11 . 0))))
		(theorem F lcAskWellC ((s t set)) #"s = t -> (lm_asksWell s <-> lm_asksWell t)" (proof (by congr)))
		(theorem F lcAskC ((x y s h Y S H set))
			#"(y = Y /\ s = S) /\ h = H -> ((lm_gets lp_table x y /\ y = pr s h -> lm_asksWell s) <-> (lm_gets lp_table x Y /\ Y = pr S H -> lm_asksWell S))"
			`(imeqd (aneqd (Lsyl lnGetsTo ,(fst 'anl)) (bitrd (Lsyl Teqeq1 ,(fst 'anl)) (Lsyl Teqeq2 (sylc xPairEq ,(snd 'anl) anr))))
				(Lsyl lcAskWellC ,(snd 'anl))))
		(theorem F lcAskAt ((x v s h set)) #"lm_allAskWell x -> (lm_gets lp_table x v /\ v = pr s h -> lm_asksWell s)"
			(inst '(y1 s1 h1) '(v s h) 'Lid (λ (p) `(mpbid (Lsyl lcAskC (iand (iand ,(at 3 1) ,(at 3 2)) ,(at 3 3))) ,p))))
		(theorem F lcFineClear ((p x h set))
			(str "(" (fine 3 'p) " /\\ x = pr (lm_ev p (yb_set mz mz lp_sys) mz) h) /\\ lm_allAskWell x -> lm_allClear lp_table x")
			`(!! opsUse b (La1i (xSetP ,(num-set 0) (xSetP xSetS (xSetP ,start-env ,(num-set 0)))))
				(!! iald y1 (!! iald s1 (!! iald h1 (exp
					(Lsyl lcClear (iand
						(Lsyl (bi1i lcFinesAt) (Lsyl (!! lcAll s e t lcFineStep)
							(iand
								(iand ,(tr (snd (fst (up 2))) `(sylc xPairEq ,(sym (at 2 1)) ,refl)) (Lsyl (bi2i lcFinesAt) (Lsyl lcStart (iand ,(fst (fst (up 2))) ,(at 2 1)))))
								anr)))
						(Lmpd anr (Lsyl lcAskAt ,(snd (up 2))))))))))))
		(theorem F pub lm_textClear ((i p x h set))
			#"lm_text i p /\ x = pr (lm_ev p (yb_set mz mz lp_sys) mz) h -> lm_allAskWell x -> lm_allClear lp_table x"
			'(exp (Lsyl lcFineClear (anim1 (anim1 ltTextFine)))))

		# -- The states of `(eq? '() '())` in the environment g, until the call; then a value, then the end
		(def F lmc_eq () class #"lm_call (lm_arg (lm_const (lm_prim lp_eq)) (lm_arg (lm_const lm_nil) (lm_arg (lm_const lm_nil) lm_end)))")
		(define program (tset '(5 7 (1 6 . 5) 7 (1 0 . 0) 7 (1 0 . 0) 6 . 0)))
		(define tour
			(lets ((nil "(lm_const lm_nil)") (args-2 (str "(lm_arg " nil " lm_end)")) (args-1 (str "(lm_arg " nil " " args-2 ")")) (all (str "(lm_arg (lm_const (lm_prim lp_eq)) " args-1 ")"))
					(rest (λ (v k) (str "(pr (lm_kRest " v ") " k ")"))) (arg (λ (more k) (str "(pr (lm_kArg " more " g) " k ")")))
					(ev (λ (e k) (str "lm_ev " e " g " k))) (rt (λ (v k) (str "lm_rt (lm_one " v ") " k)))
					(k-0 "(pr lm_kCall mz)") (k-1 (rest "(lm_prim lp_eq)" k-0)) (k-2 (rest "lm_nil" k-1)) (k-3 (rest "lm_nil" k-2)))
				(list
					(ev "lmc_eq" "mz") (ev all k-0)
					(ev "(lm_const (lm_prim lp_eq))" (arg args-1 k-0)) (rt "(lm_prim lp_eq)" (arg args-1 k-0)) (ev args-1 k-1)
					(ev nil (arg args-2 k-1)) (rt "lm_nil" (arg args-2 k-1)) (ev args-2 k-2)
					(ev nil (arg "lm_end" k-2)) (rt "lm_nil" (arg "lm_end" k-2)) (ev "lm_end" k-3)
					(rt "lm_nil" k-3) (rt "(lm_one lm_nil)" k-2) (rt "(lp_two lm_nil lm_nil)" k-1) (rt "(lm_pair (lm_prim lp_eq) (lp_two lm_nil lm_nil))" k-0)
					"lm_ap (lm_prim lp_eq) (lp_two lm_nil lm_nil) mz")))
		(def F local lcTour ((S G class) (dummy v g set)) wff
			(str "E. g (g = G /\\ (" (fold (λ (all s) (str "(" all " \\/ S = " s ")")) "S = mz" tour) " \\/ E. v S = lm_rt v mz))"))
		(define F
			(add-decided F 'lcTourGo '((s e t g set)) "lcTour s g /\\ lm_go lp_table s e t -> lcTour t g" 'lm_binds 'lm_isList))
		(define F (add-decided F 'lcTourEq '((s g x k set)) "lcTour s g /\\ s = lm_ap (lm_prim lp_eq) (lp_two x x) k -> lp_small x"))
		(define F (add-decided F 'lcTourEqv '((s g x k set)) "lcTour s g /\\ s = lm_ap (lm_prim lp_eqv) (lp_two x x) k -> lp_small x \\/ lp_isNum x"))
		(define F (add-decided F 'lcTourStart '((s g set)) "s = lm_ev lmc_eq g mz -> lcTour s g"))
		(define F (add-decided F 'lcTourEnd '((s g set)) "s = mz -> lcTour s g"))
		(define F (add-decided F 'lcTourFine '((p set)) (str "p = lmc_eq -> " (fine 3 'p))))
		(theorem F lcTourC ((S T G class)) #"S = T -> (lcTour S G <-> lcTour T G)" (proof (by congr)))
		(def F local lcTours ((g set) (dummy s set)) class #"{s | lcTour s g}")
		(theorem F lcToursAt ((s g set)) #"s ec. lcTours g <-> lcTour s g" '(ax_mp mEqId (!! indBeta v1 lcTourC)))
		(theorem F lcTourStep ((g s e t set)) #"s ec. lcTours g /\ pr s (pr e t) e. lm_step lp_table -> t ec. lcTours g"
			(cases* `(mpbid (La1i (ax_mp mEqId (lmStepAt xSetS))) anr)
				`(Lsyl (bi2i lcToursAt) (Lsyl lcTourGo (anim1 (Lsyl (bi1i lcToursAt) anl))))
				'(Lsyl (bi2i lcToursAt) (Lsyl lcTourEnd (Lsyl anr (Lsyl anr (Lsyl (!! klErr f1 u1 m1 n1) anr)))))))
		(theorem F lcTourAll ((x h set)) #"x = pr (lm_ev lmc_eq (yb_set mz mz lp_sys) mz) h -> lm_allAskWell x"
			(let ((same-env (sym (at 3 1))))
				`(!! opsUse g (La1i ,start-env)
					(!! opsUse b (La1i (xSetP ,(num-set 0) (xSetP ,program (xSetP xSetS ,(num-set 0)))))
						(!! iald y1 (!! iald s1 (!! iald h1 (exp
							,(note
								`(Lsyl (bi1i lcToursAt) (Lsyl (!! lcAll s e t lcTourStep)
									(iand
										(iand
											,(tr (up 3) `(sylc xPairEq ,(tr `(sylc xPairEq ,refl (sylc xPairEq ,refl (sylc xPairEq ,same-env ,refl))) (sym (at 3 2))) ,refl))
											(Lsyl (bi2i lcToursAt) (Lsyl lcTourStart ,(at 3 2))))
										anr)))
								`(!! iald x1 (!! iald k1 (iand (exp (Lsyl lcTourEq (anim1 anr))) (exp (Lsyl lcTourEqv (anim1 anr)))))))))))))))
		(theorem F pub lmc_eqClear ((x h set)) #"x = pr (lm_ev lmc_eq (yb_set mz mz lp_sys) mz) h -> lm_allAskWell x /\ lm_allClear lp_table x"
			`(iand lcTourAll
				(!! opsUse p (La1i ,program)
					(Lsyl lcFineClear (iand
						(iand (Lsyl lcTourFine anr) ,(tr 'anl `(sylc xPairEq (sylc xPairEq ,refl (sylc xPairEq ,(sym 'anr) ,refl)) ,refl)))
						(Lsyl lcTourAll anl))))))
	))
