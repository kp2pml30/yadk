# The names of values that wait, the last one first, are those that a call gets, the first one first
(define-library (frontend lisp push orders)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp push ops) use-all)
		(only (frontend lisp push intro) close-0 close-1)
		(only (frontend lisp push over) over-classes)
		(prefix (only (frontend lisp push builds) F) frontend/lisp/push/builds:)
		(prefix (only (frontend lisp push joins) F) frontend/lisp/push/joins:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/orders"))
		(import-unit F frontend/lisp/push/builds:F)
		(import-unit F frontend/lisp/push/joins:F)
		(define (mp* lemma . ps) (fold (λ (acc p) `(Lmpd ,p ,acc)) `(La1i ,lemma) ps))
		(define (at-rule step) `(!! relationAt i1 y1 @ exp @ Lsyl ,step (iand ,(eqs 'anl) ,(eqs 'anr))))

		# -- A list with a first element is made of its parts
		(def F local lcgWhole ((X class)) wff #"sx_head X = sym_Cons -> X = sx_Cons (sx_arg1 X) (sx_arg2 X)")
		(theorem F lcgWholeC ((X Y class)) #"X = Y -> (lcgWhole X <-> lcgWhole Y)" (proof (by congr)))
		(theorem F lcgWholeNil () #"lcgWhole sx_Nil" `(sylc absurd (La1i ,(sx-sym-ne 'Nil 'Cons)) ,(tr (sym '(La1i sx_headNode)) 'Lid)))
		(theorem F lcgWholeCons ((H L class)) #"lcgWhole (sx_Cons H L)" `(La1i (ax_mp tru ,(sym '(sylc sx_Cons_eq (La1i sx_arg1Node) (La1i sx_arg2Node))))))
		(theorem F lcgWholeAll ((T X class)) #"sx_isList T X -> lcgWhole X"
			`(Lsyl (!! sx_abE u v lcgWholeC)
				(!! sx_isListInd x l (ax_mp lcgWholeNil (ax_mp sx_Nil_set (!! sx_abI u v lcgWholeC)))
					(exp (exp (sylc (!! sx_abI u v lcgWholeC) (La1i (ax_mp ws_setSet (ax_mp ws_setSet sx_Cons_set))) (La1i lcgWholeCons)))))))

		# -- The rules of `lpc_names`
		(def F local lcgStep ((i y set) (dummy l a x set)) wff
			#"y = pr mz sx_Nil \/ E. l E. a E. x ((pr l a e. i /\ sx_isNat x) /\ y = pr (pr l (natv x)) (list_append a (sx_Cons x sx_Nil)))")
		(theorem F lcgStepC ((i y j x set)) #"i = j /\ y = x -> (lcgStep i y <-> lcgStep j x)" (proof (by congr)))
		(theorem F lcgStepAt ((i y set)) #"iterEdge i y lpc_namesRule <-> lcgStep i y" (with-dummies (d1 d2 d3) (at-rule 'lcgStepC)))
		(theorem F lcgAppSet ((a x set)) #"xSet (list_append a (sx_Cons x sx_Nil))"
			'(ax_mp (ax_mp sx_Nil_set (ax_mp ws_setSet sx_Cons_set)) (ax_mp ws_setSet list_appendSet)))
		(theorem F lcgNone () #"lpc_names mz sx_Nil"
			(with-dummies (l1 a1 x1)
				'(ax_mp tru (Lsyl (!! lpiLeaf y1 i1 (Lsyl (bi2i lcgStepAt) (orld anr))) (iand Lid (La1i (xSetP (xSetN pZeroNat) sx_Nil_set)))))))
		(def F local lcgFrom ((i y l a x set)) wff #"(pr l a e. i /\ sx_isNat x) /\ y = pr (pr l (natv x)) (list_append a (sx_Cons x sx_Nil))")
		(theorem F lcgFromC ((i y l a x m b w set)) #"(l = m /\ a = b) /\ x = w -> (lcgFrom i y l a x <-> lcgFrom i y m b w)" (proof (by congr)))
		(theorem F lcgMoreStep ((l a x u v y i set))
			#"((((sx_isNat x /\ u = pr l a) /\ v = pr l a) /\ y = pr (pr l (natv x)) (list_append a (sx_Cons x sx_Nil))) /\ u es. i) /\ v es. i -> lcgStep i y"
			(let ((side '(Lsyl anl (Lsyl anl (Lsyl anl (Lsyl anl anl)))))
					(in `(sylc xElL (Lsyl anr (Lsyl anl (Lsyl anl (Lsyl anl anl)))) (Lsyl sx_elOf (Lsyl (bi2i mMember) (Lsyl anr anl))))))
				`(orrd (!! xPut l1 xSetS (!! xPut a1 xSetS (!! xPut x1 xSetS
					(mpbird (Lsyl lcgFromC (iand (iand ,(at 3 1) ,(at 3 2)) ,(at 3 3)))
						,(downs 3 `(iand (iand ,in ,side) (Lsyl anr (Lsyl anl anl)))))))))))
		(define more-goes #"sx_isNat x /\ lpc_names l a -> lpc_names (pr l (natv x)) (list_append a (sx_Cons x sx_Nil))")
		(theorem F lcgMore ((l a x set)) more-goes
			`(Lsyl (!! lpiClose x1 z1 y1 i1 (Lsyl (bi2i lcgStepAt) lcgMoreStep)) (iand (iand anl (iand anr anr)) (La1i (xSetP (xSetP xSetS sxd_natvSet) lcgAppSet)))))

		# -- The rules of `lpg_order`
		(theorem F lcgLastStep ((n y i set)) #"mz = mz /\ y = pr mz (pr n n) -> lpeStep i y" (proof (by decide)))
		(define last-goes "lpg_order mz n n")
		(theorem F lcgLast ((n set)) last-goes `(ax_mp mEqId ,(close-0 'lpeStepAt 'lcgLastStep '(0 n . n))))
		(theorem F lcgNextStep ((l x n r u v y i set))
			#"((((mz = mz /\ u = pr l (pr (pr x n) r)) /\ v = pr l (pr (pr x n) r)) /\ y = pr (pr l x) (pr n r)) /\ u es. i) /\ v es. i -> lpeStep i y"
			(proof (by decide)))
		(define next-goes "lpg_order l (pr x n) r -> lpg_order (pr l x) n r")
		(theorem F lcgNext ((l x n r set)) next-goes (close-1 'lpeStepAt 'lcgNextStep '((l . x) n . r) refl 'Lid))
		(define F
			(fold (over-classes '()) F (list (list 'lcgMore '(l a x) more-goes) (list 'lcgLast '(n) last-goes) (list 'lcgNext '(l x n r) next-goes))))

		# -- The order of the names L is the list A, before any names B
		(def F local lcgRuns ((L A B class)) wff #"sx_isList sxt_Nat B -> lpg_order L (lpd_list B) (lpd_list (list_append A B))")
		(def F local lcgAll ((L A class) (dummy b set)) wff #"A. b lcgRuns L A b")
		(theorem F lcgRunsC ((L A B C class)) #"B = C -> (lcgRuns L A B <-> lcgRuns L A C)" (proof (by congr)))
		(theorem F lcgAllSet ((L A class) (b set)) #"lcgAll L A -> lcgRuns L A b" (use-all '(b1) '(b) 'lcgRunsC))
		(theorem F lcgAllAt ((L A B class)) #"lcgAll L A /\ sx_isList sxt_Nat B -> lpg_order L (lpd_list B) (lpd_list (list_append A B))"
			'(Lmpd anr (!! opsUse b1 (Lsyl sx_indSet anr) (mpbid (Lsyl lcgRunsC anr) (Lsyl lcgAllSet (Lsyl anl anl))))))
		(theorem F lcgListSet ((A class)) #"xSet (lpd_list A)" 'sxd_spSet)
		(theorem F lcgListC ((A B class)) #"A = B -> lpd_list A = lpd_list B" (proof (by congr)))
		(def F local lcgIs ((L A class)) wff #"(sx_isList sxt_Nat A /\ list_append A sx_Nil = A) /\ lcgAll L A")
		(theorem F lcgIsC ((L A M B class)) #"L = M /\ A = B -> (lcgIs L A <-> lcgIs M B)" (proof (by congr)))
		(theorem F lcgFirst () #"lcgIs mz sx_Nil"
			`(ax_mp tru (iand (iand (La1i sx_isList_Nil) (La1i (ax_mp sx_Nil_set abs_appNilT)))
				(!! iald b (exp (mpbird (Lsyl lpqOrderC (iand ,refl (iand ,refl (Lsyl lcgListC (Lsyl abs_appNilT (La1i ws_setSet)))))) (La1i (lcgLastAt lcgListSet))))))))
		(define one (mp* 'sx_isList_Cons '(Lsyl sx_isNat_el anr) '(La1i sx_isList_Nil)))
		# [x] before B
		(theorem F lcgOneApp ((x set) (B class)) #"sx_isNat x /\ ws_isSet B -> list_append (sx_Cons x sx_Nil) B = sx_Cons x B"
			(tr `(Lsyl abs_appCons
						(iand (Lsyl (ax_mp sxt_NatSized sx_isListSized) ,(mp* 'sx_isList_Cons '(Lsyl sx_isNat_el anl) '(La1i sx_isList_Nil)))
							(iand (La1i ws_setSet) (iand (La1i sx_Nil_set) anr))))
				(mp* 'sx_Cons_eq refl '(Lsyl abs_appNilT anr))))
		(theorem F lcgAppOne ((A B class) (x set)) #"(sx_isList sxt_Nat A /\ sx_isNat x) /\ ws_isSet B -> list_append (list_append A (sx_Cons x sx_Nil)) B = list_append A (sx_Cons x B)"
			(tr (mp* 'abs_appAss (fst 'anl) (mp* 'sx_isList_Cons `(Lsyl sx_isNat_el ,(snd 'anl)) '(La1i sx_isList_Nil)) 'anr)
				(mp* 'list_appendEq refl `(Lsyl lcgOneApp (iand ,(snd 'anl) anr)))))
		(theorem F lcgThen ((l a x set)) #"lcgIs l a /\ sx_isNat x -> lcgIs (pr l (natv x)) (list_append a (sx_Cons x sx_Nil))"
			(let* ((typed (fst (fst 'anl))) (b 'anr) (x (snd 'anl)) (cons-b (mp* 'sx_isList_Cons `(Lsyl sx_isNat_el ,x) b)))
				`(iand
					(iand ,(mp* 'list_appendTy typed one '(La1i sxt_NatSized)) (Lsyl lcgAppOne (iand (iand ,typed anr) (La1i sx_Nil_set))))
					(!! iald b (exp (Lsyl (lcgNextAt xSetS sxd_natvSet lcgListSet lcgListSet)
						(mpbid
							(Lsyl lpqOrderC (iand ,refl
								(iand ,(mp* 'lpd_listCons x b)
									(Lsyl lcgListC ,(sym `(Lsyl lcgAppOne (iand (iand ,(down typed) ,x) (La1i ws_setSet))))))))
							(Lsyl lcgAllAt (iand ,(snd (fst 'anl)) ,cons-b)))))))))

		# -- The induction over `lpc_names`
		(def F local lcgTake ((T L A class)) wff #"T = pr L A -> lcgIs L A")
		(def F local lcgTakes ((T class) (dummy l a set)) wff #"A. l A. a lcgTake T l a")
		(def F local lcgGood ((dummy t set)) class #"{t | lcgTakes t}")
		(theorem F lcgTakeC ((T L A M B class)) #"L = M /\ A = B -> (lcgTake T L A <-> lcgTake T M B)" (proof (by congr)))
		(theorem F lcgTakesC ((T U class)) #"T = U -> (lcgTakes T <-> lcgTakes U)" (proof (by congr)))
		(theorem F lcgTakesAt ((T class) (l a set)) #"lcgTakes T -> lcgTake T l a" (use-all '(l1 a1) '(l a) 'lcgTakeC))
		(theorem F lcgAt ((T class)) #"T e. lcgGood -> lcgTakes T" '(!! sx_abE t v lcgTakesC))
		(theorem F lcgIn ((y set)) #"lcgTakes y -> y ec. lcgGood" '(bi2i (ax_mp mEqId (!! indBeta t lcgTakesC))))
		(def F local lcgBelow ((i set) (dummy z set)) wff #"A. z (z es. i -> z ec. lcgGood)")
		(def F local lcgBelowOne ((i z set)) wff #"z es. i -> z ec. lcgGood")
		(theorem F lcgBelowC ((i z w set)) #"z = w -> (lcgBelowOne i z <-> lcgBelowOne i w)" '(imeqd (Lsyl elemEq (bi1i mSetEq)) (Lsyl xClel (bi1i mSetEq))))
		(theorem F lcgBelowSet ((i z set)) #"lcgBelow i -> lcgBelowOne i z" (use-all '(z1) '(z) 'lcgBelowC))
		(theorem F lcgBelowAt ((i set) (X class) (hx #"xSet X")) #"lcgBelow i /\ X e. i -> lcgTakes X"
			`(Lsyl lcgAt (!! opsUse x1 (La1i hx)
				(sylc xElL anr (Lsyl sx_elOf (Lmpd (Lsyl (bi1i mMember) (Lsyl sx_elAt (sylc xElL ,(sym 'anr) ,(snd 'anl)))) (Lsyl lcgBelowSet ,(fst 'anl))))))))
		(theorem F lcgOne ((i y l a set)) #"(lcgBelow i /\ lcgStep i y) /\ y = pr l a -> lcgIs l a"
			(let ((is (λ (hb hx p) `(xInjD xSetS xSetS ,hb ,hx ,p))) (y (sym (snd 'anl))))
				`(Lmpd ,(snd 'anl)
					(eord
						(exp (mpbird (Lsyl lcgIsC ,(is '(xSetN pZeroNat) 'sx_Nil_set (tr y 'anr))) (La1i lcgFirst)))
						(Lcom12 ,(el-ex '(m c x) (leaf
							`(mpbird (Lsyl lcgIsC ,(is '(xSetP xSetS sxd_natvSet) 'lcgAppSet (tr y (snd 'anr))))
								(Lsyl lcgThen (iand
									(Lmpd ,refl (Lsyl lcgTakesAt (Lsyl (lcgBelowAt (xSetP xSetS xSetS)) (iand ,(fst (fst 'anl)) ,(fst (fst 'anr))))))
									,(snd (fst 'anr))))))))))))
		(theorem F lcgNamesAll ((X class)) #"sx_ind lpc_namesRule X -> X e. lcgGood"
			`(!! sx_indInd2 i y z (exp (Lsyl lcgIn (!! iald l (!! iald a (exp (Lsyl lcgOne (iand (iand ,(fst 'anl) (Lsyl (bi1i lcgStepAt) ,(snd 'anl))) anr)))))))))
		(theorem F lcgOrder ((l set) (A class)) #"lpc_names l A /\ sx_isList sxt_Nat A -> lpg_order l mz (lpd_list A)"
			(let ((is
						`(Lmpd ,refl (!! opsUse a1 (Lsyl sx_indSet anr)
							(mpbid (Lsyl lcgTakeC (iand ,refl anr))
								(Lsyl lcgTakesAt (Lsyl lcgAt (Lsyl lcgNamesAll ,(fst 'anl)))))))))
				`(mpbid (Lsyl lpqOrderC (iand ,refl (iand (La1i lpd_listNil) (Lsyl lcgListC ,(snd (fst is))))))
					(Lsyl lcgAllAt (iand ,(snd is) (La1i sx_isList_Nil))))))))
