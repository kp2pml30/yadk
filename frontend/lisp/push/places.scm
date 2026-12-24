# Where a name is in a frame and in a scope, and that a name is the word it is made of
(define-library (frontend lisp push places)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(backend object proof eval)
		(frontend sx text terms)
		(only (frontend sx source tac) tset meet at-of the)
		(only (frontend lisp push ops) use-all)
		(prefix (only (logic word lia) F) logic/word/lia:)
		(prefix (only (bootstrap sx-compiler decode nat arith) F) bootstrap/sx-compiler/decode/nat/arith:)
		(prefix (only (backend amd64-bootstrap proof sx list) F) backend/amd64-bootstrap/proof/sx/list:)
		(prefix (only (frontend lisp push eqs) F) frontend/lisp/push/eqs:))
	(export F mp* head-ne in-class list-ind names-sized)
	(begin
		(define F (unit "frontend/lisp/push/places"))
		(import-unit F frontend/lisp/push/eqs:F)
		(import-unit F logic/word/lia:F)
		(import-unit F bootstrap/sx-compiler/decode/nat/arith:F)
		(import-unit F backend/amd64-bootstrap/proof/sx/list:F)
		(define (mp* lemma . ps) (fold (λ (acc p) `(Lmpd ,p ,acc)) `(La1i ,lemma) ps))
		(define (head-ne a b) `(ax_mp ,(sx-sym-ne a b) (ax_mp (Lsyl (bi1i (ax_mp tru (Teqeqd (La1i sx_headNode) (La1i sx_headNode)))) sx_headEq) con3)))
		(define names-sized '(ax_mp (ax_mp (ax_mp sxt_NatSized sxt_ListSized) sxt_OptionSized) sx_isListSized))
		(define scope-sized '(ax_mp (ax_mp (ax_mp (ax_mp sxt_NatSized sxt_ListSized) sxt_OptionSized) sxt_ListSized) sx_isListSized))
		(define (is-set p) `(Lsyl sx_indSet ,p))
		(define (el-set p) `(Lsyl lwiElSet ,p))

		# -- The equations
		(define (set x) (list 'ws_isSet x))
		(define rows
			'((lwiIndexNilE (W J) ((ws_isSet W) (ws_isSet J) (sx_sized (sx_Nil))) (lps_index W (sx_Nil) J))
				(lwiIndexConsE (W X L J) ((ws_isSet W) (ws_isSet X) (ws_isSet L) (ws_isSet J) (sx_sized (sx_Cons X L))) (lps_index W (sx_Cons X L) J))
				(lwiLenNil () ((sx_sized (sx_Nil))) (list_len (sx_Nil)))
				(lwiLenCons (X L) ((ws_isSet X) (ws_isSet L) (sx_sized (sx_Cons X L))) (list_len (sx_Cons X L)))
				(lwiPlaceNilE (W I) ((ws_isSet W) (ws_isSet I) (sx_sized (sx_Nil))) (lps_place W (sx_Nil) I))
				(lwiPlaceHitE (W L S I J)
					((ws_isSet W) (ws_isSet L) (ws_isSet S) (ws_isSet I) (sx_sized (sx_Cons L S)) (wceq (lps_index W L (sx_Z)) (sx_Some J)))
					(lps_place W (sx_Cons L S) I))
				(lwiPlaceMissE (W L S I)
					((ws_isSet W) (ws_isSet L) (ws_isSet S) (ws_isSet I) (sx_sized (sx_Cons L S)) (wceq (lps_index W L (sx_Z)) (sx_None)))
					(lps_place W (sx_Cons L S) I))))
		(generate F (λ (env mutation) (map (λ (r) (equation env r)) rows)))

		(theorem F lwiElSet ((X T class)) #"X e. T -> ws_isSet X" '(!! eximi x anl))
		(def F local lwiWord ((W class)) wff #"sx_isList sxt_Nat W")
		(def F local lwiFrame ((L class)) wff #"sx_isList (sxt_Option (sxt_List sxt_Nat)) L")
		(def F local lwiScope ((S class)) wff #"sx_isList (sxt_List (sxt_Option (sxt_List sxt_Nat))) S")
		(def F local lwiCons ((X L class)) wff #"X e. sxt_Option (sxt_List sxt_Nat) /\ lwiFrame L")
		(def F local lwiConsS ((L S class)) wff #"lwiFrame L /\ lwiScope S")
		(theorem F lwiFrameCons ((X L class)) #"lwiCons X L -> lwiFrame (sx_Cons X L)" (mp* 'sx_isList_Cons 'anl 'anr))
		(theorem F lwiScopeCons ((L S class)) #"lwiConsS L S -> lwiScope (sx_Cons L S)" (mp* 'sx_isList_Cons '(Lsyl sx_isList_el anl) 'anr))
		(theorem F lwiIndexNil ((W J class)) #"lwiWord W /\ sx_isNat J -> lps_index W sx_Nil J = sx_None"
			(mp* 'lwiIndexNilE (is-set 'anl) (is-set 'anr) `(Lsyl ,names-sized (La1i sx_isList_Nil))))
		(define cons-index
			(mp* 'lwiIndexConsE (is-set (fst 'anl)) (el-set (fst (snd 'anl))) (is-set (snd (snd 'anl))) (is-set (snd 'anl))
				`(Lsyl ,names-sized (Lsyl lwiFrameCons (Lsyl anr anl)))))
		(theorem F lwiIndexCons ((W X L J class))
			#"(lwiWord W /\ lwiCons X L) /\ sx_isNat J -> lps_index W (sx_Cons X L) J = ws_if (X = sx_Some W) (sx_Some J) (lps_index W L (nat_inc J))"
			(mp* 'lwiIndexConsE (is-set (fst 'anl)) (el-set (fst (snd 'anl))) (is-set (snd (snd 'anl))) (is-set 'anr)
				`(Lsyl ,names-sized (Lsyl lwiFrameCons (Lsyl anr anl)))))
		(theorem F lwiIndexHit ((W X L J class)) #"((lwiWord W /\ lwiCons X L) /\ sx_isNat J) /\ X = sx_Some W -> lps_index W (sx_Cons X L) J = sx_Some J"
			(tr '(Lsyl lwiIndexCons anl) '(Lsyl ws_ifT anr)))
		(theorem F lwiIndexMiss ((W X L J class))
			#"((lwiWord W /\ lwiCons X L) /\ sx_isNat J) /\ ~ X = sx_Some W -> lps_index W (sx_Cons X L) J = lps_index W L (nat_inc J)"
			(tr '(Lsyl lwiIndexCons anl) '(Lsyl ws_ifF anr)))
		(theorem F lwiPlaceNil ((W I class)) #"lwiWord W /\ sx_isNat I -> lps_place W sx_Nil I = sx_lpNone"
			(mp* 'lwiPlaceNilE (is-set 'anl) (is-set 'anr) `(Lsyl ,scope-sized (La1i sx_isList_Nil))))
		(define (cons-place lemma)
			(mp* lemma (is-set (fst (fst 'anl))) (is-set (fst (snd (fst 'anl)))) (is-set (snd (snd (fst 'anl)))) (is-set (snd 'anl))
				`(Lsyl ,scope-sized (Lsyl lwiScopeCons ,(snd (fst 'anl)))) 'anr))
		(theorem F lwiPlaceHit ((W L S I J class))
			#"((lwiWord W /\ lwiConsS L S) /\ sx_isNat I) /\ lps_index W L sx_Z = sx_Some J -> lps_place W (sx_Cons L S) I = sx_lpAt I J" (cons-place 'lwiPlaceHitE))
		(theorem F lwiPlaceMiss ((W L S I class))
			#"((lwiWord W /\ lwiConsS L S) /\ sx_isNat I) /\ lps_index W L sx_Z = sx_None -> lps_place W (sx_Cons L S) I = lps_place W S (nat_inc I)" (cons-place 'lwiPlaceMissE))

		# -- Values by their heads
		(theorem F lwiNoSome ((X class)) #"~ sx_None = sx_Some X" (head-ne 'None 'Some))
		(theorem F lwiNoAt ((X Y class)) #"~ sx_lpNone = sx_lpAt X Y" (head-ne 'lpNone 'lpAt))
		(define (in-class cong set p) `(ax_mp ,p (ax_mp ,set (!! sx_abI u v ,cong))))
		# sx_isList T X -> P X, from the congruence CONG of P, NONE: P sx_Nil and MORE: (X e. T /\ sx_isList T L) /\ P L -> P (sx_Cons X L)
		(define (list-ind cong none more)
			`(Lsyl (!! sx_abE u v ,cong)
				(!! sx_isListInd x l (ax_mp ,none (ax_mp sx_Nil_set (!! sx_abI u v ,cong)))
					(exp (exp (sylc (!! sx_abI u v ,cong) (La1i (ax_mp ws_setSet (ax_mp ws_setSet sx_Cons_set)))
						(Lsyl ,more (iand (iand (Lsyl sx_elOf (Lsyl anl anl)) (Lsyl anr anl)) (Lsyl (!! sx_abE u v ,cong) (Lsyl sx_elOf anr))))))))))
		(def F local lwiListOf ((T X class)) wff
			#"X = sx_Nil \/ (X = sx_Cons (sx_arg1 X) (sx_arg2 X) /\ (sx_arg1 X e. T /\ sx_isList T (sx_arg2 X)))")
		(def F local lwiWhole ((X class)) wff #"sx_head X = sym_Cons -> X = sx_Cons (sx_arg1 X) (sx_arg2 X)")
		(theorem F lwiWholeC ((X Y class)) #"X = Y -> (lwiWhole X <-> lwiWhole Y)" (proof (by congr)))
		(theorem F lwiWholeNil () #"lwiWhole sx_Nil" `(sylc absurd (La1i ,(sx-sym-ne 'Nil 'Cons)) ,(tr (sym '(La1i sx_headNode)) 'Lid)))
		(theorem F lwiWholeCons ((H L class)) #"lwiWhole (sx_Cons H L)" `(La1i (ax_mp tru ,(sym '(sylc sx_Cons_eq (La1i sx_arg1Node) (La1i sx_arg2Node))))))
		(theorem F lwiWholeAll ((T X class)) #"sx_isList T X -> lwiWhole X" (list-ind 'lwiWholeC 'lwiWholeNil '(La1i lwiWholeCons)))
		(theorem F lwiListCases ((T X class)) #"sx_isList T X -> lwiListOf T X"
			(cases* 'sx_isListInv '(orld anr) `(orrd (iand ,(let ((h (fst 'anr))) `(Lmpd ,h (Lsyl lwiWholeAll anl))) ,(snd 'anr)))))
		(def F local lwiSome ((X class)) wff #"sx_head X = sym_Some -> X = sx_Some (sx_arg1 X)")
		(def F local lwiPartOf ((T X class)) wff #"X = sx_None \/ (X = sx_Some (sx_arg1 X) /\ sx_arg1 X e. T)")
		(theorem F lwiSomeC ((X Y class)) #"X = Y -> (lwiSome X <-> lwiSome Y)" (proof (by congr)))
		(theorem F lwiSomeAll ((T X class)) #"sx_isOption T X -> lwiSome X"
			`(Lsyl (!! sx_abE u v lwiSomeC)
				(!! sx_isOptionInd a
					,(in-class 'lwiSomeC 'sx_None_set `(sylc absurd (La1i ,(sx-sym-ne 'None 'Some)) ,(tr (sym '(La1i sx_headNode)) 'Lid)))
					(La1i ,(in-class 'lwiSomeC '(ax_mp ws_setSet sx_Some_set) `(La1i (ax_mp tru ,(sym '(Lsyl sx_Some_eq (La1i sx_arg1Node))))))))))
		(theorem F lwiOptionCases ((T X class)) #"sx_isOption T X -> lwiPartOf T X"
			(cases* 'sx_isOptionInv '(orld anr) `(orrd (iand (Lmpd ,(fst 'anr) (Lsyl lwiSomeAll anl)) ,(snd 'anr)))))

		# -- From another first number on, the name has the place that it has from 0 on, moved by that number
		(theorem F lwiNext ((A N B C class)) #"((pNat A /\ pNat N) /\ B = pAdd u1 A) /\ C = pAdd (ms N) A -> C = pAdd N B" (proof (by lia :cert ((1 1) (0 -1)))))
		(theorem F lwiSelf ((N Z class)) #"pNat N /\ Z = mz -> N = pAdd N Z" (proof (by lia :cert ((0 -1)))))
		(theorem F lwiFirst () #"natv (nat_inc sx_Z) = u1" `(mEqTr (ax_mp sx_isNat_Z sxa_incV) (mEqTr (ax_mp natv_Z Tsuceq) ,(suc 0))))
		(theorem F lwiIncPred ((K class)) #"sx_isNat K -> natv (nat_pred (nat_inc K)) = natv K"
			(let ((nat (λ (p) `(Lsyl natvNat ,p))))
				`(mpbid (sylc pPeano2 ,(nat '(Lsyl nat_predTy nat_incTy)) ,(nat 'Lid))
					,(tr (mp* 'sxa_predV 'nat_incTy `(mtand (Lsyl pPeano1 natvNat) ,(tr (sym (down '(Lsyl sxa_incV Lid))) (tr '(Lsyl natvEq anr) '(La1i natv_Z)))))
						'(Lsyl sxa_incV Lid)))))
		(define z-nat '(La1i sx_isNat_Z))
		(define (inc p) `(Lsyl nat_incTy ,p))
		(define (num p) `(Lsyl natvNat ,p))
		(define (no-values ne none some) `(sylc absurd (La1i ,ne) ,(tr (sym none) some)))

		(def F local lwiAt ((X Y N A B class)) wff #"(sx_isNat A /\ sx_isNat B) /\ ((X = sx_Some A /\ Y = sx_Some B) /\ natv B = pAdd N (natv A))")
		(theorem F lwiAtC ((X Y N A B C D class)) #"A = C /\ B = D -> (lwiAt X Y N A B <-> lwiAt X Y N C D)" (proof (by congr)))
		(def F local lwiMoved ((X Y N class) (dummy a b set)) wff #"(X = sx_None /\ Y = sx_None) \/ E. a E. b lwiAt X Y N a b")
		(theorem F lwiMovedC ((X Y N U V M class)) #"X = U /\ (Y = V /\ N = M) -> (lwiMoved X Y N <-> lwiMoved U V M)" (proof (by congr)))
		(theorem F lwiMovedIn ((X Y N A B class)) #"lwiAt X Y N A B -> lwiMoved X Y N"
			`(!! opsUse a1 ,(is-set (fst 'anl)) (!! opsUse b1 ,(is-set (down (snd 'anl)))
				(orrd ,(ex '(a1 b1) `(mpbird (Lsyl lwiAtC (iand ,(at 2 1) ,(at 2 2))) ,(up 2)))))))
		(theorem F lwiMovedNone ((X Y N class)) #"X = sx_None /\ Y = sx_None -> lwiMoved X Y N" (with-dummies (a1 b1) 'orl))
		# 2 places that X is moved to, by u1 and by ms N: PARTS of the second one, by N from the first
		(define same-first (tr (sym (fst (fst (snd (snd 'anl))))) (fst (fst (snd (fst 'anl))))))
		(define (moved-on inj parts)
			`(iand (iand ,(snd (fst (fst 'anl))) ,(snd (fst (snd 'anl))))
				(iand (iand ,(snd (fst (snd (fst 'anl)))) ,(parts (snd (fst (snd (snd 'anl))))))
					(Lsyl lwiNext
						(iand (iand (iand ,(num (fst (fst (fst 'anl)))) anr) ,(snd (snd (fst 'anl))))
							,(tr (snd (snd (snd 'anl))) `(Taddeqd ,refl (Lsyl natvEq (Lsyl ,inj ,same-first)))))))))
		(theorem F lwiAtOn ((X Y V N A B C D class)) #"(lwiAt X Y u1 A B /\ lwiAt X V (ms N) C D) /\ pNat N -> lwiAt Y V N B D"
			(moved-on 'sx_Some_inj1 (λ (p) p)))
		(theorem F lwiMovedOn ((X Y V N class)) #"(lwiMoved X Y u1 /\ lwiMoved X V (ms N)) /\ pNat N -> lwiMoved Y V N"
			(open (fst 'anl)
				(list '()
					(open (down (snd 'anl))
						(list '() `(Lsyl lwiMovedNone (iand ,(snd (at 2 1)) ,(snd 'anr))))
						(list '(a2 b2) (no-values 'lwiNoSome (fst (at 2 1)) (fst (fst (snd 'anr)))))))
				(list '(a1 b1)
					(open (down (snd 'anl))
						(list '() (no-values 'lwiNoSome (fst 'anr) (fst (fst (snd (at 2 1))))))
						(list '(a2 b2) `(Lsyl lwiMovedIn (Lsyl lwiAtOn (iand (iand ,(at 2 1) anr) ,(downs 2 'anr)))))))))

		(def F local lwiIndexes ((W L J class)) wff #"sx_isNat J -> lwiMoved (lps_index W L sx_Z) (lps_index W L J) (natv J)")
		(def F local lwiIndexAll ((W L class) (dummy j set)) wff #"lwiWord W -> A. j lwiIndexes W L j")
		(theorem F lwiIndexesC ((W L J K class)) #"J = K -> (lwiIndexes W L J <-> lwiIndexes W L K)" (proof (by congr)))
		(theorem F lwiIndexAllC ((W L K class)) #"L = K -> (lwiIndexAll W L <-> lwiIndexAll W K)" (proof (by congr)))
		(def F local lwiIndexEach ((W L class) (dummy j set)) wff #"A. j lwiIndexes W L j")
		(theorem F lwiIndexSet ((W L class) (j set)) #"lwiIndexEach W L -> lwiIndexes W L j" (use-all '(j1) '(j) 'lwiIndexesC))
		(theorem F lwiIndexOf ((W L J class)) #"(lwiIndexAll W L /\ lwiWord W) /\ sx_isNat J -> lwiMoved (lps_index W L sx_Z) (lps_index W L J) (natv J)"
			`(Lmpd anr (!! opsUse j1 (Lsyl sx_indSet anr) (mpbid (Lsyl lwiIndexesC anr) (Lsyl lwiIndexSet (Lsyl (imp Lid) (Lsyl anl anl)))))))
		(theorem F lwiIndexAllNil ((W class) (bound j set)) #"lwiIndexAll W sx_Nil"
			`(!! iald j (exp (Lsyl lwiMovedNone (iand (Lsyl lwiIndexNil (iand anl ,z-nat)) lwiIndexNil)))))
		# both numbers are 1 step from where they were
		(define (step-on lemma of on typed nat)
			`(Lsyl ,on (iand (iand
				(mpbid (Lsyl ,lemma (iand ,refl (iand ,refl (La1i lwiFirst)))) (Lsyl ,of (iand ,typed ,(inc z-nat))))
				(mpbid (Lsyl ,lemma (iand ,refl (iand ,refl (Lsyl sxa_incV ,nat)))) (Lsyl ,of (iand ,typed ,(inc nat))))) ,(num nat))))
		(theorem F lwiIndexStep ((W X L J class))
			#"(lwiCons X L /\ lwiIndexAll W L) /\ (lwiWord W /\ sx_isNat J) -> lwiMoved (lps_index W (sx_Cons X L) sx_Z) (lps_index W (sx_Cons X L) J) (natv J)"
			(let* ((word (down (fst 'anr))) (nat (down (snd 'anr))) (typed (λ (n) `(iand (iand (iand ,word ,(down (fst 'anl))) ,n) anr))))
				(cases* '(La1i em)
					`(Lsyl lwiMovedIn (iand (iand ,z-nat ,nat)
						(iand (iand (Lsyl lwiIndexHit ,(typed z-nat)) (Lsyl lwiIndexHit ,(typed nat))) (Lsyl lwiSelf (iand ,(num nat) (La1i natv_Z))))))
					`(mpbird (Lsyl lwiMovedC (iand (Lsyl lwiIndexMiss ,(typed z-nat)) (iand (Lsyl lwiIndexMiss ,(typed nat)) ,refl)))
						,(step-on 'lwiMovedC 'lwiIndexOf 'lwiMovedOn `(iand ,(down (snd 'anl)) ,word) nat)))))
		(theorem F lwiIndexAllCons ((W X L class) (bound j set)) #"lwiCons X L /\ lwiIndexAll W L -> lwiIndexAll W (sx_Cons X L)"
			`(exp (!! iald j (exp (Lsyl lwiIndexStep (iand (Lsyl anl anl) (iand (Lsyl anr anl) anr)))))))
		(theorem F lwiIndexEvery ((W L class)) #"lwiFrame L -> lwiIndexAll W L" (list-ind 'lwiIndexAllC '(!! lwiIndexAllNil j) '(!! lwiIndexAllCons j)))
		(theorem F lwiIndexTail ((W X L class))
			#"(lwiWord W /\ lwiCons X L) /\ ~ X = sx_Some W -> lwiMoved (lps_index W L sx_Z) (lps_index W (sx_Cons X L) sx_Z) u1"
			`(mpbird (Lsyl lwiMovedC (iand ,refl (iand (Lsyl lwiIndexMiss (iand (iand anl ,z-nat) anr)) (La1i (ax_mp lwiFirst Teqcom)))))
				(Lsyl lwiIndexOf (iand (iand (Lsyl lwiIndexEvery ,(snd (snd 'anl))) ,(fst 'anl)) ,(inc z-nat)))))
		(theorem F lwiIndexCases ((W L class)) #"lwiWord W /\ lwiFrame L -> lwiPartOf sxt_Nat (lps_index W L sx_Z)"
			`(Lsyl lwiOptionCases ,(mp* 'lps_indexTy 'anl 'anr z-nat)))

		(def F local lwiAtP ((X Y N C A B class)) wff #"(sx_isNat A /\ sx_isNat B) /\ ((X = sx_lpAt A C /\ Y = sx_lpAt B C) /\ natv B = pAdd N (natv A))")
		(theorem F lwiAtPC ((X Y N C A B D E G class)) #"C = D /\ (A = E /\ B = G) -> (lwiAtP X Y N C A B <-> lwiAtP X Y N D E G)" (proof (by congr)))
		(theorem F lwiNatC ((A B class)) #"A = B -> (sx_isNat A <-> sx_isNat B)" (proof (by congr)))
		(def F local lwiMovedP ((X Y N class) (dummy a b c set)) wff #"(X = sx_lpNone /\ Y = sx_lpNone) \/ E. c E. a E. b (sx_isNat c /\ lwiAtP X Y N c a b)")
		(theorem F lwiMovedPC ((X Y N U V M class)) #"X = U /\ (Y = V /\ N = M) -> (lwiMovedP X Y N <-> lwiMovedP U V M)" (proof (by congr)))
		(theorem F lwiMovedPIn ((X Y N C A B class)) #"sx_isNat C /\ lwiAtP X Y N C A B -> lwiMovedP X Y N"
			`(!! opsUse c1 ,(is-set 'anl) (!! opsUse a1 ,(is-set (fst (fst (down 'anr)))) (!! opsUse b1 ,(is-set (snd (fst (downs 2 'anr))))
				(orrd ,(ex '(c1 a1 b1) `(iand (mpbird (Lsyl lwiNatC ,(at 3 1)) ,(fst (up 3)))
					(mpbird (Lsyl lwiAtPC (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))) ,(snd (up 3))))))))))
		(theorem F lwiMovedPNone ((X Y N class)) #"X = sx_lpNone /\ Y = sx_lpNone -> lwiMovedP X Y N" (with-dummies (c1 a1 b1) 'orl))
		(theorem F lwiAtPOn ((X Y V N C D A B E G class)) #"(lwiAtP X Y u1 C A B /\ lwiAtP X V (ms N) D E G) /\ pNat N -> lwiAtP Y V N C B G"
			(moved-on 'sx_lpAt_inj1 (λ (p) (tr p (mp* 'sx_lpAt_eq refl `(Lsyl sx_lpAt_inj2 ,same-first))))))
		(theorem F lwiMovedPOn ((X Y V N class)) #"(lwiMovedP X Y u1 /\ lwiMovedP X V (ms N)) /\ pNat N -> lwiMovedP Y V N"
			(open (fst 'anl)
				(list '()
					(open (down (snd 'anl))
						(list '() `(Lsyl lwiMovedPNone (iand ,(snd (at 2 1)) ,(snd 'anr))))
						(list '(c2 a2 b2) (no-values 'lwiNoAt (fst (at 2 1)) (fst (fst (snd (snd 'anr))))))))
				(list '(c1 a1 b1)
					(open (down (snd 'anl))
						(list '() (no-values 'lwiNoAt (fst 'anr) (fst (fst (snd (snd (at 2 1)))))))
						(list '(c2 a2 b2)
							`(Lsyl lwiMovedPIn (iand ,(fst (at 2 1)) (Lsyl lwiAtPOn (iand (iand ,(snd (at 2 1)) ,(snd 'anr)) ,(downs 2 'anr))))))))))

		(def F local lwiPlaces ((W S I class)) wff #"sx_isNat I -> lwiMovedP (lps_place W S sx_Z) (lps_place W S I) (natv I)")
		(def F local lwiPlaceEach ((W S class) (dummy i set)) wff #"A. i lwiPlaces W S i")
		(def F local lwiPlaceAll ((W S class) (dummy i set)) wff #"lwiWord W -> A. i lwiPlaces W S i")
		(theorem F lwiPlacesC ((W S I K class)) #"I = K -> (lwiPlaces W S I <-> lwiPlaces W S K)" (proof (by congr)))
		(theorem F lwiPlaceAllC ((W S K class)) #"S = K -> (lwiPlaceAll W S <-> lwiPlaceAll W K)" (proof (by congr)))
		(theorem F lwiPlaceSet ((W S class) (i set)) #"lwiPlaceEach W S -> lwiPlaces W S i" (use-all '(i1) '(i) 'lwiPlacesC))
		(theorem F lwiPlaceOf ((W S I class)) #"(lwiPlaceAll W S /\ lwiWord W) /\ sx_isNat I -> lwiMovedP (lps_place W S sx_Z) (lps_place W S I) (natv I)"
			`(Lmpd anr (!! opsUse i1 (Lsyl sx_indSet anr) (mpbid (Lsyl lwiPlacesC anr) (Lsyl lwiPlaceSet (Lsyl (imp Lid) (Lsyl anl anl)))))))
		(theorem F lwiPlaceAllNil ((W class) (bound i set)) #"lwiPlaceAll W sx_Nil"
			`(!! iald i (exp (Lsyl lwiMovedPNone (iand (Lsyl lwiPlaceNil (iand anl ,z-nat)) lwiPlaceNil)))))
		(theorem F lwiPlaceStep ((W L S I class))
			#"(lwiConsS L S /\ lwiPlaceAll W S) /\ (lwiWord W /\ sx_isNat I) -> lwiMovedP (lps_place W (sx_Cons L S) sx_Z) (lps_place W (sx_Cons L S) I) (natv I)"
			(let* ((word (down (fst 'anr))) (nat (down (snd 'anr))) (typed (λ (n p) `(iand (iand (iand ,word ,(down (fst 'anl))) ,n) ,p))))
				(cases* `(Lsyl lwiIndexCases (iand ,(fst 'anr) ,(fst (fst 'anl))))
					`(mpbird (Lsyl lwiMovedPC (iand (Lsyl lwiPlaceMiss ,(typed z-nat 'anr)) (iand (Lsyl lwiPlaceMiss ,(typed nat 'anr)) ,refl)))
						,(step-on 'lwiMovedPC 'lwiPlaceOf 'lwiMovedPOn `(iand ,(down (snd 'anl)) ,word) nat))
					`(Lsyl lwiMovedPIn (iand (Lsyl sx_isNat_elE ,(snd 'anr)) (iand (iand ,z-nat ,nat)
						(iand (iand (Lsyl lwiPlaceHit ,(typed z-nat (fst 'anr))) (Lsyl lwiPlaceHit ,(typed nat (fst 'anr))))
							(Lsyl lwiSelf (iand ,(num nat) (La1i natv_Z))))))))))
		(theorem F lwiPlaceAllCons ((W L S class) (bound i set)) #"(L e. sxt_List (sxt_Option (sxt_List sxt_Nat)) /\ lwiScope S) /\ lwiPlaceAll W S -> lwiPlaceAll W (sx_Cons L S)"
			`(exp (!! iald i (exp (Lsyl lwiPlaceStep (iand
				(iand (iand (Lsyl sx_isList_elE ,(fst (fst (up 2)))) ,(snd (fst (up 2)))) ,(snd (up 2))) (iand (Lsyl anr anl) anr)))))))
		(theorem F lwiPlaceEvery ((W S class)) #"lwiScope S -> lwiPlaceAll W S" (list-ind 'lwiPlaceAllC '(!! lwiPlaceAllNil i) '(!! lwiPlaceAllCons i)))
		# a place in the frames behind the first one
		(theorem F lwiPlaceTail ((W L S class))
			#"(lwiWord W /\ lwiConsS L S) /\ lps_index W L sx_Z = sx_None -> lwiMovedP (lps_place W S sx_Z) (lps_place W (sx_Cons L S) sx_Z) u1"
			`(mpbird (Lsyl lwiMovedPC (iand ,refl (iand (Lsyl lwiPlaceMiss (iand (iand anl ,z-nat) anr)) (La1i (ax_mp lwiFirst Teqcom)))))
				(Lsyl lwiPlaceOf (iand (iand (Lsyl lwiPlaceEvery ,(snd (snd 'anl))) ,(fst 'anl)) ,(inc z-nat)))))

		# -- A name is the word it is made of
		(def F local lwiSame ((W V class)) wff #"lwiWord V -> lpd_chars W = lpd_chars V -> W = V")
		(theorem F lwiSameC ((W V U class)) #"V = U -> (lwiSame W V <-> lwiSame W U)" (proof (by congr)))
		(def F local lwiSames ((W class) (dummy v set)) wff #"A. v lwiSame W v")
		(theorem F lwiSamesC ((W V class)) #"W = V -> (lwiSames W <-> lwiSames V)" (proof (by congr)))
		(theorem F lwiSameSet ((W class) (v set)) #"lwiSames W -> lwiSame W v" (use-all '(v1) '(v) 'lwiSameC))
		(theorem F lwiSameOf ((W V class)) #"(lwiSames W /\ lwiWord V) /\ lpd_chars W = lpd_chars V -> W = V"
			`(Lmpd anr (Lmpd ,(snd 'anl) (!! opsUse v1 ,(is-set (snd 'anl)) (mpbid (Lsyl lwiSameC anr) (Lsyl lwiSameSet ,(fst (fst 'anl))))))))
		(theorem F lwiCharsC ((W V class)) #"W = V -> lpd_chars W = lpd_chars V" (proof (by congr)))
		(define (nil-chars p) (tr `(Lsyl lwiCharsC ,p) '(La1i lpd_charsNil)))
		(define (cons-chars p typed) (tr `(Lsyl lwiCharsC ,p) (mp* 'lpd_charsCons `(Lsyl sx_isNat_elE ,(fst typed)) (snd typed))))
		(theorem F lwiNoChars ((C L class)) #"~ lm_nil = lp_c (natv C) (lpd_chars L)"
			`(ax_mp ,(ne 0 2) (ax_mp ,(fst `(xInjD ,(tset 0) ,(tset 0) ,(tset 2) (xSetP (xSetP ,(tset 8) sxd_natvSet) sxd_spSet) Lid)) con3)))
		(theorem F lwiCharsParts ((A L B K class)) #"lp_c (natv A) (lpd_chars L) = lp_c (natv B) (lpd_chars K) -> natv A = natv B /\ lpd_chars L = lpd_chars K"
			(let ((is (at-of (meet (ilist 2 (cons 8 (the 'a 'sxd_natvSet)) (the 'l 'sxd_spSet)) (ilist 2 (cons 8 (the 'b 'sxd_natvSet)) (the 'k 'sxd_spSet)) 'Lid))))
				`(iand ,(is 'a) ,(is 'l))))
		(theorem F lwiSameNil ((V class)) #"lwiSame sx_Nil V"
			`(exp ,(cases* '(Lsyl lwiListCases anl) (sym 'anr)
				`(sylc absurd (La1i lwiNoChars) ,(tr (sym '(La1i lpd_charsNil)) (tr (down 'anr) (cons-chars (fst 'anr) (snd 'anr))))))))
		(theorem F lwiSameCons ((C L V class)) #"((C e. sxt_Nat /\ lwiWord L) /\ lwiSames L) /\ lwiWord V -> lpd_chars (sx_Cons C L) = lpd_chars V -> sx_Cons C L = V"
			(let ((left (cons-chars refl (downs 2 (fst 'anl)))))
				`(exp ,(cases* `(Lsyl lwiListCases (Lsyl anr anl))
					`(sylc absurd (La1i lwiNoChars) ,(tr (sym (nil-chars 'anr)) (tr (sym (down 'anr)) left)))
					(let ((is `(Lsyl lwiCharsParts ,(tr (sym left) (tr (down 'anr) (cons-chars (fst 'anr) (snd 'anr)))))))
						(tr (mp* 'sx_Cons_eq
								(mp* 'natvInj `(Lsyl sx_isNat_elE ,(downs 2 (fst (fst 'anl)))) `(Lsyl sx_isNat_elE ,(fst (snd 'anr))) (fst is))
								`(Lsyl lwiSameOf (iand (iand ,(downs 2 (snd 'anl)) ,(snd (snd 'anr))) ,(snd is))))
							(sym (fst 'anr))))))))
		(theorem F lwiSamesNil ((bound v set)) #"lwiSames sx_Nil" '(!! ax_gen v lwiSameNil))
		(theorem F lwiSamesCons ((C L class) (bound v set)) #"(C e. sxt_Nat /\ lwiWord L) /\ lwiSames L -> lwiSames (sx_Cons C L)" '(!! iald v (exp lwiSameCons)))
		(theorem F lwiSamesAll ((W class)) #"lwiWord W -> lwiSames W" (list-ind 'lwiSamesC '(!! lwiSamesNil v) '(!! lwiSamesCons v)))
		(theorem F lwiChars ((W V class)) #"(lwiWord W /\ lwiWord V) /\ lpd_chars W = lpd_chars V -> W = V"
			`(Lsyl lwiSameOf (iand (iand (Lsyl lwiSamesAll ,(fst 'anl)) ,(snd 'anl)) anr)))
		(theorem F lwiName ((W V class)) #"(lwiWord W /\ lwiWord V) /\ lp_sym (lpd_chars W) = lp_sym (lpd_chars V) -> W = V"
			`(Lsyl lwiChars (iand anl ,(snd `(xInjD ,(tset 10) sxd_spSet ,(tset 10) sxd_spSet anr)))))))
