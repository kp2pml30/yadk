# What the names of a list are, that `lps_names` reads from a datum
(define-library (frontend lisp push named)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(backend object proof eval)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp push ops) use-all)
		(rename (only (frontend lisp push places) F mp* head-ne in-class list-ind names-sized) (F places)))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/named"))
		(import-unit F places)
		(define z-nat '(La1i sx_isNat_Z))
		(define (is-set p) `(Lsyl sx_indSet ,p))

		# -- The equations of `lps_names`
		(theorem F lps_names__rc_stepEq ((R X class) (x set)) #"X = x -> lps_names__rc_step R X = lps_names__rc_step R x"
			'(Lmpd (La1i (!! ax_gen z (La1i mEqId))) (!! lps_names__rc_cong z)))
		(define names-by
			(let ((row (λ (name vars d more lhs) (list name (append vars '(A)) (append (map (λ (x) (list 'ws_isSet x)) (append vars '(A))) (cons `(sx_sized ,d) more)) lhs)))
					(no (λ (d s) `(wn (wceq (sx_head ,d) (,s))))))
				(list
					(row 'lwnNilE '() '(sx_ldNil) '() '(lps_names (sx_ldNil) A))
					(row 'lwnSymE '(W R) '(sx_ldPair (sx_ldSym W) R) '() '(lps_names (sx_ldPair (sx_ldSym W) R) A))
					(row 'lwnOfOtherE '(C R) '(sx_ldPair C R) (list (no 'C 'sym_ldSym)) '(lps_names (sx_ldPair C R) A))
					(row 'lwnOtherE '(D) 'D (list (no 'D 'sym_ldNil) (no 'D 'sym_ldPair)) '(lps_names__rc_step (lps_names__rc_G) (ws_pr D A))))))
		(generate F (λ (env mutation) (map (λ (r) (equation env r)) names-by)))

		# -- A datum by its head
		(def F local lwnWhole ((X class)) wff
			#"(sx_head X = sym_ldNil -> X = sx_ldNil) /\ ((sx_head X = sym_ldPair -> X = sx_ldPair (sx_arg1 X) (sx_arg2 X) /\ (sx_isLDatum (sx_arg1 X) /\ sx_isLDatum (sx_arg2 X))) /\ (sx_head X = sym_ldSym -> X = sx_ldSym (sx_arg1 X) /\ lwiWord (sx_arg1 X)))")
		(theorem F lwnWholeC ((X Y class)) #"X = Y -> (lwnWhole X <-> lwnWhole Y)" (proof (by congr)))
		(define (parts-of name nil pair sym-p)
			(let ((other (λ (to) `(La1i (sylc absurd (La1i ,(sx-sym-ne name to)) ,(tr (sym '(La1i sx_headNode)) 'Lid))))))
				`(iand ,(or nil (other 'ldNil)) (iand ,(or pair (other 'ldPair)) ,(or sym-p (other 'ldSym))))))
		(define (in-whole set p) `(sylc (!! sx_abI u v lwnWholeC) (La1i ,set) ,p))
		(define (one-set name) `(ax_mp ws_setSet ,name))
		(define (typed cong node p) `(mpbird (Lsyl ,cong (La1i ,node)) ,p))
		(theorem F lwnWholeAll ((X class)) #"sx_isLDatum X -> lwnWhole X"
			`(Lsyl (!! sx_abE u v lwnWholeC)
				(!! sx_isLDatumInd a b
					(ax_mp tru ,(in-whole 'sx_ldNil_set (parts-of 'ldNil '(La1i (La1i mEqId)) #f #f)))
					(ax_mp tru ,(in-whole 'sx_ldTrue_set (parts-of 'ldTrue #f #f #f)))
					(ax_mp tru ,(in-whole 'sx_ldFalse_set (parts-of 'ldFalse #f #f #f)))
					,(in-whole (one-set 'sx_ldInt_set) (parts-of 'ldInt #f #f #f))
					,(in-whole (one-set 'sx_ldNeg_set) (parts-of 'ldNeg #f #f #f))
					,(in-whole (one-set 'sx_ldSym_set)
						(parts-of 'ldSym #f #f
							`(exp (iand (La1i ,(list 'ax_mp 'tru (sym '(Lsyl sx_ldSym_eq (La1i sx_arg1Node))))) ,(typed 'sx_indCong 'sx_arg1Node 'anl)))))
					,(in-whole (one-set 'sx_ldStr_set) (parts-of 'ldStr #f #f #f))
					(exp (exp (exp ,(in-whole '(ax_mp ws_setSet (ax_mp ws_setSet sx_ldPair_set))
						(parts-of 'ldPair #f
							`(exp (iand (La1i ,(list 'ax_mp 'tru (sym '(sylc sx_ldPair_eq (La1i sx_arg1Node) (La1i sx_arg2Node)))))
								(iand ,(typed 'sx_indCong 'sx_arg1Node (downs 3 'anl)) ,(typed 'sx_indCong 'sx_arg2Node (downs 2 'anr)))))
							#f))))))))

		# -- What it is that has names
		(theorem F lwnIf ((P wff) (A N R class) (h #"~ N = R")) #"ws_if P A N = R -> P /\ A = R"
			(cases* '(La1i em)
				`(iand anr ,(tr `(Lsyl Teqcom (Lsyl ws_ifT anr)) 'anl))
				`(sylc absurd (La1i h) ,(tr `(Lsyl Teqcom (Lsyl ws_ifF anr)) 'anl))))

		# -- That the frame L does not have the name W
		(def F local lwnOut ((W L class)) wff #"lps_index W L sx_Z = sx_None")
		(theorem F lwnOutC ((W V L K class)) #"W = V /\ L = K -> (lwnOut W L <-> lwnOut V K)" (proof (by congr)))
		(theorem F lwnOutNil ((W class)) #"lwiWord W -> lwnOut W sx_Nil" `(Lsyl lwiIndexNil (iand Lid ,z-nat)))
		(theorem F lwnOutCons ((W X L class)) #"lwiWord W /\ lwiCons X L -> (lwnOut W (sx_Cons X L) <-> ~ X = sx_Some W /\ lwnOut W L)"
			(cases* '(La1i em)
				`(ibid
					(exp (sylc absurd (La1i lwiNoSome) ,(tr (sym 'anr) `(Lsyl lwiIndexHit (iand (iand ,(down 'anl) ,z-nat) ,(down 'anr))))))
					(exp (sylc absurd ,(fst 'anr) ,(down 'anr))))
				(let ((either (λ (none some)
						`(exp ,(open '(Lsyl lwiIndexTail anl) (list '() none) (list '(a1 b1) some)))))
						(never (λ (p) `(sylc absurd (La1i lwiNoSome) ,p))))
					`(ibid
						,(either `(iand ,(downs 2 'anr) ,(fst 'anr)) (never (tr (sym (down 'anr)) (snd (fst (snd 'anr))))))
						,(either (snd 'anr) (never (tr (sym (snd (down 'anr))) (fst (fst (snd 'anr))))))))))

		# -- Lists behind each other
		(define cons-set '(Lsyl sx_indSet lwiFrameCons))
		(define (frame-1 p) `(Lsyl lwiFrameCons (iand ,p (La1i sx_isList_Nil))))
		(define (put a x) `(list_append ,a (sx_Cons ,x (sx_Nil))))
		(define (sized-cons p) `(Lsyl ,names-sized (Lsyl lwiFrameCons ,p)))
		(def F local lwnApp ((A B class)) class #"list_append A B")
		(theorem F lwnAppC ((A B C D class)) #"A = C /\ B = D -> list_append A B = list_append C D" (proof (by congr)))
		(theorem F lwnAppCons ((X L B class)) #"lwiCons X L /\ lwiFrame B -> list_append (sx_Cons X L) B = sx_Cons X (list_append L B)"
			`(Lsyl abs_appCons (iand ,(sized-cons 'anl) (iand (Lsyl lwiElSet ,(fst 'anl)) (iand ,(is-set (snd 'anl)) ,(is-set 'anr))))))
		(theorem F lwnAppNil ((B class)) #"lwiFrame B -> list_append sx_Nil B = B" `(Lsyl abs_appNilT ,(is-set 'Lid)))
		(define frames-sized '(ax_mp (ax_mp sxt_NatSized sxt_ListSized) sxt_OptionSized))
		(theorem F lwnAppTy ((A B class)) #"lwiFrame A /\ lwiFrame B -> lwiFrame (list_append A B)" (mp* 'list_appendTy 'anl 'anr `(La1i ,frames-sized)))
		(theorem F lwnPutCons ((X K class)) #"lwiCons X K -> list_append (sx_Cons X sx_Nil) K = sx_Cons X K"
			(tr `(Lsyl lwnAppCons (iand (iand anl (La1i sx_isList_Nil)) anr)) (mp* 'sx_Cons_eq refl '(Lsyl lwnAppNil anr))))
		(theorem F lwnConsC ((X L K class)) #"L = K -> sx_Cons X L = sx_Cons X K" (proof (by congr)))

		(def F local lwnAss ((X K A class)) wff #"lwiCons X K -> list_append (list_append A (sx_Cons X sx_Nil)) K = list_append A (sx_Cons X K)")
		(theorem F lwnAssC ((X K A B class)) #"A = B -> (lwnAss X K A <-> lwnAss X K B)" (proof (by congr)))
		(theorem F lwnAssNil ((X K class)) #"lwnAss X K sx_Nil"
			(tr `(Lsyl lwnAppC (iand (Lsyl lwnAppNil ,(frame-1 'anl)) ,refl)) (tr 'lwnPutCons (sym '(Lsyl lwnAppNil lwiFrameCons)))))
		(theorem F lwnAssCons ((X K Y L class)) #"(Y e. sxt_Option (sxt_List sxt_Nat) /\ lwiFrame L) /\ lwnAss X K L -> lwnAss X K (sx_Cons Y L)"
			(let ((one (frame-1 (fst 'anr))) (yl (fst 'anl)))
				`(exp ,(tr `(Lsyl lwnAppC (iand (Lsyl lwnAppCons (iand ,yl ,one)) ,refl))
					(tr `(Lsyl lwnAppCons (iand (iand ,(fst yl) (Lsyl lwnAppTy (iand ,(snd yl) ,one))) ,(snd 'anr)))
						(tr `(Lsyl lwnConsC (Lmpd anr ,(snd 'anl)))
							(sym `(Lsyl lwnAppCons (iand ,yl (Lsyl lwiFrameCons anr))))))))))
		(theorem F lwnSnoc ((A X K class)) #"lwiFrame A /\ lwiCons X K -> list_append (list_append A (sx_Cons X sx_Nil)) K = list_append A (sx_Cons X K)"
			`(imp ,(list-ind 'lwnAssC 'lwnAssNil 'lwnAssCons)))

		(def F local lwnOutBoth ((W B A class)) wff #"lwiWord W /\ lwiFrame B -> (lwnOut W (list_append A B) <-> lwnOut W A /\ lwnOut W B)")
		(theorem F lwnOutBothC ((W B A C class)) #"A = C -> (lwnOutBoth W B A <-> lwnOutBoth W B C)" (proof (by congr)))
		(theorem F lwnOutBothNil ((W B class)) #"lwnOutBoth W B sx_Nil"
			`(bitrd (Lsyl lwnOutC (iand ,refl (Lsyl lwnAppNil anr))) (ibid (exp (iand (Lsyl lwnOutNil ,(down 'anl)) anr)) (exp ,(snd 'anr)))))
		(theorem F lwnOutBothCons ((W B Y L class)) #"(Y e. sxt_Option (sxt_List sxt_Nat) /\ lwiFrame L) /\ lwnOutBoth W B L -> lwnOutBoth W B (sx_Cons Y L)"
			(let ((yl (fst 'anl)) (w (fst 'anr)) (b (snd 'anr)))
				`(exp (bitrd (Lsyl lwnOutC (iand ,refl (Lsyl lwnAppCons (iand ,yl ,b))))
					(bitrd (Lsyl lwnOutCons (iand ,w (iand ,(fst yl) (Lsyl lwnAppTy (iand ,(snd yl) ,b)))))
						(bitrd (aneq2d (Lmpd anr ,(snd 'anl)))
							(bitrd (La1i (bicom anass)) (aneq1d (bicomd (Lsyl lwnOutCons (iand ,w ,yl)))))))))))
		(theorem F lwnOutApp ((W A B class)) #"lwiFrame A /\ (lwiWord W /\ lwiFrame B) -> (lwnOut W (list_append A B) <-> lwnOut W A /\ lwnOut W B)"
			`(imp ,(list-ind 'lwnOutBothC 'lwnOutBothNil 'lwnOutBothCons)))

		# -- The names that D puts behind those of A are M: none, or the first one is new and the rest puts its own behind it
		(def F local lwnFree ((W class)) wff #"sx_head (lps_word (sx_ldSym W)) = sym_lwNone")
		(def F local lwnFirst ((D A M W R class)) wff
			#"(D = sx_ldPair (sx_ldSym W) R /\ (lwiWord W /\ sx_isLDatum R)) /\ ((lwnFree W /\ lwnOut W A) /\ lps_names R (list_append A (sx_Cons (sx_Some W) sx_Nil)) = sx_Some M)")
		(theorem F lwnFirstC ((D A M W R V S class)) #"W = V /\ R = S -> (lwnFirst D A M W R <-> lwnFirst D A M V S)" (proof (by congr)))
		(def F local lwnShape ((D A M class) (dummy w r set)) wff #"(D = sx_ldNil /\ M = A) \/ E. w E. r lwnFirst D A M w r")
		(theorem F lwnShapeNil ((D A M class)) #"D = sx_ldNil /\ M = A -> lwnShape D A M" (with-dummies (w1 r1) 'orl))
		(theorem F lwnShapeIn ((D A M W R class)) #"lwnFirst D A M W R -> lwnShape D A M"
			`(!! opsUse w1 ,(is-set (fst (snd (fst 'Lid)))) (!! opsUse r1 (Lsyl sx_indSet ,(down (snd (snd (fst 'Lid)))))
				(orrd ,(ex '(w1 r1) `(mpbird (Lsyl lwnFirstC (iand ,(at 2 1) ,(at 2 2))) ,(up 2)))))))
		(theorem F lwnOutHead ((W A class)) #"(lwiWord W /\ lwiFrame A) /\ sx_head (lps_index W A sx_Z) = sym_None -> lwnOut W A"
			(cases* '(Lsyl lwiIndexCases anl) 'anr
				`(sylc absurd (La1i ,(sx-sym-ne 'None 'Some)) ,(tr (sym (down 'anr)) (tr `(Lsyl sx_headEq ,(fst 'anr)) '(La1i sx_headNode))))))
		(define (sized p) `(Lsyl sx_isLDatumSized ,p))
		(theorem F lwnNames ((W R A class))
			#"(lwiWord W /\ sx_isLDatum R) /\ lwiFrame A -> lps_names (sx_ldPair (sx_ldSym W) R) A = ws_if (lwnFree W) (ws_if (sx_head (lps_index W A sx_Z) = sym_None) (lps_names R (list_append A (sx_Cons (sx_Some W) sx_Nil))) sx_None) sx_None"
			(mp* 'lwnSymE (is-set (fst 'anl)) (is-set (snd 'anl)) (is-set 'anr) (sized (mp* 'sx_isLDatum_ldPair `(Lsyl sx_isLDatum_ldSym ,(fst 'anl)) (snd 'anl)))))
		(theorem F lwnShapePair ((W R A M class)) #"((lwiWord W /\ sx_isLDatum R) /\ lwiFrame A) /\ lps_names (sx_ldPair (sx_ldSym W) R) A = sx_Some M -> lwnFirst (sx_ldPair (sx_ldSym W) R) A M W R"
			(let* ((all `(Lsyl (lwnIf lwiNoSome) ,(tr (sym '(Lsyl lwnNames anl)) 'anr))) (rest `(Lsyl (lwnIf lwiNoSome) ,(snd all))))
				`(iand (iand ,refl ,(fst 'anl)) (iand (iand ,(fst all) (Lsyl lwnOutHead (iand (iand ,(fst (fst (fst 'Lid))) ,(snd 'anl)) ,(fst rest)))) ,(snd rest)))))
		(theorem F lwnNoNames ((D A M class))
			#"((sx_isLDatum D /\ lwiFrame A) /\ (~ sx_head D = sym_ldNil /\ ~ sx_head D = sym_ldPair)) /\ lps_names D A = sx_Some M -> mz = u1"
			(let* ((d (fst (fst 'anl))) (a (snd (fst 'anl))))
				`(sylc absurd (La1i lwiNoSome) ,(tr
					(sym (tr (mp* 'lps_names_eq (is-set d) (is-set a)) (mp* 'lwnOtherE (is-set d) (is-set a) (sized d) (fst (snd 'anl)) (snd (snd 'anl)))))
					'anr))))
		(theorem F lwnNamesC ((D C A class)) #"D = C -> lps_names D A = lps_names C A" (proof (by congr)))
		(theorem F lwnFirstDC ((D C A M W R class)) #"D = C -> (lwnFirst D A M W R <-> lwnFirst C A M W R)" (proof (by congr)))
		(theorem F lwnInv ((D A M class)) #"(sx_isLDatum D /\ lwiFrame A) /\ lps_names D A = sx_Some M -> lwnShape D A M"
			(let* ((datum (λ (d) (fst (fst (up d))))) (frame (λ (d) (snd (fst (up d))))) (names (λ (d) (snd (up d)))) (whole `(Lsyl lwnWholeAll ,(datum 1)))
					(pair `(Lmpd anr ,(fst (snd `(Lsyl lwnWholeAll ,(datum 2))))))
					(first `(Lmpd anr ,(snd (snd `(Lsyl lwnWholeAll ,(down (fst (snd pair))))))))
					(is (tr (down (fst pair)) `(sylc sx_ldPair_eq ,(fst first) ,refl))))
				(cases* '(La1i em)
					`(Lsyl lwnShapeNil (iand (Lmpd anr ,(fst whole)) (Lsyl sx_Some_inj1
						,(tr (sym (names 1)) (tr `(Lsyl lwnNamesC (Lmpd anr ,(fst whole))) (mp* 'lwnNilE (is-set (frame 1)) (sized '(La1i sx_isLDatum_ldNil))))))))
					(cases* '(La1i em)
						(cases* '(La1i em)
							`(Lsyl lwnShapeIn (mpbird (Lsyl lwnFirstDC ,is) (Lsyl lwnShapePair (iand
								(iand (iand ,(snd first) ,(down (snd (snd pair)))) ,(frame 3))
								,(tr (sym `(Lsyl lwnNamesC ,is)) (names 3))))))
							`(sylc absurd (La1i lwiNoSome)
								,(tr (sym (mp* 'lwnOfOtherE (is-set (down (fst (snd pair)))) (is-set (down (snd (snd pair)))) (is-set (frame 3))
										(sized (mp* 'sx_isLDatum_ldPair (down (fst (snd pair))) (down (snd (snd pair))))) 'anr))
									(tr (sym `(Lsyl lwnNamesC ,(down (fst pair)))) (names 3)))))
						`(sylc absurd (La1i ,(ne 0 1)) (Lsyl lwnNoNames (iand (iand ,(fst (up 2)) (iand ,(down 'anr) anr)) ,(names 2)))))))))

		# -- The names of D do not depend on those before them: K, for all frames that have none of K
		(def F local lwnOne ((W class)) class #"sx_Cons (sx_Some W) sx_Nil")
		(theorem F lwnSomeCons ((W K class)) #"lwiWord W /\ lwiFrame K -> lwiCons (sx_Some W) K" '(anim1 (Lsyl sx_isOption_el (Lsyl sx_isOption_Some sx_isList_el))))
		(theorem F lwnOneTy ((W class)) #"lwiWord W -> lwiFrame (lwnOne W)" '(Lsyl lwiFrameCons (Lsyl lwnSomeCons (iand Lid (La1i sx_isList_Nil)))))
		(theorem F lwnOutPut ((V W A class)) #"(lwiWord V /\ lwiWord W) /\ lwiFrame A -> (lwnOut V (list_append A (lwnOne W)) <-> lwnOut V A /\ ~ sx_Some W = sx_Some V)"
			(let ((v (fst 'anl)) (w (snd 'anl)))
				`(bitrd (Lsyl lwnOutApp (iand anr (iand ,v (Lsyl lwnOneTy ,w))))
					(aneq2d (bitrd (Lsyl lwnOutCons (iand ,v (Lsyl lwnSomeCons (iand ,w (La1i sx_isList_Nil)))))
						(ibid (exp ,(fst 'anr)) (exp (iand anr (Lsyl lwnOutNil ,(down v))))))))))
		(def F local lwnApart ((A K class) (dummy w set)) wff #"A. w (lwiWord w -> lwnOut w A \/ lwnOut w K)")
		(def F local lwnApartOne ((A K W class)) wff #"lwiWord W -> lwnOut W A \/ lwnOut W K")
		(theorem F lwnApartOneC ((A K W V class)) #"W = V -> (lwnApartOne A K W <-> lwnApartOne A K V)" (proof (by congr)))
		(theorem F lwnApartSet ((A K class) (w set)) #"lwnApart A K -> lwnApartOne A K w" (use-all '(w1) '(w) 'lwnApartOneC))
		(theorem F lwnApartAt ((A K W class)) #"lwnApart A K /\ lwiWord W -> lwnOut W A \/ lwnOut W K"
			`(Lmpd anr (!! opsUse w1 ,(is-set 'anr) (mpbid (Lsyl lwnApartOneC anr) (Lsyl lwnApartSet ,(fst 'anl))))))
		(theorem F lwnApartCons ((A W K class) (bound v set))
			#"((lwiWord W /\ lwiFrame A) /\ (lwiFrame K /\ lwnOut W A)) /\ lwnApart (list_append A (lwnOne W)) K -> lwnApart A (sx_Cons (sx_Some W) K)"
			(let ((typed (λ (d) (fst (fst (fst (up d)))))) (more (λ (d) (snd (fst (fst (up d)))))))
				`(!! iald v (exp ,(cases* '(Lsyl lwnApartAt (anim1 anr))
					`(orld ,(fst `(mpbid (Lsyl lwnOutPut (iand (iand ,(down 'anr) ,(fst (typed 1))) ,(snd (typed 1)))) anr)))
					(cases* '(La1i em)
						`(orld (mpbid (Lsyl lwnOutC (iand (Lsyl sx_Some_inj1 anr) ,refl)) ,(snd (more 2))))
						`(orrd (mpbird (Lsyl lwnOutCons (iand ,(downs 2 'anr) (Lsyl lwnSomeCons (iand ,(fst (typed 2)) ,(fst (more 2)))))) (iand anr ,(down 'anr))))))))))
		(theorem F lwnApartPut ((B W K A class) (bound v set))
			#"((lwiWord W /\ lwiFrame B) /\ (lwiFrame K /\ lwiFrame A)) /\ (lwnApart B (sx_Cons (sx_Some W) K) /\ lwnApart (list_append A (lwnOne W)) K) -> lwnApart (list_append B (lwnOne W)) K"
			(let* ((all (λ (d) (fst (up d)))) (w (λ (d) (fst (fst (fst (all d)))))) (b (λ (d) (snd (fst (fst (all d)))))) (k (λ (d) (fst (snd (fst (all d)))))) (a (λ (d) (snd (snd (fst (all d))))))
					(v (λ (d) (downs d 'anr))))
				`(!! iald v (exp ,(cases* `(Lsyl lwnApartAt (iand ,(fst (snd 'anl)) anr))
					(cases* '(La1i em)
						(cases* `(Lsyl lwnApartAt (iand ,(snd (snd (all 2))) ,(v 2)))
							`(sylc absurd ,(snd `(mpbid (Lsyl lwnOutPut (iand (iand ,(v 3) ,(w 3)) ,(a 3))) anr)) ,(down 'anr))
							'(orrd anr))
						`(orld (mpbird (Lsyl lwnOutPut (iand (iand ,(v 2) ,(w 2)) ,(b 2))) (iand ,(down 'anr) anr))))
					`(orrd ,(snd `(mpbid (Lsyl lwnOutCons (iand ,(v 1) (Lsyl lwnSomeCons (iand ,(w 1) ,(k 1))))) anr))))))))
		(theorem F lwnOutHere ((B W K class)) #"((lwiWord W /\ lwiFrame B) /\ lwiFrame K) /\ lwnApart B (sx_Cons (sx_Some W) K) -> lwnOut W B"
			(cases* `(Lsyl lwnApartAt (iand anr ,(fst (fst 'anl)))) 'anr
				(let ((w (fst (fst (fst 'anl)))))
					`(sylc absurd ,(fst `(mpbid (Lsyl lwnOutCons (iand ,w (Lsyl lwnSomeCons (iand ,w ,(snd (fst 'anl)))))) anr)) ,refl))))
		(def F local lwnPuts ((D K class) (dummy b set)) wff #"A. b (lwiFrame b /\ lwnApart b K -> lps_names D b = sx_Some (list_append b K))")
		(def F local lwnPutsOne ((D K B class)) wff #"lwiFrame B /\ lwnApart B K -> lps_names D B = sx_Some (list_append B K)")
		(theorem F lwnPutsOneC ((D K B C class)) #"B = C -> (lwnPutsOne D K B <-> lwnPutsOne D K C)" (proof (by congr)))
		(theorem F lwnPutsSet ((D K class) (b set)) #"lwnPuts D K -> lwnPutsOne D K b" (use-all '(b1) '(b) 'lwnPutsOneC))
		(theorem F lwnPutsAt ((D K B class)) #"lwnPuts D K /\ (lwiFrame B /\ lwnApart B K) -> lps_names D B = sx_Some (list_append B K)"
			`(Lmpd anr (!! opsUse b1 ,(is-set (fst 'anr)) (mpbid (Lsyl lwnPutsOneC anr) (Lsyl lwnPutsSet ,(fst 'anl))))))
		(theorem F lwnPutsPair ((W R K A class) (bound b v set))
			#"((lwiWord W /\ sx_isLDatum R) /\ (lwiFrame K /\ lwiFrame A)) /\ ((lwnFree W /\ lwnApart (list_append A (lwnOne W)) K) /\ lwnPuts R K) -> lwnPuts (sx_ldPair (sx_ldSym W) R) (sx_Cons (sx_Some W) K)"
			(let* ((wr (fst (fst 'anl))) (w (fst wr)) (k (fst (snd (fst 'anl)))) (a (snd (snd (fst 'anl)))) (known (snd 'anl)) (b (fst 'anr))
					(new `(Lsyl lwnOutHere (iand (iand (iand ,w ,b) ,k) ,(snd 'anr)))))
				`(!! iald b (exp
					,(tr `(Lsyl lwnNames (iand ,wr ,b))
						(tr `(Lsyl ws_ifT ,(fst (fst known)))
							(tr `(Lsyl ws_ifT ,(tr `(Lsyl sx_headEq ,new) '(La1i sx_headNode)))
								(tr `(Lsyl lwnPutsAt (iand ,(snd known) (iand (Lsyl lwnAppTy (iand ,b (Lsyl lwnOneTy ,w)))
										(Lsyl (!! lwnApartPut v) (iand (iand (iand ,w ,b) (iand ,k ,a)) (iand ,(snd 'anr) ,(snd (fst known))))))))
									`(Lsyl sx_Some_eq (Lsyl lwnSnoc (iand ,b (Lsyl lwnSomeCons (iand ,w ,k))))))))))))))
