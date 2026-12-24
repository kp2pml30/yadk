# The names of the lambdas that forms define before any other form: all are new to the scope, and they do not depend on those before them
(define-library (frontend lisp push defined)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(backend object proof eval)
		(frontend sx text terms)
		(only (frontend lisp push ops) use-all)
		(only (frontend lisp push places) mp* head-ne)
		(prefix (only (frontend lisp push named) F) frontend/lisp/push/named:)
		(prefix (only (frontend lisp push words) F) frontend/lisp/push/words:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/defined"))
		(import-unit F frontend/lisp/push/named:F)
		(import-unit F frontend/lisp/push/words:F)
		(define z-nat '(La1i sx_isNat_Z))
		(define nil '(La1i sx_isList_Nil))
		(define (is-set p) `(Lsyl sx_indSet ,p))
		(define (sized p) `(Lsyl sx_isLDatumSized ,p))
		(define (never p q) `(sylc absurd ,p ,q))

		# -- Whether W can be a name behind those of A
		(def F local lvdNew ((W S class)) wff #"(lwnFree W /\ ~ lps_taken__p W = sx_True) /\ lps_place W S sx_Z = sx_lpNone")
		(theorem F lvdNewC ((W V S class)) #"W = V -> (lvdNew W S <-> lvdNew V S)" (proof (by congr)))
		(def F local lvdTyped ((W S A class)) wff #"lwiWord W /\ (lpn_isScope S /\ lpn_isFrame A)")
		(define place `(Lsyl lpnPlaceCons (iand ,(fst 'anl) (Lsyl ancom ,(snd 'anl)))))
		(theorem F lvdNewIn ((W S A class)) #"lvdTyped W S A /\ lps_new__p W S A = sx_True -> lvdNew W S /\ lwnOut W A"
			(let* ((is '(Lsyl lpnNewIf anr))
					(none `(Lsyl lpnNoPlace (iand ,(mp* 'lps_placeTy (fst 'anl) `(Lsyl lwiScopeCons (Lsyl ancom ,(snd 'anl))) z-nat) ,(fst (snd is)))))
					(both `(mpbid ,place ,none)))
				`(iand (iand (iand ,(fst is) ,(snd (snd is))) ,(snd both)) ,(fst both))))
		(theorem F lvdNewOut ((W S A class)) #"lvdTyped W S A /\ (lvdNew W S /\ lwnOut W A) -> lps_new__p W S A = sx_True"
			(let ((none `(mpbird ,place (iand ,(snd 'anr) ,(snd (fst 'anr))))))
				(tr `(Lsyl ws_ifT ,(fst (fst (fst 'anr))))
					(tr `(Lsyl ws_ifT ,(tr `(Lsyl sx_headEq ,none) '(La1i sx_headNode)))
						`(Lsyl ws_ifF ,(snd (fst (fst 'anr))))))))

		# -- The forms D by their parts: whether the first one defines a lambda, its name, and those behind it
		(def F local lvdRest ((D class)) class #"sx_arg2 (sx_arg1 D)")
		(def F local lvdName ((D class)) class #"sx_arg1 (sx_arg1 (lvdRest D))")
		(def F local lvdShape ((D class)) wff
			#"sx_head D = sym_ldPair /\ (sx_head (sx_arg1 D) = sym_ldPair /\ (sx_head (lvdRest D) = sym_ldPair /\ sx_head (sx_arg1 (lvdRest D)) = sym_ldSym /\ (sx_head (sx_arg2 (lvdRest D)) = sym_ldPair /\ sx_head (sx_arg2 (sx_arg2 (lvdRest D))) = sym_ldNil)))")
		(def F local lvdLambda ((D class)) wff #"bool_and (lps_define__p (sx_arg1 (sx_arg1 D))) (lps_lambda__p (sx_arg1 (sx_arg2 (lvdRest D)))) = sx_True")
		(def F local lvdSnoc ((A W class)) class #"list_append A (lwnOne W)")
		(theorem F lps_defined__rc_stepEq ((R X class) (x set)) #"X = x -> lps_defined__rc_step R X = lps_defined__rc_step R x"
			'(Lmpd (La1i (!! ax_gen z (La1i mEqId))) (!! lps_defined__rc_cong z)))
		(define one-form '(sx_ldPair (sx_ldPair H (sx_ldPair (sx_ldSym W) (sx_ldPair E (sx_ldNil)))) R))
		(define (one name yes)
			(list name '(H W E R S A)
				(append (map (λ (x) (list 'ws_isSet x)) '(H W E R S A))
					(list (list 'sx_sized one-form) '(wceq (lps_define__p H) (sx_True)) (list 'wceq '(lps_lambda__p E) (list yes))))
				(list 'lps_defined one-form 'S 'A)))
		(generate F
			(λ (env mutation)
				(list
					(equation env
						'(lvdStepE (D S A) ((ws_isSet D) (ws_isSet S) (ws_isSet A) (sx_sized D)) (lps_defined__rc_step (lps_defined__rc_G) (ws_pr D (ws_pr S A))))
						'lps_new__p 'bool_and 'list_append)
					(equation env (one 'lvdOneE 'sx_True) 'lps_new__p 'list_append)
					(equation env (one 'lvdOtherE 'sx_False) 'lps_new__p 'list_append))))
		(def F local lvdAsks ((D S A class)) wff #"sx_isLDatum D /\ (lpn_isScope S /\ lpn_isFrame A)")
		(theorem F lvdStep ((D S A class))
			#"lvdAsks D S A -> lps_defined D S A = ws_if (lvdShape D) (ws_if (lvdLambda D) (ws_if (lps_new__p (lvdName D) S A = sx_True) (lps_defined (sx_arg2 D) S (lvdSnoc A (lvdName D))) sx_None) (sx_Some A)) (sx_Some A)"
			(let ((sets (list (is-set 'anl) (is-set (fst 'anr)) (is-set (snd 'anr)))))
				(tr (apply mp* (cons 'lps_defined_eq sets)) (apply mp* (cons 'lvdStepE (append sets (list (sized 'anl))))))))
		(theorem F lvdNo ((D S A class)) #"lvdAsks D S A /\ ~ (lvdShape D /\ lvdLambda D) -> lps_defined D S A = sx_Some A"
			(tr '(Lsyl lvdStep anl)
				(cases* '(La1i em)
					(tr '(Lsyl ws_ifT anr) `(Lsyl ws_ifF (Lsyl inot (exp ,(never (downs 2 'anr) `(iand ,(down 'anr) anr))))))
					'(Lsyl ws_ifF anr))))
		(theorem F lvdYes ((D S A class)) #"lvdAsks D S A /\ (lvdShape D /\ lvdLambda D) -> lps_defined D S A = ws_if (lps_new__p (lvdName D) S A = sx_True) (lps_defined (sx_arg2 D) S (lvdSnoc A (lvdName D))) sx_None"
			(tr '(Lsyl lvdStep anl) (tr `(Lsyl ws_ifT ,(fst 'anr)) `(Lsyl ws_ifT ,(snd 'anr)))))
		(theorem F lvdParts ((D class)) #"sx_isLDatum D /\ lvdShape D -> sx_isLDatum (sx_arg2 D) /\ lwiWord (lvdName D)"
			(let* ((whole (λ (p) `(Lsyl lwnWholeAll ,p))) (pair (λ (p head) (snd `(Lmpd ,head ,(fst (snd (whole p)))))))
					(more (snd (snd 'anr))) (d (pair 'anl (fst 'anr))) (form (pair (fst d) (fst (snd 'anr)))) (rest (pair (snd form) (fst (fst more)))))
				`(iand ,(snd d) ,(snd `(Lmpd ,(snd (fst more)) ,(snd (snd (whole (fst rest)))))))))

		# -- The names K are new to S, and what D puts behind A is K, whatever A and S are that do not have them
		(def F local lvdAwayOne ((S K W class)) wff #"lwiWord W -> lwnOut W K \/ lvdNew W S")
		(def F local lvdAway ((S K class) (dummy w set)) wff #"A. w lvdAwayOne S K w")
		(theorem F lvdAwayOneC ((S K W V class)) #"W = V -> (lvdAwayOne S K W <-> lvdAwayOne S K V)" (proof (by congr)))
		(theorem F lvdAwaySet ((S K class) (w set)) #"lvdAway S K -> lvdAwayOne S K w" (use-all '(w1) '(w) 'lvdAwayOneC))
		(theorem F lvdAwayAt ((S K W class)) #"lvdAway S K /\ lwiWord W -> lwnOut W K \/ lvdNew W S"
			`(Lmpd anr (!! opsUse w1 ,(is-set 'anr) (mpbid (Lsyl lvdAwayOneC anr) (Lsyl lvdAwaySet ,(fst 'anl))))))
		(theorem F lvdAwayNil ((S class) (bound w set)) #"lvdAway S sx_Nil" '(!! ax_gen w (orld lwnOutNil)))
		(theorem F lvdAwayCons ((S K W class) (bound w set)) #"((lwiWord W /\ lwiFrame K) /\ lvdNew W S) /\ lvdAway S K -> lvdAway S (sx_Cons W K)"
			`(!! iald w (exp ,(cases* `(Lsyl lvdAwayAt (iand ,(snd 'anl) anr))
				(cases* '(La1i em)
					`(orrd (mpbid (Lsyl lvdNewC anr) ,(snd (fst (up 3)))))
					`(orld (mpbird (Lsyl lwnOutCons (iand ,(downs 2 'anr) (Lsyl lwnSomeCons ,(fst (fst (up 3)))))) (iand anr ,(down 'anr)))))
				'(orrd anr)))))
		(theorem F lvdAwayRest ((S K W class) (bound w set)) #"(lwiWord W /\ lwiFrame K) /\ lvdAway S (sx_Cons W K) -> lvdNew W S /\ lvdAway S K"
			(let ((frame (λ (p) `(Lsyl lwnSomeCons ,p))))
				`(iand
					,(cases* `(Lsyl lvdAwayAt (iand anr ,(fst 'anl)))
						(never (fst `(mpbid (Lsyl lwnOutCons (iand ,(down (fst 'anl)) ,(frame (down 'anl)))) anr)) refl)
						'anr)
					(!! iald w (exp ,(cases* `(Lsyl lvdAwayAt (iand ,(snd 'anl) anr))
						`(orld ,(snd `(mpbid (Lsyl lwnOutCons (iand ,(down 'anr) ,(frame (fst (up 2))))) anr)))
						'(orrd anr)))))))
		(def F local lvdPutsOne ((D K S B class)) wff
			#"(lpn_isScope S /\ lwiFrame B) /\ (lvdAway S K /\ lwnApart B K) -> lps_defined D S B = sx_Some (list_append B K)")
		(def F local lvdPuts ((D K class) (dummy s b set)) wff #"A. s A. b lvdPutsOne D K s b")
		(theorem F lvdPutsOneC ((D K S B T C class)) #"S = T /\ B = C -> (lvdPutsOne D K S B <-> lvdPutsOne D K T C)" (proof (by congr)))
		(theorem F lvdPutsSet ((D K class) (s b set)) #"lvdPuts D K -> lvdPutsOne D K s b" (use-all '(s1 b1) '(s b) 'lvdPutsOneC))
		(theorem F lvdPutsAt ((D K S B class)) #"lvdPuts D K /\ ((lpn_isScope S /\ lwiFrame B) /\ (lvdAway S K /\ lwnApart B K)) -> lps_defined D S B = sx_Some (list_append B K)"
			`(Lmpd anr (!! opsUse s1 ,(is-set (fst (fst 'anr))) (!! opsUse b1 ,(down (is-set (snd (fst 'anr))))
				(mpbid (Lsyl lvdPutsOneC (iand ,(at 2 1) ,(at 2 2))) (Lsyl lvdPutsSet ,(fst (up 2))))))))
		(define some-c (λ (p) `(Lsyl sx_Some_eq ,p)))
		(theorem F lvdPutsNone ((D class) (bound s b set)) #"sx_isLDatum D /\ ~ (lvdShape D /\ lvdLambda D) -> lvdPuts D sx_Nil"
			`(!! iald s (!! iald b (exp
				,(tr `(Lsyl lvdNo (iand (iand ,(fst 'anl) ,(fst 'anr)) ,(snd 'anl))) (some-c (sym `(Lsyl lwnAppRight ,(snd (fst 'anr))))))))))
		(theorem F lvdPutsMore ((D K A class) (bound s b v w set))
			#"((sx_isLDatum D /\ (lvdShape D /\ lvdLambda D)) /\ (lwiFrame K /\ lwiFrame A)) /\ (lvdPuts (sx_arg2 D) K /\ lwnApart (lvdSnoc A (lvdName D)) K) -> lvdPuts D (sx_Cons (lvdName D) K)"
			(let* ((given 'anl) (shape (snd (fst (fst given)))) (k (fst (snd (fst given)))) (a (snd (snd (fst given))))
					(word (snd `(Lsyl lvdParts (iand ,(fst (fst (fst given))) ,(fst shape))))) (s (fst (fst 'anr))) (b (snd (fst 'anr)))
					(away `(Lsyl (!! lvdAwayRest w) (iand (iand ,word ,k) ,(fst (snd 'anr)))))
					(out `(Lsyl lwnOutHere (iand (iand (iand ,word ,b) ,k) ,(snd (snd 'anr))))))
				`(!! iald s (!! iald b (exp
					,(tr `(Lsyl lvdYes (iand (iand ,(fst (fst (fst given))) ,(fst 'anr)) ,shape))
						(tr `(Lsyl ws_ifT (Lsyl lvdNewOut (iand (iand ,word ,(fst 'anr)) (iand ,(fst away) ,out))))
							(tr `(Lsyl lvdPutsAt (iand ,(fst (snd given))
									(iand (iand ,s (Lsyl lwnAppTy (iand ,b (Lsyl lwnOneTy ,word))))
										(iand ,(snd away) (Lsyl (!! lwnApartPut v) (iand (iand (iand ,word ,b) (iand ,k ,a)) (iand ,(snd (snd 'anr)) ,(snd (snd given)))))))))
								(some-c `(Lsyl lwnSnoc (iand ,b (Lsyl lwnSomeCons (iand ,word ,k)))))))))))))

		# -- By induction on D
		(def F local lvdGives ((D S A M K class)) wff #"((lwiFrame K /\ M = list_append A K) /\ (lwnApart A K /\ lvdAway S K)) /\ lvdPuts D K")
		(theorem F lvdGivesC ((D S A M K L class)) #"K = L -> (lvdGives D S A M K <-> lvdGives D S A M L)" (proof (by congr)))
		(def F local lvdMore ((D S A M class) (dummy k set)) wff #"E. k lvdGives D S A M k")
		(theorem F lvdMoreIn ((D S A M K class)) #"lvdGives D S A M K -> lvdMore D S A M"
			`(!! opsUse k1 ,(is-set (fst (fst (fst 'Lid)))) ,(ex '(k1) '(mpbird (Lsyl lvdGivesC anr) anl))))
		(def F local lvdAcc ((D S A M class)) wff #"(lpn_isScope S /\ lwiFrame A) /\ lps_defined D S A = sx_Some M -> lvdMore D S A M")
		(def F local lvdAll ((D class) (dummy s a m set)) wff #"A. s A. a A. m lvdAcc D s a m")
		(theorem F lvdAccC ((D S A M T B N class)) #"S = T /\ (A = B /\ M = N) -> (lvdAcc D S A M <-> lvdAcc D T B N)" (proof (by congr)))
		(theorem F lvdAllC ((D C class)) #"D = C -> (lvdAll D <-> lvdAll C)" (proof (by congr)))
		(theorem F lvdAllSet ((D class) (s a m set)) #"lvdAll D -> lvdAcc D s a m" (use-all '(s1 a1 m1) '(s a m) 'lvdAccC))
		(theorem F lvdFrame ((D S A M class)) #"(sx_isLDatum D /\ (lpn_isScope S /\ lwiFrame A)) /\ lps_defined D S A = sx_Some M -> lwiFrame M"
			(cases* `(Lsyl lwiOptionCases ,(mp* 'lps_definedTy (fst 'anl) (fst (snd 'anl)) (snd (snd 'anl))))
				(never '(La1i lwiNoSome) (tr (sym 'anr) (down 'anr)))
				`(mpbird (Lsyl sx_indCong (Lsyl sx_Some_inj1 ,(tr (sym (down 'anr)) (fst 'anr)))) (Lsyl sx_isList_elE ,(snd 'anr)))))
		(theorem F lvdAllAt ((D S A M class)) #"(lvdAll D /\ sx_isLDatum D) /\ ((lpn_isScope S /\ lwiFrame A) /\ lps_defined D S A = sx_Some M) -> lvdMore D S A M"
			`(Lmpd anr
				,(gets 0
					`((s1 ,(is-set (fst (fst 'anr)))) (a1 ,(is-set (snd (fst 'anr)))) (m1 ,(is-set `(Lsyl lvdFrame (iand (iand ,(snd 'anl) ,(fst 'anr)) ,(snd 'anr))))))
					`(mpbid (Lsyl lvdAccC (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))) (Lsyl lvdAllSet ,(fst (fst (up 3))))))))
		(def F local lvdBehind ((D class)) wff #"sx_head D = sym_ldPair -> lvdAll (sx_arg2 D)")
		(theorem F lvdStepOf ((D S A M class)) #"(sx_isLDatum D /\ lvdBehind D) /\ ((lpn_isScope S /\ lwiFrame A) /\ lps_defined D S A = sx_Some M) -> lvdMore D S A M"
			(cases* '(La1i em)
				(let* ((d (down (fst 'anl))) (s (down (fst (fst 'anr)))) (a (down (snd (fst 'anr)))) (parts `(Lsyl lvdParts (iand ,d ,(fst 'anr)))) (word (snd parts))
						(all `(Lsyl (lwnIf lwiNoSome) ,(tr (sym `(Lsyl lvdYes (iand (iand ,d (iand ,s ,a)) anr))) (down (snd 'anr)))))
						(new `(Lsyl lvdNewIn (iand (iand ,word (iand ,s ,a)) ,(fst all)))))
					(open `(Lsyl lvdAllAt (iand (iand (Lmpd ,(fst (fst 'anr)) ,(down (snd 'anl))) ,(fst parts))
							(iand (iand ,s (Lsyl lwnAppTy (iand ,a (Lsyl lwnOneTy ,word)))) ,(snd all))))
						(list '(k1)
							(let* ((k (fst (fst (fst 'anr)))) (word (down word)) (a (down a)) (new (down new)) (some `(Lsyl lwnSomeCons (iand ,word ,k))))
								`(Lsyl lvdMoreIn
									(iand
										(iand (iand (Lsyl lwiFrameCons ,some) ,(tr (snd (fst (fst 'anr))) `(Lsyl lwnSnoc (iand ,a ,some))))
											(iand (Lsyl (!! lwnApartCons v1) (iand (iand (iand ,word ,a) (iand ,k ,(snd new))) ,(fst (snd (fst 'anr)))))
												(Lsyl (!! lvdAwayCons w1) (iand (iand (iand ,word ,k) ,(fst new)) ,(snd (snd (fst 'anr)))))))
										(Lsyl (!! lvdPutsMore s1 b1 v1 w1)
											(iand (iand (iand ,(down d) ,(down 'anr)) (iand ,k ,a)) (iand ,(snd 'anr) ,(fst (snd (fst 'anr))))))))))))
				(let* ((d (down (fst 'anl))) (asks (down (fst 'anr))) (is `(Lsyl sx_Some_inj1 ,(tr (sym (down (snd 'anr))) `(Lsyl lvdNo (iand (iand ,d ,asks) anr))))))
					`(Lsyl lvdMoreIn
						(iand (iand (iand ,nil ,(tr is (sym `(Lsyl lwnAppRight ,(snd asks)))))
								(iand (!! iald w1 (exp (orrd (Lsyl lwnOutNil anr)))) (La1i (!! lvdAwayNil w1))))
							(Lsyl (!! lvdPutsNone s1 b1) (iand ,d anr)))))))
		(theorem F lvdStepAll ((D class) (bound s a m set)) #"sx_isLDatum D /\ lvdBehind D -> lvdAll D" '(!! iald s (!! iald a (!! iald m (exp lvdStepOf)))))
		(define (one-set name) `(ax_mp ws_setSet ,name))
		(define (in-all set datum rest) `(sylc (!! sx_abI u v lvdAllC) (La1i ,set) (Lsyl (!! lvdStepAll s1 a1 m1) (iand ,datum ,rest))))
		(define (leaf name set datum) (in-all set datum `(La1i ,(never `(La1i ,(sx-sym-ne name 'ldPair)) (tr (sym '(La1i sx_headNode)) 'Lid)))))
		(theorem F lvdAllIs ((D class)) #"sx_isLDatum D -> lvdAll D"
			`(Lsyl (!! sx_abE u v lvdAllC)
				(!! sx_isLDatumInd a b
					(ax_mp tru ,(leaf 'ldNil 'sx_ldNil_set '(La1i sx_isLDatum_ldNil)))
					(ax_mp tru ,(leaf 'ldTrue 'sx_ldTrue_set '(La1i sx_isLDatum_ldTrue)))
					(ax_mp tru ,(leaf 'ldFalse 'sx_ldFalse_set '(La1i sx_isLDatum_ldFalse)))
					,(leaf 'ldInt (one-set 'sx_ldInt_set) 'sx_isLDatum_ldInt)
					,(leaf 'ldNeg (one-set 'sx_ldNeg_set) 'sx_isLDatum_ldNeg)
					,(leaf 'ldSym (one-set 'sx_ldSym_set) 'sx_isLDatum_ldSym)
					,(leaf 'ldBytes (one-set 'sx_ldBytes_set) 'sx_isLDatum_ldBytes)
					(exp (exp ,(leaf 'ldTyped '(ax_mp ws_setSet (ax_mp ws_setSet sx_ldTyped_set)) (mp* 'sx_isLDatum_ldTyped (down 'anl) (down 'anr)))))
					(exp (exp (exp ,(in-all '(ax_mp ws_setSet (ax_mp ws_setSet sx_ldPair_set)) (mp* 'sx_isLDatum_ldPair (downs 2 'anl) (down 'anr))
						`(exp ,(down '(mpbird (Lsyl lvdAllC (La1i sx_arg2Node)) (Lsyl (!! sx_abE u v lvdAllC) (Lsyl sx_elOf anr))))))))))))

		# -- The names from none on
		(def F local lvdFrom ((D S L class)) wff #"(sx_isLDatum D /\ lpn_isScope S) /\ lps_defined D S sx_Nil = sx_Some L")
		(theorem F lvdAwayC ((S K L class)) #"K = L -> (lvdAway S K <-> lvdAway S L)" (proof (by congr)))
		(theorem F lvdAwayOf ((D S L class)) #"lvdFrom D S L -> lvdAway S L"
			(open `(Lsyl lvdAllAt (iand (iand (Lsyl lvdAllIs ,(fst 'anl)) ,(fst 'anl)) (iand (iand ,(snd 'anl) ,nil) anr)))
				(list '(k1)
					`(mpbird (Lsyl lvdAwayC ,(tr (snd (fst (fst 'anr))) `(Lsyl lwnAppNil ,(fst (fst (fst 'anr)))))) ,(snd (snd (fst 'anr)))))))
		(def F local lvdForm ((H W E R class)) class #"sx_ldPair (sx_ldPair H (sx_ldPair (sx_ldSym W) (sx_ldPair E sx_ldNil))) R")
		(def F local lvdFormTy ((H W E R class)) wff #"(sx_isLDatum H /\ (lwiWord W /\ sx_isLDatum E)) /\ sx_isLDatum R")
		(define form-ty
			(mp* 'sx_isLDatum_ldPair
				(mp* 'sx_isLDatum_ldPair (fst 'anl)
					(mp* 'sx_isLDatum_ldPair `(Lsyl sx_isLDatum_ldSym ,(fst (snd 'anl))) (mp* 'sx_isLDatum_ldPair (snd (snd 'anl)) '(La1i sx_isLDatum_ldNil))))
				'anr))
		(theorem F lvdFormIs ((H W E R class)) #"lvdFormTy H W E R -> sx_isLDatum (lvdForm H W E R)" form-ty)
		(define (sets-of p s) (list (is-set (fst (fst p))) (is-set (fst (snd (fst p)))) (is-set (snd (snd (fst p)))) (is-set (snd p)) (is-set s) '(La1i sx_Nil_set) (sized `(Lsyl lvdFormIs ,p))))
		(theorem F lvdOther ((H W E R S L class))
			#"(lvdFormTy H W E R /\ lpn_isScope S) /\ ((lps_define__p H = sx_True /\ lps_lambda__p E = sx_False) /\ lps_defined (lvdForm H W E R) S sx_Nil = sx_Some L) -> L = sx_Nil"
			`(Lsyl sx_Some_inj1 ,(tr (sym (snd 'anr)) (apply mp* (cons 'lvdOtherE (append (sets-of (fst 'anl) (snd 'anl)) (list (fst (fst 'anr)) (snd (fst 'anr)))))))))
		(theorem F lvdNoneOf ((S L class)) #"lpn_isScope S /\ lps_defined sx_ldNil S sx_Nil = sx_Some L -> L = sx_Nil"
			`(Lsyl sx_Some_inj1 ,(tr (sym 'anr)
				`(Lsyl lvdNo (iand (iand (La1i sx_isLDatum_ldNil) (iand anl ,nil))
					(Lsyl inot (exp ,(never `(La1i ,(sx-sym-ne 'ldNil 'ldPair)) (tr (sym '(La1i sx_headNode)) (fst (fst 'anr)))))))))))
		(def F local lvdSplit ((W R S L K class)) wff
			#"(L = sx_Cons W K /\ (lwiFrame K /\ lwnOut W K)) /\ (lps_new__p W S sx_Nil = sx_True /\ lps_defined R S sx_Nil = sx_Some K)")
		(def F local lvdSplits ((W R S L class) (dummy k set)) wff #"E. k lvdSplit W R S L k")
		(theorem F lvdSplitsOut ((W R S L class) (bound k set)) #"lvdSplits W R S L -> E. k lvdSplit W R S L k" 'Lid)
		(theorem F lvdSplitsBack ((W R S L class) (bound k set)) #"E. k lvdSplit W R S L k -> lvdSplits W R S L" 'Lid)
		(theorem F lvdSplitOf ((H W E R S L class))
			#"(lvdFormTy H W E R /\ lpn_isScope S) /\ ((lps_define__p H = sx_True /\ lps_lambda__p E = sx_True) /\ lps_defined (lvdForm H W E R) S sx_Nil = sx_Some L) -> lvdSplits W R S L"
			(let* ((ty (fst 'anl)) (s (snd 'anl)) (word (fst (snd (fst ty)))) (r (snd ty))
					(all `(Lsyl (lwnIf lwiNoSome) ,(tr (sym (apply mp* (cons 'lvdOneE (append (sets-of ty s) (list (fst (fst 'anr)) (snd (fst 'anr))))))) (snd 'anr)))))
				(open `(Lsyl lvdAllAt (iand (iand (Lsyl lvdAllIs ,r) ,r) (iand (iand ,s (Lsyl lwnAppTy (iand ,nil (Lsyl lwnOneTy ,word)))) ,(snd all))))
					(list '(k1)
						(let* ((frame (fst (fst (fst 'anr)))) (word (down word)) (one `(Lsyl lwnAppNil (Lsyl lwnOneTy ,word))) (apart (snd (fst 'anr))))
							`(Lsyl (!! lvdSplitsBack k1) ,(ex '(k1)
								`(iand
									(iand ,(tr (snd (fst (fst 'anr))) (tr `(Lsyl lwnAppC (iand ,one ,refl)) `(Lsyl lwnPutCons (Lsyl lwnSomeCons (iand ,word ,frame)))))
										(iand ,frame (Lsyl lwnApartOut (iand ,word (mpbid (Lsyl lwnApartC ,one) ,(fst apart))))))
									(iand ,(down (fst all))
										,(tr `(Lsyl lvdPutsAt (iand ,(snd 'anr) (iand (iand ,(down s) ,nil) (iand ,(snd apart) (La1i (!! lwnApartNil v1))))))
											(some-c `(Lsyl lwnAppNil ,frame))))))))))))))
