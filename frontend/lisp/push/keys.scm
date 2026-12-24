# The names of a group and its lambdas, for 1 name more
(define-library (frontend lisp push keys)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp push ops) use-all)
		(only (frontend lisp push over) over-classes)
		(prefix (only (frontend lisp push words) F) frontend/lisp/push/words:)
		(prefix (only (frontend lisp push conses) F) frontend/lisp/push/conses:)
		(prefix (only (frontend lisp push opens) F) frontend/lisp/push/opens:)
		(prefix (only (frontend lisp source one-program) F) frontend/lisp/source/one-program:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/keys"))
		(import-unit F frontend/lisp/push/words:F)
		(import-unit F frontend/lisp/push/conses:F)
		(import-unit F frontend/lisp/push/opens:F)
		(import-unit F frontend/lisp/source/one-program:F)
		(define name-set `(xSetP ,(tset 10) sxd_spSet))
		(define z-nat '(La1i sx_isNat_Z))
		(define (up1 p) `(Lsyl Tsuceq ,p))
		(define (edge a b) `(sylc xPairEq ,a ,b))

		(def F local lckNew ((W K class)) wff #"lwiWord W /\ lwiFrame K")
		(theorem F lckCons ((W K class)) #"lckNew W K -> lwiCons (sx_Some W) K"
			'(iand (Lsyl sx_isOption_el (Lsyl sx_isOption_Some (Lsyl sx_isList_el anl))) anr))
		(theorem F lckNameC ((A B class)) #"A = B -> lpn_name A = lpn_name B" (proof (by congr)))
		(theorem F lckNameNe ((W V class)) #"(lwiWord W /\ lwiWord V) /\ ~ sx_Some V = sx_Some W -> ~ lpn_name W = lpn_name V"
			`(mtd anr (exp (Lsyl sx_Some_eq (Lsyl Teqcom (Lsyl lwiName (iand ,(fst 'anl) anr)))))))

		# -- The names of a map with 1 entry more
		(theorem F lckPutC ((R A B C class)) #"A = B -> (lt_names (yb_set R A C) = lt_add (lt_names R) A <-> lt_names (yb_set R B C) = lt_add (lt_names R) B)" (proof (by congr)))
		(theorem F lckNamesPut ((R X V N class) (hn #"xSet N") (hx #"xSet X") (hv #"xSet V")) #"N e. lt_names (yb_set R X V) <-> (N e. lt_names R \/ N = X)"
			'(bitr (ax_mp (iani mEqId (ax_mp tru (!! opsUse a1 (La1i hx) (mpbid (Lsyl lckPutC anr) (La1i (loNamesPut hv)))))) lnInC) (lnAddAt hn)))
		(theorem F lckNamesOther ((R X V N class) (hn #"xSet N") (hx #"xSet X") (hv #"xSet V")) #"~ N = X -> (N e. lt_names (yb_set R X V) <-> N e. lt_names R)"
			`(bitrd (La1i (lckNamesPut hn hx hv)) (ibid (exp ,(cases* 'anr 'anr `(sylc absurd ,(fst 'anl) anr))) (exp (orld anr)))))
		(theorem F lckMovedNone ((X Y N class)) #"lwiMoved X Y N -> (Y = sx_None <-> X = sx_None)"
			(open 'Lid
				(list '() `(ibid (exp ,(down (fst 'anr))) (exp ,(down (snd 'anr)))))
				(list '(a1 b1)
					(let ((no (λ (p) `(exp (sylc absurd (La1i lwiNoSome) ,(tr (sym 'anr) (down p)))))))
						`(ibid ,(no (snd (fst (snd 'anr)))) ,(no (fst (fst (snd 'anr)))))))))

		(def F local lckKeysAt ((L T W class)) wff #"sx_isList sxt_Nat W -> (lps_index W L sx_Z = sx_None <-> ~ lpn_name W e. lt_names T)")
		(theorem F lckKeysC ((L T W V class)) #"W = V -> (lckKeysAt L T W <-> lckKeysAt L T V)" (proof (by congr)))
		(theorem F lckKeysSet ((L T class) (w set)) #"lpn_keys L T -> lckKeysAt L T w" (use-all '(w1) '(w) 'lckKeysC))
		(theorem F lckKeysOf ((L T W class)) #"lpn_keys L T -> lckKeysAt L T W"
			'(exp (Lmpd anr (!! opsUse w1 (Lsyl sx_indSet anr) (mpbid (Lsyl lckKeysC anr) (Lsyl lckKeysSet (Lsyl anl anl)))))))
		(theorem F lckKeysNil ((bound w set)) #"lpn_keys sx_Nil mz"
			`(!! ax_gen w (ibid (La1i (La1i (lnNames0 ,name-set))) (exp (Lsyl lwiIndexNil (iand anl ,z-nat))))))
		(theorem F lckKeysOne ((W K T V X class) (hv #"xSet V"))
			#"(lckNew W K /\ lpn_keys K T) /\ lwiWord X -> (lps_index X (sx_Cons (sx_Some W) K) sx_Z = sx_None <-> ~ lpn_name X e. lt_names (yb_set T (lpn_name W) V))"
			(let ((typed `(iand ,(snd 'anl) (Lsyl lckCons ,(fst (fst 'anl))))))
				(cases* '(La1i em)
					`(ibid
						(exp (sylc absurd (La1i lwiNoSome) ,(tr (sym 'anr) (down `(Lsyl lwiIndexHit (iand (iand ,typed ,z-nat) anr))))))
						(exp (sylc absurd anr (Lsyl (bi2i (lckNamesPut ,name-set ,name-set hv)) (orrd (Lsyl lckNameC (Lsyl sx_Some_inj1 (Lsyl Teqcom ,(snd 'anl)))))))))
					`(bitrd (Lsyl lckMovedNone (Lsyl lwiIndexTail (iand ,typed anr)))
						(bitrd (Lmpd ,(snd 'anl) (Lsyl lckKeysOf ,(snd (fst 'anl))))
							(noteqd (Lsyl bicom (Lsyl (lckNamesOther ,name-set ,name-set hv)
								(Lsyl lckNameNe (iand (iand ,(snd 'anl) ,(fst (fst (fst 'anl)))) anr))))))))))
		(theorem F lckKeysCons ((W K T V class) (bound w set) (hv #"xSet V")) #"lckNew W K /\ lpn_keys K T -> lpn_keys (sx_Cons (sx_Some W) K) (yb_set T (lpn_name W) V)"
			'(!! iald w (exp (lckKeysOne hv))))

		# -- The only value at a place
		(theorem F lckOnlyC ((J R V K S class)) #"J = K /\ R = S -> (lwxOnly J R V <-> lwxOnly K S V)" (proof (by congr)))
		(theorem F lckOnlyPut ((A D V class) (bound k set) (ha #"xSet A")) #"lwxOnly A (yb_set D A V) V"
			`(!! ax_gen k (bitr (smSetAt ha xSetS) (ibii (eori anr (Lsyl (sylc absurd anl (La1i mEqId)) Lid)) (Lsyl orl (iand ,refl Lid))))))
		(theorem F lckOnlyOther ((A B D V U class) (bound k set) (ha #"xSet A")) #"~ A = B /\ lwxOnly A D U -> lwxOnly A (yb_set D B V) U"
			`(!! iald k (bitrd (La1i (smSetAt ha xSetS))
				(bitrd (ibid (exp ,(cases* 'anr `(sylc absurd ,(downs 2 'anl) ,(fst 'anr)) (snd 'anr))) (exp (orrd (iand ,(fst 'anl) anr))))
					(Lsyl (!! eal k) anr)))))
		(theorem F lckUpAt ((M class) (y i k set) (bound j set)) #"y = ms i -> (pr y k e. sxd_from1 M <-> pr i k e. M)"
			`(bitrd (La1i (!! sxd_from1At j))
				(ibid
					(!! opsElim j (exp (sylc xElL ,(edge `(Lsyl lcsMsInj ,(tr (sym (fst 'anr)) 'anl)) refl) ,(snd 'anr))))
					(exp (!! xPut j xSetS (iand ,(tr (fst 'anl) (sym (up1 'anr))) (sylc xElL ,(edge (sym 'anr) refl) ,(snd 'anl))))))))
		(theorem F lckOnlyUpSet ((M U class) (y i set) (bound k set)) #"y = ms i /\ lwxOnly i M U -> lwxOnly y (sxd_from1 M) U"
			'(!! iald k (bitrd (Lsyl (!! lckUpAt j) anl) (Lsyl (!! eal k) anr))))
		(theorem F lckOnlyUp ((A M U class) (ha #"xSet A")) #"lwxOnly A M U -> lwxOnly (ms A) (sxd_from1 M) U"
			`(!! opsUse i1 (La1i ha) (!! opsUse y1 (La1i (lpqMsSet ha))
				(mpbid (Lsyl lckOnlyC (iand anr ,refl))
					(Lsyl (!! lckOnlyUpSet k) (iand ,(tr 'anr (sym (up1 (down 'anr)))) (mpbird (Lsyl lckOnlyC (iand ,(down 'anr) ,refl)) ,(up 2))))))))
		(theorem F lckNotZero ((A class) (ha #"xSet A")) #"~ ms A = mz"
			`(ax_mp tru (!! opsUse j1 (La1i ha) (mtd (La1i smMsNe) (exp ,(tr (sym 'anr) (sym (up1 (down 'anr)))))))))

		# -- The lambda of a name
		(theorem F lckLambdaC ((M R T X J Z N B Q E Y K U C P D class))
			#"(X = Y /\ J = K) /\ ((N = U /\ B = C) /\ (Q = P /\ E = D)) -> (lwxLambda M R T X J Z N B Q E <-> lwxLambda M R T Y K Z U C P D)" (proof (by congr)))
		(def F local lckHas ((M R T X J Z class) (dummy n b q e set)) wff #"E. n E. b E. q E. e lwxLambda M R T X J Z n b q e")
		(theorem F lckHasC ((M R T X J Z Y K class)) #"X = Y /\ J = K -> (lckHas M R T X J Z <-> lckHas M R T Y K Z)" (proof (by congr)))
		(theorem F lckHasIn ((M R T X J Z class) (n b q e set)) #"lwxLambda M R T X J Z n b q e -> lckHas M R T X J Z"
			`(!! xPut n1 xSetS (!! xPut b1 xSetS (!! xPut q1 xSetS (!! xPut e1 xSetS
				(mpbird (Lsyl lckLambdaC (iand (iand ,refl ,refl) (iand (iand ,(at 4 1) ,(at 4 2)) (iand ,(at 4 3) ,(at 4 4))))) ,(up 4)))))))
		(define cons-is '(ax_mp (iani mEqId lcsFirst) lckOnlyC))
		(theorem F lckHere ((M R T X Z N B Q E class) (hx #"xSet X"))
			#"lpr_only M B (lpr_lambda N Q E Z) -> lwxLambda M (sxd_cons (pr N B) R) (yb_set T X (pr Q E)) X mz Z N B Q E"
			`(iand (La1i (ax_mp (!! lckOnlyPut k (xSetN pZeroNat)) (bi2i ,cons-is))) (iand (La1i (!! lckOnlyPut k hx)) Lid)))
		(theorem F lckPast ((M R T V W X Y A Z N B Q E class) (hx #"xSet X") (ha #"xSet A"))
			#"~ X = Y /\ lwxLambda M R T X A Z N B Q E -> lwxLambda M (sxd_cons V R) (yb_set T Y W) X (ms A) Z N B Q E"
			`(iand
				(mpbird (La1i ,cons-is) (Lsyl (!! lckOnlyOther k (lpqMsSet ha)) (iand (La1i (lckNotZero ha)) (Lsyl (lckOnlyUp ha) ,(fst 'anr)))))
				(iand (Lsyl (!! lckOnlyOther k hx) (iand anl ,(fst (snd 'anr)))) ,(snd (snd 'anr)))))

		# -- The lambdas of a group
		(def F local lckGroupAt ((M L R T Z W J class)) wff #"lwiWord W /\ lps_index W L sx_Z = sx_Some J -> lckHas M R T (lpn_name W) (natv J) Z")
		(def F local lckGroupEach ((M L R T Z class) (dummy w j set)) wff #"A. w A. j lckGroupAt M L R T Z w j")
		(def F local lckSome ((M N B Z class) (dummy q e set)) wff #"E. q E. e lpr_only M B (lpr_lambda N q e Z)")
		(def F local lckRest ((M R Z class) (dummy i n b set)) wff #"A. i A. n A. b (pr i (pr n b) e. R -> lckSome M n b Z)")
		(theorem F lckGroupOf ((M L R T Z class)) #"lpn_group M L R T Z -> lckGroupEach M L R T Z /\ lckRest M R Z" 'Lid)
		(theorem F lckGroupIn ((M L R T Z class)) #"lckGroupEach M L R T Z /\ lckRest M R Z -> lpn_group M L R T Z" 'Lid)
		(theorem F lckGroupC ((M L R T Z W J V K class)) #"W = V /\ J = K -> (lckGroupAt M L R T Z W J <-> lckGroupAt M L R T Z V K)" (proof (by congr)))
		(theorem F lckGroupSet ((M L R T Z class) (w j set)) #"lckGroupEach M L R T Z -> lckGroupAt M L R T Z w j" (use-all '(w1 j1) '(w j) 'lckGroupC))
		(theorem F lckGroupHas ((M L R T Z W class) (j set)) #"lckGroupEach M L R T Z /\ (lwiWord W /\ lps_index W L sx_Z = sx_Some j) -> lckHas M R T (lpn_name W) (natv j) Z"
			`(!! opsUse w1 (Lsyl sx_indSet ,(fst 'anr)) (Lmpd ,(down 'anr) (mpbid (Lsyl lckGroupC (iand anr ,refl)) (Lsyl lckGroupSet ,(down 'anl))))))
		(def F local lckMade ((M W K R T Z N B Q E class)) wff #"(lckNew W K /\ lpn_group M K R T Z) /\ lpr_only M B (lpr_lambda N Q E Z)")
		(theorem F lckOne ((M W K R T Z X J class) (n b q e set))
			#"lckMade M W K R T Z n b q e /\ (lwiWord X /\ lps_index X (sx_Cons (sx_Some W) K) sx_Z = sx_Some J) -> lckHas M (sxd_cons (pr n b) R) (yb_set T (lpn_name W) (pr q e)) (lpn_name X) (natv J) Z"
			(let* ((new (fst (fst (fst 'anl)))) (word (fst (snd 'anl))) (typed `(iand ,word (Lsyl lckCons ,new))) (is (snd (snd 'anl))))
				(cases* '(La1i em)
					`(mpbird
						(Lsyl lckHasC (iand (Lsyl lckNameC (Lsyl sx_Some_inj1 (Lsyl Teqcom anr)))
							,(tr `(Lsyl natvEq (Lsyl sx_Some_inj1 ,(tr (sym is) `(Lsyl lwiIndexHit (iand (iand ,typed ,z-nat) anr))))) '(La1i natv_Z))))
						(Lsyl lckHasIn (Lsyl (lckHere ,name-set) ,(snd (fst 'anl)))))
					(open `(Lsyl lwiIndexTail (iand ,typed anr))
						(list '() `(sylc absurd (La1i lwiNoSome) ,(tr (sym (snd 'anr)) (down is))))
						(list '(i1 j1)
							`(mpbird
								(Lsyl lckHasC (iand ,refl
									,(tr `(Lsyl natvEq (Lsyl sx_Some_inj1 ,(tr (sym (down is)) (snd (fst (snd 'anr)))))) (sym `(Lsyl lpnNext (iand ,(fst (fst 'anr)) ,(snd (snd 'anr))))))))
								,(open `(Lsyl lckGroupHas (iand (Lsyl anl (Lsyl lckGroupOf ,(down (snd (fst (fst 'anl)))))) (iand ,(down word) ,(fst (fst (snd 'anr))))))
									(list '(n1 b1 q1 e1)
										`(Lsyl lckHasIn (Lsyl (lckPast ,name-set sxd_natvSet)
											(iand (Lsyl lckNameNe (iand (iand ,(downs 2 word) ,(downs 2 (fst new))) ,(downs 2 'anr))) anr)))))))))))
		(theorem F lckSomeC ((M N B Z U C class)) #"N = U /\ B = C -> (lckSome M N B Z <-> lckSome M U C Z)" (proof (by congr)))
		(def F local lckRestAt ((M R Z I N B class)) wff #"pr I (pr N B) e. R -> lckSome M N B Z")
		(theorem F lckRestC ((M R Z I N B J U C class)) #"I = J /\ (N = U /\ B = C) -> (lckRestAt M R Z I N B <-> lckRestAt M R Z J U C)" (proof (by congr)))
		(theorem F lckRestSet ((M R Z class) (i n b set)) #"lckRest M R Z -> lckRestAt M R Z i n b" (use-all '(i1 n1 b1) '(i n b) 'lckRestC))
		(theorem F lckSomeIn ((M N B Z class) (q e set)) #"lpr_only M B (lpr_lambda N q e Z) -> lckSome M N B Z"
			`(!! xPut q1 xSetS (!! xPut e1 xSetS
				(mpbird (Lsyl lpiOnlyC (iand ,refl (iand ,refl (sylc xPairEq ,refl (sylc xPairEq ,(at 2 1) (sylc xPairEq ,(at 2 2) ,refl)))))) ,(up 2)))))
		(theorem F lckRestOne ((M R Z class) (i n b q e m c set))
			#"(lckRest M R Z /\ lpr_only M b (lpr_lambda n q e Z)) /\ pr i (pr m c) e. sxd_cons (pr n b) R -> lckSome M m c Z"
			`(!! opsUse v1 (La1i (xSetP xSetS xSetS))
				,(open `(Lsyl (bi1i (!! sxd_consAt j)) (sylc xElL ,(edge refl (sym 'anr)) ,(snd 'anl)))
					(list '() `(mpbird (Lsyl lckSomeC (xInjD xSetS xSetS xSetS xSetS ,(tr (sym (down 'anr)) (snd 'anr)))) (Lsyl lckSomeIn ,(downs 2 (snd 'anl)))))
					(list '(j) `(Lmpd (sylc xElL ,(edge refl (down 'anr)) ,(snd 'anr)) (Lsyl lckRestSet ,(downs 2 (fst 'anl))))))))
		(define group-goes #"lckMade M W K R T Z n b q e -> lpn_group M (sx_Cons (sx_Some W) K) (sxd_cons (pr n b) R) (yb_set T (lpn_name W) (pr q e)) Z")
		(theorem F lckGroupCons ((M W K R T Z class) (n b q e set)) group-goes
			`(Lsyl lckGroupIn (iand (!! iald w1 (!! iald j1 (exp lckOne)))
				(!! iald i1 (!! iald m1 (!! iald c1 (exp (Lsyl lckRestOne (anim1 (iand (Lsyl anr (Lsyl lckGroupOf ,(snd 'anl))) anr))))))))))
		(define F (fold (over-classes '(M W K R T Z)) F (list (list 'lckGroupCons '(n b q e) group-goes))))
		(theorem F lckGroupNil ((M Z class) (bound w j i m c set)) #"lpn_group M sx_Nil mz mz Z"
			`(ax_mp (iani
					(!! ax_gen w (!! ax_gen j (sylc absurd (La1i lwiNoSome) ,(tr (sym `(Lsyl lwiIndexNil (iand anl ,z-nat))) 'anr))))
					(!! ax_gen i (!! ax_gen m (!! ax_gen c (sylc absurd (La1i lnNot0) Lid)))))
				lckGroupIn))))
