# The code of `(letrec P B)`: the blocks of the lambdas P and those of B, both in the scope of the group
(define-library (frontend lisp push letrecs)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp push opens) field mp* typed)
		(only (frontend lisp push lambdas) know)
		(prefix (only (frontend lisp push lambdas) F) frontend/lisp/push/lambdas:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/letrecs"))
		(import-unit F frontend/lisp/push/lambdas:F)
		(define one '(ax_mp sx_isNat_Z sx_isNat_B1))
		(def F local lcrLams ((P L S N class)) class #"lps_code sx_lmGroup P (sx_Cons L S) sx_Z (sx_B1 sx_Z) (sx_B0 (sx_B1 sx_Z)) N")
		(def F local lcrFrom ((P N class)) class #"nat_add N (lps_size P)")
		(def F local lcrBody ((B P L S K F N class)) class #"lps_code sx_lmExpr B (sx_Cons L S) F K (nat_inc F) (lcrFrom P N)")
		# `know` is for this too
		(def F local lcrKnow ((A P B L S G K F N T C class)) wff
			#"(lpcTyped (lclOf A P B) S G K F N /\ lclParts3 A P B) /\ ((lps_way sx_lmExpr A = sx_lyLetrec /\ (lps_word A = sx_lwLetrec /\ lps_names (lps_firsts P) sx_Nil = sx_Some L)) /\ lps_code sx_lmExpr (lclOf A P B) S G K F N = sx_lCode T C)")
		(theorem F lcrNames ((A P B L S G K F N T C class)) #"lcrKnow A P B L S G K F N T C -> sx_isList (sxt_Option (sxt_List sxt_Nat)) L"
			`(Lsyl lcoNames (iand (Lsyl lps_firstsTy ,(know 'p 'Lid)) ,(know 'names 'Lid))))
		(define scope (mp* 'sx_isList_Cons '(Lsyl sx_isList_el lcrNames) (know 'scope 'Lid)))
		(theorem F lcrLamsTyped ((A P B L S G K F N T C class)) #"lcrKnow A P B L S G K F N T C -> lpcTyped P (sx_Cons L S) sx_Z (sx_B1 sx_Z) (sx_B0 (sx_B1 sx_Z)) N"
			(typed (know 'p 'Lid) scope '(La1i sx_isNat_Z) `(La1i ,one) `(La1i (ax_mp ljNotZ (ax_mp ,one sx_isNat_B0))) (know 'n 'Lid)))
		(theorem F lcrFromTy ((P N class)) #"sx_isLDatum P /\ sx_isNat N -> sx_isNat (lcrFrom P N)" (mp* 'nat_addTy 'anr '(Lsyl lps_sizeTy anl)))
		(theorem F lcrBodyTyped ((A P B L S G K F N T C class)) #"lcrKnow A P B L S G K F N T C -> lpcTyped B (sx_Cons L S) F K (nat_inc F) (lcrFrom P N)"
			(typed (know 'b 'Lid) scope (know 'f 'Lid) (know 'k 'Lid) `(Lsyl nat_incTy ,(know 'f 'Lid)) `(Lsyl lcrFromTy (iand ,(know 'p 'Lid) ,(know 'n 'Lid)))))
		(def F local lcrCode ((G F T C Y X class)) wff
			(str #"(Y = sx_lLams (sx_arg1 Y) (sx_arg2 Y) /\ (sx_isList sxt_LLam (sx_arg1 Y) /\ sx_isList sxt_LBlock (sx_arg2 Y))) /\ "
				#"((X = sx_lCode (sx_arg1 X) (sx_arg2 X) /\ (sx_isLTerm (sx_arg1 X) /\ sx_isList sxt_LBlock (sx_arg2 X))) /\ "
				#"(T = sx_ltLet F (sx_loRec (sx_arg1 Y) G) (sx_arg1 X) /\ C = list_append (sx_arg2 Y) (sx_arg2 X)))"))
		(theorem F lcrCodeOf ((A P B L S G K F N T C class)) #"lcrKnow A P B L S G K F N T C -> lcrCode G F T C (lcrLams P L S N) (lcrBody B P L S K F N)"
			(let* ((set (λ (x) `(Lsyl sx_indSet ,(know x 'Lid)))) (tys (λ (lemma) (map (λ (x) (field x `(Lsyl ,lemma Lid))) '(datum scope g k f n))))
					(eq (apply mp*
							(append (list 'lpq_letrec '(La1i sx_lmExpr_set) (set 'a) (set 'p) (set 'b) '(Lsyl sx_indSet lcrNames)) (map set '(scope g k f n))
								(list `(Lsyl sx_isLDatumSized ,(know 'datum 'Lid)) (know 'way 'Lid) (know 'names 'Lid)))))
					(split `(Lsyl lpvGroup ,(tr (sym eq) (know 'code 'Lid)))))
				`(iand (Lsyl lpvLams (iand ,(apply mp* (ilist 'lps_codeTy '(La1i sx_isLMode_lmGroup) (tys 'lcrLamsTyped))) ,(fst (fst split))))
					(iand (Lsyl lpvCode (iand ,(apply mp* (ilist 'lps_codeTy '(La1i sx_isLMode_lmExpr) (tys 'lcrBodyTyped))) ,(snd (fst split)))) ,(snd split)))))

		# -- The numbers of the blocks
		(theorem F lcrNums ((N M A P B X class))
			#"((pNat N /\ (pNat A /\ (pNat P /\ pNat B))) /\ (M = pAdd N P /\ X = pAdd u2 (pAdd A (pAdd u2 (pAdd P (pAdd u2 (pAdd B u1))))))) -> ((~ paLT N N /\ ~ paLT (pAdd N X) (pAdd N P)) /\ (~ paLT M N /\ ~ paLT (pAdd N X) (pAdd M B))) /\ ~ paLT M (pAdd N P)"
			(proof (by lia :cert (((#false ((1 -1))) (((0 -1)) ((0 1) (1 -1)))) ((0 -1))))))
		(theorem F lcrSplit ((A P B L S G K F N T C class)) #"lcrKnow A P B L S G K F N T C -> ljSplit (lclOf A P B) N P N B (lcrFrom P N)"
			(let* ((n (know 'n 'Lid)) (size (λ (x) `(Lsyl natvNat (Lsyl lps_sizeTy ,(know x 'Lid)))))
					(nums `(Lsyl lcrNums (iand (iand (Lsyl natvNat ,n) (iand ,(size 'a) (iand ,(size 'p) ,(size 'b))))
								(iand ,(mp* 'sxa_addV n `(Lsyl lps_sizeTy ,(know 'p 'Lid))) (Lsyl lclSize ,(know 'parts 'Lid))))))
					(p `(iand ,(know 'p 'Lid) ,n)) (b `(iand ,(know 'b 'Lid) (Lsyl lcrFromTy ,p))) (d `(iand ,(know 'datum 'Lid) ,n)))
				`(iand (iand (Lsyl (!! ljSubOf b1) (iand (iand ,p ,d) ,(fst (fst nums)))) (Lsyl (!! ljSubOf b1) (iand (iand ,b ,d) ,(snd (fst nums)))))
					(Lsyl (!! ljApartOf b1) (iand (iand ,p ,b) ,(snd nums))))))

		# -- 1 scope, 1 program
		(theorem F lcrTerm ((A P B L S G K F N T C class))
			#"lcrKnow A P B L S G K F N T C -> lpd_term T = yb_let (natv F) (lpd_op (sx_loRec (sx_arg1 (lcrLams P L S N)) G)) (lpd_term (sx_arg1 (lcrBody B P L S K F N)))"
			(let ((x (λ (x) (know x 'Lid))) (code '(Lsyl lcrCodeOf Lid)))
				(tr `(Lsyl lpaTermC ,(fst (snd (snd code))))
					(mp* 'lpd_termLet (x 'f) (mp* 'sx_isLOp_loRec (fst (snd (fst code))) (x 'g)) (fst (snd (fst (snd code))))))))
		(def F local lcrScope ((P L S N R Z class)) class #"lpr_group (lpd_lams (sx_arg1 (lcrLams P L S N))) R Z")
		(theorem F lcrLamsSet ((X class)) #"xSet (lpd_lams X)" 'sxd_spSet)
		(theorem F lcrLetC ((X F O J class)) #"F = O -> yb_let X F J = yb_let X O J" (proof (by congr)))
		(theorem F lcrScopeSet ((P L S N class) (r z set)) #"xSet (lcrScope P L S N r z)" '(xSetP (xSetP (xSetN tu1) (xSetP lcrLamsSet xSetS)) xSetS))
		(theorem F lcrGroupScopeC ((M S L R T Z Q class))
			#"R = Q -> ((((lpn_isScope S /\ sx_isList (sxt_Option (sxt_List sxt_Nat)) L) /\ ((lpn_keys L T /\ lpn_group M L R T (lpr_group R T Z)) /\ lpn_scope M S Z)) -> lpn_scope M (sx_Cons L S) (lpr_group R T Z)) <-> (((lpn_isScope S /\ sx_isList (sxt_Option (sxt_List sxt_Nat)) L) /\ ((lpn_keys L T /\ lpn_group M L Q T (lpr_group Q T Z)) /\ lpn_scope M S Z)) -> lpn_scope M (sx_Cons L S) (lpr_group Q T Z)))"
			(proof (by congr)))
		(theorem F lcrGroupScope ((M S L R class) (t z set) (hr #"xSet R"))
			#"(lpn_isScope S /\ sx_isList (sxt_Option (sxt_List sxt_Nat)) L) /\ ((lpn_keys L t /\ lpn_group M L R t (lpr_group R t z)) /\ lpn_scope M S z) -> lpn_scope M (sx_Cons L S) (lpr_group R t z)"
			'(ax_mp tru (!! opsUse r1 (La1i hr) (mpbid (Lsyl lcrGroupScopeC anr) (La1i lpn_groupScope)))))
		# the names of a group are lambdas of its scope
		(theorem F lcrGroup ((M L R T Z class)) #"lpn_group M L R T (lpr_group R T Z) -> lpg_group M Z R T" (with-dummies (w1 j1 n1 b1 q1 e1 k1 i1) 'anr))
		(def F local lcrRuns ((P B L S K F N R E Z U V class)) wff
			(str #"lcoGroupWith U L P (sx_Cons L S) N (sx_arg1 (lcrLams P L S N)) (sx_arg2 (lcrLams P L S N)) R (lcrScope P L S N R Z) /\ "
				#"lcoWith V B (sx_Cons L S) F K (nat_inc F) (lcrFrom P N) (sx_arg1 (lcrBody B P L S K F N)) (sx_arg2 (lcrBody B P L S K F N)) E (lcrScope P L S N R Z)"))
		(def F local lcrGiven ((A P B L S G K F N T C R E Z U V class)) wff #"(lcrKnow A P B L S G K F N T C /\ lpn_keys L R) /\ lcrRuns P B L S K F N R E Z U V")
		(define split '(Lsyl lcrSplit (Lsyl anl anl)))
		(define within `(iand ,(fst (fst (fst 'anr))) ,(fst (snd 'anr))))
		(theorem F lcrWithin ((A P B L S G K F N T C R E Z U V class)) #"lcrGiven A P B L S G K F N T C R E Z U V -> lpc_within (lt_both U V) (lclOf A P B) N"
			`(Lsyl (!! ljTwoWithin b1 w1) (iand ,split ,within)))
		(theorem F lcrRun ((A P B L S G K F N T C class) (bound m p set) (t e z v w set))
			#"lcrGiven A P B L S G K F N T C t e z v w -> lcoRun m p (lt_both v w) (lclOf A P B) S G K F N T C (lm_rec t e) z"
			(let* ((h '(Lsyl anl (Lsyl anl anl))) (code `(Lsyl lcrCodeOf ,h)) (here '(Lsyl ljHere anr)) (runs '(Lsyl anr anl))
					(agrees `(Lsyl (!! ljTwoAgrees b1 w1) (iand (iand ,(down split) ,(down within)) ,(fst (fst here)))))
					(blocks `(Lsyl (!! ljInAppend u3 v3 x3 l3) (iand (iand ,(snd (snd (fst code))) ,(snd (snd (fst (snd code)))))
								(mpbid (Lsyl ljBlocksC ,(snd (snd (snd code)))) ,(snd (fst here))))))
					(group `(Lmpd ,(fst agrees) (Lsyl (!! lcoHasAt m) ,(snd (fst (fst runs))))))
					(scope `(Lsyl (lcrGroupScope lcrLamsSet) (iand (iand ,(know 'scope h) (Lsyl lcrNames ,h)) (iand (iand (Lsyl anr (Lsyl anl anl)) ,group) ,(snd here)))))
					(lams `(Lmpd (Lsyl ljHereIn (iand (iand ,(fst agrees) ,(fst blocks)) ,scope)) (Lsyl (!! lcoLamsAt m p) ,(snd (fst runs)))))
					(run `(Lmpd (Lsyl ljHereIn (iand (iand ,(snd agrees) ,(snd blocks)) ,scope)) (Lsyl (!! lcoRunsAt m p) ,(snd (snd runs))))))
				`(exp (iand (Lsyl (!! ljLambdasBoth b1 v1) (iand ,lams ,(fst run)))
					(mpbird (Lsyl lpaExprC ,(tr `(Lsyl lcrTerm ,h) '(La1i (ax_mp lpd_opRec lcrLetC))))
						(Lsyl (lpbRecAt xSetS xSetS sxd_natvSet sxd_natvSet sxd_natvSet lcrLamsSet xSetS sxd_natvSet sxd_trSet)
							(iand (iand (Lsyl lcrGroup ,group) (Lsyl sxa_incV ,(know 'f h))) ,(snd run))))))))

		# -- The case
		(theorem F lcrNotLam ((Q wff) (t e set)) #"lt_isLam (lm_rec t e) -> Q" (proof (by decide)))
		(def F local lcrMeant ((A P B L S G K F N T C R E class)) wff
			#"(lcrKnow A P B L S G K F N T C /\ lpn_keys L R) /\ (lcoNamed P (sx_Cons L S) R /\ lcoMeans B (sx_Cons L S) E)")
		(theorem F lcrMeans ((A P B L S G K F N T C class) (t e set)) #"lcrMeant A P B L S G K F N T C t e -> lcoMeans (lclOf A P B) S (lm_rec t e)"
			(let* ((h '(Lsyl anl (Lsyl anl anl)))
					(binds `(Lsyl lpn_groupBinds (iand (iand ,(know 'scope h) (Lsyl lcrNames ,h)) (iand (Lsyl anr (Lsyl anl anl)) anr)))))
				`(!! iald c1 (exp (Lsyl (lpmRecAt xSetS sxd_trSet xSetS sxd_trSet xSetS sxd_trSet)
					(iand (Lsyl lclShape (iand ,(know 'parts h) (mpbid ,(snd (fst (snd (snd `(Lsyl lpn_word ,(know 'a h)))))) ,(know 'word h))))
						(iand (Lsyl (lcoNamedAt (lnBothSet xSetS (lnNamesAll xSetS))) (iand ,(fst (snd 'anl)) ,binds))
							(Lsyl (lcoMeansAt (lnBothSet xSetS (lnNamesAll xSetS))) (iand ,(snd (snd 'anl)) ,binds)))))))))
		(def F local lcrAlls ((P B L S K F N R E class)) wff
			(str #"lcoGroupAll L P (sx_Cons L S) N (sx_arg1 (lcrLams P L S N)) (sx_arg2 (lcrLams P L S N)) R /\ "
				#"lcoAll B (sx_Cons L S) F K (nat_inc F) (lcrFrom P N) (sx_arg1 (lcrBody B P L S K F N)) (sx_arg2 (lcrBody B P L S K F N)) E"))
		(theorem F lcrAllOf ((A P B L S G K F N T C class) (t e set) (bound z set))
			#"(lcrKnow A P B L S G K F N T C /\ lpn_keys L t) /\ lcrAlls P B L S K F N t e -> lcoAll (lclOf A P B) S G K F N T C (lm_rec t e)"
			`(!! iald z
				,(open `(Lsyl (lcoGroupAllAt lcrScopeSet) ,(fst 'anr))
					(list '(v1)
						(open `(Lsyl (lcoAllAt lcrScopeSet) ,(down (snd 'anr)))
							(list '(w1)
								(let ((given `(iand ,(fst (up 2)) (iand ,(at 2 1) anr))))
									`(Lsyl (lcoDoesIn (lnBothSet xSetS xSetS))
										(iand (Lsyl lcrWithin ,given) (!! iald m1 (!! iald p1 (Lsyl (!! lcrRun m1 p1) ,given))))))))))))
		(theorem F lcrLetrec ((A P B L S G K F N T C class))
			#"lcrKnow A P B L S G K F N T C /\ (lpc_good P /\ lpc_good B) -> lpc_expr (lclOf A P B) S G K F N T C"
			(let ((lams `(Lsyl lcoGroup (iand (Lsyl lcrLamsTyped anl) (iand ,(fst 'anr) (iand ,(know 'names 'anl) (Lsyl anl (Lsyl anl (Lsyl lcrCodeOf anl))))))))
					(body `(Lsyl lcoExpr (iand (Lsyl lcrBodyTyped anl) (iand ,(snd 'anr) (Lsyl anl (Lsyl anl (Lsyl anr (Lsyl lcrCodeOf anl))))))))
					(t (at 2 1)) (e 'anr))
				(open `(Lsyl (!! lcoGroupOut t1) ,lams)
					(list '(t1)
						(open `(Lsyl (!! lcoExprOut e1) ,(down body))
							(list '(e1)
								(let ((known `(iand ,(fst (up 2)) ,(snd (fst t)))))
									`(Lsyl (lcoExprIn ,(tset '(3 t1 . e1)))
										(iand (iand (Lsyl lcrMeans (iand ,known (iand ,(fst (fst t)) ,(fst (fst e))))) (La1i lcrNotLam))
											(Lsyl (!! lcrAllOf z1) (iand ,known (iand ,(snd t) ,(snd e)))))))))))))))
