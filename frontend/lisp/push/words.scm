# What the pushing knows of names
(define-library (frontend lisp push words)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(frontend sx text terms)
		(only (frontend sx source tac) tset the)
		(rename (only (frontend lisp push places) F mp* head-ne) (F places))
		(prefix (only (frontend lisp push good) F) frontend/lisp/push/good:)
		(prefix (only (frontend lisp push export push) F) frontend/lisp/push/export/push:)
		(prefix (only (frontend lisp push vars) F) frontend/lisp/push/vars:)
		(only (frontend lisp push ops) use-all)
		(prefix (only (frontend lisp push simple) F) frontend/lisp/push/simple:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/words"))
		(import-unit F frontend/lisp/push/good:F)
		(import-unit F frontend/lisp/push/export/push:F)
		(import-unit F places)
		(import-unit F frontend/lisp/push/vars:F)
		(import-unit F frontend/lisp/push/simple:F)
		(define name-set `(xSetP ,(tset 10) sxd_spSet))
		(define z-nat '(La1i sx_isNat_Z))
		(def F lpn_isFrame ((L class)) wff #"sx_isList (sxt_List sxt_Nat) L")
		(def F lpn_isScope ((S class)) wff #"sx_isList (sxt_List (sxt_List sxt_Nat)) S")
		(def F lpn_name ((W class)) class #"lp_sym (lpd_chars W)")
		(def F lpn_binds ((S T class) (dummy w set)) wff #"A. w (sx_isList sxt_Nat w -> (lps_place w S sx_Z = sx_lpNone <-> ~ lpn_name w e. T))")
		(def F lpn_scope ((M S Z class) (dummy w i j set)) wff
			#"A. w A. i A. j (sx_isList sxt_Nat w /\ lps_place w S sx_Z = sx_lpAt i j -> lpg_var M Z (lpn_name w) (natv i) (natv j))")

		# -- The names of the frame L are those of T: what a scope with this frame binds
		(def F local lpnOnly ((L T class) (dummy w set)) wff #"A. w (lwiWord w -> (lps_index w L sx_Z = sx_None <-> ~ lpn_name w e. T))")
		(theorem F lpnPlaceCons ((W L S class))
			#"lwiWord W /\ lwiConsS L S -> (lps_place W (sx_Cons L S) sx_Z = sx_lpNone <-> lps_index W L sx_Z = sx_None /\ lps_place W S sx_Z = sx_lpNone)"
			(cases* '(Lsyl lwiIndexCases (anim2 anl))
				(let ((never (λ (p) `(sylc absurd (La1i lwiNoAt) ,p))))
					`(bitr4d
						,(open '(Lsyl lwiPlaceTail Lid)
							(list '() `(ibid (exp ,(down (fst 'anr))) (exp ,(down (snd 'anr)))))
							(list '(c1 a1 b1)
								(let ((at (fst (snd (snd 'anr)))))
									`(ibid (exp ,(never (tr (sym 'anr) (down (snd at))))) (exp ,(never (tr (sym 'anr) (down (fst at)))))))))
						(ibid (exp ,(snd 'anr)) (exp (iand ,(down 'anr) anr)))))
				`(ibid
					(exp (sylc absurd (La1i lwiNoAt) ,(tr (sym 'anr) `(Lsyl lwiPlaceHit (iand (iand ,(down 'anl) ,z-nat) ,(down (fst 'anr)))))))
					(exp (sylc absurd (La1i lwiNoSome) ,(tr (sym (fst 'anr)) (down (fst 'anr))))))))
		(theorem F lpnBindsCons ((L S C T class)) #"lwiConsS L S /\ (lpnOnly L T /\ lpn_binds S C) -> lpn_binds (sx_Cons L S) (lt_both C T)"
			`(!! iald w (exp (bitr4d
				(bitrd (Lsyl lpnPlaceCons (iand anr ,(fst 'anl)))
					(aneqd (Lmpd anr (Lsyl (!! eal w) ,(fst (snd 'anl)))) (Lmpd anr (Lsyl (!! eal w) ,(snd (snd 'anl))))))
				(La1i (bitr (noteqi (lnBothAt ,name-set)) (bitr notor ancomb)))))))

		# where a scope with the frame L has its names, from what the variables of this frame and of those behind it are
		(theorem F lpnSucc ((N class)) #"pNat N -> ms N = pAdd u1 N" (proof (by lia)))
		(theorem F lpnNext ((A B class)) #"sx_isNat A /\ natv B = pAdd u1 (natv A) -> ms (natv A) = natv B"
			(tr '(Lsyl lpnSucc (Lsyl natvNat anl)) (sym 'anr)))
		(theorem F lpnVarC ((M Z X I J K L class)) #"I = K /\ J = L -> (lpg_var M Z X I J <-> lpg_var M Z X K L)" (proof (by congr)))
		(theorem F lpnScopeCons ((M L S Z Y class) (G wff) (bound w i j set) (typed #"G -> lwiConsS L S") (behind #"G -> lpn_scope M S Z")
				(here #"(G /\ lwiWord w) /\ lps_index w L sx_Z = sx_Some j -> lpg_var M Y (lpn_name w) mz (natv j)")
				(past #"((G /\ lwiWord w) /\ lps_index w L sx_Z = sx_None) /\ (sx_isNat i /\ lpg_var M Z (lpn_name w) (natv i) (natv j)) -> lpg_var M Y (lpn_name w) (ms (natv i)) (natv j)"))
			#"G -> lpn_scope M (sx_Cons L S) Y"
			(let ((word `(iand ,(fst 'anr) (Lsyl typed anl))))
				`(!! iald w (!! iald k (!! iald j (exp
					,(cases* `(Lsyl lwiIndexCases (iand ,(fst 'anr) ,(fst '(Lsyl typed anl))))
						(open `(Lsyl lwiPlaceTail (iand ,(down word) anr))
							(list '() `(sylc absurd (La1i lwiNoAt) ,(tr (sym (snd 'anr)) (downs 2 (snd 'anr)))))
							(list '(c1 i b1)
								(let ((is (tr (sym (snd (fst (snd (snd 'anr))))) (downs 2 (snd 'anr)))))
									`(mpbid
										(Lsyl lpnVarC (iand
											,(tr `(Lsyl lpnNext (iand ,(fst (fst (snd 'anr))) ,(snd (snd (snd 'anr))))) `(Lsyl natvEq (Lsyl sx_lpAt_inj1 ,is)))
											,refl))
										(Lsyl past (iand (iand (iand ,(downs 2 'anl) ,(downs 2 (fst 'anr))) ,(down 'anr))
											(iand ,(fst (fst (snd 'anr)))
												(Lmpd (iand ,(downs 2 (fst 'anr)) ,(tr (fst (fst (snd (snd 'anr)))) (mp* 'sx_lpAt_eq refl `(Lsyl sx_lpAt_inj2 ,is))))
													(Lsyl (!! eal j) (Lsyl (!! eal i) (Lsyl (!! eal w) (Lsyl behind ,(downs 2 'anl)))))))))))))
						(let ((is (tr (sym `(Lsyl lwiPlaceHit (iand (iand ,(down word) ,z-nat) ,(fst 'anr)))) (down (snd 'anr)))))
							`(mpbid (Lsyl lpnVarC (iand ,(tr (sym '(La1i natv_Z)) `(Lsyl natvEq (Lsyl sx_lpAt_inj1 ,is))) ,refl))
								(Lsyl here (iand (iand ,(down 'anl) ,(down (fst 'anr))) ,(tr (fst 'anr) `(Lsyl sx_Some_eq (Lsyl sx_lpAt_inj2 ,is))))))))))))))

		(theorem F pub lpn_none ((bound m set)) #"lpn_binds sx_Nil mz /\ A. m lpn_scope m sx_Nil mz"
			`(ax_mp tru (iand
				(!! iald w (exp (ibid (La1i (La1i lnNot0)) (exp (Lsyl lwiPlaceNil (iand (Lsyl anr anl) ,z-nat))))))
				(!! iald m (!! iald w (!! iald i (!! iald j (exp
					(sylc absurd (La1i lwiNoAt) ,(tr (sym `(Lsyl lwiPlaceNil (iand ,(fst 'anr) ,z-nat))) (snd 'anr)))))))))))
		(theorem F pub lpn_word ((D class))
			#"sx_isLDatum D -> ((lps_word D = sx_lwQuote <-> lpd_datum D = lt_quote) /\ (lps_word D = sx_lwIf <-> lpd_datum D = lt_if)) /\ (((lps_word D = sx_lwLambda <-> lpd_datum D = lt_lambda) /\ (lps_word D = sx_lwLetrec <-> lpd_datum D = lt_letrec)) /\ (lps_word D = sx_lwSeq <-> lpd_datum D = lt_seq))"
			'lwkWords)
		(theorem F pub lpn_defines ((D class))
			#"sx_isLDatum D -> (lps_define__p D = sx_True <-> lpd_datum D = lt_define) /\ (lps_lambda__p D = sx_True <-> lt_isLambda (lpd_datum D))"
			'(iand lwkDefine lwkLambda))

		# a scope with a frame of parameters
		(def F local lpnFits ((L S Q T class)) wff #"lwiConsS L S /\ lwqFit L Q T")
		(define fit-only (fst (fst 'anr)))
		(define fit-places (snd (fst 'anr)))
		(define fit-kept '(Lsyl anr anr))
		(theorem F lpnFitBinds ((L S C Q T class)) #"lpnFits L S Q T /\ lpn_binds S C -> lpn_binds (sx_Cons L S) (lt_both C T)"
			`(Lsyl lpnBindsCons (iand ,(fst 'anl) (iand (Lsyl ,fit-only anl) anr))))
		(theorem F lpnFitScope ((M L S Q T class) (z set) (bound w i j set) (hq #"xSet Q")) #"lpnFits L S Q T /\ lpn_scope M S z -> lpn_scope M (sx_Cons L S) (lpr_args Q z)"
			`(!! lpnScopeCons w i j ,(fst 'anl) anr
				(Lsyl (lwqVarAt hq xSetS ,name-set sxd_natvSet) (Lmpd (iand ,(snd 'anl) anr) (Lsyl lwqPlaceSet (Lsyl ,fit-places ,(fst (fst 'anl))))))
				(Lsyl (lwxVarArgs hq sxd_natvSet sxd_natvSet) (iand
					(iand (Lsyl natvNat ,(fst 'anr))
						(Lsyl (lwqKeptAt ,name-set) (iand (Lsyl ,fit-kept ,(fst (fst (fst 'anl))))
							(mpbid (Lmpd ,(snd (fst 'anl)) (Lsyl (!! eal w) (Lsyl ,fit-only ,(fst (fst (fst 'anl)))))) ,(snd 'anl)))))
					,(snd 'anr)))))
		(define params-are #"E. q E. t E. p ((lt_params (lpd_datum D) q t /\ lpg_takes q (lpd_count (lps_count D)) p) /\ A. s (lpn_isScope s -> A. c (lpn_binds s c -> lpn_binds (sx_Cons L s) (lt_both c t)) /\ A. m A. z (lpn_scope m s z -> lpn_scope m (sx_Cons L s) (lpr_args p z))))")
		(def F local lpnParams ((D L class) (dummy q t p m s z c set)) wff params-are)
		(theorem F lpnParamsOf ((D L class) (bound q t p m s z c w1 i1 j1 set)) #"sx_isLDatum D /\ lps_names (lps_params D) sx_Nil = sx_Some L -> lpnParams D L"
			(let ((fits `(iand (iand (Lsyl lwqParamsFrame ,(fst 'anl)) anr) ,(snd 'anl))))
				(open 'lwqParams (list '(q t p) (ex '(q t p) `(iand ,(fst 'anr)
					(!! iald s (exp (iand
						(!! iald c (exp (Lsyl lpnFitBinds (iand ,(down fits) anr))))
						(!! iald m (!! iald z (exp (Lsyl (!! lpnFitScope w1 i1 j1 xSetS) (iand ,(down fits) anr))))))))))))))))
		(theorem F pub lpn_params ((D L class) (bound q t p m s z c set)) (str #"sx_isLDatum D /\ lps_names (lps_params D) sx_Nil = sx_Some L -> " params-are)
			(with-dummies (q1 t1 p1 m1 s1 z1 c1 w1 i1 j1) 'lpnParamsOf))
		(define named-is #"E. w E. r E. k ((D = sx_ldPair (sx_ldSym w) r /\ L = sx_Cons w k) /\ ((sx_isList sxt_Nat w /\ lt_free (lpn_name w)) /\ (lps_names r sx_Nil = sx_Some k /\ lps_index w k sx_Z = sx_None)))")
		(def F local lpnNamed ((D L class) (dummy w r k set)) wff named-is)
		(theorem F lpnNamesOf ((D L class) (bound w r k set)) #"sx_isLDatum D /\ lps_names D sx_Nil = sx_Some L -> D = sx_ldNil /\ L = sx_Nil \/ lpnNamed D L"
			(open 'lwnTops
				(list '() '(orld anr))
				(list '(w r k)
					(let ((word (fst (fst (snd 'anr)))))
						`(orrd ,(ex '(w r k) `(iand ,(fst 'anr)
							(iand (iand ,(fst word) (Lsyl lwkFree ,word)) ,(snd (snd 'anr))))))))))
		(theorem F pub lpn_namesInv ((D L class) (bound w r k set)) (str #"sx_isLDatum D /\ lps_names D sx_Nil = sx_Some L -> D = sx_ldNil /\ L = sx_Nil \/ " named-is) '(!! lpnNamesOf w r k))

		# -- A name that a form defines
		(define (never p q) `(sylc absurd ,p ,q))
		(define true-no `(La1i ,(head-ne 'False 'True)))
		(theorem F lpnNoPlace ((P class)) #"sx_isLPlace P /\ sx_head P = sym_lpNone -> P = sx_lpNone"
			(cases* '(Lsyl sx_isLPlaceInv anl) 'anr
				(never `(La1i ,(sx-sym-ne 'lpAt 'lpNone)) (tr (sym (tr `(Lsyl sx_headEq ,(fst 'anr)) '(La1i sx_headNode))) (down 'anr)))))
		(theorem F lpnNotIf ((P wff)) #"ws_if P sx_False sx_True = sx_True -> ~ P" `(Lsyl inot (exp ,(never true-no (tr (sym '(Lsyl ws_ifT anr)) 'anl)))))
		(theorem F lpnNewIf ((W S L class))
			#"lps_new__p W S L = sx_True -> lwnFree W /\ (sx_head (lps_place W (sx_Cons L S) sx_Z) = sym_lpNone /\ ~ lps_taken__p W = sx_True)"
			(let* ((asks (λ (p) `(Lsyl (lwnIf ,(head-ne 'False 'True)) ,p))) (free (asks 'Lid)) (place (asks (snd free))))
				`(iand ,(fst free) (iand ,(fst place) (Lsyl lpnNotIf ,(snd place))))))
		(theorem F pub lpn_new ((W S L class))
			#"(sx_isList sxt_Nat W /\ (lpn_isScope S /\ lpn_isFrame L)) /\ lps_new__p W S L = sx_True -> (lt_free (lpn_name W) /\ ~ lpn_name W e. lt_names lt_globals) /\ (lps_place W S sx_Z = sx_lpNone /\ lps_index W L sx_Z = sx_None)"
			(let ((word (fst 'anl)) (is '(Lsyl lpnNewIf anr)) (typed '(Lsyl ancom (Lsyl anr anl))))
				`(iand
					(iand (Lsyl lwkFree (iand ,word ,(fst is))) (Lsyl lwkUntaken (iand ,word ,(snd (snd is)))))
					(Lsyl ancom (mpbid (Lsyl lpnPlaceCons (iand ,word ,typed))
						(Lsyl lpnNoPlace (iand ,(mp* 'lps_placeTy word `(Lsyl lwiScopeCons ,typed) z-nat) ,(fst (snd is)))))))))

		# the frame of 1 name X
		(theorem F lpnAddBoth ((C N X class) (hn #"xSet N")) #"N e. lt_both C (lt_add mz X) <-> N e. lt_add C X"
			'(bitr4gi (lnBothAt hn) (lnAddAt hn) (oreq2i (bitr (lnAddAt hn) (ibii (eori (ax_mp lnNot0 absurd) Lid) orr)))))
		(theorem F lpnBindsC ((S C T class) (bound w set) (h #"lpn_name w e. C <-> lpn_name w e. T")) #"lpn_binds S C -> lpn_binds S T"
			'(!! iald w (exp (bitrd (imp (!! eal w)) (La1i (noteqi h))))))
		(def F local lpnOne ((W S C X class) (dummy m z set)) wff
			#"(lpn_binds S C -> lpn_binds (sx_Cons (sx_Cons W sx_Nil) S) (lt_add C X)) /\ A. m A. z (lpn_scope m S z -> lpn_scope m (sx_Cons (sx_Cons W sx_Nil) S) (lpr_args (lm_qArg X lm_qEnd) z))")
		(theorem F lpnOneC ((W S C X Y class)) #"X = Y -> (lpnOne W S C X <-> lpnOne W S C Y)" (proof (by congr)))
		(theorem F lpnOneSet ((W S C class) (x set) (bound m z w i j set)) #"(lwiWord W /\ lwiScope S) /\ x = lpn_name W -> lpnOne W S C x"
			(let* ((word (fst 'anl)) (frame `(Lsyl lwiFrameCons (iand (Lsyl sx_isList_el ,word) (La1i sx_isList_Nil))))
					(fits `(iand (iand ,frame ,(snd 'anl)) (Lsyl lwqFitOne (iand ,word anr)))))
				`(iand
					(exp (Lsyl (!! lpnBindsC w (lpnAddBoth ,name-set)) (Lsyl lpnFitBinds (iand ,(down fits) anr))))
					(!! iald m (!! iald z (exp (Lsyl (!! lpnFitScope w i j ,(tset '(2 x 0 . 0))) (iand ,(down fits) anr))))))))
		(theorem F lpnOneOf ((W S C class)) #"lwiWord W /\ lwiScope S -> lpnOne W S C (lpn_name W)"
			(with-dummies (m1 z1 w1 i1 j1) `(!! opsUse x1 (La1i ,name-set) (mpbid (Lsyl lpnOneC anr) (!! lpnOneSet m1 z1 w1 i1 j1)))))
		(theorem F lpnSucc0 () #"ms mz = u1" (proof (by lia)))
		(theorem F lpnTakesOne ((X class) (h #"xSet X")) #"lpg_takes (lm_qArg X lm_qEnd) (ll_count mz u1) (lm_qArg X lm_qEnd)"
			(let ((none (tset '(0 . 0))))
				`(ax_mp (ax_mp (iani pZeroNat lwcTakesEnd) (lwcTakesArgAt ,none h ,none ,(num-set 0) ,(num-set 0)))
					(bi1i (ax_mp (ax_mp lpnSucc0 xEq2) lwqTakesC)))))
		(theorem F pub lpn_one ((W S C class) (bound m z set))
			#"sx_isList sxt_Nat W /\ lpn_isScope S -> (lpg_takes (lm_qArg (lpn_name W) lm_qEnd) (ll_count mz u1) (lm_qArg (lpn_name W) lm_qEnd) /\ (lpn_binds S C -> lpn_binds (sx_Cons (sx_Cons W sx_Nil) S) (lt_add C (lpn_name W)))) /\ A. m A. z (lpn_scope m S z -> lpn_scope m (sx_Cons (sx_Cons W sx_Nil) S) (lpr_args (lm_qArg (lpn_name W) lm_qEnd) z))"
			`(iand (iand (La1i (lpnTakesOne ,name-set)) (Lsyl anl lpnOneOf)) (Lsyl anr lpnOneOf)))

		(def F lpn_keys ((L T class) (dummy w set)) wff #"A. w (sx_isList sxt_Nat w -> (lps_index w L sx_Z = sx_None <-> ~ lpn_name w e. lt_names T))")
		(theorem F pub lpn_groupBinds ((S L C T class))
			#"(lpn_isScope S /\ lpn_isFrame L) /\ (lpn_keys L T /\ lpn_binds S C) -> lpn_binds (sx_Cons L S) (lt_both C (lt_names T))"
			`(Lsyl lpnBindsCons (anim1 ancom)))
		(def F lpn_group ((M L R T Z class) (dummy w j n b q e k i set)) wff
			#"A. w A. j (sx_isList sxt_Nat w /\ lps_index w L sx_Z = sx_Some j -> E. n E. b E. q E. e (A. k (pr (natv j) k e. R <-> k = pr n b) /\ (A. k (pr (lpn_name w) k e. T <-> k = pr q e) /\ lpr_only M b (lpr_lambda n q e Z)))) /\ A. i A. n A. b (pr i (pr n b) e. R -> E. q E. e lpr_only M b (lpr_lambda n q e Z))")
		(theorem F pub lpn_groupScope ((M S L class) (r t z set))
			#"(lpn_isScope S /\ lpn_isFrame L) /\ ((lpn_keys L t /\ lpn_group M L r t (lpr_group r t z)) /\ lpn_scope M S z) -> lpn_scope M (sx_Cons L S) (lpr_group r t z)"
			(with-dummies (k1 k2)
				`(!! lpnScopeCons w i j (Lsyl ancom anl) (Lsyl anr anr)
					,(open `(Lmpd (iand ,(snd 'anl) anr) (Lsyl (!! eal j) (Lsyl (!! eal w) ,(fst (snd (fst (snd (fst 'anl))))))))
						(list '(n b q e) `(Lsyl (lwxVarHere ,name-set sxd_natvSet) anr)))
					(Lsyl (lwxVarGroup ,name-set sxd_natvSet sxd_natvSet) (iand
						(iand (Lsyl natvNat ,(fst 'anr)) (mpbid (Lmpd ,(snd (fst 'anl)) (Lsyl (!! eal w) ,(fst (fst (snd (fst (fst 'anl))))))) ,(snd 'anl)))
						,(snd 'anr))))))

		# -- A simple datum: what it means is an E that has the op O
		(def F local lpnMeansAt ((D S G O E class) (dummy m z c set)) wff
			#"A. c (lpn_binds S c -> lt_expr c (lpd_datum D) E) /\ A. m A. z (lpn_scope m S z -> lpg_op m z E (natv G) (lpd_op O))")
		(theorem F lpnMeansAtC ((D S G O E B class)) #"E = B -> (lpnMeansAt D S G O E <-> lpnMeansAt D S G O B)" (proof (by congr)))
		(def F local lpnMeans ((D S G O class) (dummy e set)) wff #"E. e lpnMeansAt D S G O e")
		(theorem F lpnMeansIn ((D S G O E class) (h #"xSet E")) #"lpnMeansAt D S G O E -> lpnMeans D S G O" '(!! xPut e1 h (mpbird (Lsyl lpnMeansAtC anr) anl)))
		(theorem F lpnExprC ((C D A E class)) #"D = A -> (lt_expr C D E <-> lt_expr C A E)" (proof (by congr)))
		(theorem F lpnOpIs ((O K class)) #"O = K -> lpd_op O = lpd_op K" (proof (by congr)))
		(define (as-op is p) `(mpbird (Lsyl lpqOpC (iand ,refl (iand ,refl (iand ,refl ,is)))) ,p))
		(define const-set `(xSetP ,(tset 15) (xSetP ,(tset 0) hv)))
		(theorem F lpnConst ((D S G O V class) (H wff) (bound c m z set) (hv #"xSet V") (expr #"H /\ lpn_binds S c -> lt_expr c (lpd_datum D) (lm_const V)")
				(self #"H -> lwlSelf m V") (op #"H -> lpd_op O = ll_const V"))
			#"H -> lpnMeans D S G O"
			`(Lsyl (lpnMeansIn (xSetP ,(tset 1) hv)) (iand
				(!! iald c (exp expr))
				(!! iald m (!! iald z (exp ,(down (as-op 'op `(Lsyl (lwlOpConstAt xSetS hv sxd_natvSet ,const-set) (iand self ,refl))))))))))
		(define (const-op is) (tr '(Lsyl lpnOpIs Lid) `(La1i (mEqTr lpd_opConst (ax_mp (ax_mp ,is xEq2) xEq2)))))
		(theorem F lpnOpDatum ((O X class)) #"O = sx_loConst (sx_lvDatum X) -> lpd_op O = ll_const (lpd_datum X)" (const-op 'lpd_constDatum))
		(theorem F lpnOpPrim ((O J class)) #"O = sx_loConst (sx_lvPrim J) -> lpd_op O = ll_const (lm_prim (natv J))" (const-op 'lpd_constPrim))
		(theorem F lpnQuoted ((D S G O A X class) (bound c m z set)) #"lwsQuoted D O A X -> lpnMeans D S G O"
			`(!! lpnConst c m z sxd_trSet
				(mpbird (Lsyl lpnExprC ,(snd (snd 'anl))) (Lsyl (lwlQuoteAt xSetS sxd_trSet sxd_trSet) ,(fst (snd 'anl))))
				(Lsyl lwlData ,(fst 'anl))
				(Lsyl lpnOpDatum ,(snd 'anl))))

		# what a scope says of a word that is a class
		(define (is-set p) `(Lsyl sx_indSet ,p))
		(def F local lpnBindsAt ((S T W class)) wff #"lwiWord W -> (lps_place W S sx_Z = sx_lpNone <-> ~ lpn_name W e. T)")
		(theorem F lpnBindsAtC ((S T W V class)) #"W = V -> (lpnBindsAt S T W <-> lpnBindsAt S T V)" (proof (by congr)))
		(theorem F lpnBindsSet ((S T class) (w set)) #"lpn_binds S T -> lpnBindsAt S T w" (use-all '(w1) '(w) 'lpnBindsAtC))
		(theorem F lpnBindsOf ((S T W class)) #"lpn_binds S T /\ lwiWord W -> (lps_place W S sx_Z = sx_lpNone <-> ~ lpn_name W e. T)"
			`(Lmpd anr (!! opsUse w1 ,(is-set 'anr) (mpbid (Lsyl lpnBindsAtC anr) (Lsyl lpnBindsSet ,(fst 'anl))))))
		(theorem F lpnBound ((S T W I J class)) #"(lpn_binds S T /\ lwiWord W) /\ lps_place W S sx_Z = sx_lpAt I J -> lpn_name W e. T"
			(cases* '(La1i em) 'anr `(sylc absurd (La1i lwiNoAt) ,(tr (sym `(mpbird (Lsyl lpnBindsOf ,(fst 'anl)) anr)) (down 'anr)))))
		(def F local lpnScopeAt ((M S Z W I J class)) wff #"lwiWord W /\ lps_place W S sx_Z = sx_lpAt I J -> lpg_var M Z (lpn_name W) (natv I) (natv J)")
		(theorem F lpnScopeAtC ((M S Z W I J V K L class)) #"W = V /\ (I = K /\ J = L) -> (lpnScopeAt M S Z W I J <-> lpnScopeAt M S Z V K L)" (proof (by congr)))
		(theorem F lpnScopeSet ((M S Z class) (w i j set)) #"lpn_scope M S Z -> lpnScopeAt M S Z w i j" (use-all '(w1 i1 j1) '(w i j) 'lpnScopeAtC))
		(theorem F lpnScopeOf ((M S Z W I J class))
			#"(lpn_scope M S Z /\ lwiWord W) /\ (lps_place W S sx_Z = sx_lpAt I J /\ (sx_isNat I /\ sx_isNat J)) -> lpg_var M Z (lpn_name W) (natv I) (natv J)"
			`(Lmpd (iand ,(snd 'anl) ,(fst 'anr))
				(!! opsUse w1 ,(is-set (snd 'anl)) (!! opsUse i1 ,(down (is-set (fst (snd 'anr)))) (!! opsUse j1 ,(downs 2 (is-set (snd (snd 'anr))))
					(mpbid (Lsyl lpnScopeAtC (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))) (Lsyl lpnScopeSet ,(fst (fst (up 3))))))))))

		(def F local lpnWordOf ((D W class)) wff #"lpd_datum D = lpn_name W /\ (lwiWord W /\ lwnFree W)")
		(theorem F lpnPlaced ((D S G O W I J class) (bound c m z set)) #"lpnWordOf D W /\ lwsPlaced (lps_place W S sx_Z) G O I J -> lpnMeans D S G O"
			(let ((word (fst (snd (fst 'anl)))))
				`(Lsyl (lpnMeansIn (xSetP ,(tset 0) ,name-set)) (iand
					(!! iald c (exp (mpbird (Lsyl lpnExprC ,(fst (fst 'anl))) (Lsyl (lwlNameAt xSetS ,name-set) (iand
						(Lsyl lwkFree ,(snd (fst 'anl)))
						(Lsyl lpnBound (iand (iand anr ,word) ,(fst (fst (snd 'anl))))))))))
					(!! iald m (!! iald z (exp
						,(as-op (tr `(Lsyl lpnOpIs ,(snd (snd 'anl))) '(La1i lpd_opVar))
							`(Lsyl (lwlOpVarAt xSetS ,name-set sxd_natvSet sxd_natvSet sxd_natvSet (xSetP ,(tset 15) (xSetP ,(tset 1) (xSetP sxd_natvSet (xSetP sxd_natvSet sxd_natvSet)))))
								(iand (Lsyl lpnScopeOf (iand (iand anr ,word) ,(fst (snd 'anl)))) ,refl))))))))))
		(theorem F lpnPrim ((D S G O W J class) (bound c m z set)) #"lpnWordOf D W /\ lwsPrim (lps_place W S sx_Z) (lps_global W) O J -> lpnMeans D S G O"
			(let ((prim-set `(xSetP ,(tset 6) sxd_natvSet)) (word (fst (snd (fst 'anl)))) (number (fst (snd (snd 'anl)))))
				`(!! lpnConst c m z ,prim-set
					(mpbird (Lsyl lpnExprC ,(fst (fst 'anl))) (Lsyl (lwlKnownAt xSetS ,name-set ,prim-set) (iand
						(iand (Lsyl lwkFree ,(snd (fst 'anl))) (mpbid (Lsyl lpnBindsOf (iand anr ,word)) ,(fst (snd 'anl))))
						(Lsyl lwkPrimitive (iand ,word ,(fst number))))))
					(Lsyl (lwlPlainAt ,prim-set) (Lsyl (lwlPrim sxd_natvSet) (Lsyl natvNat ,(snd (fst (snd 'anr))))))
					(Lsyl lpnOpPrim ,(snd (snd 'anr))))))
		(theorem F lpnSimple ((D S G O class) (bound c m z set)) #"lwsGiven D S G O -> lpnMeans D S G O"
			(cases* '(Lsyl lwsKinds (Lsyl anr anr))
				'(Lsyl (!! lpnQuoted c m z) lwsPairQuoted)
				(cases* '(Lsyl anr lwsSymNamed)
					'(Lsyl (!! lpnPlaced c m z) (anim1 (Lsyl anl lwsSymNamed)))
					'(Lsyl (!! lpnPrim c m z) (anim1 (Lsyl anl lwsSymNamed))))))
		(theorem F pub lpn_simple ((D S G O class) (bound e m z c set))
			#"((sx_isLDatum D /\ lpn_isScope S) /\ sx_isNat G) /\ (lps_simple__p D = sx_True /\ lps_simple D S G = sx_Some O) -> E. e (A. c (lpn_binds S c -> lt_expr c (lpd_datum D) e) /\ A. m A. z (lpn_scope m S z -> lpg_op m z e (natv G) (lpd_op O)))"
			(with-dummies (c1 m1 z1) 'lpnSimple))))
