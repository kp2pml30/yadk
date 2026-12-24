# What the pushing knows of names
(define-library (frontend lisp push words)
	(import (owl toplevel)
		(core file)
		(core mm1)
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
		(def F lpn_isScope ((S class)) wff #"sx_isList (sxt_List (sxt_Option (sxt_List sxt_Nat))) S")
		(def F lpn_name ((W class)) class #"lp_sym (lpd_chars W)")
		(def F lpn_binds ((S T class) (dummy w set)) wff #"A. w (sx_isList sxt_Nat w -> (lps_place w S sx_Z = sx_lpNone <-> ~ lpn_name w e. T))")
		(def F lpn_scope ((M S Z class) (dummy w i j set)) wff
			#"A. w A. i A. j (sx_isList sxt_Nat w /\ lps_place w S sx_Z = sx_lpAt i j -> lpg_var M Z (lpn_name w) (natv i) (natv j))")
		(def F lpn_sys ((M S Z class)) wff #"~ S = sx_Nil /\ lpg_var M Z mz (natv (nat_pred (list_len S))) mz")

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
		# a frame of 1 value without a name
		(def F local lpnFrame1 () class #"sx_Cons sx_None sx_Nil")
		(theorem F lpnFrame1C () #"lwiCons sx_None sx_Nil" '(iani (ax_mp sx_isOption_None sx_isOption_el) sx_isList_Nil))
		(theorem F lpnFrame1Is () #"lwiFrame lpnFrame1" '(ax_mp lpnFrame1C lwiFrameCons))
		(theorem F lpnIndex1 ((W class)) #"lwiWord W -> lps_index W lpnFrame1 sx_Z = sx_None"
			(tr `(Lsyl lwiIndexMiss (iand (iand (iand Lid (La1i lpnFrame1C)) ,z-nat) (La1i lwiNoSome)))
				`(Lsyl lwiIndexNil (iand Lid (Lsyl nat_incTy ,z-nat)))))
		(theorem F lpnOnly1 ((bound w set)) #"lpnOnly lpnFrame1 mz" '(!! ax_gen w (ibid (La1i (La1i lnNot0)) (exp (Lsyl lpnIndex1 anl)))))
		(theorem F lpnBindsC ((S C T class) (bound w set) (h #"lpn_name w e. C <-> lpn_name w e. T")) #"lpn_binds S C -> lpn_binds S T"
			'(!! iald w (exp (bitrd (imp (!! eal w)) (La1i (noteqi h))))))
		(theorem F lpnSymbol ((W class)) #"lt_isSymbol (lpn_name W)" `(ax_mp tru (!! xPut l1 sxd_spSet (sylc xPairEq ,refl ,(sym 'anr)))))
		(theorem F lpnNoSymbol ((W class) (x set)) #"~ lt_isSymbol x -> ~ lpn_name W = x" '(con3 (mpbid lnSymbolC (La1i lpnSymbol))))
		(define q-1 '(2 x 0 . 0))
		(theorem F lpnScope1 ((M S class) (x z set) (bound w i j set))
			#"(lpn_isScope S /\ ~ lt_isSymbol x) /\ lpn_scope M S z -> lpn_scope M (sx_Cons lpnFrame1 S) (lpr_args (lm_qArg x lm_qEnd) z)"
			`(!! lpnScopeCons w i j (iand (La1i lpnFrame1Is) ,(fst 'anl)) anr
				(sylc absurd (La1i lwiNoSome) ,(tr (sym `(Lsyl lpnIndex1 ,(snd 'anl))) 'anr))
				(Lsyl (lwxVarArgs ,(tset q-1) sxd_natvSet sxd_natvSet) (iand
					(iand (Lsyl natvNat ,(fst 'anr)) (Lsyl (lwxKeeps1 ,name-set) (Lsyl lpnNoSymbol ,(snd (fst (fst (fst 'anl)))))))
					,(snd 'anr)))))

		# -- The value of `main`
		(define frames-sized '(ax_mp (ax_mp (ax_mp sxt_NatSized sxt_ListSized) sxt_OptionSized) sxt_ListSized))
		(theorem F lpnLenNat ((S class)) #"lwiScope S -> sx_isNat (list_len S)" (mp* 'list_lenTy 'Lid `(La1i ,frames-sized)))
		(theorem F lpnNoNil ((L S class)) #"~ sx_Cons L S = sx_Nil" (head-ne 'Cons 'Nil))
		(theorem F lpnLenCons ((L S class)) #"lwiConsS L S -> list_len (sx_Cons L S) = nat_inc (list_len S)"
			(mp* 'lwiLenCons '(Lsyl sx_indSet anl) '(Lsyl sx_indSet anr) `(Lsyl (ax_mp ,frames-sized sx_isListSized) lwiScopeCons)))
		(theorem F lpnLastC ((S T class)) #"S = T -> ms (natv (nat_pred (list_len S))) = ms (natv (nat_pred (list_len T)))" (proof (by congr)))
		(theorem F lpnLenC ((S T class)) #"S = T -> natv (list_len S) = natv (list_len T)" (proof (by congr)))
		(theorem F lpnPredC ((N K class)) #"N = K -> natv (nat_pred N) = natv (nat_pred K)" (proof (by congr)))
		(theorem F lpnPredLen ((L S class)) #"lwiConsS L S -> natv (nat_pred (list_len (sx_Cons L S))) = natv (list_len S)"
			(tr '(Lsyl lpnPredC lpnLenCons) '(Lsyl lwiIncPred (Lsyl lpnLenNat anr))))
		(theorem F lpnLast ((S class)) #"lwiScope S /\ ~ S = sx_Nil -> ms (natv (nat_pred (list_len S))) = natv (list_len S)"
			(cases* '(Lsyl lwiListCases anl) `(sylc absurd ,(snd 'anl) anr)
				(let ((typed `(iand (Lsyl sx_isList_elE ,(fst (snd 'anr))) ,(snd (snd 'anr)))))
					(tr `(Lsyl lpnLastC ,(fst 'anr))
						(tr `(Lsyl Tsuceq (Lsyl lpnPredLen ,typed))
							(tr (sym `(Lsyl sxa_incV (Lsyl lpnLenNat (Lsyl anr ,typed))))
								(sym (tr `(Lsyl lpnLenC ,(fst 'anr)) `(Lsyl natvEq (Lsyl lpnLenCons ,typed))))))))))
		(theorem F lpnSysCons ((M L S Y class)) #"((lwiConsS L S /\ ~ S = sx_Nil) /\ lpg_var M Y mz (ms (natv (nat_pred (list_len S)))) mz) -> lpn_sys M (sx_Cons L S) Y"
			`(iand (La1i lpnNoNil)
				(mpbid (Lsyl lpnVarC (iand ,(tr `(Lsyl lpnLast (iand ,(snd (fst 'anl)) ,(snd 'anl))) (sym `(Lsyl lpnPredLen ,(fst 'anl)))) ,refl)) anr)))
		(theorem F lpnSys1 ((M S class) (x z set)) #"(lpn_isScope S /\ ~ x = mz) /\ lpn_sys M S z -> lpn_sys M (sx_Cons lpnFrame1 S) (lpr_args (lm_qArg x lm_qEnd) z)"
			`(Lsyl lpnSysCons (iand (iand (iand (La1i lpnFrame1Is) ,(fst 'anl)) ,(fst 'anr))
				(Lsyl (lwxVarArgs ,(tset q-1) sxd_natvSet ,(tset 0)) (iand
					(iand (Lsyl natvNat (Lsyl nat_predTy (Lsyl lpnLenNat ,(fst 'anl))))
						(Lsyl (lwxKeeps1 ,(tset 0)) (mtbid (La1i (ibii Teqcom Teqcom)) ,(snd 'anl))))
					,(snd 'anr))))))

		(theorem F pub lpn_unnamed ((S T class) (bound x m z set))
			#"(lpn_isScope S /\ ~ lt_isSymbol x) /\ lpn_binds S T -> lpn_binds (sx_Cons (sx_Cons sx_None sx_Nil) S) T /\ A. m A. z ((lpn_scope m S z -> lpn_scope m (sx_Cons (sx_Cons sx_None sx_Nil) S) (lpr_args (lm_qArg x lm_qEnd) z)) /\ (~ x = mz /\ lpn_sys m S z -> lpn_sys m (sx_Cons (sx_Cons sx_None sx_Nil) S) (lpr_args (lm_qArg x lm_qEnd) z)))"
			`(iand
				(Lsyl (!! lpnBindsC w1 (bitr (lnBothAt ,name-set) (ibii (eori Lid (sylc absurd (La1i lnNot0) Lid)) orl)))
					(Lsyl lpnBindsCons (iand (iand (La1i lpnFrame1Is) ,(fst 'anl)) (iand (La1i (!! lpnOnly1 w1)) anr))))
				(!! iald m (!! iald z (iand
					(exp (Lsyl (!! lpnScope1 w1 i1 j1) (anim1 anl)))
					(exp (Lsyl lpnSys1 (iand (iand ,(fst (fst 'anl)) ,(fst 'anr)) ,(snd 'anr)))))))))
		(theorem F pub lpn_sysFirst ((M class)) #"lpn_sys M (sx_Cons (sx_Cons sx_None sx_Nil) sx_Nil) (lpr_args (lm_qArg mz lm_qEnd) mz)"
			`(ax_mp tru (iand (La1i lpnNoNil)
				(mpbird (Lsyl lpnVarC (iand (La1i (mEqTr (ax_mp (iani lpnFrame1Is sx_isList_Nil) lpnPredLen) lwqLenZero)) ,refl))
					(La1i (ax_mp (ax_mp lwxKeepsEnd (lwqStartsAt ,(tset '(0 . 0)) ,(tset 0))) (lwqVarAt ,(tset '(2 0 0 . 0)) ,(tset 0) ,(tset 0) ,(tset 0))))))))
		(theorem F pub lpn_word ((D class))
			#"sx_isLDatum D -> (lps_word D = sx_lwNone <-> ~ lt_keyword (lpd_datum D)) /\ (((lps_word D = sx_lwQuote <-> lpd_datum D = lr_quote) /\ (lps_word D = sx_lwIf <-> lpd_datum D = lt_if)) /\ (((lps_word D = sx_lwLambda <-> lpd_datum D = lt_lambda) /\ (lps_word D = sx_lwLetrec <-> lpd_datum D = lt_letrec)) /\ ((lps_word D = sx_lwDefine <-> lpd_datum D = lt_define) /\ (lps_word D = sx_lwRecord <-> lpd_datum D = lt_recordType))))"
			'lwkWords)

		# a scope with a frame of parameters
		(def F local lpnFits ((D L S Q T class)) wff #"lwiConsS L S /\ lwqFit D L Q T")
		(define fit-only (fst (fst (snd 'anr))))
		(define fit-places (snd (fst (snd 'anr))))
		(define fit-kept (snd (snd 'anr)))
		(theorem F lpnFitBinds ((D L S C class) (q t set)) #"lpnFits D L S q t /\ lpn_binds S C -> lpn_binds (sx_Cons L S) (lt_both C t)"
			`(Lsyl lpnBindsCons (iand ,(fst 'anl) (iand (Lsyl ,fit-only anl) anr))))
		(theorem F lpnFitScope ((M D L S class) (q t z set) (bound w i j set)) #"lpnFits D L S q t /\ lpn_scope M S z -> lpn_scope M (sx_Cons L S) (lpr_args q z)"
			`(!! lpnScopeCons w i j ,(fst 'anl) anr
				(Lsyl (lwqVarAt xSetS xSetS ,name-set sxd_natvSet) (Lmpd (iand ,(snd 'anl) anr) (Lsyl lwqPlaceSet (Lsyl ,fit-places ,(fst (fst 'anl))))))
				(Lsyl (lwxVarArgs xSetS sxd_natvSet sxd_natvSet) (iand
					(iand (Lsyl natvNat ,(fst 'anr))
						(Lsyl (lwqKeptAt ,name-set) (iand (Lsyl ,(fst fit-kept) ,(fst (fst (fst 'anl))))
							(mpbid (Lmpd ,(snd (fst 'anl)) (Lsyl (!! eal w) (Lsyl ,fit-only ,(fst (fst (fst 'anl)))))) ,(snd 'anl)))))
					,(snd 'anr)))))
		(theorem F lpnFitSys ((M D L S class) (q t z set)) #"lpnFits D L S q t /\ lpn_sys M S z -> lpn_sys M (sx_Cons L S) (lpr_args q z)"
			`(Lsyl lpnSysCons (iand (iand ,(fst 'anl) ,(fst 'anr))
				(Lsyl (lwxVarArgs xSetS sxd_natvSet ,(tset 0)) (iand
					(iand (Lsyl natvNat (Lsyl nat_predTy (Lsyl lpnLenNat ,(snd (fst 'anl)))))
						(Lsyl (lwqKeptAt ,(tset 0)) (Lsyl ,fit-kept anl)))
					,(snd 'anr))))))
		(define params-are #"E. q E. t ((lt_params (lpd_datum D) q t /\ lpg_arity q (natv (list_len L))) /\ A. s (lpn_isScope s -> A. c (lpn_binds s c -> lpn_binds (sx_Cons L s) (lt_both c t)) /\ A. m A. z ((lpn_scope m s z -> lpn_scope m (sx_Cons L s) (lpr_args q z)) /\ (lpn_sys m s z -> lpn_sys m (sx_Cons L s) (lpr_args q z)))))")
		(def F local lpnParams ((D L class) (dummy q t m s z c set)) wff params-are)
		(theorem F lpnParamsOf ((D L class) (bound q t m s z c w1 i1 j1 set)) #"sx_isLDatum D /\ lps_names D sx_Nil = sx_Some L -> lpnParams D L"
			(let ((fits `(iand (iand (Lsyl lwnFrame (iand (iand ,(fst (fst 'anl)) (La1i sx_isList_Nil)) ,(snd (fst 'anl)))) anr) ,(snd 'anl))))
				(open 'lwqParams (list '(q t) (ex '(q t) `(iand ,(fst 'anr)
					(!! iald s (exp (iand
						(!! iald c (exp (Lsyl lpnFitBinds (iand ,(down fits) anr))))
						(!! iald m (!! iald z (iand
							(exp (Lsyl (!! lpnFitScope w1 i1 j1) (iand ,(down fits) anr)))
							(exp (Lsyl lpnFitSys (iand ,(down fits) anr)))))))))))))))
		(theorem F pub lpn_params ((D L class) (bound q t m s z c set)) (str #"sx_isLDatum D /\ lps_names D sx_Nil = sx_Some L -> " params-are)
			(with-dummies (q1 t1 m1 s1 z1 c1 w1 i1 j1) 'lpnParamsOf))
		(define named-is #"E. w E. r E. k ((D = sx_ldPair (sx_ldSym w) r /\ L = sx_Cons (sx_Some w) k) /\ ((sx_isList sxt_Nat w /\ lt_free (lpn_name w)) /\ (lps_names r sx_Nil = sx_Some k /\ lps_index w k sx_Z = sx_None)))")
		(def F local lpnNamed ((D L class) (dummy w r k set)) wff named-is)
		(theorem F lpnFree ((W class)) #"lwiWord W /\ lwnFree W -> lt_free (lpn_name W)" '(iand (La1i lpnSymbol) lwkFree))
		(theorem F lpnNamesOf ((D L class) (bound w r k set)) #"sx_isLDatum D /\ lps_names D sx_Nil = sx_Some L -> D = sx_ldNil /\ L = sx_Nil \/ lpnNamed D L"
			(open 'lwnTops
				(list '() '(orld anr))
				(list '(w r k)
					(let ((word (fst (fst (snd 'anr)))))
						`(orrd ,(ex '(w r k) `(iand ,(fst 'anr)
							(iand (iand ,(fst word) (Lsyl lpnFree ,word)) ,(snd (snd 'anr))))))))))
		(theorem F pub lpn_namesInv ((D L class) (bound w r k set)) (str #"sx_isLDatum D /\ lps_names D sx_Nil = sx_Some L -> D = sx_ldNil /\ L = sx_Nil \/ " named-is) '(!! lpnNamesOf w r k))
		(def F lpn_keys ((L T class) (dummy w set)) wff #"A. w (sx_isList sxt_Nat w -> (lps_index w L sx_Z = sx_None <-> ~ lpn_name w e. lt_names T))")
		(theorem F pub lpn_groupBinds ((S L C T class))
			#"(lpn_isScope S /\ sx_isList (sxt_Option (sxt_List sxt_Nat)) L) /\ (lpn_keys L T /\ lpn_binds S C) -> lpn_binds (sx_Cons L S) (lt_both C (lt_names T))"
			`(Lsyl lpnBindsCons (anim1 ancom)))
		(def F lpn_group ((M L R T Z class) (dummy w j n b q e k i set)) wff
			#"A. w A. j (sx_isList sxt_Nat w /\ lps_index w L sx_Z = sx_Some j -> E. n E. b E. q E. e (A. k (pr (natv j) k e. R <-> k = pr n b) /\ (A. k (pr (lpn_name w) k e. T <-> k = pr q e) /\ lpr_only M b (lpr_lambda n q e Z)))) /\ A. i A. n A. b (pr i (pr n b) e. R -> E. q E. e lpr_only M b (lpr_lambda n q e Z))")
		(theorem F pub lpn_groupScope ((M S L class) (r t z set))
			#"(lpn_isScope S /\ sx_isList (sxt_Option (sxt_List sxt_Nat)) L) /\ ((lpn_keys L t /\ lpn_group M L r t (lpr_group r t z)) /\ lpn_scope M S z) -> lpn_scope M (sx_Cons L S) (lpr_group r t z)"
			(with-dummies (k1 k2)
				`(!! lpnScopeCons w i j (Lsyl ancom anl) (Lsyl anr anr)
					,(open `(Lmpd (iand ,(snd 'anl) anr) (Lsyl (!! eal j) (Lsyl (!! eal w) ,(fst (snd (fst (snd (fst 'anl))))))))
						(list '(n b q e) `(Lsyl (lwxVarHere ,name-set sxd_natvSet) anr)))
					(Lsyl (lwxVarGroup ,name-set sxd_natvSet sxd_natvSet) (iand
						(iand (Lsyl natvNat ,(fst 'anr)) (mpbid (Lmpd ,(snd (fst 'anl)) (Lsyl (!! eal w) ,(fst (fst (snd (fst (fst 'anl))))))) ,(snd 'anl)))
						,(snd 'anr))))))

		# -- A simple datum: what it means is an E that is no lambda and has the op O
		(def F local lpnMeansAt ((D S G O E class) (dummy m z c set)) wff
			#"(~ lt_isLam E /\ A. c (lpn_binds S c -> lt_expr c (lpd_datum D) E)) /\ A. m A. z (lpn_scope m S z -> lpg_op m z E (natv G) (lpd_op O))")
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
				(iand (La1i (lwlConstNoLam hv)) (!! iald c (exp expr)))
				(!! iald m (!! iald z (exp ,(down (as-op 'op `(Lsyl (lwlOpConstAt xSetS hv sxd_natvSet ,const-set) (iand self ,refl))))))))))
		(define (const-op is) (tr '(Lsyl lpnOpIs Lid) `(La1i (mEqTr lpd_opConst (ax_mp (ax_mp ,is xEq2) xEq2)))))
		(theorem F lpnOpDatum ((O X class)) #"O = sx_loConst (sx_lvDatum X) -> lpd_op O = ll_const (lpd_datum X)" (const-op 'lpd_constDatum))
		(theorem F lpnOpPrim ((O J class)) #"O = sx_loConst (sx_lvPrim J) -> lpd_op O = ll_const (lm_prim (natv J))" (const-op 'lpd_constPrim))
		(theorem F lpnQuoted ((D S G O A X class) (bound c m z set)) #"lwsQuoted D O A X -> lpnMeans D S G O"
			`(!! lpnConst c m z sxd_trSet
				(mpbird (Lsyl lpnExprC ,(snd (snd 'anl))) (Lsyl (lwlQuoteAt xSetS sxd_trSet sxd_trSet) ,(fst (snd 'anl))))
				(Lsyl lwlData ,(fst 'anl))
				(Lsyl lpnOpDatum ,(snd 'anl))))
		(theorem F lpnOther ((D S G O class) (bound c m z set))
			#"(sx_isLDatum D /\ O = sx_loConst (sx_lvDatum D)) /\ (~ sx_head D = sym_ldPair /\ ~ sx_head D = sym_ldSym) -> lpnMeans D S G O"
			(let ((sorts `(Lsyl lwkSorts ,(fst (fst 'anl)))))
				`(!! lpnConst c m z sxd_trSet
					(Lsyl (lwlConstAt xSetS sxd_trSet) (sylc obq_norI (Lmpd ,(snd (snd 'anl)) ,(fst sorts)) (Lmpd ,(fst (snd 'anl)) ,(snd sorts))))
					(Lsyl lwlData ,(fst 'anl))
					(Lsyl lpnOpDatum ,(snd 'anl)))))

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
					(iand (La1i (lwlNameNoLam ,name-set))
						(!! iald c (exp (mpbird (Lsyl lpnExprC ,(fst (fst 'anl))) (Lsyl (lwlNameAt xSetS ,name-set) (iand
							(Lsyl lpnFree ,(snd (fst 'anl)))
							(Lsyl lpnBound (iand (iand anr ,word) ,(fst (fst (snd 'anl)))))))))))
					(!! iald m (!! iald z (exp
						,(as-op (tr `(Lsyl lpnOpIs ,(snd (snd 'anl))) '(La1i lpd_opVar))
							`(Lsyl (lwlOpVarAt xSetS ,name-set sxd_natvSet sxd_natvSet sxd_natvSet (xSetP ,(tset 15) (xSetP ,(tset 1) (xSetP sxd_natvSet (xSetP sxd_natvSet sxd_natvSet)))))
								(iand (Lsyl lpnScopeOf (iand (iand anr ,word) ,(fst (snd 'anl)))) ,refl))))))))))
		(theorem F lpnPrim ((D S G O W J class) (bound c m z set)) #"lpnWordOf D W /\ lwsPrim (lps_place W S sx_Z) (lps_index W lps_globals sx_Z) O J -> lpnMeans D S G O"
			(let ((prim-set `(xSetP ,(tset 6) sxd_natvSet)) (word (fst (snd (fst 'anl)))) (number (fst (snd (snd 'anl)))))
				`(!! lpnConst c m z ,prim-set
					(mpbird (Lsyl lpnExprC ,(fst (fst 'anl))) (Lsyl (lwlKnownAt xSetS ,name-set ,prim-set) (iand
						(iand (Lsyl lpnFree ,(snd (fst 'anl))) (mpbid (Lsyl lpnBindsOf (iand anr ,word)) ,(fst (snd 'anl))))
						(Lsyl lwkPrimitive (iand ,word ,(fst number))))))
					(Lsyl (lwlPlainAt ,prim-set) (Lsyl (lwlPrim sxd_natvSet) (Lsyl natvNat ,(snd (fst (snd 'anr))))))
					(Lsyl lpnOpPrim ,(snd (snd 'anr))))))
		(theorem F lpnSimple ((D S G O class) (bound c m z set)) #"lwsGiven D S G O -> lpnMeans D S G O"
			(cases* '(La1i em)
				'(Lsyl (!! lpnQuoted c m z) lwsPairQuoted)
				(cases* '(La1i em)
					(let ((named `(Lsyl lwsSymNamed (iand ,(up 2) anr))))
						(cases* (snd named)
							`(Lsyl (!! lpnPlaced c m z) (iand ,(down (fst named)) anr))
							`(Lsyl (!! lpnPrim c m z) (iand ,(down (fst named)) anr))))
					(let ((no `(iand ,(down 'anr) anr)))
						`(Lsyl (!! lpnOther c m z) (iand (iand ,(fst (fst (fst (up 2)))) (Lsyl lwsOther (iand ,(snd (snd (up 2))) ,no))) ,no))))))
		(theorem F pub lpn_simple ((D S G O class) (bound e m z c set))
			#"((sx_isLDatum D /\ lpn_isScope S) /\ sx_isNat G) /\ (lps_simple__p D = sx_True /\ lps_simple D S G = sx_Some O) -> E. e ((~ lt_isLam e /\ A. c (lpn_binds S c -> lt_expr c (lpd_datum D) e)) /\ A. m A. z (lpn_scope m S z -> lpg_op m z e (natv G) (lpd_op O)))"
			(with-dummies (c1 m1 z1) 'lpnSimple))))
