# The end of the forms of a program: its value is that of `main`, also behind a group of lambdas that is still open
(define-library (frontend lisp push exits)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx-compiler decode bridge) sxb-lit sxb-isnat sxb-natv)
		(frontend sx text terms)
		(only (frontend sx source tac) tset meet clashed)
		(prefix (only (frontend lisp source ground) F) frontend/lisp/source/ground:)
		(only (frontend lisp push over) over-classes)
		(only (frontend lisp push opens) field mp* typed)
		(prefix (only (frontend lisp push cases) F) frontend/lisp/push/cases:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/exits"))
		(import-unit F frontend/lisp/push/cases:F)
		(import-unit F frontend/lisp/source/ground:F)
		(define (is-set p) `(Lsyl sx_indSet ,p))
		(define (lit n) (str "(" (sxb-lit n) ")"))
		(define codes '(109 97 105 110))
		(define main '(10 2 (8 . 109) 2 (8 . 97) 2 (8 . 105) 2 (8 . 110) 0 . 0))
		(define main-var `(0 . ,main))

		# -- The name `main`
		(def F local lceMain () class (foldr (λ (c r) (str "sx_Cons " (lit c) " (" r ")")) "sx_Nil" codes))
		(def F local lceDatum () class "sx_ldSym lceMain")
		(theorem F lceMainTy () #"lwiWord lceMain" (foldr (λ (c r) `(ax_mp (iani ,(sxb-isnat c) ,r) lwkWordCons)) 'sx_isList_Nil codes))
		(theorem F lceMainIs () #"lpn_name lceMain = lt_main"
			`(ax_mp
				,(cdr (foldr
						(λ (c r)
							(let ((ty `(iani ,(sxb-isnat c) ,(car r))))
								(cons `(ax_mp ,ty lwkWordCons) `(ax_mp (iani ,ty (iani (ax_mp tru ,(sxb-natv c)) ,(cdr r))) lwkCharsCons))))
						'(sx_isList_Nil . lpd_charsNil) codes))
				lwkNameC))
		(define main-ty '(La1i lceMainTy))
		(define datum-ty '(La1i (ax_mp lceMainTy sx_isLDatum_ldSym)))

		# -- It is no primitive, so its op reads its place
		(theorem F lceNoName () #"~ lt_main e. lt_names lt_globals" (proof (by ground)))
		(theorem F lceNamed ((J class)) #"lps_global lceMain = sx_Some J -> lt_main e. lt_names lt_globals"
			`(sylc xElL (La1i lceMainIs)
				(Lsyl (bi2i (!! lnNamesAt v1 lwkNameSet))
					(!! xPut v1 (xSetP ,(num-set 6) sxd_natvSet)
						(sylc xElL (sylc xPairEq ,refl ,(sym 'anr)) ,(down `(Lsyl lwkPrimitive (iand ,main-ty Lid))))))))
		(theorem F lceNoGlobal ((J class)) #"~ lps_global lceMain = sx_Some J" '(mt lceNamed lceNoName))
		(def F local lcePlaced ((S G O I J class)) wff "lwsPlaced (lps_place lceMain S sx_Z) G O I J")
		(def F local lcePlacedIn ((S G O class)) wff "lcePlaced S G O (sx_arg1 (lps_place lceMain S sx_Z)) (sx_arg2 (lps_place lceMain S sx_Z))")
		(theorem F lceNamedC ((D S G O W V class)) #"W = V -> (lwsNamed D S G O W <-> lwsNamed D S G O V)" (proof (by congr)))
		(theorem F lcePlacedOf ((S G O class)) #"lwsGiven lceDatum S G O -> lcePlacedIn S G O"
			(cases* '(Lsyl anr (mpbid (La1i (ax_mp sx_arg1Node lceNamedC)) (Lsyl lwsSymNamed (iand Lid (La1i sx_headNode)))))
				'anr
				`(sylc absurd (La1i lceNoGlobal) ,(fst (fst (snd 'anr))))))
		(theorem F lceTops ((S G O I J class)) #"lcePlaced S G O I J -> lcoTops sx_ldNil S (lm_var lt_main)"
			`(!! iald c1 (exp (Lsyl (lctMainAt xSetS sxd_trSet)
				(iand (sylc xElL (La1i lceMainIs) (Lsyl lpnBound (iand (iand anr ,main-ty) ,(fst (fst 'anl))))) (La1i lpd_datumNil))))))
		(theorem F lceAll ((S G O I J class)) #"lcePlaced S G O I J -> lpaAll S G O (lm_var lt_main)"
			`(!! iald m1 (!! iald z1 (exp (Lsyl (lwlOpVarAt xSetS ,(tset main) sxd_natvSet sxd_natvSet sxd_natvSet lpnOpSet)
				(iand
					(mpbid (Lsyl lwlVarC (iand ,refl (iand (La1i lceMainIs) (iand ,refl ,refl)))) (Lsyl lpnScopeOf (iand (iand anr ,main-ty) ,(fst 'anl))))
					,(tr `(Lsyl lpnOpIs ,(snd 'anl)) '(La1i lpd_opVar))))))))

		# -- The code, for each environment G and the names from F on
		(def F local lceEnd ((S G K F class)) class #"lps_let F (lps_simple lceDatum S G) (sx_lCode (sx_ltReturn K F) sx_Nil)")
		(define (of x) (field x 'anl))
		(theorem F lceEndForms ((S G K F N T B class)) #"lpcTyped sx_ldNil S G K F N /\ lceEnd S G K F = sx_lCode T B -> lpc_forms sx_ldNil S G K F N T B"
			(let* ((code `(Lsyl lpaOpCodeOf (iand ,(typed datum-ty (of 'scope) (of 'g) (of 'k) (of 'f) (of 'n)) anr)))
					(placed `(Lsyl lcePlacedOf
							(iand (iand (iand ,datum-ty ,(of 'scope)) ,(of 'g)) (iand (La1i (ax_mp (ax_mp sx_headNode lwsNotPair) lpaNoPair)) ,(fst (fst code))))))
					(op `(Lmpd ,(snd '(Lsyl ljHere anr)) (Lsyl lpaAllAt (Lsyl lceAll ,(down placed)))))
					(term (down `(Lsyl lpaOpTerm (iand (iand ,(of 'k) ,(of 'f)) ,code)))))
				`(Lsyl (lcoFormsIn ,(tset main-var))
					(iand (Lsyl lceTops ,placed)
						(!! iald z1 (Lsyl (lcoDoesIn ,(tset 0))
							(iand (Lsyl (!! lpaNoneWithin b1 w1) ,refl)
								(!! iald m1 (!! iald p1 (exp (iand (Lsyl (!! lpaNoLambdas b1 u1) ,refl)
									(mpbird (Lsyl lpaExprC ,term)
										(Lsyl (lpbOpAt ,(tset main-var) xSetS sxd_natvSet sxd_natvSet sxd_natvSet lpnOpSet) ,op)))))))))))))
		(theorem F lceNoStart ((w set)) #"w = lm_nil -> ~ loStarts w"
			`(Lsyl inot (exp
				,(open '(Lsyl (!! lchStartsOut t1 x1 b1 e1) anr)
					(list '(t1 x1 b1 e1) (clashed (meet '(0 . 0) '(2 t1 . e1) (tr (sym (down 'anl)) (fst 'anr)))))))))
		(define F (fold (over-classes '()) F (list (list 'lceNoStart '(w) #"w = lm_nil -> ~ loStarts w"))))
		(theorem F lceEndIn ((S G K F N T B class))
			#"lpcTyped sx_ldNil S G K F N /\ lps_group G F lchNoLams (lceEnd S F K (nat_inc F)) = sx_lCode T B -> lpc_formsIn sx_Nil sx_ldNil S G K F N T B"
			(let* ((next `(Lsyl nat_incTy ,(of 'f)))
					(code-ty (mp* 'lps_letTy next (mp* 'lps_simpleTy datum-ty (of 'scope) (of 'f))
							(mp* 'sx_isLCode_lCode (mp* 'sx_isLTerm_ltReturn (of 'k) next) '(La1i sx_isList_Nil)))))
				`(Lsyl lchOpen
					(iand
						(iand (iand anl (La1i (ax_mp lpd_datumNil (lceNoStartAt sxd_trSet)))) (iand ,code-ty anr))
						(exp (Lsyl lceEndForms
							(iand ,(down (typed '(La1i sx_isLDatum_ldNil) (of 'scope) (of 'f) (of 'k) next (of 'n))) ,(fst 'anr))))))))

		# -- The case
		(define (by eq end)
			`(Lsyl ,end
				(iand anl
					,(tr (sym (apply mp* (cons eq (append (map (λ (x) (is-set (of x))) '(scope g k f n)) '((La1i (ax_mp sx_isLDatum_ldNil sx_isLDatumSized)))))))
						'anr))))
		(theorem F lceForms ((S G K F N T B class))
			#"lpcTyped sx_ldNil S G K F N /\ lps_code (sx_lmForms sx_False) sx_ldNil S G K F N = sx_lCode T B -> lpc_forms sx_ldNil S G K F N T B"
			(by 'lpq_formsEnd 'lceEndForms))
		(theorem F lceFormsIn ((S G K F N T B class))
			#"lpcTyped sx_ldNil S G K F N /\ lps_code (sx_lmForms sx_True) sx_ldNil S G K F N = sx_lCode T B -> lpc_formsIn sx_Nil sx_ldNil S G K F N T B"
			(by 'lpq_formsEndIn 'lceEndIn))))
