# The end of the forms of a program: `(exit sys (main sys))`
(define-library (frontend lisp push exits)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (backend object proof eval) equation)
		(only (bootstrap sx-compiler decode bridge) sxb-lit sxb-isnat sxb-natv)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp push intro) close-0)
		(only (frontend lisp push over) over-classes)
		(only (frontend lisp push ops) use-all)
		(only (frontend lisp push opens) field mp* typed)
		(prefix (only (frontend lisp push selves) F) frontend/lisp/push/selves:)
		(prefix (only (frontend lisp push simple) F) frontend/lisp/push/simple:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/exits"))
		(import-unit F frontend/lisp/push/selves:F)
		(import-unit F frontend/lisp/push/simple:F)
		(define (is-set p) `(Lsyl sx_indSet ,p))
		(define (nat-ty n) `(La1i ,(sxb-isnat n)))
		(define nil '(La1i sx_isList_Nil))
		(define (nats-ty h l) (mp* 'sx_isList_Cons `(Lsyl sx_isNat_el ,h) l))
		(define (lit n) (str "(" (sxb-lit n) ")"))
		(define z-ty '(La1i sx_isNat_Z))

		# -- The place of `main`
		(define codes '(109 97 105 110))
		(def F local lceMain () class (foldr (λ (c r) (str "sx_Cons " (lit c) " (" r ")")) "sx_Nil" codes))
		(theorem F lceMainTy () #"lwiWord lceMain" (foldr (λ (c r) `(ax_mp (iani ,(sxb-isnat c) ,r) lwkWordCons)) 'sx_isList_Nil codes))
		(theorem F lceMainIs () #"lpn_name lceMain = lt_main"
			`(ax_mp
				,(cdr (foldr
						(λ (c r)
							(let ((ty `(iani ,(sxb-isnat c) ,(car r))))
								(cons `(ax_mp ,ty lwkWordCons) `(ax_mp (iani ,ty (iani (ax_mp tru ,(sxb-natv c)) ,(cdr r))) lwkCharsCons))))
						'(sx_isList_Nil . lpd_charsNil) codes))
				lwkNameC))
		(def F local lcePlace ((S class)) class "lps_place lceMain S sx_Z")
		(def F local lceAt ((S class)) wff #"lcePlace S = sx_lpAt (sx_arg1 (lcePlace S)) (sx_arg2 (lcePlace S)) /\ (sx_isNat (sx_arg1 (lcePlace S)) /\ sx_isNat (sx_arg2 (lcePlace S)))")
		(define place-ty (mp* 'lps_placeTy '(La1i lceMainTy) 'anl z-ty))
		(theorem F lceAtOf ((S class)) #"lpn_isScope S /\ sx_head (lcePlace S) = sym_lpAt -> lceAt S"
			`(iand (Lmpd anr (Lsyl lwsAtAll ,place-ty))
				,(cases* `(Lsyl sx_isLPlaceInv ,place-ty)
					`(sylc absurd (La1i ,(sx-sym-ne 'lpNone 'lpAt)) ,(tr (sym (tr '(Lsyl sx_headEq anr) '(La1i sx_headNode))) (down 'anr)))
					(snd 'anr))))
		(theorem F lceBoundC ((S T W V class)) #"W = V -> ((sx_isList sxt_Nat W -> (lps_place W S sx_Z = sx_lpNone <-> ~ lpn_name W e. T)) <-> (sx_isList sxt_Nat V -> (lps_place V S sx_Z = sx_lpNone <-> ~ lpn_name V e. T)))"
			(proof (by congr)))
		(theorem F lceBinds ((S T class) (w set)) #"lpn_binds S T -> sx_isList sxt_Nat w -> (lps_place w S sx_Z = sx_lpNone <-> ~ lpn_name w e. T)" (use-all '(w1) '(w) 'lceBoundC))
		(theorem F lceHasMain ((S T I J class)) #"lcePlace S = sx_lpAt I J /\ lpn_binds S T -> lt_main e. T"
			`(sylc xElL (La1i lceMainIs)
				(Lsyl dne (mtbid
					(Lmpd (La1i lceMainTy) (!! opsUse w1 (La1i (ax_mp lceMainTy sx_indSet)) (mpbid (Lsyl lceBoundC anr) (Lsyl lceBinds ,(snd 'anl)))))
					(Lsyl inot (exp (sylc absurd (La1i lwiNoAt) ,(tr (sym 'anr) (fst 'anl)))))))))

		# -- The meaning
		(theorem F lceEndStep ((s w y i set)) #"(lt_main e. s /\ w = lm_nil) /\ y = pr s (pr w lt_exit) -> loForms i y" '(:steps (by decide)))
		(define end-goes #"lt_main e. s /\ w = lm_nil -> sx_ind lt_formsRule (pr s (pr w lt_exit))")
		(define exit-set '(5 7 (1 6 . 19) 7 (0 . 0) 7 (5 7 (0 . (10 2 (8 . 109) 2 (8 . 97) 2 (8 . 105) 2 (8 . 110) 0 . 0)) 7 (0 . 0) 6 . 0) 6 . 0))
		(theorem F lceEnd ((s w set)) end-goes (close-0 'loFormsAt 'lceEndStep `(s w . ,exit-set)))
		(define F (fold (over-classes '()) F (list (list 'lceEnd '(s w) end-goes))))
		(theorem F lceTops ((S I J class)) #"lcePlace S = sx_lpAt I J -> lcoTops sx_ldNil S lt_exit"
			`(!! iald c1 (exp (Lsyl (lceEndAt xSetS sxd_trSet) (iand lceHasMain (La1i lpd_datumNil))))))

		# -- The code: `exit` and `sys` have the names F and the one behind it, then the frame of the call `(main sys)`
		(def F local lceNext ((F class)) class #"nat_inc (nat_inc F)")
		(def F local lceSys ((S G class)) class #"sx_loVar G (nat_pred (list_len S)) sx_Z")
		(def F local lceInner ((S G F I J class)) class
			#"sx_ltLet (nat_inc (lceNext F)) (sx_loVar G I J) (sx_ltLet (nat_inc (nat_inc (lceNext F))) (lceSys S G) (sx_ltApply (nat_inc (lceNext F)) (lcxOne (nat_inc (nat_inc (lceNext F)))) (lceNext F)))")
		(def F local lceLast () class (str "sx_ltApply " (lit 3) " (sx_Cons " (lit 4) " (sx_Cons sx_Z sx_Nil)) " (lit 2)))
		(def F local lceFrame ((S G K F N I J class)) class #"sx_ltLet (lceNext F) (sx_loFrame N (sx_Cons G (sx_Cons K (lcxTwo F)))) (lceInner S G F I J)")
		(def F local lceExit () class (str "sx_loConst (sx_lvPrim " (lit 19) ")"))
		(def F local lceTerm ((S G K F N I J class)) class #"sx_ltLet F lceExit (sx_ltLet (nat_inc F) (lceSys S G) (lceFrame S G K F N I J))")
		(def F local lceBlocks ((F N class)) class #"sx_Cons (sx_lbRest N (lcxTwo F) lceLast) (list_append sx_Nil sx_Nil)")
		(define (nat-term n) (cond ((= n 0) '(sx_Z)) ((even? n) (list 'sx_B0 (nat-term (quotient n 2)))) (else (list 'sx_B1 (nat-term (quotient n 2))))))
		(define main-term (foldr (λ (c r) (list 'sx_Cons (nat-term c) r)) '(sx_Nil) codes))
		(generate F
			(λ (env mutation)
				(list
					(equation env
						(list 'lceExitE '(S G K F N I J)
							(append (map (λ (x) (list 'ws_isSet x)) '(S G K F N)) (list (list 'wceq (list 'lps_place main-term 'S '(sx_Z)) '(sx_lpAt I J))))
							'(lps_exit S G K F N)))
					(equation env (list 'lceFourE '() (map (λ (n) (list 'sx_isNat (nat-term n))) '(3 1 0)) (list 'nat_inc (nat-term 3)))))))
		(def F local lceGiven ((S G K F N I J class)) wff #"lpcTyped sx_ldNil S G K F N /\ (lcePlace S = sx_lpAt I J /\ (sx_isNat I /\ sx_isNat J))")
		(define (of x) (field x 'anl))
		(define sets (map (λ (x) (is-set (of x))) '(scope g k f n)))
		(theorem F lceExitIs ((S G K F N I J class)) #"lceGiven S G K F N I J -> lps_exit S G K F N = sx_lCode (lceTerm S G K F N I J) (lceBlocks F N)"
			(apply mp* (cons 'lceExitE (append sets (list (fst 'anr))))))
		(theorem F lceCode ((S G K F N I J class)) #"lceGiven S G K F N I J -> lps_code sx_lmForms sx_ldNil S G K F N = sx_lCode (lceTerm S G K F N I J) (lceBlocks F N)"
			(tr (apply mp* (cons 'lpq_formsEnd (append sets '((La1i (ax_mp sx_isLDatum_ldNil sx_isLDatumSized)))))) 'lceExitIs))
		(generate F
			(λ (env mutation)
				(list
					(equation env
						(list 'lceNoExitE '(S G K F N)
							(append (map (λ (x) (list 'ws_isSet x)) '(S G K F N)) (list (list 'wn (list 'wceq (list 'sx_head (list 'lps_place main-term 'S '(sx_Z))) '(sym_lpAt)))))
							'(lps_exit S G K F N))))))

		# -- The ops
		(define nats-sized '(ax_mp sxt_NatSized sx_isListSized))
		(define (next p) `(Lsyl nat_incTy ,p))
		(define (one-ty p) (nats-ty p nil))
		(define c-ty (next (next (of 'f))))
		(define m-ty (next c-ty))
		(define y-ty (next m-ty))
		(theorem F lceSysTy ((S G class)) #"lpn_isScope S /\ sx_isNat G -> sx_isLOp (lceSys S G)"
			(mp* 'sx_isLOp_loVar 'anr `(Lsyl nat_predTy ,(mp* 'list_lenTy 'anl '(La1i (ax_mp (ax_mp (ax_mp sxt_NatSized sxt_ListSized) sxt_OptionSized) sxt_ListSized)))) z-ty))
		(define sys-ty `(Lsyl lceSysTy (iand ,(of 'scope) ,(of 'g))))
		(define main-ty (mp* 'sx_isLOp_loVar (of 'g) (fst (snd 'anr)) (snd (snd 'anr))))
		(define call-ty (mp* 'sx_isLTerm_ltApply m-ty (one-ty y-ty) c-ty))
		(define last-ty (mp* 'sx_isLTerm_ltApply (nat-ty 3) (nats-ty (nat-ty 4) (one-ty z-ty)) (nat-ty 2)))
		(define frame-ty (mp* 'sx_isLOp_loFrame (of 'n) (nats-ty (of 'g) (nats-ty (of 'k) (nats-ty (of 'f) (one-ty (next (of 'f))))))))
		(define exit-ty `(La1i (ax_mp (ax_mp ,(sxb-isnat 19) sx_isLConst_lvPrim) sx_isLOp_loConst)))
		(define inner-sys-ty (mp* 'sx_isLTerm_ltLet y-ty sys-ty call-ty))
		(theorem F lceInnerTy ((S G K F N I J class)) #"lceGiven S G K F N I J -> sx_isLTerm (lceInner S G F I J)" (mp* 'sx_isLTerm_ltLet m-ty main-ty inner-sys-ty))
		(theorem F lceInnerTerm ((S G K F N I J class))
			#"lceGiven S G K F N I J -> lpd_term (lceInner S G F I J) = yb_let (natv (nat_inc (lceNext F))) (lpd_op (sx_loVar G I J)) (lpd_term (sx_ltLet (nat_inc (nat_inc (lceNext F))) (lceSys S G) (sx_ltApply (nat_inc (lceNext F)) (lcxOne (nat_inc (nat_inc (lceNext F)))) (lceNext F))))"
			(mp* 'lpd_termLet m-ty main-ty inner-sys-ty))
		(theorem F lceSysTerm ((X S G T class)) #"(sx_isNat X /\ sx_isLTerm T) /\ (lpn_isScope S /\ sx_isNat G) -> lpd_term (sx_ltLet X (lceSys S G) T) = yb_let (natv X) (lpd_op (lceSys S G)) (lpd_term T)"
			(mp* 'lpd_termLet (fst 'anl) '(Lsyl lceSysTy anr) (snd 'anl)))
		(theorem F lceFrameTy ((S G K F N I J class)) #"lceGiven S G K F N I J -> sx_isLTerm (lceFrame S G K F N I J)" (mp* 'sx_isLTerm_ltLet c-ty frame-ty 'lceInnerTy))
		(theorem F lceTermIs ((S G K F N I J class))
			#"lceGiven S G K F N I J -> lpd_term (lceTerm S G K F N I J) = yb_let (natv F) (lpd_op lceExit) (lpd_term (sx_ltLet (nat_inc F) (lceSys S G) (lceFrame S G K F N I J)))"
			(mp* 'lpd_termLet (of 'f) exit-ty (mp* 'sx_isLTerm_ltLet (next (of 'f)) sys-ty 'lceFrameTy)))

		(define main-set (tset '(10 2 (8 . 109) 2 (8 . 97) 2 (8 . 105) 2 (8 . 110) 0 . 0)))
		(theorem F lceSysOp ((S G class) (m z set)) #"lpn_sys m S z -> lpg_op m z (lm_var mz) (natv G) (lpd_op (lceSys S G))"
			`(Lsyl (lcdOpStepAt xSetS ,(tset 0) sxd_natvSet sxd_natvSet sxd_natvSet lpnOpSet)
				(iand (mpbird (Lsyl lwlVarC (iand ,refl (iand ,refl (iand ,refl (La1i natv_Z))))) anr) (La1i lpd_opVar))))
		(theorem F lceMainOp ((S G I J class) (m z set)) #"lcePlace S = sx_lpAt I J /\ (ws_isSet I /\ ws_isSet J) -> lpn_scope m S z -> lpg_op m z (lm_var lt_main) (natv G) (lpd_op (sx_loVar G I J))"
			`(exp (Lsyl (lcdOpStepAt xSetS ,main-set sxd_natvSet sxd_natvSet sxd_natvSet lpnOpSet)
				(iand
					(mpbid (Lsyl lwlVarC (iand ,refl (iand (La1i lceMainIs) (iand ,refl ,refl))))
						(Lmpd (iand (La1i lceMainTy) ,(fst 'anl))
							,(gets 0 `((w1 (La1i (ax_mp lceMainTy sx_indSet))) (i1 ,(fst (snd 'anl))) (j1 ,(snd (snd 'anl))))
								`(mpbid (Lsyl lcdPlaceC (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))) (Lsyl lcdPlace ,(snd (up 3)))))))
					(La1i lpd_opVar)))))
		(theorem F lceConstC ((A B class)) #"A = B -> ll_const (lm_prim A) = ll_const (lm_prim B)" (proof (by congr)))
		(theorem F lceConstIn ((A B class)) #"A = B -> ll_const A = ll_const B" (proof (by congr)))
		(theorem F lcePrimC ((A B class)) #"A = B -> lm_prim A = lm_prim B" (proof (by congr)))
		(theorem F lceExitOp ((G class) (m z set)) #"mz = mz -> lpg_op m z (lm_const (lm_prim lp_exit)) (natv G) (lpd_op lceExit)"
			`(Lsyl (lwlOpConstAt xSetS ,(tset '(6 . 19)) sxd_natvSet lpnOpSet)
				(iand
					(mpbid (Lsyl lwlSelfC (Lsyl lcePrimC ,(sxb-natv 19)))
						(La1i (ax_mp (ax_mp (ax_mp ,(sxb-isnat 19) natvNat) (lwlPrim sxd_natvSet)) (lwlPlainAt (xSetP ,(tset 6) sxd_natvSet)))))
					,(tr '(La1i lpd_opConst) (tr '(La1i (ax_mp lpd_constPrim lceConstIn)) `(Lsyl lceConstC ,(sxb-natv 19)))))))

		# -- The call `(main sys)`, with the name M of the environment behind the frame
		(def F local lceMainArgs () class #"lm_arg (lm_var lt_main) (lm_arg (lm_var mz) lm_end)")
		(define end-set (tset '(6 . 0)))
		(define sys-args-set (tset '(7 (0 . 0) 6 . 0)))
		(define main-var-set `(xSetP ,(tset 0) ,main-set))
		(define main-args-set `(xSetP ,(tset 7) (xSetP ,main-var-set ,sys-args-set)))
		(define call-set `(xSetP ,(tset 5) ,main-args-set))
		(define names-set `(xSetP (xSetP ,(tset 0) sxd_natvSet) sxd_natvSet))
		(theorem F lceNamesC ((L K X A B class)) #"L = K /\ A = B -> (lpc_names (pr L X) A <-> lpc_names (pr K X) B)" (proof (by congr)))
		(theorem F lceNamesC1 ((L K A class)) #"L = K -> (lpc_names L A <-> lpc_names K A)" (proof (by congr)))
		(theorem F lceTwoNames ((F class)) #"sx_isNat F -> lpc_names (pr (pr mz (natv F)) (natv (nat_inc F))) (lcxTwo F)"
			`(!! opsUse l1 (La1i (xSetP ,(tset 0) sxd_natvSet))
				(mpbid (Lsyl lceNamesC (iand anr (Lsyl lcxTwoIs anl)))
					(Lsyl lcvNames (iand (iand (Lsyl lcxOneTy anl) ,(next 'anl)) (mpbird (Lsyl lceNamesC1 anr) (Lsyl lcxName anl)))))))
		(define (two-names p) `(Lsyl lceTwoNames ,p))
		(def F local lceRuns ((S G K F N I J M Z class)) wff #"lceGiven S G K F N I J /\ (lpn_scope M S Z /\ lpn_sys M S Z)")
		(define (r-of p) `(Lsyl ,p anl))
		(theorem F lceMainRun ((S G K F N I J class) (p m z set))
			#"lceRuns S G K F N I J m z -> lpg_expr p m (lm_call lceMainArgs) z (natv G) (natv (lceNext F)) (natv (nat_inc (lceNext F))) (lpd_term (lceInner S G F I J))"
			(let* ((m (r-of m-ty)) (y (r-of y-ty)) (c (r-of c-ty)) (scope (r-of (of 'scope))) (g (r-of (of 'g)))
					(end `(Lsyl lcxEnd (iand ,(typed '(La1i sx_isLDatum_ldNil) scope g c (next y) (r-of (of 'n))) (iand ,m ,(one-ty y)))))
					(main `(Lmpd ,(fst 'anr) (Lsyl lceMainOp (iand ,(r-of (fst 'anr)) (iand ,(is-set (r-of (fst (snd 'anr)))) ,(is-set (r-of (snd (snd 'anr))))))))))
				`(Lsyl (lpbCallAt ,main-args-set xSetS sxd_natvSet sxd_natvSet sxd_natvSet sxd_trSet)
					(mpbird (Lsyl lcvSpineC (Lsyl lceInnerTerm anl))
						(Lsyl (lpbArgAt ,main-var-set ,sys-args-set xSetS sxd_natvSet sxd_natvSet sxd_natvSet ,(tset 0) lpnOpSet sxd_natvSet sxd_trSet)
							(iand (iand ,main (Lsyl sxa_incV ,m))
								(mpbird (Lsyl lcvSpineC (Lsyl lceSysTerm (iand (iand ,y ,(r-of call-ty)) (iand ,scope ,g))))
									(Lsyl (lpbArgAt ,(tset '(0 . 0)) ,end-set xSetS sxd_natvSet sxd_natvSet sxd_natvSet (xSetP ,(tset 0) sxd_natvSet) lpnOpSet sxd_natvSet sxd_trSet)
										(iand (iand (Lsyl lceSysOp ,(snd 'anr)) (Lsyl sxa_incV ,y))
											(Lsyl (lcoSpineAt ,names-set) (iand (Lsyl lcxEndSpine ,end) ,(two-names m))))))))))))

		# -- The frame of this call, and the block behind it
		(define two-ty (nats-ty (of 'f) (one-ty (next (of 'f)))))
		(theorem F lceCodeIs ((T class)) #"sx_isLTerm T -> sx_lCode T sx_Nil = sx_lCode (sx_arg1 (sx_lCode T sx_Nil)) (sx_arg2 (sx_lCode T sx_Nil)) /\ (sx_isLTerm (sx_arg1 (sx_lCode T sx_Nil)) /\ sx_isList sxt_LBlock (sx_arg2 (sx_lCode T sx_Nil)))"
			`(iand ,(sym (mp* 'sx_lCode_eq '(La1i sx_arg1Node) '(La1i sx_arg2Node)))
				(iand (mpbird (Lsyl sx_indCong (La1i sx_arg1Node)) Lid) (mpbird (Lsyl sx_indCong (La1i sx_arg2Node)) (La1i sx_isList_Nil)))))
		(theorem F lceFrameCode ((S G K F N I J class))
			#"lceGiven S G K F N I J -> lcfCode G K (lceNext F) N (lcxTwo F) (lceFrame S G K F N I J) (lceBlocks F N) (sx_lCode (lceInner S G F I J) sx_Nil) (sx_lCode lceLast sx_Nil)"
			(let ((arg1 (sym '(La1i sx_arg1Node))) (arg2 (sym '(La1i sx_arg2Node))))
				`(iand (Lsyl lceCodeIs lceInnerTy)
					(iand (Lsyl lceCodeIs ,last-ty)
						(iand ,(mp* 'sx_ltLet_eq refl refl arg1) ,(mp* 'sx_Cons_eq (mp* 'sx_lbRest_eq refl refl arg1) (mp* 'list_appendEq arg2 arg2)))))))
		(theorem F lceSavedIs ((F class)) (str "sx_isNat F -> lcfNames (lcxTwo F) = sx_Cons " (lit 3) " (sx_Cons " (lit 4) " (sx_Cons sx_Z sx_Nil))")
			(let ((one (one-ty (next 'Lid))) (sized (λ (l) `(Lsyl ,nats-sized ,l))))
				(tr (mp* 'lcsSavedCons (sized (nats-ty 'Lid one)) 'Lid one (nat-ty 3))
					(mp* 'sx_Cons_eq refl
						(tr (mp* 'lcsSavedCons (sized one) (next 'Lid) nil (next (nat-ty 3)))
							(mp* 'sx_Cons_eq (mp* 'lceFourE (nat-ty 3) (nat-ty 1) (nat-ty 0)) (mp* 'lcsSavedNil (sized nil) (next (next (nat-ty 3))))))))))
		(theorem F lceLastEnd ((S G K F N I J class))
			(str "lceGiven S G K F N I J -> lcvEnd (lcfNames (lcxTwo F)) S " (lit 1) " " (lit 2) " (lcsFree (lcxTwo F)) sx_Z (sx_arg1 (sx_lCode lceLast sx_Nil)) sx_Nil")
			`(mpbird (Lsyl lcxEndC (iand (Lsyl lceSavedIs ,(of 'f)) (La1i sx_arg1Node)))
				(Lsyl lcxEnd (iand ,(typed '(La1i sx_isLDatum_ldNil) (of 'scope) (nat-ty 1) (nat-ty 2) `(Lsyl lcsFreeTy ,two-ty) z-ty)
						(iand ,(nat-ty 3) ,(nats-ty (nat-ty 4) (one-ty z-ty)))))))
		(theorem F lceArgC ((P M E A S G K F T class)) #"E = A -> (lpg_expr P M E S G K F T <-> lpg_expr P M A S G K F T)" (proof (by congr)))
		(theorem F lceOneC ((M P L G K F T E A Z H class)) #"E = A -> (lcoSpineOne M P L G K F T (lm_arg E lm_end) Z H <-> lcoSpineOne M P L G K F T (lm_arg A lm_end) Z H)" (proof (by congr)))
		(theorem F lceSpineAt ((G K F N L T B Y Z E class) (m p z l set) (he #"xSet E"))
			(str #"((lcfTypes G K F N L /\ lcfCode G K F N L T B Y Z) /\ pr (natv N) (pr (lpd_rest L) (lpd_term (sx_arg1 Z))) e. p) /\ "
				#"(lpg_expr p m E z (natv G) (natv F) (natv (nat_inc F)) (lpd_term (sx_arg1 Y)) /\ "
				"lcoSpine m p (lcfNames L) " (lit 1) " " (lit 2) " (lcsFree L) (sx_arg1 Z) lm_end z) -> lcoSpineOne m p L G K F T (lm_arg E lm_end) z l")
			`(!! opsUse e1 (La1i he) (mpbid (Lsyl lceOneC anr)
				(Lsyl (lcfSpineBy ,end-set) (iand (Lsyl anl anl) (iand (mpbird (Lsyl lceArgC anr) ,(fst '(Lsyl anr anl))) ,(snd '(Lsyl anr anl))))))))
		(theorem F lceExprC ((P M E S G K F T R class)) #"T = R -> (lpg_expr P M E S G K F (lpd_term T) <-> lpg_expr P M E S G K F (lpd_term R))" (proof (by congr)))
		(theorem F lceFrameRun ((S G K F N I J class) (p m z set))
			#"lceRuns S G K F N I J m z /\ ljIn (lceBlocks F N) p -> lcoSpine m p (lcxTwo F) G K (lceNext F) (lceFrame S G K F N I J) (lm_arg (lm_call lceMainArgs) lm_end) z"
			(let* ((h '(Lsyl anl anl)) (of-h (λ (p) `(Lsyl ,p ,h))) (code (of-h 'lceFrameCode)) (y (snd (snd (fst code)))) (z (snd (snd (fst (snd code)))))
					(block (mp* 'sx_isLBlock_lbRest (of-h (of 'n)) (of-h two-ty) (fst (snd (fst (snd code))))))
					(blocks `(mpbid (Lsyl (!! ljInCons x4 b4) (iand ,block ,(mp* 'list_appendTy y z '(La1i sxt_LBlockSized)))) (mpbid (Lsyl ljBlocksC ,(snd (snd (snd code)))) anr)))
					(types `(iand (iand (iand ,(of-h (of 'g)) ,(of-h (of 'k))) (iand ,(of-h c-ty) ,(of-h (of 'n)))) ,(of-h two-ty))))
				`(!! iald l1 (Lsyl (lceSpineAt ,call-set)
					(iand (iand (iand ,types ,code) (sylc xElL (La1i lpd_blockRest) ,(snd blocks)))
						(iand (mpbird (Lsyl lceExprC (La1i sx_arg1Node)) (Lsyl lceMainRun anl)) (Lsyl lcxEndSpine ,(of-h 'lceLastEnd))))))))

		# -- The call of `exit`, and the case
		(theorem F lceRun ((S G K F N I J class) (p m z set))
			#"lceRuns S G K F N I J m z /\ ljIn (lceBlocks F N) p -> lpg_expr p m lt_exit z (natv G) (natv K) (natv F) (lpd_term (lceTerm S G K F N I J))"
			(let* ((h '(Lsyl anl anl)) (of-h (λ (p) `(Lsyl ,p ,h))) (f (of-h (of 'f))) (args `(xSetP ,(tset 7) (xSetP ,call-set ,end-set))))
				`(Lsyl (lpbCallAt (xSetP ,(tset 7) (xSetP ,(tset '(1 6 . 19)) (xSetP ,(tset 7) (xSetP ,(tset '(0 . 0)) ,args)))) xSetS sxd_natvSet sxd_natvSet sxd_natvSet sxd_trSet)
					(mpbird (Lsyl lcvSpineC ,(of-h 'lceTermIs))
						(Lsyl (lpbArgAt ,(tset '(1 6 . 19)) (xSetP ,(tset 7) (xSetP ,(tset '(0 . 0)) ,args)) xSetS sxd_natvSet sxd_natvSet sxd_natvSet ,(tset 0) lpnOpSet sxd_natvSet sxd_trSet)
							(iand (iand (Lsyl lceExitOp ,refl) (Lsyl sxa_incV ,f))
								(mpbird (Lsyl lcvSpineC (Lsyl lceSysTerm (iand (iand ,(next f) ,(of-h 'lceFrameTy)) (iand ,(of-h (of 'scope)) ,(of-h (of 'g))))))
									(Lsyl (lpbArgAt ,(tset '(0 . 0)) ,args xSetS sxd_natvSet sxd_natvSet sxd_natvSet (xSetP ,(tset 0) sxd_natvSet) lpnOpSet sxd_natvSet sxd_trSet)
										(iand (iand (Lsyl lceSysOp ,(snd (snd 'anl))) (Lsyl sxa_incV ,(next f)))
											(Lsyl (lcoSpineAt ,names-set) (iand lceFrameRun ,(two-names f))))))))))))
		(theorem F lceFormsOf ((S G K F N I J class)) #"lceGiven S G K F N I J -> lpc_forms sx_ldNil S G K F N (lceTerm S G K F N I J) (lceBlocks F N)"
			(let ((here `(Lsyl ljHere ,(fst 'anr))))
				`(Lsyl (lcoFormsIn ,(tset exit-set))
					(iand (Lsyl lceTops ,(fst 'anr))
						(!! iald z1 (Lsyl (lcoTopDoesIn ,(tset 0))
							(iand (Lsyl (!! lpaNoneWithin b1 w1) ,refl)
								(!! iald m1 (!! iald p1 (exp (iand (Lsyl (!! lpaNoLambdas b1 u1) ,refl)
									(Lsyl lceRun (iand (iand anl (iand ,(snd here) ,(snd 'anr))) ,(snd (fst here)))))))))))))))
		(theorem F lceFormsC ((D S G K F N T B A C class)) #"T = A /\ B = C -> (lpc_forms D S G K F N T B <-> lpc_forms D S G K F N A C)" (proof (by congr)))
		(theorem F lceForms ((S G K F N T B class)) #"lpcTyped sx_ldNil S G K F N /\ lps_code sx_lmForms sx_ldNil S G K F N = sx_lCode T B -> lpc_forms sx_ldNil S G K F N T B"
			(let* ((f-of (λ (x) (field x '(Lsyl anl anl)))) (f-sets (map (λ (x) (is-set (f-of x))) '(scope g k f n)))
					(ends (apply mp* (cons 'lpq_formsEnd (append f-sets '((La1i (ax_mp sx_isLDatum_ldNil sx_isLDatumSized)))))))
					(at `(Lsyl lceAtOf (iand ,(f-of 'scope) anr))) (given `(iand ,(fst 'anl) ,at))
					(same (tr (sym (snd 'anl)) `(Lsyl lceCode ,given))))
				(cases* '(La1i em)
					`(mpbird (Lsyl lceFormsC (iand (Lsyl sx_lCode_inj1 ,same) (Lsyl sx_lCode_inj2 ,same))) (Lsyl lceFormsOf ,given))
					`(sylc absurd (La1i lpvNoCode) ,(tr (sym (tr ends (apply mp* (cons 'lceNoExitE (append f-sets '(anr)))))) (snd 'anl))))))
		))
