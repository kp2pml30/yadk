# What a code that is there was made of: the parts of each function that makes codes of codes
(define-library (frontend lisp push splits)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(frontend sx text terms)
		(prefix (only (frontend lisp push coded) F) frontend/lisp/push/coded:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/splits"))
		(import-unit F frontend/lisp/push/coded:F)
		(define (head-ne a b) `(ax_mp ,(sx-sym-ne a b) (ax_mp (Lsyl (bi1i (ax_mp tru (Teqeqd (La1i sx_headNode) (La1i sx_headNode)))) sx_headEq) con3)))
		(theorem F lpvNoCode ((T B class)) #"~ sx_lNone = sx_lCode T B" (head-ne 'lNone 'lCode))
		(theorem F lpvNoLams ((T B class)) #"~ sx_lNone = sx_lLams T B" (head-ne 'lNone 'lLams))
		(theorem F lpvIf ((P wff) (A N R class) (h #"~ N = R")) #"ws_if P A N = R -> P /\ A = R"
			(cases* '(La1i em)
				`(iand anr ,(tr `(Lsyl Teqcom (Lsyl ws_ifT anr)) 'anl))
				`(sylc absurd (La1i h) ,(tr `(Lsyl Teqcom (Lsyl ws_ifF anr)) 'anl))))
		# both parts are there, by the shape NE of nothing, and T and B are what INJ1 and INJ2 say
		(define (parts ne inj1 inj2)
			`(Lsyl (iand (iand anl ,(fst 'anr)) (iand (Lsyl Teqcom (Lsyl ,inj1 ,(snd 'anr))) (Lsyl Teqcom (Lsyl ,inj2 ,(snd 'anr)))))
				(Lsyl (iand anl (Lsyl (lpvIf ,ne) anr)) (lpvIf ,ne))))
		(define of-code (parts 'lpvNoCode 'sx_lCode_inj1 'sx_lCode_inj2))
		(theorem F lpvLet ((F O C T B class))
			#"lps_let F O C = sx_lCode T B -> (sx_head O = sym_Some /\ sx_head C = sym_lCode) /\ (T = sx_ltLet F (sx_arg1 O) (sx_arg1 C) /\ B = sx_arg2 C)"
			of-code)
		(theorem F lpvThen ((G K F N L C D T B class))
			#"lps_then G K F N L C D = sx_lCode T B -> (sx_head C = sym_lCode /\ sx_head D = sym_lCode) /\ (T = sx_ltLet F (sx_loFrame N (sx_Cons G (sx_Cons K L))) (sx_arg1 C) /\ B = sx_Cons (sx_lbRest N L (sx_arg1 D)) (list_append (sx_arg2 C) (sx_arg2 D)))"
			of-code)
		(theorem F lpvBranch ((X F C D T B class))
			#"lps_branch X F C D = sx_lCode T B -> (sx_head C = sym_lCode /\ sx_head D = sym_lCode) /\ (T = sx_ltLet F (sx_loIsFalse X) (sx_ltBranch F (sx_arg1 D) (sx_arg1 C)) /\ B = list_append (sx_arg2 C) (sx_arg2 D))"
			of-code)
		(theorem F lpvLam ((P N C D T B class))
			#"lps_lam P N C D = sx_lLams T B -> (sx_head C = sym_lCode /\ sx_head D = sym_lLams) /\ (T = sx_Cons (sx_lLam P N) (sx_arg1 D) /\ B = sx_Cons (sx_lbBody N (sx_arg1 C)) (list_append (sx_arg2 C) (sx_arg2 D)))"
			(parts 'lpvNoLams 'sx_lLams_inj1 'sx_lLams_inj2))
		(theorem F lpvGroup ((G F C D T B class))
			#"lps_group G F C D = sx_lCode T B -> (sx_head C = sym_lLams /\ sx_head D = sym_lCode) /\ (T = sx_ltLet F (sx_loRec (sx_arg1 C) G) (sx_arg1 D) /\ B = list_append (sx_arg2 C) (sx_arg2 D))"
			of-code)
		(theorem F lpvJoined ((P N C D T B class))
			(str #"lps_joined P N C D = sx_lCode T B -> (sx_head C = sym_lCode /\ (sx_head D = sym_lCode /\ (sx_head (sx_arg1 D) = sym_ltLet /\ sx_head (sx_arg2 (sx_arg1 D)) = sym_loRec))) /\ "
				#"(T = sx_ltLet (sx_arg1 (sx_arg1 D)) (sx_loRec (sx_Cons (sx_lLam P N) (sx_arg1 (sx_arg2 (sx_arg1 D)))) (sx_arg2 (sx_arg2 (sx_arg1 D)))) (sx_arg3 (sx_arg1 D)) /\ B = sx_Cons (sx_lbBody N (sx_arg1 C)) (list_append (sx_arg2 C) (sx_arg2 D)))")
			of-code)
		(theorem F lpvClosure ((G F N P C D T B class))
			#"lps_closure G F N P C D = sx_lCode T B -> (sx_head C = sym_lCode /\ sx_head D = sym_lCode) /\ (T = sx_ltLet F (sx_loClosure P N G) (sx_arg1 D) /\ B = sx_Cons (sx_lbBody N (sx_arg1 C)) (list_append (sx_arg2 C) (sx_arg2 D)))"
			of-code)
		(theorem F lpvCall ((L K T B class))
			#"lps_call L K = sx_lCode T B -> sx_head L = sym_Cons /\ (T = sx_ltApply (sx_arg1 L) (sx_arg2 L) K /\ B = sx_Nil)"
			`(Lsyl (iand anl (iand (Lsyl Teqcom (Lsyl sx_lCode_inj1 anr)) (Lsyl Teqcom (Lsyl sx_lCode_inj2 anr)))) (lpvIf lpvNoCode)))

		# -- A value by its head
		(define (other a b) `(sylc absurd (La1i ,(sx-sym-ne a b)) ,(tr (sym '(La1i sx_headNode)) 'Lid)))
		(define whole2 (λ (eq) `(La1i ,(list 'ax_mp 'tru (sym `(sylc ,eq (La1i sx_arg1Node) (La1i sx_arg2Node)))))))
		(define (in-class cong set p) `(ax_mp ,p (ax_mp ,set (!! sx_abI w u ,cong))))
		(def F local lpvSomeIs ((X class)) wff #"sx_head X = sym_Some -> X = sx_Some (sx_arg1 X)")
		(theorem F lpvSomeC ((X Y class)) #"X = Y -> (lpvSomeIs X <-> lpvSomeIs Y)" (proof (by congr)))
		(theorem F lpvSomeAll ((T X class)) #"sx_isOption T X -> lpvSomeIs X"
			`(Lsyl (!! sx_abE w u lpvSomeC)
				(!! sx_isOptionInd a ,(in-class 'lpvSomeC 'sx_None_set (other 'None 'Some))
					(La1i ,(in-class 'lpvSomeC '(ax_mp ws_setSet sx_Some_set) `(La1i ,(list 'ax_mp 'tru (sym '(Lsyl sx_Some_eq (La1i sx_arg1Node))))))))))
		(theorem F lpvSome ((T X class)) #"sx_isOption T X /\ sx_head X = sym_Some -> X = sx_Some (sx_arg1 X) /\ sx_arg1 X e. T"
			`(iand (imp lpvSomeAll)
				,(cases* '(Lsyl sx_isOptionInv anl)
					`(sylc absurd (La1i ,(sx-sym-ne 'None 'Some)) ,(tr (sym (tr '(Lsyl sx_headEq anr) '(La1i sx_headNode))) (down 'anr)))
					(snd 'anr))))
		(def F local lpvCodeIs ((X class)) wff
			#"(sx_head X = sym_lCode -> X = sx_lCode (sx_arg1 X) (sx_arg2 X)) /\ (sx_head X = sym_lLams -> X = sx_lLams (sx_arg1 X) (sx_arg2 X))")
		(theorem F lpvCodeC ((X Y class)) #"X = Y -> (lpvCodeIs X <-> lpvCodeIs Y)" (proof (by congr)))
		(define (both p q) `(ax_mp tru (iand (La1i ,p) (La1i ,q))))
		(define (set2 s) `(ax_mp ws_setSet (ax_mp ws_setSet ,s)))
		(theorem F lpvCodeAll ((X class)) #"sx_isLCode X -> lpvCodeIs X"
			`(Lsyl (!! sx_abE w u lpvCodeC)
				(!! sx_isLCodeInd a b ,(in-class 'lpvCodeC 'sx_lNone_set (both (other 'lNone 'lCode) (other 'lNone 'lLams)))
					(La1i (La1i ,(in-class 'lpvCodeC (set2 'sx_lCode_set) (both (whole2 'sx_lCode_eq) (other 'lCode 'lLams)))))
					(La1i (La1i ,(in-class 'lpvCodeC (set2 'sx_lLams_set) (both (other 'lLams 'lCode) (whole2 'sx_lLams_eq))))))))
		(define (typed-as yes)
			(let ((no (λ (a) `(sylc absurd (La1i ,(sx-sym-ne a yes)) ,(tr (sym (fst 'anr)) (down 'anr))))))
				(cases* '(Lsyl sx_isLCodeInv anl)
					(cases* 'anr
						`(sylc absurd (La1i ,(sx-sym-ne 'lNone yes)) ,(tr (sym (tr '(Lsyl sx_headEq anr) '(La1i sx_headNode))) (downs 2 'anr)))
						(if (eq? yes 'lCode) (snd 'anr) `(sylc absurd (La1i ,(sx-sym-ne 'lCode yes)) ,(tr (sym (fst 'anr)) (downs 2 'anr)))))
					(if (eq? yes 'lLams) (snd 'anr) (no 'lLams)))))
		(theorem F lpvCode ((X class))
			#"sx_isLCode X /\ sx_head X = sym_lCode -> X = sx_lCode (sx_arg1 X) (sx_arg2 X) /\ (sx_isLTerm (sx_arg1 X) /\ sx_isList sxt_LBlock (sx_arg2 X))"
			`(iand (imp (Lsyl anl lpvCodeAll)) ,(typed-as 'lCode)))
		(theorem F lpvLams ((X class))
			#"sx_isLCode X /\ sx_head X = sym_lLams -> X = sx_lLams (sx_arg1 X) (sx_arg2 X) /\ (sx_isList sxt_LLam (sx_arg1 X) /\ sx_isList sxt_LBlock (sx_arg2 X))"
			`(iand (imp (Lsyl anr lpvCodeAll)) ,(typed-as 'lLams)))))
