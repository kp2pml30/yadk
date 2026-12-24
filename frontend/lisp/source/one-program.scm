# A text is at most 1 program: a list of datums is at most 1 expression
(define-library (frontend lisp source one-program)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp source text) params-rule expr-rule gets-rule forms-rule)
		(only (frontend lisp source once) grows same-out use-in same-of same-in)
		(prefix (only (frontend lisp source text) F) frontend/lisp/source/text:)
		(prefix (only (frontend sx text unique) F) frontend/sx/text/unique:)
		(prefix (only (frontend sx source example) F) frontend/sx/source/example:)
		(prefix (only (model wasm extended sound vals) F) model/wasm/extended/sound/vals:)
		(prefix (only (frontend lisp source one-datum) F) frontend/lisp/source/one-datum:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/source/one-program"))
		(import-unit F frontend/lisp/source/text:F)
		(import-unit F frontend/sx/text/unique:F)
		(import-unit F frontend/sx/source/example:F)
		(import-unit F model/wasm/extended/sound/vals:F)
		(import-unit F frontend/lisp/source/one-datum:F)
		(define (step-at c) `(!! relationAt i1 y1 @ exp @ Lsyl ,c (iand ,(eqs 'anl) ,(eqs 'anr))))
		(define (grown step) (string-append "A. z (z es. r -> z ec. s) /\\ " step " r y -> " step " s y"))
		# 2 derivations by R with the last steps STEP, of <Y, X> with NAMES in it: the 1st from what is in `loWith` of M
		(define (last-steps r m step y x out)
			(string-append "((A. z (z es. i -> z ec. loWith seq_univ " r " " m ") /\\ " step " i y) /\\ (A. u (u es. j -> u ec. sxuOf " r ") /\\ " step " j x)) /\\ (y = " y " /\\ x = " x ") -> " out))
		(define (pairs m names y x out) (string-append "pr y x e. " m " <-> " names "(y = " y " /\\ x = " x " -> " out ")"))
		(define (once mono at in names step)
			`(!! loOnce i j x y z u ,mono (La1i seq_univAt) ,(same-out at `(bi2i (!! ,in ,@names)) names `(!! ,step ,@names z u))))

		# -- Parameters
		(def F local loParams ((i y set) (dummy x d q t set)) wff params-rule)
		(theorem F loParamsC ((i y j x set)) #"i = j /\ y = x -> (loParams i y <-> loParams j x)" (proof (by congr)))
		(theorem F loParamsAt ((i y set)) #"iterEdge i y lt_paramsRule <-> loParams i y" (with-dummies (n1 n2 n3 n4) (step-at 'loParamsC)))
		(theorem F loParamsMore ((r s y set) (bound z set)) (grown "loParams") (proof (by decide lt_free)))
		(theorem F loParamsMono () #"sx_mono lt_paramsRule" (grows 'loParamsAt 'loParamsMore))
		(def F local loSame1 ((Y X class) (dummy d v w set)) wff #"A. d A. v A. w (Y = pr d v /\ X = pr d w -> v = w)")
		(theorem F loSame1C ((Y X Z W class)) #"Y = Z /\ X = W -> (loSame1 Y X <-> loSame1 Z W)" (proof (by congr)))
		(def F local loSames1 ((dummy y x set)) class #"relationClass y x (loSame1 y x)")
		(theorem F loSames1At ((y x set) (bound d v w set)) (pairs "loSames1" "A. d A. v A. w " "pr d v" "pr d w" "v = w") (same-in 'loSame1C))
		(define (split-pair p) `(xInjD xSetS xSetS xSetS xSetS ,p))
		(define pair-set '(La1i (xSetP xSetS xSetS)))
		# the results of 2 derivations about the same parameters
		(define (same1 mem) (split-pair (same-of '(bi1i (!! loSames1At d1 v1 w1)) mem '(d1 v1 w1) (list '(La1i xSetS) pair-set pair-set) '(d1 . v1) '(d1 . w1) 'v1 'w1)))
		(theorem F loParamsUse ((c d q t r u set))
			#"(pr c (pr q t) e. loWith seq_univ lt_paramsRule loSames1 /\ sx_ind lt_paramsRule (pr d (pr r u))) /\ c = d -> q = r /\ t = u"
			(same1 `(Lsyl loUse (iand ,(fst 'anl) (mpbird (Lsyl sx_indCong (sylc xPairEq anr ,refl)) ,(snd 'anl))))))
		(theorem F loParamsOut ((i j y x set) (bound d v w z u set)) (last-steps "lt_paramsRule" "loSames1" "loParams" "pr d v" "pr d w" "v = w")
			(proof (by decide loParamsUse)))
		(theorem F loParamsOnce ((Y class)) #"sx_ind lt_paramsRule Y -> Y e. loWith seq_univ lt_paramsRule loSames1"
			(once 'loParamsMono 'loParamsAt 'loSames1At '(d v w) 'loParamsOut))
		(theorem F loParamsFun ((c d q t r u set)) #"(lt_params c q t /\ lt_params d r u) /\ c = d -> q = r /\ t = u"
			'(Lsyl loParamsUse (anim1 (anim1 loParamsOnce))))

		# -- A name of `lt_globals` has 1 value
		(def F local loFun ((G class) (dummy x v w set)) wff #"A. x A. v A. w (pr x v e. G /\ pr x w e. G -> v = w)")
		(theorem F loFun0 () #"loFun mz" '(!! ax_gen x (!! ax_gen v (!! ax_gen w (Lsyl (ax_mp lnNot0 absurd) anl)))))
		(theorem F loFunHas ((L V G class) (h #"loFun G")) #"loFun (lt_has L V G)"
			(let ((at-v '(Lsyl (bi1i (smSetAt xSetS xSetS)) anl)) (at-w '(Lsyl (bi1i (smSetAt xSetS xSetS)) anr)))
				`(!! ax_gen x (!! ax_gen v (!! ax_gen w
							,(cases* at-v
								(cases* (down at-w)
									(to (snd (at 2 1)) (snd 'anr))
									`(sylc absurd ,(fst 'anr) ,(fst (at 2 1))))
								(cases* (down at-w)
									`(sylc absurd ,(fst (at 2 1)) ,(fst 'anr))
									`(Lsyl (ax_mp h (Lsyl (!! eal w) (Lsyl (!! eal v) (!! eal x)))) (iand ,(snd (at 2 1)) ,(snd 'anr))))))))))
		(theorem F loGlobalsFun () #"loFun lt_globals" (let loop ((n 27)) (if (= n 0) 'loFun0 `(loFunHas ,(loop (- n 1))))))
		(theorem F loGlobal ((bound x v w set) (z set)) #"(pr x v e. lt_globals /\ pr z w e. lt_globals) /\ x = z -> v = w"
			`(Lsyl (ax_mp loGlobalsFun (Lsyl (!! eal w) (Lsyl (!! eal v) (!! eal x)))) (iand ,(fst 'anl) (sylc xElL (sylc xPairEq ,(sym 'anr) ,refl) ,(snd 'anl)))))

		# -- Expressions, arguments and bindings
		(def F local loExpr ((i y set) (dummy s x v a b c d e f g q r t set)) wff expr-rule)
		(theorem F loExprC ((i y j x set)) #"i = j /\ y = x -> (loExpr i y <-> loExpr j x)" (proof (by congr)))
		(theorem F loExprAt ((i y set)) #"iterEdge i y lt_exprRule <-> loExpr i y"
			(with-dummies (n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13) (step-at 'loExprC)))
		(theorem F loExprMore ((r s y set) (bound z set)) (grown "loExpr") (proof (by decide lt_free lt_params lt_keyword)))
		(theorem F loExprMono () #"sx_mono lt_exprRule" (grows 'loExprAt 'loExprMore))
		# bindings of 1 datum have the same names in any scope, which is why the scope of the bodies is the same
		(def F local loAlike ((V W class) (dummy r q a b c d e f set)) wff
			#"(V = mz /\ W = mz) \/ E. r E. q E. a E. b E. c E. d E. e E. f ((V = yb_set r a (pr c d) /\ W = yb_set q b (pr e f)) /\ (a = b /\ lt_names r = lt_names q))")
		(def F local loSame3 ((Y X class) (dummy k s d v w set)) wff
			#"A. k A. s A. d A. v A. w (Y = pr k (pr s (pr d v)) /\ X = pr k (pr s (pr d w)) -> v = w)")
		(def F local loNames3 ((Y X class) (dummy s t d v w set)) wff
			#"A. s A. t A. d A. v A. w (Y = lt_isR s d v /\ X = lt_isR t d w -> loAlike v w)")
		(theorem F loSame3C ((Y X Z W class)) #"Y = Z /\ X = W -> (loSame3 Y X /\ loNames3 Y X <-> loSame3 Z W /\ loNames3 Z W)" (proof (by congr)))
		(def F local loSames3 ((dummy y x set)) class #"relationClass y x (loSame3 y x /\ loNames3 y x)")
		(theorem F loSames3At ((y x set)) #"pr y x e. loSames3 <-> loSame3 y x /\ loNames3 y x" (same-in 'loSame3C))
		(theorem F loSames3E ((y x set) (bound k s d v w set))
			#"pr y x e. loSames3 -> A. k A. s A. d A. v A. w (y = pr k (pr s (pr d v)) /\ x = pr k (pr s (pr d w)) -> v = w)" '(Lsyl anl (bi1i loSames3At)))
		(theorem F loSames3N ((y x set) (bound s t d v w set))
			#"pr y x e. loSames3 -> A. s A. t A. d A. v A. w (y = lt_isR s d v /\ x = lt_isR t d w -> loAlike v w)" '(Lsyl anr (bi1i loSames3At)))
		# a premise by the kind KIND in the 1st derivation, and 1 in the 2nd
		(define (kinds kind) (str "(" kind " S D V e. loWith seq_univ lt_exprRule loSames3 /\\ sx_ind lt_exprRule (" kind " T C W)) /\\ "))
		(define (use-same n)
			(same-of '(!! loSames3E k1 s1 d1 v1 w1)
				`(Lsyl loUse (iand ,(fst (fst 'anl))
						(mpbird (Lsyl sx_indCong (sylc xPairEq ,refl (sylc xPairEq ,(fst 'anr) (sylc xPairEq ,(snd 'anr) ,refl)))) ,(snd (fst 'anl)))))
				'(k1 s1 d1 v1 w1)
				(list `(La1i ,(num-set n)) (fst (fst (snd 'anl))) (snd (fst (snd 'anl))) (fst (snd (snd 'anl))) (snd (snd (snd 'anl))))
				'(k1 s1 d1 . v1) '(k1 s1 d1 . w1) 'v1 'w1))
		(define (same-kind kind) (str "(" (kinds kind) "((xSet S /\\ xSet D) /\\ (xSet V /\\ xSet W))) /\\ (S = T /\\ D = C) -> V = W"))
		(theorem F loUseE ((S T D C V W class)) (same-kind "lt_isE") (use-same 0))
		(theorem F loUseA ((S T D C V W class)) (same-kind "lt_isA") (use-same 1))
		(theorem F loUseR ((S T D C V W class)) (same-kind "lt_isR") (use-same 2))
		(theorem F loNamesPut ((R C class) (a set) (hc #"xSet C")) #"lt_names (yb_set R a C) = lt_add (lt_names R) a"
			(lets ((in '(!! lnNamesAt v xSetS)) (put '(smSetAt xSetS xSetS)) (named (λ (p) `(Lsyl (bi2i ,in) (Lsyl (!! iex v) ,p)))))
				`(!! ax_gen x (bitr (ibii sx_elOf sx_elAt) (bitr4 (bitr
									(ibii
										(Lsyl (!! eex v ,(cases* `(bi1i ,put) `(orrd ,(fst 'anr)) `(orld ,(named (snd 'anr))))) (bi1i ,in))
										,(cases* '(La1i em)
											`(sylc xElL ,(sym 'anr) (La1i (lnNamesNew xSetS hc)))
											(cases* 'anl
												(el `(Lsyl (bi1i ,in) anr) (el-ex '(v) (leaf (named `(Lsyl (bi2i ,put) (orrd (iand ,(at 3 1) anr)))))))
												`(sylc absurd ,(at 2 1) anr))))
									(bicom (lnAddAt xSetS))) (ibii sx_elOf sx_elAt))))))
		(theorem F loAlikeNames ((V W class)) #"loAlike V W -> lt_names V = lt_names W"
			(let ((c (λ (p) `(Lsyl lnNamesC ,p))))
				(open 'Lid
					(list '() (to (c (fst 'anr)) (c (snd 'anr))))
					(let ((put '(La1i (loNamesPut (xSetP xSetS xSetS)))))
						(list '(r q a b c d e f)
							(to (tr (c (fst (fst 'anr))) (tr put `(Lsyl lnAddC (iand ,(snd (snd 'anr)) ,(fst (snd 'anr))))))
								(tr (c (snd (fst 'anr))) put)))))))
		(theorem F loUseNames ((S T class) (d c v w set))
			#"((lt_isR S d v e. loWith seq_univ lt_exprRule loSames3 /\ sx_ind lt_exprRule (lt_isR T c w)) /\ (xSet S /\ xSet T)) /\ d = c -> lt_names v = lt_names w"
			(use-in '(!! loSames3N s1 t1 d1 v1 w1)
				`(Lsyl loUse (iand ,(fst (fst 'anl))
						(mpbird (Lsyl sx_indCong (sylc xPairEq ,refl (sylc xPairEq ,refl (sylc xPairEq anr ,refl)))) ,(snd (fst 'anl)))))
				'(s1 t1 d1 v1 w1) (ilist (fst (snd 'anl)) (snd (snd 'anl)) (map (λ (i) '(La1i xSetS)) '(1 2 3))) '(2 s1 d1 . v1) '(2 t1 d1 . w1)
				(λ (p is) (tr (sym `(Lsyl lnNamesC ,(is 'v1))) (tr `(Lsyl loAlikeNames ,p) `(Lsyl lnNamesC ,(is 'w1)))))))
		(theorem F loExprNames ((i j y x set) (bound s t d v w z u set))
			(last-steps "lt_exprRule" "loSames3" "loExpr" "lt_isR s d v" "lt_isR t d w" "loAlike v w")
			(proof (by decide loUseR loUseE loUseNames)))
		(theorem F loExprSame ((i j y x set) (bound k s d v w z u set))
			(last-steps "lt_exprRule" "loSames3" "loExpr" "pr k (pr s (pr d v))" "pr k (pr s (pr d w))" "v = w")
			(proof (by decide loUseR loUseE loUseA loUseNames loParamsFun loGlobal)))
		(theorem F loExprOnce ((Y class)) #"sx_ind lt_exprRule Y -> Y e. loWith seq_univ lt_exprRule loSames3"
			`(!! loOnce i j x y z u loExprMono (La1i seq_univAt)
				(Lsyl (bi2i loSames3At) (iand
						,(same-out 'loExprAt 'Lid '(k s d v w) '(!! loExprSame k s d v w z u))
						,(same-out 'loExprAt 'Lid '(s t d v w) '(!! loExprNames s t d v w z u))))))
		(theorem F loExprFun ((S T D C V W class))
			#"((lt_expr S D V /\ lt_expr T C W) /\ ((xSet S /\ xSet D) /\ (xSet V /\ xSet W))) /\ (S = T /\ D = C) -> V = W"
			'(Lsyl loUseE (anim1 (anim1 (anim1 loExprOnce)))))
		# a datum that is a lambda in 1 scope is a lambda in any, and a definition is no expression
		(theorem F loLamStep ((i j y z s x a q b t c e set))
			#"((loExpr i y /\ y = lt_isE (lt_add s x) a (lm_lam q b)) /\ (loExpr j z /\ z = lt_isE t c e)) /\ a = c -> lt_isLam e" (proof (by decide)))
		(theorem F loLam ((s x a q b t c e set)) #"(lt_expr (lt_add s x) a (lm_lam q b) /\ lt_expr t c e) /\ a = c -> lt_isLam e"
			'(imp (!! loInv2 i1 j1 x1 y1 z1 u1 loExprMono
					(exp (Lsyl loLamStep (anim1 (anim (anim1 (bi1i loExprAt)) (anim1 (bi1i loExprAt)))))))))
		(def F local loHas ((K A class) (dummy d set)) wff #"E. d A = lm_pair K d")
		(theorem F loNoFormStep ((i y s a e set))
			#"(loExpr i y /\ y = lt_isE s a e) /\ (loHas lt_define a \/ loHas lt_recordType a) -> mz = u1" (proof (by decide)))
		(theorem F loNoForm ((s a e set)) #"lt_expr s a e /\ (loHas lt_define a \/ loHas lt_recordType a) -> mz = u1"
			'(imp (!! sxuInv x1 j1 z1 loExprMono (exp (Lsyl loNoFormStep (anim1 (anim1 (Lsyl (bi1i loExprAt) anr))))))))

		# -- The accessors of a record type
		(def F local loGets ((T U class) (i y set) (dummy x g d s z f e set)) wff gets-rule)
		(theorem F loGetsC ((T U class) (i y j x set)) #"i = j /\ y = x -> (loGets T U i y <-> loGets T U j x)" (proof (by congr)))
		(theorem F loGetsAt ((T U class) (i y set)) #"iterEdge i y (lt_getsRule T U) <-> loGets T U i y"
			(with-dummies (n1 n2 n3 n4 n5 n6 n7) (step-at 'loGetsC)))
		(theorem F loGetsMore ((a b r s y set) (bound z set)) (grown "loGets a b") (proof (by decide lt_free)))
		(theorem F loGetsMono ((a b set)) #"sx_mono (lt_getsRule a b)" (grows 'loGetsAt 'loGetsMore))
		# the names behind them do not depend on the expression that is within
		(def F local loNames4 ((Y X class) (dummy s d c f v e g w set)) wff
			#"A. s A. d A. c A. f A. v A. e A. g A. w (Y = pr (pr s d) (pr c (pr f v)) /\ X = pr (pr s d) (pr e (pr g w)) -> c = e)")
		(def F local loSame4 ((Y X class) (dummy s d c f v e w set)) wff
			#"A. s A. d A. c A. f A. v A. e A. w (Y = pr (pr s d) (pr c (pr f v)) /\ X = pr (pr s d) (pr e (pr f w)) -> v = w)")
		(theorem F loSame4C ((Y X Z W class)) #"Y = Z /\ X = W -> (loNames4 Y X /\ loSame4 Y X <-> loNames4 Z W /\ loSame4 Z W)" (proof (by congr)))
		(def F local loSames4 ((dummy y x set)) class #"relationClass y x (loNames4 y x /\ loSame4 y x)")
		(theorem F loSames4At ((y x set)) #"pr y x e. loSames4 <-> loNames4 y x /\ loSame4 y x" (same-in 'loSame4C))
		(theorem F loSames4N ((y x set) (bound s d c f v e g w set))
			#"pr y x e. loSames4 -> A. s A. d A. c A. f A. v A. e A. g A. w (y = pr (pr s d) (pr c (pr f v)) /\ x = pr (pr s d) (pr e (pr g w)) -> c = e)"
			'(Lsyl anl (bi1i loSames4At)))
		(theorem F loSames4E ((y x set) (bound s d c f v e w set))
			#"pr y x e. loSames4 -> A. s A. d A. c A. f A. v A. e A. w (y = pr (pr s d) (pr c (pr f v)) /\ x = pr (pr s d) (pr e (pr f w)) -> v = w)"
			'(Lsyl anr (bi1i loSames4At)))
		(define gets-pair
			#"(pr (pr S d) (pr c (pr f v)) e. loWith seq_univ (lt_getsRule a b) loSames4 /\ sx_ind (lt_getsRule a b) (pr (pr T k) (pr e (pr g w)))) /\ xSet S")
		(define (use-gets in names tx eqs x y)
			(same-of in
				`(Lsyl loUse (iand ,(fst (fst 'anl)) (mpbird (Lsyl sx_indCong ,eqs) ,(snd (fst 'anl)))))
				names (cons (snd 'anl) (map (λ (x) '(La1i xSetS)) (cdr names))) '((s1 . d1) c1 f1 . v1) tx x y))
		(define (same-list s d) `(sylc xPairEq ,s ,d))
		(theorem F loUseGetsN ((S T class) (a b d c f v k e g w set)) (str "(" gets-pair ") /\\ (S = T /\\ d = k) -> c = e")
			(use-gets '(!! loSames4N s1 d1 c1 f1 v1 e1 g1 w1) '(s1 d1 c1 f1 v1 e1 g1 w1) '((s1 . d1) e1 g1 . w1)
				`(sylc xPairEq ,(same-list (fst 'anr) (snd 'anr)) ,refl) 'c1 'e1))
		(theorem F loUseGetsE ((S T class) (a b d c f v k e g w set)) (str "(" gets-pair ") /\\ ((S = T /\\ d = k) /\\ f = g) -> v = w")
			(use-gets '(!! loSames4E s1 d1 c1 f1 v1 e1 w1) '(s1 d1 c1 f1 v1 e1 w1) '((s1 . d1) e1 f1 . w1)
				`(sylc xPairEq ,(same-list (fst (fst 'anr)) (snd (fst 'anr))) (sylc xPairEq ,refl (sylc xPairEq ,(snd 'anr) ,refl))) 'v1 'w1))
		(theorem F loGetsNames ((a b i j y x set) (bound s d c f v e g w z u set))
			(last-steps "(lt_getsRule a b)" "loSames4" "loGets a b" "pr (pr s d) (pr c (pr f v))" "pr (pr s d) (pr e (pr g w))" "c = e")
			(proof (by decide loUseGetsN)))
		(theorem F loGetsSame ((a b i j y x set) (bound s d c f v e w z u set))
			(last-steps "(lt_getsRule a b)" "loSames4" "loGets a b" "pr (pr s d) (pr c (pr f v))" "pr (pr s d) (pr e (pr f w))" "v = w")
			(proof (by decide loUseGetsE)))
		(theorem F loGetsOnce ((Y class) (a b set)) #"sx_ind (lt_getsRule a b) Y -> Y e. loWith seq_univ (lt_getsRule a b) loSames4"
			`(!! loOnce i j x y z u loGetsMono (La1i seq_univAt)
				(Lsyl (bi2i loSames4At) (iand
						,(same-out 'loGetsAt 'Lid '(s d c f v e g w) '(!! loGetsNames s d c f v e g w z u))
						,(same-out 'loGetsAt 'Lid '(s d c f v e w) '(!! loGetsSame s d c f v e w z u))))))
		(define (gets-twice eqs out)
			(str "((lt_gets a b S d c f v /\\ lt_gets p q T k e g w) /\\ xSet S) /\\ ((a = p /\\ b = q) /\\ " eqs ") -> " out))
		(define gets-moved
			`(iand (iand (iand (Lsyl loGetsOnce ,(fst (fst 'anl))) (mpbird (Lsyl lnGetsC (iand ,(fst 'anr) ,refl)) ,(snd (fst 'anl)))) ,(snd 'anl)) ,(snd 'anr)))
		(theorem F loGetsFunN ((S T class) (a b d c f v p q k e g w set)) (gets-twice "(S = T /\\ d = k)" "c = e") `(Lsyl loUseGetsN ,gets-moved))
		(theorem F loGetsFunE ((S T class) (a b d c f v p q k e g w set)) (gets-twice "((S = T /\\ d = k) /\\ f = g)" "v = w") `(Lsyl loUseGetsE ,gets-moved))

		# -- Forms
		(def F local loForms ((i y set) (dummy s x a b d e f q t u m p g n z set)) wff forms-rule)
		(theorem F loFormsC ((i y j x set)) #"i = j /\ y = x -> (loForms i y <-> loForms j x)" (proof (by congr)))
		(theorem F loFormsAt ((i y set)) #"iterEdge i y lt_formsRule <-> loForms i y"
			(with-dummies (n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15) (step-at 'loFormsC)))
		(theorem F loFormsMore ((r s y set) (bound z set)) (grown "loForms")
			(proof (by decide lt_free lt_expr lt_params lt_gets lm_isList)))
		(theorem F loFormsMono () #"sx_mono lt_formsRule" (grows 'loFormsAt 'loFormsMore))
		(def F local loSame2 ((Y X class) (dummy s d v w set)) wff #"A. s A. d A. v A. w (Y = pr s (pr d v) /\ X = pr s (pr d w) -> v = w)")
		(theorem F loSame2C ((Y X Z W class)) #"Y = Z /\ X = W -> (loSame2 Y X <-> loSame2 Z W)" (proof (by congr)))
		(def F local loSames2 ((dummy y x set)) class #"relationClass y x (loSame2 y x)")
		(theorem F loSames2At ((y x set) (bound s d v w set)) (pairs "loSames2" "A. s A. d A. v A. w " "pr s (pr d v)" "pr s (pr d w)" "v = w") (same-in 'loSame2C))
		(theorem F loUseForms ((S T class) (d v c w set))
			#"((pr S (pr d v) e. loWith seq_univ lt_formsRule loSames2 /\ sx_ind lt_formsRule (pr T (pr c w))) /\ xSet S) /\ (S = T /\ d = c) -> v = w"
			(same-of '(bi1i (!! loSames2At s1 d1 v1 w1))
				`(Lsyl loUse (iand ,(fst (fst 'anl))
						(mpbird (Lsyl sx_indCong (sylc xPairEq ,(fst 'anr) (sylc xPairEq ,(snd 'anr) ,refl))) ,(snd (fst 'anl)))))
				'(s1 d1 v1 w1) (cons (snd 'anl) (map (λ (x) '(La1i xSetS)) '(1 2 3))) '(s1 d1 . v1) '(s1 d1 . w1) 'v1 'w1))
		(theorem F loFormsOut ((i j y x set) (bound s d v w z u set))
			(last-steps "lt_formsRule" "loSames2" "loForms" "pr s (pr d v)" "pr s (pr d w)" "v = w")
			(proof (by decide loUseForms loExprFun loLam loNoForm loParamsFun loGetsFunN loGetsFunE)))
		(theorem F loFormsOnce ((Y class)) #"sx_ind lt_formsRule Y -> Y e. loWith seq_univ lt_formsRule loSames2"
			(once 'loFormsMono 'loFormsAt 'loSames2At '(s d v w) 'loFormsOut))
		(theorem F loFormsFun ((d c p q set)) #"(lt_forms d p /\ lt_forms c q) /\ d = c -> p = q"
			`(Lsyl loUseForms (iand (iand (Lsyl (anim1 loFormsOnce) anl) (La1i ,(num-set 0))) (iand ,refl anr))))
		(theorem F pub lm_textOnce ((I class) (p q set)) #"lm_text I p /\ lm_text I q -> p = q"
			(open 'anl
				(list '(d)
					(open '(Lsyl anr anl)
						(list '(e)
							`(Lsyl loFormsFun (iand (iand ,(snd (at 2 1)) ,(snd (at 2 2))) (Lsyl loReadsOnce (iand ,(fst (at 2 1)) ,(fst (at 2 2)))))))))))))
