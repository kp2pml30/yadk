# A text is at most 1 program: a list of datums is at most 1 expression
(define-library (frontend lisp source one-program)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp source text) params-rule expr-rule forms-rule)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source once) grows same-out use-in same-of same-in)
		(prefix (only (frontend lisp source text) F) frontend/lisp/source/text:)
		(prefix (only (frontend sx text unique) F) frontend/sx/text/unique:)
		(prefix (only (frontend sx source example) F) frontend/sx/source/example:)
		(prefix (only (frontend lisp source one-datum) F) frontend/lisp/source/one-datum:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/source/one-program"))
		(import-unit F frontend/lisp/source/text:F)
		(import-unit F frontend/sx/text/unique:F)
		(import-unit F frontend/sx/source/example:F)
		(import-unit F frontend/lisp/source/one-datum:F)
		(define (step-at c) `(!! relationAt i1 y1 @ exp @ Lsyl ,c (iand ,(eqs 'anl) ,(eqs 'anr))))
		(define (grown step) (string-append "A. z (z es. r -> z ec. s) /\\ " step " r y -> " step " s y"))
		# 2 derivations by R with the last steps STEP, of <Y, X> with NAMES in it: the 1st from what is in `loWith` of N and M
		(define (last-steps n r m step y x out)
			(string-append "((A. z (z es. i -> z ec. loWith " n " " r " " m ") /\\ " step " i y) /\\ (A. u (u es. j -> u ec. sxuOf " r ") /\\ " step " j x)) /\\ (y = " y " /\\ x = " x ") -> " out))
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
		(define (results rule)
			(str "(pr c (pr q t) e. loWith seq_univ " rule #" loSames1 /\ sx_ind " rule #" (pr d (pr r u))) /\ c = d -> q = r /\ t = u"))
		(define use-results (same1 `(Lsyl loUse (iand ,(fst 'anl) (mpbird (Lsyl sx_indCong (sylc xPairEq anr ,refl)) ,(snd 'anl))))))
		(theorem F loParamsUse ((c d q t r u set)) (results "lt_paramsRule") use-results)
		(theorem F loParamsOut ((i j y x set) (bound d v w z u set)) (last-steps "seq_univ" "lt_paramsRule" "loSames1" "loParams" "pr d v" "pr d w" "v = w")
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
		(theorem F loGlobalsFun () #"loFun lt_globals" (let loop ((n 30)) (if (= n 0) 'loFun0 `(loFunHas ,(loop (- n 1))))))
		(theorem F loGlobal ((bound x v w set) (z set)) #"(pr x v e. lt_globals /\ pr z w e. lt_globals) /\ x = z -> v = w"
			`(Lsyl (ax_mp loGlobalsFun (Lsyl (!! eal w) (Lsyl (!! eal v) (!! eal x)))) (iand ,(fst 'anl) (sylc xElL (sylc xPairEq ,(sym 'anr) ,refl) ,(snd 'anl)))))

		# -- Expressions, arguments and bindings
		(def F local loExpr ((i y set) (dummy s x v a b c d e f g q r t set)) wff expr-rule)
		(theorem F loExprC ((i y j x set)) #"i = j /\ y = x -> (loExpr i y <-> loExpr j x)" (proof (by congr)))
		(theorem F loExprAt ((i y set)) #"iterEdge i y lt_exprRule <-> loExpr i y"
			(with-dummies (n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13) (step-at 'loExprC)))
		(theorem F loExprMore ((r s y set) (bound z set)) (grown "loExpr") (proof (by decide lt_free lt_params)))
		(theorem F loExprMono () #"sx_mono lt_exprRule" (grows 'loExprAt 'loExprMore))
		# a name with # is no expression, so a call does not start with a core form
		(def F local loCall ((Y class) (dummy s a d e l set)) wff
			(flat #"A. s A. a A. e A. l (Y = lt_isE s a e /\ a = lr_form l -> mz = u1) /\
				A. s A. a A. d A. e A. l (Y = lt_isA s (lm_pair a d) e /\ a = lr_form l -> mz = u1)"))
		(theorem F loCallC ((Y Z class)) #"Y = Z -> (loCall Y <-> loCall Z)" (proof (by congr)))
		(def F local loCalls ((dummy y set)) class #"{y | loCall y}")
		(theorem F loCallsAt ((y set)) #"y ec. loCalls <-> loCall y" '(ax_mp mEqId (!! indBeta x loCallC)))
		(theorem F loCallE ((y set) (bound s a e l set)) #"y ec. loCalls -> A. s A. a A. e A. l (y = lt_isE s a e /\ a = lr_form l -> mz = u1)"
			(with-dummies (d) '(Lsyl anl (bi1i loCallsAt))))
		(theorem F loCallA ((y set) (bound s a d e l set))
			#"y ec. loCalls -> A. s A. a A. d A. e A. l (y = lt_isA s (lm_pair a d) e /\ a = lr_form l -> mz = u1)" '(Lsyl anr (bi1i loCallsAt)))
		(theorem F loFormC ((K L class)) #"K = L -> lr_form K = lr_form L" (proof (by congr)))
		# from T in `loCalls`, the tree TREE of the NAMES, with a = lr_form L
		(define (use-call in names tree)
			(lets ((k (length names)) (n (+ k 1)) (is (λ (x) (at n (cdr (assq x (zip cons names (iota 1 1 n)))))))
					(over (λ (on-name on-pair) (let loop ((t tree)) (cond ((number? t) (on-name t)) ((symbol? t) (on-name t)) (else (on-pair (loop (car t)) (loop (cdr t))))))))
					(set (over (λ (t) (if (number? t) (num-set t) 'xSetS)) (λ (a b) `(xSetP ,a ,b))))
					(old (over (λ (t) (if (number? t) refl (sym (is t)))) (λ (a b) `(sylc xPairEq ,a ,b)))))
				(foldr
					(λ (xi p) `(!! opsUse ,(car xi) ,(if (eq? (car xi) 'l1) (snd (snd (up (cdr xi)))) '(La1i xSetS)) ,p))
					`(!! opsUse y1 (La1i ,set)
						(Lmpd (iand ,(tr (at n n) old) ,(tr (is 'a1) (tr (fst (snd (up n))) (sym `(Lsyl loFormC ,(is 'l1))))))
							,(fold (λ (p x) `(Lsyl (!! eal ,x) ,p)) `(Lsyl (!! ,in ,@names) (sylc sx_elEq ,(at n n) ,(fst (up n)))) names)))
					(zip cons names (iota 0 1 k)))))
		(theorem F loCallName ((s a e set) (L class)) #"lt_isE s a e e. loCalls /\ (a = lr_form L /\ xSet L) -> mz = u1"
			(use-call 'loCallE '(s1 a1 e1 l1) '(0 s1 a1 . e1)))
		(theorem F loCallPair ((s a d e set) (L class)) #"lt_isA s (lm_pair a d) e e. loCalls /\ (a = lr_form L /\ xSet L) -> mz = u1"
			(use-call 'loCallA '(s1 a1 d1 e1 l1) '(1 s1 (2 a1 . d1) . e1)))
		(theorem F loHashed ((l m set) (bound k set)) #"m = lp_c sxt_hash l -> E. k m = lp_c sxt_hash k"
			`(!! xPut k xSetS ,(tr 'anl `(sylc xPairEq ,refl (sylc xPairEq ,refl ,(sym 'anr))))))
		(theorem F loFreeForm ((x l set)) #"lt_free x /\ x = lr_form l -> mz = u1"
			(open 'anl (list '(l1)
				`(sylc absurd ,(snd 'anr)
					(Lsyl (!! loHashed k1) ,(snd `(xInjD ,(num-set 10) xSetS ,(num-set 10) ,(tset '(2 (8 . 35) . l)) ,(tr2 (fst 'anr) (snd 'anl)))))))))
		(theorem F loCallsStepE ((i y s a e l set) (bound z set))
			#"(A. z (z es. i -> z ec. loCalls) /\ loExpr i y) /\ (y = lt_isE s a e /\ a = lr_form l) -> mz = u1" (proof (by decide loFreeForm)))
		(theorem F loCallsStepA ((i y s a d e l set) (bound z set))
			#"(A. z (z es. i -> z ec. loCalls) /\ loExpr i y) /\ (y = lt_isA s (lm_pair a d) e /\ a = lr_form l) -> mz = u1"
			(proof (by decide loCallName)))
		(theorem F loCallsStep ((i y set) (bound z s a d e l set)) #"A. z (z es. i -> z ec. loCalls) /\ loExpr i y -> y ec. loCalls"
			(let ((all (λ (names step) (foldr (λ (x p) `(!! iald ,x ,p)) `(exp (!! ,step z)) names))))
				`(Lsyl (bi2i loCallsAt) (iand ,(all '(s a e l) 'loCallsStepE) ,(all '(s a d e l) 'loCallsStepA)))))
		(define calls-step '(!! loCallsStep w s1 a1 d1 e1 l1))
		(theorem F loWithAll ((N R M class) (i set) (bound w z x set)) #"A. z (z es. i -> z ec. loWith N R M) -> A. w (w es. i -> w ec. N)"
			'(!! iald w (exp (Lsyl sx_elAt (Lsyl anl (Lsyl (!! loWithAt x) (Lsyl sx_elOf (sylc (!! sx_hypAt z) anl anr))))))))
		(theorem F loCallsAll ((Y class)) #"sx_ind lt_exprRule Y -> Y e. loCalls"
			`(!! sx_indInd2 i y w (exp (Lsyl ,calls-step (anim2 (bi1i loExprAt))))))
		(theorem F loCallInd ((s a d e set) (L class)) #"sx_ind lt_exprRule (lt_isA s (lm_pair a d) e) /\ (a = lr_form L /\ xSet L) -> mz = u1"
			'(Lsyl loCallPair (anim1 loCallsAll)))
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
		(theorem F loCallWith ((s a d e set) (L class))
			#"lt_isA s (lm_pair a d) e e. loWith loCalls lt_exprRule loSames3 /\ (a = lr_form L /\ xSet L) -> mz = u1"
			'(Lsyl loCallPair (anim1 (Lsyl anl (!! loWithAt x)))))
		# a premise by the kind KIND in the 1st derivation, and 1 in the 2nd
		(define (kinds kind) (str "(" kind " S D V e. loWith loCalls lt_exprRule loSames3 /\\ sx_ind lt_exprRule (" kind " T C W)) /\\ "))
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
			#"((lt_isR S d v e. loWith loCalls lt_exprRule loSames3 /\ sx_ind lt_exprRule (lt_isR T c w)) /\ (xSet S /\ xSet T)) /\ d = c -> lt_names v = lt_names w"
			(use-in '(!! loSames3N s1 t1 d1 v1 w1)
				`(Lsyl loUse (iand ,(fst (fst 'anl))
						(mpbird (Lsyl sx_indCong (sylc xPairEq ,refl (sylc xPairEq ,refl (sylc xPairEq anr ,refl)))) ,(snd (fst 'anl)))))
				'(s1 t1 d1 v1 w1) (ilist (fst (snd 'anl)) (snd (snd 'anl)) (map (λ (i) '(La1i xSetS)) '(1 2 3))) '(2 s1 d1 . v1) '(2 t1 d1 . w1)
				(λ (p is) (tr (sym `(Lsyl lnNamesC ,(is 'v1))) (tr `(Lsyl loAlikeNames ,p) `(Lsyl lnNamesC ,(is 'w1)))))))
		(theorem F loExprNames ((i j y x set) (bound s t d v w z u set))
			(last-steps "loCalls" "lt_exprRule" "loSames3" "loExpr" "lt_isR s d v" "lt_isR t d w" "loAlike v w")
			(proof (by decide loUseR loUseE loUseNames)))
		(theorem F loExprSame ((i j y x set) (bound k s d v w z u set))
			(last-steps "loCalls" "lt_exprRule" "loSames3" "loExpr" "pr k (pr s (pr d v))" "pr k (pr s (pr d w))" "v = w")
			(proof (by decide loUseR loUseE loUseA loUseNames loParamsFun loGlobal loCallWith loCallInd)))
		(theorem F loExprOnce ((Y class)) #"sx_ind lt_exprRule Y -> Y e. loWith loCalls lt_exprRule loSames3"
			`(!! loOnce i j x y z u loExprMono (Lsyl ,calls-step (anim (!! loWithAll w z v) (bi1i loExprAt)))
				(Lsyl (bi2i loSames3At) (iand
						,(same-out 'loExprAt 'Lid '(k s d v w) '(!! loExprSame k s d v w z u))
						,(same-out 'loExprAt 'Lid '(s t d v w) '(!! loExprNames s t d v w z u))))))
		(theorem F loExprFun ((S T D C V W class))
			#"((lt_expr S D V /\ lt_expr T C W) /\ ((xSet S /\ xSet D) /\ (xSet V /\ xSet W))) /\ (S = T /\ D = C) -> V = W"
			'(Lsyl loUseE (anim1 (anim1 (anim1 loExprOnce)))))
		(theorem F loLambdaNames ((S T class) (d c v w set))
			#"((lt_lambdas S d v /\ lt_lambdas T c w) /\ (xSet S /\ xSet T)) /\ d = c -> lt_names v = lt_names w"
			'(Lsyl loUseNames (anim1 (anim1 (anim1 loExprOnce)))))
		(theorem F loLambdasFun ((s t d c v w set))
			#"(lt_lambdas (lt_both s (lt_names v)) d v /\ lt_lambdas (lt_both t (lt_names w)) c w) /\ (s = t /\ d = c) -> v = w"
			(let ((scope '(La1i (lnBothSet xSetS (lnNamesAll xSetS)))) (set '(La1i xSetS)))
				`(Lsyl loUseR (iand (iand (Lsyl (anim1 loExprOnce) anl) (iand (iand ,scope ,set) (iand ,set ,set)))
						(iand (Lsyl lnBothC (iand ,(fst 'anr) (Lsyl loLambdaNames (iand (iand anl (iand ,scope ,scope)) ,(snd 'anr))))) ,(snd 'anr))))))

		# -- Groups of lambdas
		(def F local loStarts ((G class) (dummy t x a d set)) wff #"E. t E. x E. a E. d (G = lm_pair t d /\ (t = lt_l3 lt_define x a /\ lt_isLambda a))")
		(def F local loGroup ((i y set) (dummy x a d g r t set)) wff
			(flat #"E. g (~ loStarts g /\ y = pr g (pr lm_nil g)) \/
				E. t E. x E. a E. d E. r E. g ((pr d (pr r g) e. i /\ (lt_defines t x a /\ lt_isLambda a)) /\ y = pr (lm_pair t d) (pr (lm_pair (lp_two x a) r) g))"))
		(theorem F loGroupC ((i y j x set)) #"i = j /\ y = x -> (loGroup i y <-> loGroup j x)" (proof (by congr)))
		(theorem F loGroupAt ((i y set)) #"iterEdge i y lt_groupRule <-> loGroup i y" (with-dummies (n1 n2 n3 n4 n5 n6) (step-at 'loGroupC)))
		(theorem F loGroupMore ((r s y set) (bound z set)) (grown "loGroup") (proof (by decide lt_isLambda)))
		(theorem F loGroupMono () #"sx_mono lt_groupRule" (grows 'loGroupAt 'loGroupMore))
		(theorem F loGroupUse ((c d q t r u set)) (results "lt_groupRule") use-results)
		(theorem F loGroupOut ((i j y x set) (bound d v w z u set)) (last-steps "seq_univ" "lt_groupRule" "loSames1" "loGroup" "pr d v" "pr d w" "v = w")
			(proof (by decide loGroupUse)))
		(theorem F loGroupOnce ((Y class)) #"sx_ind lt_groupRule Y -> Y e. loWith seq_univ lt_groupRule loSames1"
			(once 'loGroupMono 'loGroupAt 'loSames1At '(d v w) 'loGroupOut))
		(theorem F loGroupFun ((c d q t r u set)) #"(lt_group c q t /\ lt_group d r u) /\ c = d -> q = r /\ t = u"
			'(Lsyl loGroupUse (anim1 (anim1 loGroupOnce))))
		# no group starts at the end of the forms, nor at another value
		(define (no-group step) `(imp (!! sxuInv x1 j1 z1 loGroupMono (exp (Lsyl ,step (anim1 (anim1 (Lsyl (bi1i loGroupAt) anr))))))))
		(theorem F loGroupNilStep ((i y d p g set)) #"(loGroup i y /\ y = pr d (pr p g)) /\ d = lm_nil -> p = lm_nil" (proof (by decide)))
		(theorem F loGroupNil ((d p g set)) #"lt_group d p g /\ d = lm_nil -> p = lm_nil" (no-group 'loGroupNilStep))
		(define value #"(d = lm_pair t e /\ (t = lt_l3 lt_define x a /\ ~ lt_isLambda a)) -> p = lm_nil")
		(theorem F loGroupValueStep ((i y d p g t x a e set)) (str #"(loGroup i y /\ y = pr d (pr p g)) /\ " value) (proof (by decide)))
		(theorem F loGroupValue ((d p g t x a e set)) (str #"lt_group d p g /\ " value) (no-group 'loGroupValueStep))

		# -- Forms
		(def F local loForms ((i y set) (dummy s x a d e f g p r t set)) wff forms-rule)
		(theorem F loFormsC ((i y j x set)) #"i = j /\ y = x -> (loForms i y <-> loForms j x)" (proof (by congr)))
		(theorem F loFormsAt ((i y set)) #"iterEdge i y lt_formsRule <-> loForms i y"
			(with-dummies (n1 n2 n3 n4 n5 n6 n7 n8 n9 n10) (step-at 'loFormsC)))
		(theorem F loFormsMore ((r s y set) (bound z set)) (grown "loForms")
			(proof (by decide lt_free lt_expr lt_group lt_lambdas lt_isLambda)))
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
			(last-steps "seq_univ" "lt_formsRule" "loSames2" "loForms" "pr s (pr d v)" "pr s (pr d w)" "v = w")
			(proof (by decide loUseForms loExprFun loGroupFun loGroupNil loGroupValue loLambdasFun)))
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
