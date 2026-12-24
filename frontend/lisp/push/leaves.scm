# What has no parts to push: a constant, a name and a primitive, as an expression of the machine and as an op
(define-library (frontend lisp push leaves)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend lisp push intro) close-0)
		(only (frontend lisp push over) over-classes)
		(prefix (only (frontend lisp push params) F) frontend/lisp/push/params:)
		(prefix (only (frontend lisp push kinds) F) frontend/lisp/push/kinds:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/leaves"))
		(import-unit F frontend/lisp/push/params:F)
		(import-unit F frontend/lisp/push/kinds:F)
		(define (cat . xs) (string->symbol (foldr str "" xs)))

		# -- A number is no pair: it is 0, or has 0 in it
		(def F local lwlHas0 ((N class) (dummy s set)) wff #"A. s (s = mz -> s ec. N)")
		(def F local lwlNum ((N class)) wff #"N = mz \/ lwlHas0 N")
		(theorem F lwlNumC ((N K class)) #"N = K -> (lwlNum N <-> lwlNum K)" (proof (by congr)))
		(theorem F lwlHas0Of ((N class) (bound s set)) #"lwlHas0 N /\ s = mz -> s ec. N" '(imp (!! eal s)))
		(theorem F lwlNumNext ((N class) (bound s set)) #"lwlNum N -> lwlNum (ms N)"
			`(orrd (!! iald s (exp (Lsyl (bi2i ldIn1) ,(cases* 'anl `(orrd ,(tr (down 'anr) (sym 'anr))) `(orld (Lsyl lwlHas0Of (iand anr ,(down 'anr))))))))))
		(theorem F lwlNums ((N class)) #"pNat N -> lwlNum N"
			(with-dummies (x1 y1 s1) '(interpInd lwlNumC lwlNumC lwlNumC lwlNumC (ax_mp mEqId orl) (La1i lwlNumNext))))
		(theorem F lwlNoPair ((n a b set)) #"pNat n -> ~ n = pr a b"
			`(Lsyl inot (exp ,(cases* '(Lsyl lwlNums anl)
				`(sylc absurd (La1i (xPairNe xSetS)) ,(tr (sym (down 'anr)) 'anr))
				`(!! opsUse s1 (La1i ,(tset 0))
					(Lsyl (!! ldPairNo a1 y1 xSetS) (iand anr (mpbid (Lsyl bCEval ,(downs 2 'anr)) (Lsyl lwlHas0Of (iand ,(down 'anr) anr))))))))))
		(theorem F lwlNoPairs ((n set) (bound a b set)) #"pNat n -> ~ E. a E. b n = pr a b"
			`(ax_mp ,(el-ex '(a b) '(ax_mp lwlNoPair con2)) con2))

		# -- Data mean themselves
		(def F local lwlSelf ((M V class)) wff #"lpr_value M V V")
		(theorem F lwlSelfC ((M V W class)) #"V = W -> (lwlSelf M V <-> lwlSelf M W)" (proof (by congr)))
		(def F local lwlPlain ((M V class)) wff #"lpr_plain V -> lwlSelf M V")
		(theorem F lwlPlainC ((M V W class)) #"V = W -> (lwlPlain M V <-> lwlPlain M W)" (proof (by congr)))
		(theorem F lwlPlainAt ((M V class) (h #"xSet V")) #"lpr_plain V -> lwlSelf M V"
			'(ax_mp tru (!! opsUse a1 (La1i h) (mpbid (Lsyl lwlPlainC anr) (La1i lpiPlain)))))
		(def F local lwlBoth ((M A B class)) wff #"lwlSelf M A /\ lwlSelf M B -> lwlSelf M (lm_pair A B)")
		(theorem F lwlBothC ((M A B C D class)) #"A = C /\ B = D -> (lwlBoth M A B <-> lwlBoth M C D)" (proof (by congr)))
		(theorem F lwlPairAt ((M A B class) (ha #"xSet A") (hb #"xSet B")) #"lwlSelf M A /\ lwlSelf M B -> lwlSelf M (lm_pair A B)"
			`(ax_mp tru (!! opsUse a1 (La1i ha) (!! opsUse b1 (La1i hb) (mpbid (Lsyl lwlBothC (iand ,(at 2 1) ,(at 2 2))) (La1i lpiPair))))))
		(def F local lwlType ((M N A class)) wff #"lwlSelf M A -> lwlSelf M (lp_typed (lp_sym N) A)")
		(theorem F lwlTypeC ((M N A K B class)) #"N = K /\ A = B -> (lwlType M N A <-> lwlType M K B)" (proof (by congr)))
		(theorem F lwlTypeAt ((M N A class) (hn #"xSet N") (ha #"xSet A")) #"lwlSelf M A -> lwlSelf M (lp_typed (lp_sym N) A)"
			`(ax_mp tru (!! opsUse n1 (La1i hn) (!! opsUse a1 (La1i ha) (mpbid (Lsyl lwlTypeC (iand ,(at 2 1) ,(at 2 2))) (La1i lpiTyped))))))
		(theorem F lwlNilHolds ((a set)) #"a = lm_nil /\ lpr_holds a -> mz = u1" (proof (by decide)))
		(theorem F lwlNilProc ((a set)) #"a = lm_nil /\ lp_isProc a -> mz = u1" (proof (by decide)))
		(define (never p) `(sylc absurd (La1i ,(ne 0 1)) ,p))
		(theorem F lwlNil ((a set)) #"a = lm_nil -> lpr_plain a" (with-dummies (d1) `(iand (Lsyl inot (exp ,(never 'lwlNilHolds))) (exp ,(never 'lwlNilProc)))))
		(define (is-plain set shape) `(!! opsUse a1 (La1i ,set) (mpbid (Lsyl lpiPlainC anr) ,shape)))
		(define F
			(fold
				(λ (u row)
					(add-theorem u (cat "lwl" (car row)) '((N class) (h #"xSet N")) (str "lpr_plain (" (cadr row) " N)")
						`(ax_mp tru (!! opsUse n1 (La1i h)
							,(is-plain `(xSetP ,(num-set (caddr row)) h) `(Lsyl ,(cat "lqk" (car row)) ,(tr 'anr `(Lsyl xEq2 ,(sym (at 2 1))))))))))
				F
				'(("Nat" "lp_nat" 8) ("Neg" "lp_neg" 9) ("Sym" "lp_sym" 10) ("Bytes" "lp_bytes" 4))))
		(theorem F lwlPrimHolds ((a n set)) #"a = lm_prim n /\ lpr_holds a -> mz = u1" (proof (by decide)))
		(theorem F lwlHoldsC ((V W class)) #"V = W -> (~ lpr_holds V <-> ~ lpr_holds W)" (proof (by congr)))
		(theorem F lwlPrimNo ((N class) (h #"xSet N")) #"~ lpr_holds (lm_prim N)"
			`(ax_mp tru (!! opsUse n1 (La1i h) (!! opsUse a1 (La1i (xSetP ,(num-set 6) h))
				(mpbid (Lsyl lwlHoldsC anr) (Lsyl inot (exp ,(never `(Lsyl lwlPrimHolds (iand ,(tr (at 3 2) `(Lsyl xEq2 ,(sym (at 3 1)))) anr))))))))))
		(theorem F lwlPrim ((N class) (h #"xSet N")) #"pNat N -> lpr_plain (lm_prim N)"
			(with-dummies (d1 d2)
				`(iand
					(La1i (lwlPrimNo h))
					(exp ,(down `(!! xPut n1 h (iand (Lsyl xEq2 ,(sym 'anr)) (Lsyl lwlNoPairs (mpbird (Lsyl lwqNatC anr) anl)))))))))
		(def F local lwlDatum ((M D class)) wff #"lwlSelf M (lpd_datum D)")
		(theorem F lwlDatumC ((M D E class)) #"D = E -> (lwlDatum M D <-> lwlDatum M E)" (proof (by congr)))
		(theorem F lwlData ((M D class)) #"sx_isLDatum D -> lwlDatum M D"
			(let* ((in (λ (set p) `(sylc (!! sx_abI u v lwlDatumC) (La1i ,set) ,p)))
					(self (λ (is plain set) `(mpbird (Lsyl lwlSelfC ,is) (La1i (ax_mp ,plain (lwlPlainAt ,set))))))
					(flat (λ (name plain value)
						`(ax_mp tru ,(in (cat "sx_ld" name "_set") (self `(La1i ,(cat "lpd_datum" name)) `(ax_mp tru ,(is-plain (tset value) `(Lsyl ,plain anr))) (tset value))))))
					(leaf (λ (name plain tag set)
						(in `(ax_mp ws_setSet ,(cat "sx_ld" name "_set")) (self (cat "lpd_datum" name) `(,plain ,set) `(xSetP ,(num-set tag) ,set)))))
					(part (λ (p) `(Lsyl (!! sx_abE u v lwlDatumC) (Lsyl sx_elOf ,p)))))
				`(Lsyl (!! sx_abE u v lwlDatumC)
					(!! sx_isLDatumInd a b
						,(flat 'Nil 'lwlNil '(0 . 0)) ,(flat 'True 'lqkTrue '(7 . 0)) ,(flat 'False 'lqkFalse '(1 . 0))
						,(leaf 'Int 'lwlNat 8 'sxd_natvSet) ,(leaf 'Neg 'lwlNeg 9 'sxd_natvSet) ,(leaf 'Sym 'lwlSym 10 'sxd_spSet) ,(leaf 'Bytes 'lwlBytes 4 'sxd_spSet)
						(exp (exp ,(in '(ax_mp ws_setSet (ax_mp ws_setSet sx_ldTyped_set))
							`(mpbird (Lsyl lwlSelfC (Lsyl (imp lpd_datumTyped) anl)) (Lsyl (lwlTypeAt sxd_spSet sxd_trSet) ,(part 'anr))))))
						(exp (exp (exp ,(in '(ax_mp ws_setSet (ax_mp ws_setSet sx_ldPair_set))
							`(mpbird (Lsyl lwlSelfC (Lsyl (imp lpd_datumPair) (iand ,(downs 2 'anl) ,(down 'anr))))
								(Lsyl (lwlPairAt sxd_trSet sxd_trSet) (iand ,(part (downs 2 'anr)) ,(part 'anr))))))))))))

		# -- The expression that a simple datum is
		(define step '(:steps (by decide lt_free (same lwqFreeC))))
		(theorem F lwlNameStep ((s x y i set)) #"(lt_free x /\ x e. s) /\ y = lt_isE s x (lm_var x) -> loExpr i y" step)
		(theorem F lwlName ((s x set)) #"lt_free x /\ x e. s -> lt_expr s x (lm_var x)" (close-0 'loExprAt 'lwlNameStep '(0 s x 0 . x)))
		(theorem F lwlKnownStep ((s x v y i set)) #"((lt_free x /\ ~ x e. s) /\ pr x v e. lt_globals) /\ y = lt_isE s x (lm_const v) -> loExpr i y" step)
		(theorem F lwlKnown ((s x v set)) #"(lt_free x /\ ~ x e. s) /\ pr x v e. lt_globals -> lt_expr s x (lm_const v)"
			(close-0 'loExprAt 'lwlKnownStep '(0 s x 1 . v)))
		(theorem F lwlQuoteStep ((s k d y i set)) #"k = lt_quote /\ y = lt_isE s (lp_two k d) (lm_const d) -> loExpr i y" step)
		(theorem F lwlQuote ((s k d set)) #"k = lt_quote -> lt_expr s (lp_two k d) (lm_const d)" (close-0 'loExprAt 'lwlQuoteStep '(0 s (2 k 2 d 0 . 0) 1 . d)))
		(define F (fold (over-classes '()) F
			(list
				(list 'lwlName '(s x) #"lt_free x /\ x e. s -> lt_expr s x (lm_var x)")
				(list 'lwlKnown '(s x v) #"(lt_free x /\ ~ x e. s) /\ pr x v e. lt_globals -> lt_expr s x (lm_const v)")
				(list 'lwlQuote '(s k d) #"k = lt_quote -> lt_expr s (lp_two k d) (lm_const d)"))))

		# -- The op
		(theorem F lwlVarC ((M S X I J T Y K L class)) #"S = T /\ (X = Y /\ (I = K /\ J = L)) -> (lpg_var M S X I J <-> lpg_var M T Y K L)" (proof (by congr)))
		(theorem F lwlValueC ((M V W A B class)) #"V = A /\ W = B -> (lpr_value M V W <-> lpr_value M A B)" (proof (by congr)))
		(define op '(:steps (by decide lpg_var (same lwlVarC lwlValueC))))
		(theorem F lwlOpConst ((M class) (s v g f set)) #"lpr_value M v v /\ f = ll_const v -> lpg_op M s (lm_const v) g f" op)
		(theorem F lwlOpVar ((M class) (s x g i j f set)) #"lpg_var M s x i j /\ f = ll_var g i j -> lpg_op M s (lm_var x) g f" op)
		(define F (fold (over-classes '(M)) F
			(list
				(list 'lwlOpConst '(s v g f) #"lpr_value M v v /\ f = ll_const v -> lpg_op M s (lm_const v) g f")
				(list 'lwlOpVar '(s x g i j f) #"lpg_var M s x i j /\ f = ll_var g i j -> lpg_op M s (lm_var x) g f"))))))
