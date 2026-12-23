# The machine has 1 next state for each event, and a choice of events only in the table and in the messages of errors
(define-library (frontend lisp source one-run)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset meet clashed inst)
		(rename (only (frontend lisp source steps) groups inst rule-of cong invert) (inst fill))
		(only (frontend lisp source once) grows same-out same-of same-in)
		(prefix (only (frontend lisp source text) F) frontend/lisp/source/text:)
		(prefix (only (frontend sx text unique) F) frontend/sx/text/unique:)
		(prefix (only (frontend sx source example) F) frontend/sx/source/example:)
		(prefix (only (model wasm extended sound vals) F) model/wasm/extended/sound/vals:)
		(prefix (only (frontend lisp source example) F) frontend/lisp/source/example:)
		(prefix (only (frontend lisp source once) F)frontend/lisp/source/once:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/source/one-run"))
		(import-unit F frontend/lisp/source/text:F)
		(import-unit F frontend/sx/text/unique:F)
		(import-unit F frontend/sx/source/example:F)
		(import-unit F model/wasm/extended/sound/vals:F)
		(import-unit F frontend/lisp/source/example:F)
		(import-unit F frontend/lisp/source/once:F)
		(def F lm_isRead ((E class) (dummy s set)) wff #"E. s E = lm_in s \/ E = lm_inFailed")
		(def F lm_alike ((E F class) (dummy s t u set)) wff
			#"(E = F \/ E. s E. t E. u (E = lm_out s t /\ F = lm_out s u)) \/ (lm_isRead E /\ lm_isRead F)")
		(def F lm_row ((P N A E V class)) wff #"pr N (pr A (pr E V)) e. P")
		(def F lm_clearName ((S class) (dummy x g k a b set)) wff
			#"A. x A. g A. k A. a A. b (S = lm_ev (lm_var x) g k /\ (pr x a e. g /\ pr x b e. g) -> a = b)")
		(def F lm_clearCall ((P S class) (dummy n a k e v f w set)) wff
			#"A. n A. a A. k A. e A. v A. f A. w (S = lm_ap (lm_prim n) a k /\ (lm_row P n a e v /\ lm_row P n a f w) -> lm_alike e f /\ (e = f -> v = w))")
		(def F lm_clear ((P S class)) wff #"lm_clearName S /\ lm_clearCall P S")

		# -- A class that is no set is not in a pair, as in frontend/sx/baseline/proof/sim-set.scm: its pair is of the empty set and of
		# that of the 2nd part
		(theorem F lnNoP ((p q wff)) #"~p -> ((q <-> p) <-> ~q)"
			'(ibid (exp (mtand anl (mpbid (Lsyl anr anl) anr))) (exp (ibid (exp (sylc absurd (Lsyl anr anl) anr)) (exp (sylc absurd (Lsyl anl anl) anr))))))
		(theorem F lnNotSet ((Z class) (y set)) #"~ xSet Z -> ~ y = Z" '(con3 (mpbid (!! exeqd x1 Teqeq2) (La1i xSetS))))
		(theorem F lnPairAt ((Z class) (c x set) (bound y set)) #"~ xSet Z -> (x ec. pr Z c <-> zEmpty x \/ upair c c x)"
			'(bitrd (La1i (!! xMemC y)) (oreqd (!! aleqd y (Lsyl lnNoP lnNotSet))
				(bitrd (!! aleqd y (bieq2d (Lsyl bior1 lnNotSet))) (La1i (bicom (!! xSingleAt y)))))))
		(theorem F lnEmptyC ((e x set) (bound y set)) #"e =s x -> (zEmpty e <-> zEmpty x)" '(!! aleqd y (noteqd xElem2)))
		(theorem F lnEmptyIs ((e x set) (bound y set)) #"zEmpty e -> (x =s e <-> zEmpty x)"
			'(ibid (exp (mpbid (Lsyl (!! lnEmptyC y) (Lsyl eqcom anr)) anl))
				(exp (Lsyl (!! ax_ext y) (!! iald y (ibid (exp (sylc absurd (Lsyl emptyNo (Lsyl anr anl)) anr)) (exp (sylc absurd (Lsyl emptyNo (Lsyl anl anl)) anr))))))))
		(theorem F lnUpairAt ((a b u x set) (bound y set)) #"upair a b u -> (x es. u <-> x =s a \/ x =s b)"
			'(!! get y (Lsyl bi1 (bieqd elemEq (oreqd eqeq1 eqeq1)))))
		(theorem F lnPairSet ((Z class) (c set) (bound e t u x y set)) #"~ xSet Z -> xSet (pr Z c)"
			`(!! opsUse e (La1i emptySet) (!! opsUse t (La1i pairExists) (!! opsUse u (La1i pairExists)
				(Lsyl (!! iex u) (Lsyl (bi2i (!! df_cleq x)) (!! iald x (bitrd (La1i mMember) (bitrd (Lsyl (!! lnUpairAt y) anr)
					(bitrd (oreqd (Lsyl (!! lnEmptyIs y) ,(at 3 1)) (Lsyl xUpIs (Lsyl anr anl)))
						(bicomd (Lsyl (!! lnPairAt y) ,(up 3)))))))))))))
		(theorem F lnPairOf ((Z class) (r q c set) (bound e y set)) #"pr Z c = pr r q -> xSet Z"
			(let ((no '(sylc absurd (Lsyl emptyNo (Lsyl anr anl)) (mpbird (Lsyl (!! lnUpairAt y) anr) (orld (La1i eqid))))))
				(cases* '(La1i em) 'anr `(!! opsUse e (La1i emptySet)
					,(cases* `(Lsyl (bi1i xMem) (mpbid (Lsyl bCEval ,(up 2)) (mpbird (Lsyl (!! lnPairAt y) (Lsyl anr anl)) (orld anr)))) no no)))))
		(theorem F lnPairIn ((Z J K R T class) (c set) (bound e t u x y w r1 t1 set) (hj #"xSet J") (hk #"xSet K") (hr #"xSet R") (ht #"xSet T"))
			#"pr J (pr Z c) = pr K (pr R T) -> xSet Z"
			(cases* '(La1i em) 'anr
				`(!! opsUse w (Lsyl (!! lnPairSet e t u x y) anr) (!! opsUse r1 (La1i hr) (!! opsUse t1 (La1i ht) (Lsyl (!! lnPairOf e y) (mEqTrd
					,(downs 2 `(mEqTrd (opsSym anr) ,(snd `(xInjD hj xSetS hk (xSetP hr ht) (mEqTrd (sylc xPairEq ,refl anr) ,(up 2))))))
					(sylc xPairEq (opsSym (Lsyl anr anl)) (opsSym anr)))))))))

		# -- Parameters
		(def F local lnBind ((i y set) (dummy x q v a g h set)) wff
			#"E. g (y = lm_bind lm_qEnd lm_nil g g) \/ E. x E. a E. g (y = lm_bind (lm_qRest x) a g (yb_set g x a)) \/ E. x E. q E. v E. a E. g E. h (lm_bind q a (yb_set g x v) h e. i /\ y = lm_bind (lm_qArg x q) (lm_pair v a) g h)")
		(theorem F lnBindC ((i y j x set)) #"i = j /\ y = x -> (lnBind i y <-> lnBind j x)" (proof (by congr)))
		(theorem F lnBindAt ((i y set)) #"iterEdge i y lm_bindRule <-> lnBind i y"
			(with-dummies (n1 n2 n3 n4 n5 n6) `(!! relationAt i1 y1 @ exp @ Lsyl lnBindC (iand ,(eqs 'anl) ,(eqs 'anr)))))
		(theorem F lnBindMore ((r s y set) (bound z set)) #"A. z (z es. r -> z ec. s) /\ lnBind r y -> lnBind s y" (proof (by decide)))
		(theorem F lnBindMono () #"sx_mono lm_bindRule" (grows 'lnBindAt 'lnBindMore))
		(def F local lnSame ((Y X class) (dummy q a g h j set)) wff
			#"A. q A. a A. g A. h A. j (Y = lm_bind q a g h /\ X = lm_bind q a g j -> h = j)")
		(theorem F lnSameC ((Y X Z W class)) #"Y = Z /\ X = W -> (lnSame Y X <-> lnSame Z W)" (proof (by congr)))
		(def F local lnSames ((dummy y x set)) class #"relationClass y x (lnSame y x)")
		(theorem F lnSamesAt ((y x set) (bound q a g h j set))
			#"pr y x e. lnSames <-> A. q A. a A. g A. h A. j (y = lm_bind q a g h /\ x = lm_bind q a g j -> h = j)" (same-in 'lnSameC))
		(theorem F lnBindUse ((q a r b h j set) (G D class))
			#"((lm_bind q a G h e. loWith seq_univ lm_bindRule lnSames /\ sx_ind lm_bindRule (lm_bind r b D j)) /\ xSet G) /\ ((q = r /\ a = b) /\ G = D) -> h = j"
			(let ((is 'anr) (any '(La1i xSetS)))
				(same-of '(bi1i (!! lnSamesAt q1 a1 g1 h1 j1))
					`(Lsyl loUse (iand ,(fst (fst 'anl))
							(mpbird (Lsyl sx_indCong (sylc xPairEq (sylc xPairEq ,(fst (fst is)) ,(snd (fst is))) (sylc xPairEq ,(snd is) ,refl))) ,(snd (fst 'anl)))))
					'(q1 a1 g1 h1 j1) (list any any (snd 'anl) any any) '((q1 . a1) g1 . h1) '((q1 . a1) g1 . j1) 'h1 'j1)))
		(theorem F lnBindOut ((i j y x set) (bound q a g h k z u set))
			#"((A. z (z es. i -> z ec. loWith seq_univ lm_bindRule lnSames) /\ lnBind i y) /\ (A. u (u es. j -> u ec. sxuOf lm_bindRule) /\ lnBind j x)) /\ (y = lm_bind q a g h /\ x = lm_bind q a g k) -> h = k"
			(proof (by decide lnBindUse)))
		(theorem F lnBindOnce ((Y class)) #"sx_ind lm_bindRule Y -> Y e. loWith seq_univ lm_bindRule lnSames"
			`(!! loOnce i j x y z u lnBindMono (La1i seq_univAt)
				,(same-out 'lnBindAt '(bi2i (!! lnSamesAt q a g h k)) '(q a g h k) '(!! lnBindOut q a g h k z u))))
		(theorem F lnBinds ((q a h j set) (G class)) #"xSet G -> lm_binds q a G h /\ lm_binds q a G j -> h = j"
			`(exp (Lsyl lnBindUse (iand (iand (iand (Lsyl lnBindOnce ,(fst 'anr)) ,(snd 'anr)) anl) (iand (iand ,refl ,refl) ,refl)))))
		(theorem F lnBindsSet ((q a h set) (G class) (bound i x j y z u set)) #"lm_binds q a G h -> xSet G"
			(let ((from (λ (k t is) `(Lsyl (!! lnPairIn d1 d2 d3 d4 d5 d6 d7 d8 (xSetP xSetS xSetS) ,(tset k) xSetS ,t) ,(tr2 (down '(Lsyl anr anl)) is)))))
				`(Lsyl
					(!! loInv2 i j x y z u lnBindMono
						,(open '(Lsyl (bi1i lnBindAt) (Lsyl anl anl))
							(list '(g1) (from '((0 . 0) 0 . 0) 'xSetS 'anr))
							(list '(x1 a1 g1) (from '((1 . x1) . a1) '(smSetSet xSetS (xSetP xSetS xSetS)) 'anr))
							(list '(x1 q1 v1 a1 g1 h1) (from '((2 x1 . q1) 2 v1 . a1) 'xSetS '(Lsyl anr anr)))))
					(iand Lid Lid))))
		(theorem F pub lm_bindsOnce ((q a h j set) (G class)) #"lm_binds q a G h /\ lm_binds q a G j -> h = j"
			'(sylc lnBinds (Lsyl (!! lnBindsSet i1 x1 j1 y1 z1 u1) anl) Lid))

		# -- What the 2nd step from a state is. The names of a rule, with 1 behind, are sets
		(define (one x) (string->symbol (str x "1")))
		(define (state key) (let ((t (caddr (rule-of key)))) (fill t (map (λ (x) (cons x (list 'the (one x) 'xSetS))) '(x a b c f q r g h j v k)))))
		(define (new next f rest) (tr rest (cong next (λ (x) (sym (f x))))))
		(define (second key next) (invert (state key) (λ (f rest) `(iand ,(at 3 2) ,(new next f rest)))))
		(theorem F lnValues ((P class) (s o z a1 k1 set)) #"s = lm_ap lm_values a1 k1 /\ lm_go P s o z -> o = mz /\ z = lm_rt a1 k1" (second 'values '(1 a . k)))
		(theorem F lnCwv ((P class) (s o z f1 b1 k1 set))
			#"s = lm_ap lm_cwv (lm_pair f1 (lm_one b1)) k1 /\ lm_go P s o z -> o = mz /\ z = lm_ap f1 lm_nil (pr (lm_kRecv b1) k1)"
			(second 'cwv '(2 f (0 . 0) (4 . b) . k)))
		(theorem F lnRecv ((P class) (s o z v1 f1 k1 set)) #"s = lm_rt v1 (pr (lm_kRecv f1) k1) /\ lm_go P s o z -> o = mz /\ z = lm_ap f1 v1 k1"
			(second 'rrecv '(2 f v . k)))
		(theorem F lnApply ((P class) (s o z f1 a1 k1 set)) #"s = lm_ap lm_apply (lm_pair f1 (lm_one a1)) k1 /\ lm_go P s o z -> o = mz /\ z = lm_ap f1 a1 k1"
			(invert (state 'apply) (λ (f rest) `(iand ,(at 3 2) ,(new '(2 f a . k) f (snd rest))))))
		(theorem F lnVar ((P class) (s o z x1 g1 k1 set) (bound w set))
			#"s = lm_ev (lm_var x1) g1 k1 /\ lm_go P s o z -> o = mz /\ E. w (pr x1 w e. g1 /\ z = lm_rt (lm_one w) k1)"
			(invert (state 'var)
				(λ (f rest)
					`(iand ,(at 3 2) (!! xPut w xSetS (iand
						(sylc xElR ,(sym (down (f 'g))) (sylc xElL (sylc xPairEq ,(sym (down (f 'x))) ,(sym 'anr)) ,(down (fst rest))))
						,(tr (down (snd rest)) `(sylc xPairEq ,refl (sylc xPairEq (sylc xPairEq ,refl (sylc xPairEq ,(sym 'anr) ,refl)) ,(sym (down (f 'k))))))))))))
		(theorem F lnIf ((P class) (s o z v1 b1 c1 g1 k1 set))
			#"s = lm_rt (lm_one v1) (pr (lm_kIf b1 c1 g1) k1) /\ lm_go P s o z -> o = mz /\ (~ v1 = lm_false /\ z = lm_ev b1 g1 k1 \/ v1 = lm_false /\ z = lm_ev c1 g1 k1)"
			(invert (state 'rif)
				(λ (f rest)
					(let ((g (λ (x) (down (f x)))))
						`(iand ,(at 3 2)
							,(cases* rest
								`(orld (iand (mtbird (Lsyl Teqeq1 ,(g 'v)) ,(fst 'anr)) ,(new '(0 b g . k) g (snd 'anr))))
								`(orrd (iand ,(tr (g 'v) (fst 'anr)) ,(new '(0 c g . k) g (snd 'anr))))))))))
		(theorem F lnClo ((P class) (s o z q1 b1 r1 g1 a1 k1 set) (bound w set))
			#"s = lm_ap (lm_clo q1 b1 r1 g1) a1 k1 /\ lm_go P s o z -> o = mz /\ E. w (lm_binds q1 a1 (lm_recEnv r1 g1) w /\ z = lm_ev b1 w k1)"
			(invert (state 'clo)
				(λ (f rest)
					(let ((f (λ (x) (if (eq? x 'h) 'anr (down (f x))))))
						`(iand ,(at 3 2) (!! xPut w xSetS (iand
							(mpbird (Lsyl lmBindsC (iand (iand ,(f 'q) ,(f 'a)) (iand (Lsyl lmRecC (iand ,(f 'r) ,(f 'g))) ,(f 'h)))) ,(down (fst rest)))
							,(new '(0 b h . k) f (down (snd rest))))))))))
		(theorem F lnRowIs ((P N A M B E V W class)) #"(N = M /\ A = B) /\ V = W -> (lm_row P N A E V <-> lm_row P M B E W)" (proof (by congr)))
		(def F local lnEnds ((V T K class)) wff #"V = mz /\ T = mz \/ ~ V = mz /\ T = lm_rt V K")
		(theorem F lnEndsC ((V W T K H class)) #"V = W /\ K = H -> (lnEnds V T K <-> lnEnds W T H)" (proof (by congr)))
		(theorem F lnPrim ((P class) (s o z n1 a1 k1 set) (bound w set))
			#"s = lm_ap (lm_prim n1) a1 k1 /\ lm_go P s o z -> E. w (lm_row P n1 a1 o w /\ lnEnds w z k1)"
			(let ((st '(2 (6 . (the n1 xSetS)) (the a1 xSetS) . (the k1 xSetS))))
				(el 'anr
					(el-or
						(list
							`(xAnd ,(el-or (map
									(λ (g) (el-ex (car g) (el-or (map (λ (r) (el-ex (cadr r) (leaf (clashed (meet st (caddr r) (tr2 (up 3) (fst 'anr))))))) (cdr g)))))
									groups)))
							(el-ex '(n a v k)
								(leaf
									(lets ((l (meet st '(2 (6 . n) a . k) (tr2 (up 2) (fst (fst 'anr))))) (is (λ (x) (sym (down (cdr (assq x l)))))))
										`(!! xPut w xSetS (iand
											(mpbird (Lsyl lnRowIs (iand (iand ,(is 'n) ,(is 'a)) anr)) ,(down (snd (fst 'anr))))
											(mpbird (Lsyl lnEndsC (iand anr ,(is 'k))) ,(down (snd 'anr)))))))))))))

		# -- 2 steps from 1 state
		(theorem F lnRowC ((P S N A K E V O W n a k e v f w class))
			#"(((n = N /\ a = A) /\ k = K) /\ (e = E /\ v = V)) /\ (f = O /\ w = W) -> ((S = lm_ap (lm_prim n) a k /\ (lm_row P n a e v /\ lm_row P n a f w) -> lm_alike e f /\ (e = f -> v = w)) <-> (S = lm_ap (lm_prim N) A K /\ (lm_row P N A E V /\ lm_row P N A O W) -> lm_alike E O /\ (E = O -> V = W)))"
			(proof (by congr)))
		(theorem F lnRows ((P class) (s n1 a1 k1 e1 v1 o1 w1 set))
			#"lm_clear P s -> (s = lm_ap (lm_prim n1) a1 k1 /\ (lm_row P n1 a1 e1 v1 /\ lm_row P n1 a1 o1 w1) -> lm_alike e1 o1 /\ (e1 = o1 -> v1 = w1))"
			(inst '(n a k e v f w) '(n1 a1 k1 e1 v1 o1 w1) 'anr
				(λ (h) `(mpbid (Lsyl lnRowC (iand (iand (iand (iand ,(at 7 1) ,(at 7 2)) ,(at 7 3)) (iand ,(at 7 4) ,(at 7 5))) (iand ,(at 7 6) ,(at 7 7)))) ,h))))
		(theorem F lnSilent ((e o t z set)) #"(e = mz /\ o = mz) /\ t = z -> lm_alike e o /\ (e = o -> t = z)"
			(with-dummies (d1 d2 d3) `(iand (orld (orld ,(to (fst 'anl) (snd 'anl)))) (exp ,(down 'anr)))))
		(theorem F lnEndsOnce ((v w t z k l set)) #"(lnEnds v t k /\ lnEnds w z l) /\ (v = w /\ k = l) -> t = z"
			(lets ((v= (fst 'anr)) (d2 (λ (p) (downs 2 p))))
				(cases* (fst 'anl)
					(cases* (down (snd 'anl)) (to (snd (down 'anr)) (snd 'anr))
						`(sylc absurd ,(fst 'anr) ,(tr2 (d2 v=) (fst (down 'anr)))))
					(cases* (down (snd 'anl)) `(sylc absurd ,(fst (down 'anr)) ,(tr (d2 v=) (fst 'anr)))
						(to (snd (down 'anr)) (tr (snd 'anr) `(sylc xPairEq ,refl (sylc xPairEq ,(sym (d2 v=)) ,(sym (d2 (snd 'anr)))))))))))
		(theorem F lnGoOnce ((P class) (s e t o z set)) #"lm_clear P s /\ (lm_go P s e t /\ lm_go P s o z) -> lm_alike e o /\ (e = o -> t = z)"
			(lets
				((go2 (snd (snd (up 2)))) (s= (fst 'anr)) (t= (snd 'anr)) (V 'xSetS)
					(silent (λ (o= same) `(Lsyl lnSilent (iand (iand ,(at 2 1) ,o=) ,same))))
					# by TWO, what the 2nd step is
					(plain (λ (two t=) (note two (list 'Lsyl 'lnSilent `(iand (iand ,(at 3 1) ,(fst 'anr)) ,(to (down t=) (snd 'anr)))))))
					(by (λ (lemma . sets) (plain `(mpbid (Lsyl (,lemma ,@sets) ,s=) ,go2) t=)))
					# G -> Q from P: G -> A /\ E. X B, by BODY with A and B behind G
					(behind (λ (p x body) (el p `(xAnd ,(el-ex (list x) (leaf body))))))
					(of (λ (lemma) (plain `(Lsyl ,lemma (iand ,s= ,go2)) t=)))
					(cases
						(list
							(cons 'var
								(behind `(Lsyl (!! lnVar w) (iand ,s= ,go2)) 'w
									(lets ((r (at 4 2)) (a= `(Lmpd (iand ,(fst r) (iand ,(fst (snd r)) ,(fst 'anr)))
											,(fold (λ (p x) `(Lsyl (!! eal ,x) ,p)) (fst (fst (up 4))) '(x g k a w)))))
										`(Lsyl lnSilent (iand (iand ,(at 4 1) ,(at 4 3))
											,(tr (snd (snd r)) (to `(sylc xPairEq ,refl (sylc xPairEq (sylc xPairEq ,refl (sylc xPairEq ,a= ,refl)) ,refl)) (snd 'anr))))))))
							(cons 'const (by 'lmConst V V V)) (cons 'lam (by 'lmLam V V V V)) (cons 'rec (by 'lmRec V V V V)) (cons 'if (by 'lmIf V V V V V))
							(cons 'call (by 'lmCall V V V)) (cons 'end (by 'lmEnd V V)) (cons 'arg (by 'lmArg V V V V))
							(cons 'rcall
								(plain
									`(mpbid (Lsyl (lmRtCall ,V ,V ,V)
											,(tr s= `(sylc xPairEq ,refl (sylc xPairEq (sylc xPairEq ,refl (sylc xPairEq ,(fst t=) ,refl)) ,refl)))) ,go2)
									(snd t=)))
							(cons 'rif
								(note `(Lsyl lnIf (iand ,s= ,go2))
									(let ((end `(Lsyl lnSilent (iand (iand ,(at 5 1) ,(fst (at 5 3))) ,(to (snd (at 5 4)) (snd 'anr)))))
											(not (λ (p q) `(sylc absurd ,(fst p) ,(fst q)))))
										(cases* (down t=)
											(cases* (snd (at 2 1)) end (not (at 2 1) 'anr))
											(cases* (snd (at 2 1)) (not 'anr (at 2 1)) end)))))
							(cons 'rarg (by 'lmRtArg V V V V)) (cons 'rrest (by 'lmRtRest V V V)) (cons 'rrecv (of 'lnRecv))
							(cons 'clo
								(behind `(Lsyl (!! lnClo w) (iand ,s= ,go2)) 'w
									`(Lsyl lnSilent (iand (iand ,(at 4 1) ,(at 4 3))
										,(tr (snd (snd (at 4 2)))
											(to `(sylc xPairEq ,refl (sylc xPairEq ,refl (sylc xPairEq (Lsyl lm_bindsOnce (iand ,(fst (snd (at 4 2))) ,(fst 'anr))) ,refl)))
												(snd 'anr)))))))
							(cons 'cont (by 'lmCont V V V)) (cons 'values (of 'lnValues)) (cons 'callcc (by 'lmCallcc V V)) (cons 'cwv (of 'lnCwv))
							(cons 'apply (plain `(Lsyl lnApply (iand ,s= ,go2)) (snd t=))))))
				(el (fst 'anr)
					(el-or
						(list
							`(xAnd ,(el-or (map
									(λ (g) (el-ex (car g) (el-or (map (λ (r) (el-ex (cadr r) (leaf (cdr (assq (car r) cases))))) (cdr g)))))
									groups)))
							(el-ex '(n a v k)
								(leaf
									(open `(Lsyl (!! lnPrim w) (iand ,(fst (fst 'anr)) ,(snd (snd (up 1)))))
										(list '(w)
											(note `(Lmpd (iand ,(fst (fst (at 2 1))) (iand ,(snd (fst (at 2 1))) ,(fst 'anr))) (Lsyl lnRows ,(fst (up 2))))
												`(iand ,(fst 'anr)
													(exp (Lsyl lnEndsOnce (iand (iand ,(snd (at 4 1)) ,(snd (at 4 2))) (iand (Lmpd anr ,(snd (at 4 3))) ,refl)))))))))))))))
		(def F local lnGoes ((P S class) (dummy g w set)) wff #"E. g E. w lm_go P S g w")
		(theorem F lnNoGo ((P class) (s e t set) (Q wff)) #"~ lnGoes P s /\ lm_go P s e t -> Q"
			`(sylc absurd anl (!! xPut g1 xSetS (!! xPut w1 xSetS (mpbird (Lsyl lmGoC (iand (iand ,refl ,(at 2 1)) anr)) (Lsyl anr ,(up 2)))))))
		(theorem F lnErrorIs ((P class) (s e t set) (bound f u m n set))
			#"lmErr P s e t -> (~ s = mz /\ ~ E. f E. u lm_go P s f u) /\ (E. m E. n (bytes_seq m n /\ e = lm_err m) /\ t = mz)" 'Lid)
		(theorem F lnMessage ((e set) (bound m n k set)) #"E. m E. n (bytes_seq m n /\ e = lm_err m) -> E. k e = lm_err k"
			(el-ex '(m n) `(!! xPut k xSetS ,(tr (down 'anr) `(sylc xPairEq ,refl ,(sym 'anr))))))
		(theorem F lnError ((P class) (s e t set) (bound m set)) #"lmErr P s e t -> (~ lnGoes P s /\ E. m e = lm_err m) /\ t = mz"
			'(Lsyl (iand (iand (Lsyl anr anl) (Lsyl (!! lnMessage m1 n1 m) (Lsyl anl anr))) (Lsyl anr anr)) (!! lnErrorIs f1 u1 m1 n1)))
		(def F lm_choice ((P S E F class) (dummy g w m set)) wff
			#"lm_alike E F \/ ~ E. g E. w lm_go P S g w /\ (E. m E = lm_err m /\ E. m F = lm_err m)")
		(theorem F lnStepOnce ((P class) (s e t o z set) (bound m set))
			#"lm_clear P s /\ (pr s (pr e t) e. lm_step P /\ pr s (pr o z) e. lm_step P) -> (lm_alike e o \/ ~ lnGoes P s /\ (E. m e = lm_err m /\ E. m o = lm_err m)) /\ (e = o -> t = z)"
			(lets
				((step (λ (p) `(mpbid (Lsyl (lmStepAt xSetS) ,refl) ,p))) (error (λ (p) `(Lsyl (!! lnError m) ,p)))
					(stuck (λ (p) (fst (fst (error p))))) (message (λ (p) (snd (fst (error p))))))
				(cases* (step (fst 'anr))
					(cases* (step (snd (down 'anr)))
						`(Lsyl (anim1 orl) (Lsyl lnGoOnce (iand ,(fst (up 2)) (iand ,(at 2 1) ,(at 2 2)))))
						`(Lsyl lnNoGo (iand ,(stuck 'anr) ,(at 2 1))))
					(cases* (step (snd (down 'anr)))
						`(Lsyl lnNoGo (iand ,(stuck (at 2 1)) anr))
						`(iand (orrd (iand ,(stuck 'anr) (iand ,(message (at 2 1)) ,(message (at 2 2)))))
							(exp ,(down (to (snd (error (at 2 1))) (snd (error (at 2 2)))))))))))
		(theorem F pub lm_stepOnce ((P class) (s e t o z set))
			#"lm_clear P s /\ (pr s (pr e t) e. lm_step P /\ pr s (pr o z) e. lm_step P) -> lm_choice P s e o /\ (e = o -> t = z)" '(!! lnStepOnce m1))

		# -- 2 runs from 1 start
		(def F lm_gets ((P class) (x y set)) wff #"io_chain x (run_step (lm_step P)) y")
		(def F lm_allClear ((P class) (x set) (dummy y s h set)) wff #"A. y A. s A. h (lm_gets P x y /\ y = pr s h -> lm_clear P s)")
		(def F lm_part ((P class) (x y z set) (dummy v p q s h a t b u set)) wff
			#"E. v E. p E. q E. s E. h E. a E. t E. b E. u (((lm_gets P x v /\ v = pr s h) /\ (lm_choice P s a b /\ ~ a = b)) /\ ((p = pr t (pr a h) /\ lm_gets P p y) /\ (q = pr u (pr b h) /\ lm_gets P q z)))")
		(theorem F lnGetsTo ((P class) (x y z set)) #"y = z -> (lm_gets P x y <-> lm_gets P x z)" '(Lsyl ioRC (bi1i mSetEq)))
		(theorem F lnGetsFrom ((P class) (x y z set)) #"x = y -> (lm_gets P x z <-> lm_gets P y z)" '(!! exeqd n1 (Lsyl foldInit (bi1i mSetEq))))
		(theorem F lnGets0 ((P class) (x y set)) #"y = x -> lm_gets P x y" 'ioR0)
		(theorem F lnGets1 ((P class) (x v y set)) #"lm_gets P x v /\ iterEdge v y (run_step (lm_step P)) -> lm_gets P x y" 'ioRS)
		(theorem F lnClearS ((P class) (s t set)) #"s = t -> (lm_clear P s <-> lm_clear P t)" (proof (by congr)))
		(theorem F lnClearC ((P class) (x y s h Y S H set))
			#"(y = Y /\ s = S) /\ h = H -> ((lm_gets P x y /\ y = pr s h -> lm_clear P s) <-> (lm_gets P x Y /\ Y = pr S H -> lm_clear P S))"
			`(imeqd (aneqd (Lsyl lnGetsTo ,(fst 'anl)) (bitrd (Lsyl Teqeq1 ,(fst 'anl)) (Lsyl Teqeq2 (sylc xPairEq ,(snd 'anl) anr))))
				(Lsyl lnClearS ,(snd 'anl))))
		(theorem F lnClearAt ((P class) (x v s h set)) #"lm_allClear P x -> (lm_gets P x v /\ v = pr s h -> lm_clear P s)"
			(inst '(y1 s1 h1) '(v s h) 'Lid (λ (p) `(mpbid (Lsyl lnClearC (iand (iand ,(at 3 1) ,(at 3 2)) ,(at 3 3))) ,p))))
		(theorem F lnChoiceIs ((P class) (s e o set) (bound g w m set))
			#"lm_choice P s e o -> lm_alike e o \/ ~ E. g E. w lm_go P s g w /\ (E. m e = lm_err m /\ E. m o = lm_err m)" 'Lid)
		(theorem F lnChoiceC ((P class) (s a b e o set)) #"a = e /\ b = o -> (lm_choice P s a b /\ ~ a = b <-> lm_choice P s e o /\ ~ e = o)" (proof (by congr)))
		(theorem F lnAlike0 ((e o set)) #"lm_alike e o /\ e = mz -> o = mz" (proof (by decide)))
		(theorem F lnAlike1 ((e o set)) #"lm_alike e o /\ o = mz -> e = mz" (proof (by decide)))
		(theorem F lnError0 ((e set) (Q wff) (bound m set)) #"E. m e = lm_err m /\ e = mz -> Q"
			`(imp ,(el-ex '(m) `(exp (sylc absurd (La1i (xPairNe ,(num-set 1))) ,(tr2 'anl 'anr))))))
		# a choice is between 2 events, so no step without an event is part of one
		(theorem F lnNotMz ((P class) (s e o set)) #"lm_choice P s e o /\ ~ e = o -> ~ e = mz /\ ~ o = mz"
			(lets
				((is '(Lsyl (!! lnChoiceIs g1 w1 m1) (Lsyl anl anl))) (no (λ (p) `(Lsyl inot (exp ,p))))
					(same (λ (p q) `(sylc absurd (Lsyl anr ,(up 2)) ,(to p q)))))
				`(iand
					,(no (cases* is (same (down 'anr) `(Lsyl lnAlike0 (iand anr ,(down 'anr))))
							`(Lsyl (!! lnError0 m1) (iand ,(fst (snd 'anr)) ,(down 'anr)))))
					,(no (cases* is (same `(Lsyl lnAlike1 (iand anr ,(down 'anr))) (down 'anr))
							`(Lsyl (!! lnError0 m1) (iand ,(snd (snd 'anr)) ,(down 'anr))))))))
		(def F local lnAdds ((E H K class)) wff #"E = mz /\ K = H \/ ~ E = mz /\ K = pr E H")
		(theorem F lnAddsNew ((e h k set)) #"lnAdds e h k /\ ~ e = mz -> k = pr e h"
			(cases* 'anl `(sylc absurd ,(at 2 1) ,(fst 'anr)) (snd 'anr)))
		(theorem F lnAddsOnce ((e o h k l set)) #"(lnAdds e h k /\ lnAdds o h l) /\ e = o -> k = l"
			(cases* (fst 'anl)
				(cases* (down (snd 'anl)) (to (snd (down 'anr)) (snd 'anr)) `(sylc absurd ,(fst 'anr) ,(tr2 (at 3 1) (fst (at 3 2)))))
				(cases* (down (snd 'anl)) `(sylc absurd ,(fst (down 'anr)) ,(tr (at 3 1) (fst 'anr)))
					(to (snd (down 'anr)) (tr (snd 'anr) `(sylc xPairEq ,(sym (at 3 1)) ,refl))))))
		(theorem F lnTwo ((P class) (s e o h t u k l set) (bound a b set))
			#"(lm_choice P s e o /\ (e = o -> t = u)) /\ (lnAdds e h k /\ lnAdds o h l) -> (t = u /\ k = l) \/ E. a E. b ((lm_choice P s a b /\ ~ a = b) /\ (k = pr a h /\ l = pr b h))"
			(cases* '(La1i em)
				`(orld (iand (Lmpd anr ,(snd (fst 'anl))) (Lsyl lnAddsOnce (iand ,(snd 'anl) anr))))
				`(orrd ,(note `(iand ,(fst (fst 'anl)) anr)
					(note '(Lsyl lnNotMz anr)
						`(!! xPut a xSetS (!! xPut b xSetS
							(iand (mpbird (Lsyl lnChoiceC (iand ,(at 2 1) ,(at 2 2))) ,(down (down (down 'anr))))
								,(let ((h (snd (up 5))))
									`(iand
										,(tr `(Lsyl lnAddsNew (iand ,(fst h) ,(fst (at 3 1)))) `(sylc xPairEq ,(sym (at 2 1)) ,refl))
										,(tr `(Lsyl lnAddsNew (iand ,(snd h) ,(snd (at 3 1)))) `(sylc xPairEq ,(sym (at 2 2)) ,refl))))))))))))
		(theorem F lnTakeTwo ((P class) (s h t k u l set) (bound a b set))
			#"(lm_clear P s /\ ioTake (lm_step P) s h t k) /\ ioTake (lm_step P) s h u l -> (t = u /\ k = l) \/ E. a E. b ((lm_choice P s a b /\ ~ a = b) /\ (k = pr a h /\ l = pr b h))"
			(let ((stuck '(sylc absurd (La1i lm_noUb) (Lsyl anl anr))))
				(open (snd 'anl)
					(list '(e1) (cases* 'anr
						(open (snd (up 2))
							(list '(o1) (cases* 'anr
								`(Lsyl (!! lnTwo a b) (iand (Lsyl lm_stepOnce (iand ,(fst (fst (up 4))) (iand ,(fst (at 4 2)) ,(fst (at 4 4))))) (iand ,(snd (at 4 2)) ,(snd (at 4 4)))))
								stuck)))
						stuck)))))
		(define part-names '(v1 p1 q1 s1 h1 a1 t1 b1 u1))
		(theorem F lnPartNew ((P class) (x v w t z set))
			#"((lm_allClear P x /\ lm_gets P x v) /\ (iterEdge v w (run_step (lm_step P)) /\ iterEdge v t (run_step (lm_step P)))) /\ lm_gets P t z -> lm_gets P w z \/ lm_part P x w z"
			(open `(Lsyl ioRunAt ,(fst (snd 'anl)))
				(list '(s1 h1 t1 k1)
					(open `(Lsyl ioRunAt ,(down (snd (snd 'anl))))
						(list '(s2 h2 u1 l1)
							(lets ((g (up 2)) (one (at 2 1)) (two 'anr) (same `(xInjD xSetS xSetS xSetS xSetS ,(tr2 (fst (fst one)) (fst (fst two)))))
									(again `(mpbird (Lsyl ioStepC ,same) ,(snd two)))
									(clear `(Lmpd (iand ,(snd (fst (fst g))) ,(fst (fst one))) (Lsyl lnClearAt ,(fst (fst (fst g)))))))
								(open `(Lsyl (!! lnTakeTwo a1 b1) (iand (iand ,clear ,(snd one)) ,again))
									(list '()
										`(orld (mpbid (Lsyl lnGetsFrom ,(to (down (snd (fst two))) (tr (down (snd (fst one))) (list 'sylc 'xPairEq (fst 'anr) (snd 'anr))))) ,(snd (up 3)))))
									(list '(a1 b1)
										`(orrd (!! xPut v1 xSetS (!! xPut p1 xSetS (!! xPut q1 xSetS
											,(lets ((g (up 6)) (is (at 6 3)) (one (at 6 1)) (two (at 6 2)))
												(ex '(s1 h1 a1 t1 b1 u1)
													`(iand
														(iand (iand (mpbird (Lsyl lnGetsTo ,(at 6 4)) ,(snd (fst (fst g)))) ,(tr (at 6 4) (fst (fst one)))) ,(fst is))
														(iand
															(iand ,(tr (at 6 5) (tr (snd (fst one)) `(sylc xPairEq ,refl ,(fst (snd is))))) (Lsyl lnGets0 ,(sym (at 6 5))))
															(iand ,(tr (at 6 6) (tr (snd (fst two)) `(sylc xPairEq ,refl ,(snd (snd is)))))
																(mpbird (Lsyl lnGetsFrom ,(at 6 6)) ,(snd g)))))))))))))))))))
		(theorem F lnPartOn ((P class) (x v w z set)) #"lm_part P x v z /\ iterEdge v w (run_step (lm_step P)) -> lm_part P x w z"
			(open 'anl (list part-names (ex part-names
				`(iand ,(fst 'anr) (iand (iand ,(fst (fst (snd 'anr))) (Lsyl lnGets1 (iand ,(snd (fst (snd 'anr))) ,(snd (up 1))))) ,(snd (snd 'anr))))))))
		(def F local lnComp ((P class) (x z y set)) wff #"(lm_gets P y z \/ lm_gets P z y) \/ lm_part P x y z")
		(theorem F lnCompStep ((P class) (x z v w set))
			#"((lm_allClear P x /\ lm_gets P x v) /\ lnComp P x z v) /\ iterEdge v w (run_step (lm_step P)) -> lnComp P x z w"
			(open (snd 'anl)
				(list '()
					(cases* 'anr
						(open '(Lsyl (!! io_chainHead t1) anr)
							(list '() `(orld (orrd (Lsyl lnGets1 (iand (Lsyl lnGets0 ,(sym 'anr)) ,(snd (up 3)))))))
							(list '(t1)
								(cases* `(Lsyl lnPartNew (iand (iand ,(fst (fst (up 3))) (iand ,(snd (up 3)) ,(fst 'anr))) ,(snd 'anr))) '(orld (orld anr)) '(orrd anr))))
						`(orld (orrd (Lsyl lnGets1 (iand anr ,(snd (up 2))))))))
				(list '() `(orrd (Lsyl lnPartOn (iand anr ,(snd (up 1))))))))
		(def F local lnWith ((P class) (x z set) (dummy y set)) class #"{y | lm_gets P x y /\ lnComp P x z y}")
		(theorem F lnCompC ((P class) (x z y w set)) #"y = w -> (lnComp P x z y <-> lnComp P x z w)"
			`(oreqd (oreqd lnGetsFrom lnGetsTo) ,(all part-names '(aneq2d (aneq1d (aneq2d lnGetsTo))))))
		(theorem F lnWithAt ((P class) (x z y set)) #"y ec. lnWith P x z <-> lm_gets P x y /\ lnComp P x z y"
			'(!! mBeta u1 (aneqd ioRC (Lsyl lnCompC (bi2i mSetEq)))))
		(theorem F lnWithStep ((G wff) (P class) (x z v w set) (h #"G -> lm_allClear P x"))
			#"(G /\ v ec. lnWith P x z) /\ iterEdge v w (run_step (lm_step P)) -> w ec. lnWith P x z"
			(let ((in '(Lsyl (bi1i lnWithAt) (Lsyl anr anl))))
				`(Lsyl (bi2i lnWithAt) (iand (Lsyl lnGets1 (iand ,(fst in) anr)) (Lsyl lnCompStep (iand (iand (iand (Lsyl h (Lsyl anl anl)) ,(fst in)) ,(snd in)) anr))))))
		(theorem F pub lm_runsOnce ((P class) (x y z set))
			#"lm_allClear P x -> lm_gets P x y /\ lm_gets P x z -> (lm_gets P y z \/ lm_gets P z y) \/ lm_part P x y z"
			`(exp (Lsyl (Lsyl anr (bi1i lnWithAt)) (Lsyl (!! ioInd v1 w1 (lnWithStep Lid)) (iand (iand anl
				(Lsyl (bi2i lnWithAt) (iand (Lsyl lnGets0 ,refl) (orld (orld ,(snd 'anr)))))) ,(fst 'anr))))))
		(theorem F lnEndGo ((P class) (s e t set) (Q wff)) #"s = mz /\ lm_go P s e t -> Q" (invert 0 #false))
		(theorem F lnEndStop ((P class) (y z h set)) #"lm_gets P y z /\ y = pr mz h -> z = y"
			(open '(Lsyl (!! io_chainHead t1) anl)
				(list '() 'anr)
				(list '(t1)
					(open `(Lsyl ioRunAt ,(fst 'anr))
						(list '(s1 h1 u1 k1)
							(note (fst `(xInjD xSetS xSetS ,(num-set 0) xSetS ,(tr2 (fst (fst 'anr)) (snd (up 2)))))
								(open (snd (at 2 1))
									(list '(e1)
										(cases* 'anr
											(cases* `(mpbid (Lsyl (lmStepAt xSetS) ,refl) ,(fst 'anr))
												`(Lsyl lnEndGo (iand ,(at 4 1) anr))
												`(sylc absurd ,(fst (fst '(Lsyl (!! lnErrorIs f2 u2 m2 n2) anr))) ,(at 4 1)))
											'(sylc absurd (La1i lm_noUb) (Lsyl anl anr)))))))))))
		(theorem F pub lm_endsOnce ((P class) (x y z h j set))
			#"lm_allClear P x -> lm_gets P x y /\ lm_gets P x z -> y = pr mz h /\ z = pr mz j -> h = j \/ lm_part P x y z"
			(let ((same (λ (p) `(orld ,(snd `(xInjD ,(num-set 0) xSetS ,(num-set 0) xSetS ,p))))) (y= (fst (at 3 1))) (z= (snd (at 3 1))))
				`(exp (exp ,(cases* '(Lsyl (imp lm_runsOnce) anl)
					(cases* 'anr
						(same (tr2 y= (tr (sym `(Lsyl lnEndStop (iand anr ,y=))) z=)))
						(same (tr2 y= (tr `(Lsyl lnEndStop (iand anr ,z=)) z=))))
					'(orrd anr))))))))
