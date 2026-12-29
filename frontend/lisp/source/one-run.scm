# The machine has 1 next state for each event, and a choice of events only in the tables, in the messages of errors and in giving up
(define-library (frontend lisp source one-run)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset meet clashed inst)
		(rename (only (frontend lisp source steps) groups inst rule-of cong invert) (inst fill))
		(only (frontend lisp source once) grows same-out same-of same-in)
		(only (frontend lisp source machine) flat)
		(prefix (only (frontend lisp source text) F) frontend/lisp/source/text:)
		(prefix (only (frontend sx text unique) F) frontend/sx/text/unique:)
		(prefix (only (frontend sx source example) F) frontend/sx/source/example:)
		(prefix (only (frontend lisp source example) F) frontend/lisp/source/example:)
		(prefix (only (frontend lisp source once) F)frontend/lisp/source/once:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/source/one-run"))
		(import-unit F frontend/lisp/source/text:F)
		(import-unit F frontend/sx/text/unique:F)
		(import-unit F frontend/sx/source/example:F)
		(import-unit F frontend/lisp/source/example:F)
		(import-unit F frontend/lisp/source/once:F)
		(def F lm_isRead ((E class) (dummy s set)) wff #"E. s E = lm_in s \/ E = lm_inFailed")
		(def F lm_alike ((E F class) (dummy s t u n x v w set)) wff
			(flat #"((E = F \/ E. s E. t E. u (E = lm_out s t /\ F = lm_out s u)) \/ (lm_isRead E /\ lm_isRead F)) \/
				E. n E. x E. v E. w (E = lm_asked n x v /\ F = lm_asked n x w)"))
		(def F lm_row ((P N A E V class)) wff #"pr N (pr A (pr E V)) e. P")
		(def F lm_clearTable ((P class) (dummy n a e v f w set)) wff
			#"A. n A. a A. e A. v A. f A. w (lm_row P n a e v /\ lm_row P n a f w -> (lm_alike e f /\ (e = f -> v = w)) /\ ~ e = lm_gaveUp)")
		(def F lm_clearName ((S class) (dummy x g k a b set)) wff
			#"A. x A. g A. k A. a A. b (S = lm_ev (lm_var x) g k /\ (pr x a e. g /\ pr x b e. g) -> a = b)")

		# -- A class that is no set is not in a pair: its pair is of the empty set and of that of the 2nd part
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
		(theorem F lnValues ((P O class) (s o z a1 k1 set)) #"s = lm_ap lm_values a1 k1 /\ lm_go P O s o z -> o = mz /\ z = lm_rt a1 k1" (second 'values '(1 a . k)))
		(theorem F lnCwv ((P O class) (s o z f1 b1 k1 set))
			#"s = lm_ap lm_cwv (lm_pair f1 (lm_one b1)) k1 /\ lm_go P O s o z -> o = mz /\ z = lm_ap f1 lm_nil (pr (lm_kRecv b1) k1)"
			(second 'cwv '(2 f (0 . 0) (4 . b) . k)))
		(theorem F lnRecv ((P O class) (s o z v1 f1 k1 set)) #"s = lm_rt v1 (pr (lm_kRecv f1) k1) /\ lm_go P O s o z -> o = mz /\ z = lm_ap f1 v1 k1"
			(second 'rrecv '(2 f v . k)))
		(theorem F lnApply ((P O class) (s o z f1 a1 k1 set)) #"s = lm_ap lm_apply (lm_pair f1 (lm_one a1)) k1 /\ lm_go P O s o z -> o = mz /\ z = lm_ap f1 a1 k1"
			(invert (state 'apply) (λ (f rest) `(iand ,(at 3 2) ,(new '(2 f a . k) f (snd rest))))))
		(theorem F lnVar ((P O class) (s o z x1 g1 k1 set) (bound w1 set))
			#"s = lm_ev (lm_var x1) g1 k1 /\ lm_go P O s o z -> o = mz /\ E. w1 (pr x1 w1 e. g1 /\ z = lm_rt (lm_one w1) k1)"
			(invert (state 'var)
				(λ (f rest)
					`(iand ,(at 3 2) (!! xPut w1 xSetS (iand
						(sylc xElR ,(sym (down (f 'g))) (sylc xElL (sylc xPairEq ,(sym (down (f 'x))) ,(sym 'anr)) ,(down (fst rest))))
						,(tr (down (snd rest)) `(sylc xPairEq ,refl (sylc xPairEq (sylc xPairEq ,refl (sylc xPairEq ,(sym 'anr) ,refl)) ,(sym (down (f 'k))))))))))))
		(theorem F lnIf ((P O class) (s o z v1 b1 c1 g1 k1 set))
			#"s = lm_rt (lm_one v1) (pr (lm_kIf b1 c1 g1) k1) /\ lm_go P O s o z -> o = mz /\ (~ v1 = lm_false /\ z = lm_ev b1 g1 k1 \/ v1 = lm_false /\ z = lm_ev c1 g1 k1)"
			(invert (state 'rif)
				(λ (f rest)
					(let ((g (λ (x) (down (f x)))))
						`(iand ,(at 3 2)
							,(cases* rest
								`(orld (iand (mtbird (Lsyl Teqeq1 ,(g 'v)) ,(fst 'anr)) ,(new '(0 b g . k) g (snd 'anr))))
								`(orrd (iand ,(tr (g 'v) (fst 'anr)) ,(new '(0 c g . k) g (snd 'anr))))))))))
		(theorem F lnClo ((P O class) (s o z q1 b1 r1 g1 a1 k1 set) (bound w1 set))
			#"s = lm_ap (lm_clo q1 b1 r1 g1) a1 k1 /\ lm_go P O s o z -> o = mz /\ E. w1 (lm_binds q1 a1 (lm_recEnv r1 g1) w1 /\ z = lm_ev b1 w1 k1)"
			(invert (state 'clo)
				(λ (f rest)
					(let ((f (λ (x) (if (eq? x 'h) 'anr (down (f x))))))
						`(iand ,(at 3 2) (!! xPut w1 xSetS (iand
							(mpbird (Lsyl lmBindsC (iand (iand ,(f 'q) ,(f 'a)) (iand (Lsyl lmRecC (iand ,(f 'r) ,(f 'g))) ,(f 'h)))) ,(down (fst rest)))
							,(new '(0 b h . k) f (down (snd rest))))))))))
		(theorem F lnRowIs ((P N A M B E V W class)) #"(N = M /\ A = B) /\ V = W -> (lm_row P N A E V <-> lm_row P M B E W)" (proof (by congr)))
		(theorem F lnPrim ((P O class) (s o z n1 a1 k1 set) (bound w set))
			#"s = lm_ap (lm_prim n1) a1 k1 /\ lm_go P O s o z -> E. w (lm_row P n1 a1 o w /\ lmAfter w k1 z)"
			(lets
				((st '(2 (6 . (the n1 xSetS)) (the a1 xSetS) . (the k1 xSetS)))
					(other (λ (d form) (leaf (clashed (meet st form (tr2 (up d) (fst 'anr))))))))
				(with-dummies (d1 d2 d3 d4 d5) (el 'anr
					(el-or
						(list
							(el-or
								(list
									`(xAnd ,(el-or (map (λ (g) (el-ex (car g) (el-or (map (λ (r) (el-ex (cadr r) (other 3 (caddr r)))) (cdr g))))) groups)))
									(el-ex '(n a v k)
										(leaf
											(lets ((l (meet st '(2 (6 . n) a . k) (tr2 (up 2) (fst (fst 'anr))))) (is (λ (x) (sym (down (cdr (assq x l)))))))
												`(!! xPut w xSetS (iand
													(mpbird (Lsyl lnRowIs (iand (iand ,(is 'n) ,(is 'a)) anr)) ,(down (snd (fst 'anr))))
													(mpbird (Lsyl lmAfterC (iand anr ,(is 'k))) ,(down (snd 'anr))))))))))
							(el-or (list (el-ex '(v k) (other 2 '(1 (2 v 0 . 0) (6 . 0) . k))) (el-ex '(v) (other 2 '(1 (2 v 0 . 0) . 0)))))))))))

		# -- 2 rows of a table for the same arguments
		(theorem F lnRowC ((P N A E V O W n a e v f w class))
			#"((n = N /\ a = A) /\ (e = E /\ v = V)) /\ (f = O /\ w = W) -> ((lm_row P n a e v /\ lm_row P n a f w -> (lm_alike e f /\ (e = f -> v = w)) /\ ~ e = lm_gaveUp) <-> (lm_row P N A E V /\ lm_row P N A O W -> (lm_alike E O /\ (E = O -> V = W)) /\ ~ E = lm_gaveUp))"
			(proof (by congr)))
		(theorem F lnRows ((P class) (n1 a1 e1 v1 o1 w1 set))
			#"lm_clearTable P -> (lm_row P n1 a1 e1 v1 /\ lm_row P n1 a1 o1 w1 -> (lm_alike e1 o1 /\ (e1 = o1 -> v1 = w1)) /\ ~ e1 = lm_gaveUp)"
			(inst '(n a e v f w) '(n1 a1 e1 v1 o1 w1) 'Lid
				(λ (h) `(mpbid (Lsyl lnRowC (iand (iand (iand ,(at 6 1) ,(at 6 2)) (iand ,(at 6 3) ,(at 6 4))) (iand ,(at 6 5) ,(at 6 6)))) ,h))))
		(theorem F lnRowGoesOn ((P class) (n a e v set)) #"lm_clearTable P /\ lm_row P n a e v -> ~ e = lm_gaveUp"
			(snd '(Lmpd (iand anr anr) (Lsyl lnRows anl))))
		(theorem F lnAfterOnce ((v w t z k set)) #"(lmAfter v k t /\ lmAfter w k z) /\ v = w -> t = z"
			(lets ((v= (at 3 1)) (absurd (λ (yes no) `(sylc absurd ,no ,yes))))
				(cases* (fst 'anl)
					(cases* (down (snd 'anl)) (to (snd (at 2 1)) (snd 'anr)) (absurd (tr2 v= (fst (at 2 1))) (fst 'anr)))
					(cases* (down (snd 'anl)) (absurd (tr v= (fst 'anr)) (fst (at 2 1)))
						(tr (snd (at 2 1)) (tr `(sylc xPairEq ,refl (sylc xPairEq ,v= ,refl)) (sym (snd 'anr))))))))
		(theorem F lnTwoRows ((P class) (n a e v o w k t z set))
			#"(lm_clearTable P /\ (lm_row P n a e v /\ lmAfter v k t)) /\ (lm_row P n a o w /\ lmAfter w k z) -> lm_alike e o /\ (e = o -> t = z)"
			(note (fst `(Lmpd (iand ,(fst (snd 'anl)) ,(fst 'anr)) (Lsyl lnRows ,(fst 'anl))))
				`(iand ,(fst 'anr) (exp (Lsyl lnAfterOnce (iand (iand ,(snd (snd (fst (up 2)))) ,(snd (snd (up 2)))) (Lmpd anr ,(snd (at 2 1)))))))))
		(theorem F lnEqual ((e o t z set)) #"e = o /\ t = z -> lm_alike e o /\ (e = o -> t = z)"
			(with-dummies (d1 d2 d3 d4 d5 d6 d7) `(iand (orld (orld (orld anl))) (exp ,(down 'anr)))))

		# -- 2 steps from 1 state
		(define tables #"(lm_clearTable P /\ lm_clearTable O)")
		(theorem F lnGoOnce ((P O class) (s e t o z set))
			(string-append "(" tables #" /\ lm_clearName s) /\ (lm_go P O s e t /\ lm_go P O s o z) -> lm_alike e o /\ (e = o -> t = z)")
			(lets
				((go2 (snd (snd (up 2)))) (s= (fst 'anr)) (t= (snd 'anr)) (V 'xSetS)
					# by TWO, what the 2nd step is, with what the 1st is, E= and T=
					(same (λ (e= t= two) (note two `(Lsyl lnEqual (iand ,(to (down e=) (fst 'anr)) ,(to (down t=) (snd 'anr)))))))
					(plain (λ (two t=) (same (at 2 1) t= two)))
					(by (λ (lemma . sets) (plain `(mpbid (Lsyl (,lemma ,@sets) ,s=) ,go2) t=)))
					# G -> Q from P: G -> A /\ E. X B, by BODY with A and B behind G
					(behind (λ (p x body) (el p `(xAnd ,(el-ex (list x) (leaf body))))))
					(of (λ (lemma) (plain `(Lsyl ,lemma (iand ,s= ,go2)) t=)))
					# the state S= with the 1 value V= in it
					(with-value (λ (s= v=) (tr s= `(sylc xPairEq ,refl (sylc xPairEq (sylc xPairEq ,refl (sylc xPairEq ,v= ,refl)) ,refl)))))
					(rest (snd 'anr)) (acts (with-value (at 2 1) (fst 'anr)))
					(action (λ (lemma . sets) (same (fst rest) (snd rest) `(mpbid (Lsyl (,lemma ,@sets) ,acts) ,go2))))
					(cases
						(list
							(cons 'var
								(behind `(Lsyl (!! lnVar w) (iand ,s= ,go2)) 'w
									(lets ((r (at 4 2)) (a= `(Lmpd (iand ,(fst r) (iand ,(fst (snd r)) ,(fst 'anr)))
											,(fold (λ (p x) `(Lsyl (!! eal ,x) ,p)) (snd (fst (up 4))) '(x g k a w)))))
										`(Lsyl lnEqual (iand ,(to (at 4 1) (at 4 3))
											,(tr (snd (snd r)) (to `(sylc xPairEq ,refl (sylc xPairEq (sylc xPairEq ,refl (sylc xPairEq ,a= ,refl)) ,refl)) (snd 'anr))))))))
							(cons 'const (by 'lmConst V V V)) (cons 'lam (by 'lmLam V V V V)) (cons 'rec (by 'lmRec V V V V)) (cons 'if (by 'lmIf V V V V V))
							(cons 'call (by 'lmCall V V V)) (cons 'end (by 'lmEnd V V)) (cons 'arg (by 'lmArg V V V V)) (cons 'seq (by 'lmSeq V V V V))
							(cons 'rcall (plain `(mpbid (Lsyl (lmRtCall ,V ,V ,V) ,(with-value s= (fst t=))) ,go2) (snd t=)))
							(cons 'rif
								(note `(Lsyl lnIf (iand ,s= ,go2))
									(let ((end `(Lsyl lnEqual (iand ,(to (at 5 1) (fst (at 5 3))) ,(to (snd (at 5 4)) (snd 'anr)))))
											(not (λ (p q) `(sylc absurd ,(fst p) ,(fst q)))))
										(cases* (down t=)
											(cases* (snd (at 2 1)) end (not (at 2 1) 'anr))
											(cases* (snd (at 2 1)) (not 'anr (at 2 1)) end)))))
							(cons 'rarg (by 'lmRtArg V V V V)) (cons 'rrest (by 'lmRtRest V V V)) (cons 'rrecv (of 'lnRecv))
							(cons 'rseq (by 'lmRtSeq V V V V)) (cons 'rthen (by 'lmRtThen V V V))
							(cons 'clo
								(behind `(Lsyl (!! lnClo w) (iand ,s= ,go2)) 'w
									`(Lsyl lnEqual (iand ,(to (at 4 1) (at 4 3))
										,(tr (snd (snd (at 4 2)))
											(to `(sylc xPairEq ,refl (sylc xPairEq ,refl (sylc xPairEq (Lsyl lm_bindsOnce (iand ,(fst (snd (at 4 2))) ,(fst 'anr))) ,refl)))
												(snd 'anr)))))))
							(cons 'values (of 'lnValues)) (cons 'cwv (of 'lnCwv)) (cons 'apply (plain `(Lsyl lnApply (iand ,s= ,go2)) (snd t=))))))
				(el (fst 'anr)
					(el-or
						(list
							(el-or
								(list
									`(xAnd ,(el-or (map
											(λ (g) (el-ex (car g) (el-or (map (λ (r) (el-ex (cadr r) (leaf (cdr (assq (car r) cases))))) (cdr g)))))
											groups)))
									(el-ex '(n a v k)
										(leaf
											(open `(Lsyl (!! lnPrim w) (iand ,(fst (fst 'anr)) ,(snd (snd (up 1)))))
												(list '(w)
													`(Lsyl lnTwoRows (iand (iand ,(fst (fst (fst (up 2)))) (iand ,(snd (fst (at 2 1))) ,(snd (at 2 1)))) anr))))))))
							(el-or
								(list
									(el-ex '(v k)
										`(xAnd
											,(el-or
												(list
													(el-ex '(w) (leaf (action 'lmRunPure V V)))
													(el-ex '(m f) (leaf (action 'lmRunBind V V V)))
													(el-ex '(n a w)
														(leaf
															(open `(mpbid (Lsyl (!! lmRunOp z1 ,V ,V ,V) ,acts) ,go2)
																(list '(z1) `(Lsyl lnTwoRows (iand (iand ,(snd (fst (fst (up 3)))) ,(snd (at 3 2))) anr))))))))))
									(el-ex '(v) (leaf (same (fst rest) (snd rest) `(mpbid (Lsyl (lmRtEnd ,V) ,s=) ,(snd (snd (up 1))))))))))))))
		(theorem F lnGoesOn ((P O class) (s e t set)) (string-append tables #" /\ lm_go P O s e t -> ~ e = lm_gaveUp")
			(lets
				((no (λ (event e=) `(Lsyl inot (exp ,(clashed (meet event '(4 . 0) (tr2 (down e=) 'anr)))))))
					(row (λ (d side p) `(Lsyl lnRowGoesOn (iand ,(side (fst (up d))) ,p)))))
				(el 'anr
					(el-or
						(list
							(el-or (list (leaf (no 0 (fst 'anr))) (el-ex '(n a v k) (leaf (row 1 fst (snd (fst 'anr)))))))
							(el-or
								(list
									(el-ex '(v k)
										`(xAnd
											,(el-or
												(list (el-ex '(w) (leaf (no 0 (fst (snd 'anr))))) (el-ex '(m f) (leaf (no 0 (fst (snd 'anr)))))
													(el-ex '(n a w) (leaf (row 2 snd (fst (snd 'anr)))))))))
									(el-ex '(v) (leaf (no '(0 . 0) (fst (snd 'anr))))))))))))

		(def F local lnGoes ((P O S class) (dummy g w set)) wff #"E. g E. w lm_go P O S g w")
		(theorem F lnNoGo ((P O class) (s e t set) (Q wff)) #"~ lnGoes P O s /\ lm_go P O s e t -> Q"
			`(sylc absurd anl (!! xPut g1 xSetS (!! xPut w1 xSetS (mpbird (Lsyl lmGoC (iand (iand ,refl ,(at 2 1)) anr)) (Lsyl anr ,(up 2)))))))
		(theorem F lnErrorIs ((P O class) (s e t set) (bound f u m n set))
			#"lmErr P O s e t -> (~ s = mz /\ ~ E. f E. u lm_go P O s f u) /\ (E. m E. n (bytes_seq m n /\ e = lm_err m) /\ t = mz)" 'Lid)
		(theorem F lnMessage ((e set) (bound m n k set)) #"E. m E. n (bytes_seq m n /\ e = lm_err m) -> E. k e = lm_err k"
			(el-ex '(m n) `(!! xPut k xSetS ,(tr (down 'anr) `(sylc xPairEq ,refl ,(sym 'anr))))))
		(theorem F lnError ((P O class) (s e t set) (bound m set)) #"lmErr P O s e t -> (~ lnGoes P O s /\ E. m e = lm_err m) /\ t = mz"
			'(Lsyl (iand (iand (Lsyl anr anl) (Lsyl (!! lnMessage m1 n1 m) (Lsyl anl anr))) (Lsyl anr anr)) (!! lnErrorIs f1 u1 m1 n1)))
		(def F lm_choice ((P O S E F class) (dummy g w m set)) wff
			#"(lm_alike E F \/ (E = lm_gaveUp \/ F = lm_gaveUp)) \/ ~ E. g E. w lm_go P O S g w /\ (E. m E = lm_err m /\ E. m F = lm_err m)")
		(define plain #"lm_go P O s e t \/ lmErr P O s e t")
		(theorem F lnPlainOnce ((P O class) (s e t o z set))
			(string-append "(" tables #" /\ lm_clearName s) /\ ((" plain #") /\ (lm_go P O s o z \/ lmErr P O s o z)) -> lm_choice P O s e o /\ (e = o -> t = z)")
			(lets ((error (λ (p) `(Lsyl (!! lnError m1) ,p))) (stuck (λ (p) (fst (fst (error p))))) (message (λ (p) (snd (fst (error p))))))
				(with-dummies (d1 d2 d3 d4 d5) (cases* (fst 'anr)
					(cases* (snd (down 'anr))
						`(Lsyl (anim1 (Lsyl orl orl)) (Lsyl lnGoOnce (iand ,(fst (up 2)) (iand ,(at 2 1) ,(at 2 2)))))
						`(Lsyl lnNoGo (iand ,(stuck 'anr) ,(at 2 1))))
					(cases* (snd (down 'anr))
						`(Lsyl lnNoGo (iand ,(stuck (at 2 1)) anr))
						`(iand (orrd (iand ,(stuck 'anr) (iand ,(message (at 2 1)) ,(message (at 2 2)))))
							(exp ,(down (to (snd (error (at 2 1))) (snd (error (at 2 2))))))))))))

		# -- A step of the machine that may give up
		(theorem F lnLimitedC ((P O class) (s y a b set))
			#"s = a /\ y = b -> (pr s y e. lm_step P O \/ ~ s = mz /\ y = pr lm_gaveUp mz <-> pr a b e. lm_step P O \/ ~ a = mz /\ b = pr lm_gaveUp mz)"
			(proof (by congr)))
		(theorem F lnLimited ((P O class) (s y set)) #"iterEdge s y (lm_stepLimited P O) <-> pr s y e. lm_step P O \/ ~ s = mz /\ y = pr lm_gaveUp mz"
			`(!! relationAt a b (exp (Lsyl lnLimitedC (iand ,(eqs 'anl) ,(eqs 'anr))))))
		(define gives-up (tset '(4 . 0)))
		(define ended (num-set 0))
		(define (limited s e t) (str "(lm_go P O " s " " e " " t " \\/ lmErr P O " s " " e " " t " \\/ ~ " s " = mz /\\ (" e " = lm_gaveUp /\\ " t " = mz))"))
		(theorem F lnLimitedStep ((P O class) (s e t set)) (str "pr s (pr e t) e. lm_stepLimited P O -> " (limited "s" "e" "t"))
			`(!! opsUse y1 (La1i (xSetP xSetS xSetS))
				,(cases* `(Lsyl (bi1i lnLimited) (Lsyl (bi2i xEdge) (sylc xElL (sylc xPairEq ,refl ,(sym 'anr)) anl)))
					`(orld (mpbid (Lsyl (lmStepAt xSetS) ,refl) (sylc xElL (sylc xPairEq ,refl ,(at 2 1)) anr)))
					`(orrd (iand ,(fst 'anr) (xInjD xSetS xSetS ,gives-up ,ended ,(tr2 (at 2 1) (snd 'anr))))))))
		(theorem F lnGivesUp ((P O class) (s set) (bound p set)) #"~ s = mz -> E. p pr s p e. lm_stepLimited P O"
			`(!! xPut p (xSetP ,gives-up ,ended) (Lsyl (bi1i xEdge) (Lsyl (bi2i lnLimited) (orrd Lid)))))
		(theorem F lnNoUb ((P O class) (s set)) #"~ run_ub (lm_stepLimited P O) s"
			'(ax_mp (sylc absurd anr (Lsyl (!! lnGivesUp p) anl)) inot))
		(theorem F lnUp ((P O class) (s e t set)) (string-append "(" tables #" /\ " (limited "s" "e" "t") #") /\ e = lm_gaveUp -> t = mz")
			(cases* (snd 'anl)
				(cases* 'anr `(sylc absurd (Lsyl lnGoesOn (iand ,(fst (fst (up 2))) anr)) ,(snd (up 2))) (snd '(Lsyl (!! lnError m1) anr)))
				(snd (snd 'anr))))
		(theorem F lnStepOnce ((P O class) (s e t o z set))
			(string-append "(" tables #" /\ lm_clearName s) /\ (pr s (pr e t) e. lm_stepLimited P O /\ pr s (pr o z) e. lm_stepLimited P O) -> lm_choice P O s e o /\ (e = o -> t = z)")
			(let ((up2 (λ (d side) `(iand ,(fst (fst (up d))) (Lsyl lnLimitedStep ,(side (snd (up d))))))))
				(with-dummies (d1 d2 d3 d4 d5 d6) (cases* `(Lsyl lnLimitedStep ,(fst 'anr))
					(cases* `(Lsyl lnLimitedStep ,(snd (down 'anr)))
						`(Lsyl lnPlainOnce (iand ,(fst (up 2)) (iand ,(at 2 1) anr)))
						`(iand (orld (orrd (orrd ,(fst (snd 'anr)))))
							(exp ,(to `(Lsyl lnUp (iand ,(up2 3 fst) ,(tr 'anr (fst (snd (at 3 2)))))) (snd (snd (at 3 2)))))))
					`(iand (orld (orrd (orld ,(fst (snd 'anr)))))
						(exp ,(to (snd (snd (at 2 1))) `(Lsyl lnUp (iand ,(up2 2 snd) ,(tr2 'anr (fst (snd (at 2 1)))))))))))))
		(theorem F pub lm_stepOnce ((P O class) (s e t o z set))
			#"(lm_clearTable P /\ lm_clearTable O) /\ lm_clearName s -> pr s (pr e t) e. lm_stepLimited P O /\ pr s (pr o z) e. lm_stepLimited P O -> lm_choice P O s e o /\ (e = o -> t = z)"
			'(exp lnStepOnce))

		# -- 2 runs from 1 start
		(def F lm_gets ((P O class) (x y set)) wff #"io_chain x (run_step (lm_stepLimited P O)) y")
		(def F lm_allClear ((P O class) (x set) (dummy y s h set)) wff #"A. y A. s A. h (lm_gets P O x y /\ y = pr s h -> lm_clearName s)")
		(def F lm_by ((P O S H E T K class)) wff #"pr S (pr E T) e. lm_stepLimited P O /\ (E = mz /\ K = H \/ ~ E = mz /\ K = pr E H)")
		(def F lm_part ((P O class) (x y z set) (dummy v p q s h a t b u k l set)) wff
			(string-append
				#"E. v E. p E. q E. s E. h E. a E. t E. b E. u E. k E. l (((lm_gets P O x v /\ v = pr s h) /\ (lm_choice P O s a b /\ ~ a = b)) /\ "
				#"(((p = pr t k /\ lm_gets P O p y) /\ (q = pr u l /\ lm_gets P O q z)) /\ (lm_by P O s h a t k /\ lm_by P O s h b u l)))"))
		(def F lm_oneRun ((P O class) (x y z set)) wff #"(lm_gets P O y z \/ lm_gets P O z y) \/ lm_part P O x y z")
		(theorem F lnGetsTo ((P O class) (x y z set)) #"y = z -> (lm_gets P O x y <-> lm_gets P O x z)" '(Lsyl ioRC (bi1i mSetEq)))
		(theorem F lnGetsFrom ((P O class) (x y z set)) #"x = y -> (lm_gets P O x z <-> lm_gets P O y z)" '(!! exeqd n1 (Lsyl foldInit (bi1i mSetEq))))
		(theorem F lnGets0 ((P O class) (x y set)) #"y = x -> lm_gets P O x y" 'ioR0)
		(theorem F lnGets1 ((P O class) (x v y set)) #"lm_gets P O x v /\ iterEdge v y (run_step (lm_stepLimited P O)) -> lm_gets P O x y" 'ioRS)
		(theorem F lnClearS ((s t set)) #"s = t -> (lm_clearName s <-> lm_clearName t)" (proof (by congr)))
		(theorem F lnClearC ((P O class) (x y s h Y S H set))
			#"(y = Y /\ s = S) /\ h = H -> ((lm_gets P O x y /\ y = pr s h -> lm_clearName s) <-> (lm_gets P O x Y /\ Y = pr S H -> lm_clearName S))"
			`(imeqd (aneqd (Lsyl lnGetsTo ,(fst 'anl)) (bitrd (Lsyl Teqeq1 ,(fst 'anl)) (Lsyl Teqeq2 (sylc xPairEq ,(snd 'anl) anr))))
				(Lsyl lnClearS ,(snd 'anl))))
		(theorem F lnClearAt ((P O class) (x v s h set)) #"lm_allClear P O x -> (lm_gets P O x v /\ v = pr s h -> lm_clearName s)"
			(inst '(y1 s1 h1) '(v s h) 'Lid (λ (p) `(mpbid (Lsyl lnClearC (iand (iand ,(at 3 1) ,(at 3 2)) ,(at 3 3))) ,p))))
		(def F local lnAdds ((E H K class)) wff #"E = mz /\ K = H \/ ~ E = mz /\ K = pr E H")
		(theorem F lnAddsOnce ((e o h k l set)) #"(lnAdds e h k /\ lnAdds o h l) /\ e = o -> k = l"
			(cases* (fst 'anl)
				(cases* (down (snd 'anl)) (to (snd (down 'anr)) (snd 'anr)) `(sylc absurd ,(fst 'anr) ,(tr2 (at 3 1) (fst (at 3 2)))))
				(cases* (down (snd 'anl)) `(sylc absurd ,(fst (down 'anr)) ,(tr (at 3 1) (fst 'anr)))
					(to (snd (down 'anr)) (tr (snd 'anr) `(sylc xPairEq ,(sym (at 3 1)) ,refl))))))
		(def F local lnFork ((P O S H A T K B U L class)) wff #"(lm_choice P O S A B /\ ~ A = B) /\ (lm_by P O S H A T K /\ lm_by P O S H B U L)")
		(theorem F lnForkC ((P O class) (s h a t k b u l e o set)) #"a = e /\ b = o -> (lnFork P O s h a t k b u l <-> lnFork P O s h e t k o u l)" (proof (by congr)))
		(theorem F lnTwo ((P O class) (s e o h t u k l set) (bound a b set))
			#"(lm_choice P O s e o /\ (e = o -> t = u)) /\ (lm_by P O s h e t k /\ lm_by P O s h o u l) -> (t = u /\ k = l) \/ E. a E. b lnFork P O s h a t k b u l"
			(cases* '(La1i em)
				`(orld (iand (Lmpd anr ,(snd (fst 'anl))) (Lsyl lnAddsOnce (iand (iand ,(snd (fst (snd 'anl))) ,(snd (snd (snd 'anl)))) anr))))
				`(orrd ,(note `(iand (iand ,(fst (fst 'anl)) anr) ,(snd 'anl))
					`(!! xPut a xSetS (!! xPut b xSetS (mpbird (Lsyl lnForkC (iand ,(at 2 1) ,(at 2 2))) ,(down (down 'anr)))))))))
		(theorem F lnTakeTwo ((P O class) (s h t k u l set) (bound a b set))
			(string-append "((" tables #" /\ lm_clearName s) /\ ioTake (lm_stepLimited P O) s h t k) /\ ioTake (lm_stepLimited P O) s h u l -> (t = u /\ k = l) \/ E. a E. b lnFork P O s h a t k b u l")
			(let ((stuck '(sylc absurd (La1i lnNoUb) (Lsyl anl anr))))
				(open (snd 'anl)
					(list '(e1) (cases* 'anr
						(open (snd (up 2))
							(list '(o1) (cases* 'anr
								`(Lsyl (!! lnTwo a b) (iand (Lsyl lnStepOnce (iand ,(fst (fst (up 4))) (iand ,(fst (at 4 2)) ,(fst (at 4 4))))) (iand ,(at 4 2) ,(at 4 4))))
								stuck)))
						stuck)))))
		(define good (string-append "(" tables #" /\ lm_allClear P O x)"))
		(define part-names '(v1 p1 q1 s1 h1 a1 t1 b1 u1 k1 l1))
		(theorem F lnPartNew ((P O class) (x v w t z set))
			(string-append "((" good #" /\ lm_gets P O x v) /\ (iterEdge v w (run_step (lm_stepLimited P O)) /\ iterEdge v t (run_step (lm_stepLimited P O)))) /\ lm_gets P O t z -> lm_gets P O w z \/ lm_part P O x w z")
			(open `(Lsyl ioRunAt ,(fst (snd 'anl)))
				(list '(s1 h1 t1 k1)
					(open `(Lsyl ioRunAt ,(down (snd (snd 'anl))))
						(list '(s2 h2 u1 l1)
							(lets ((g (up 2)) (one (at 2 1)) (two 'anr) (same `(xInjD xSetS xSetS xSetS xSetS ,(tr2 (fst (fst one)) (fst (fst two)))))
									(again `(mpbird (Lsyl ioStepC ,same) ,(snd two))) (start (fst (fst (fst g))))
									(clear `(iand ,(fst start) (Lmpd (iand ,(snd (fst (fst g))) ,(fst (fst one))) (Lsyl lnClearAt ,(snd start))))))
								(open `(Lsyl (!! lnTakeTwo a1 b1) (iand (iand ,clear ,(snd one)) ,again))
									(list '()
										`(orld (mpbid (Lsyl lnGetsFrom ,(to (down (snd (fst two))) (tr (down (snd (fst one))) (list 'sylc 'xPairEq (fst 'anr) (snd 'anr))))) ,(snd (up 3)))))
									(list '(a1 b1)
										`(orrd (!! xPut v1 xSetS (!! xPut p1 xSetS (!! xPut q1 xSetS
											,(lets ((g (up 6)) (is (at 6 3)) (one (at 6 1)) (two (at 6 2)))
												(ex '(s1 h1 a1 t1 b1 u1 k1 l1)
													`(iand
														(iand (iand (mpbird (Lsyl lnGetsTo ,(at 6 4)) ,(snd (fst (fst g)))) ,(tr (at 6 4) (fst (fst one)))) ,(fst is))
														(iand
															(iand
																(iand ,(tr (at 6 5) (snd (fst one))) (Lsyl lnGets0 ,(sym (at 6 5))))
																(iand ,(tr (at 6 6) (snd (fst two))) (mpbird (Lsyl lnGetsFrom ,(at 6 6)) ,(snd g))))
															,(snd is)))))))))))))))))
		(theorem F lnPartOn ((P O class) (x v w z set)) #"lm_part P O x v z /\ iterEdge v w (run_step (lm_stepLimited P O)) -> lm_part P O x w z"
			(let ((one (fst (fst (snd 'anr)))))
				(open 'anl (list part-names (ex part-names
					`(iand ,(fst 'anr)
						(iand (iand (iand ,(fst one) (Lsyl lnGets1 (iand ,(snd one) ,(snd (up 1))))) ,(snd (fst (snd 'anr)))) ,(snd (snd 'anr)))))))))
		(theorem F lnOneStep ((P O class) (x z v w set))
			(string-append "((" good #" /\ lm_gets P O x v) /\ lm_oneRun P O x v z) /\ iterEdge v w (run_step (lm_stepLimited P O)) -> lm_oneRun P O x w z")
			(open (snd 'anl)
				(list '()
					(cases* 'anr
						(open '(Lsyl (!! io_chainHead t1) anr)
							(list '() `(orld (orrd (Lsyl lnGets1 (iand (Lsyl lnGets0 ,(sym 'anr)) ,(snd (up 3)))))))
							(list '(t1)
								(cases* `(Lsyl lnPartNew (iand (iand ,(fst (fst (up 3))) (iand ,(snd (up 3)) ,(fst 'anr))) ,(snd 'anr))) '(orld (orld anr)) '(orrd anr))))
						`(orld (orrd (Lsyl lnGets1 (iand anr ,(snd (up 2))))))))
				(list '() `(orrd (Lsyl lnPartOn (iand anr ,(snd (up 1))))))))
		(def F local lnWith ((P O class) (x z set) (dummy y set)) class #"{y | lm_gets P O x y /\ lm_oneRun P O x y z}")
		(theorem F lnOneRunC ((P O class) (x z y w set)) #"y = w -> (lm_oneRun P O x y z <-> lm_oneRun P O x w z)"
			`(oreqd (oreqd lnGetsFrom lnGetsTo) ,(all part-names '(aneq2d (aneq1d (aneq1d (aneq2d lnGetsTo)))))))
		(theorem F lnWithAt ((P O class) (x z y set)) #"y ec. lnWith P O x z <-> lm_gets P O x y /\ lm_oneRun P O x y z"
			'(!! mBeta u1 (aneqd ioRC (Lsyl lnOneRunC (bi2i mSetEq)))))
		(theorem F lnWithStep ((G wff) (P O class) (x z v w set) (h #"G -> (lm_clearTable P /\ lm_clearTable O) /\ lm_allClear P O x"))
			#"(G /\ v ec. lnWith P O x z) /\ iterEdge v w (run_step (lm_stepLimited P O)) -> w ec. lnWith P O x z"
			(let ((in '(Lsyl (bi1i lnWithAt) (Lsyl anr anl))))
				`(Lsyl (bi2i lnWithAt) (iand (Lsyl lnGets1 (iand ,(fst in) anr)) (Lsyl lnOneStep (iand (iand (iand (Lsyl h (Lsyl anl anl)) ,(fst in)) ,(snd in)) anr))))))
		(theorem F pub lm_runsOnce ((P O class) (x y z set))
			#"(lm_clearTable P /\ lm_clearTable O) /\ lm_allClear P O x -> lm_gets P O x y /\ lm_gets P O x z -> lm_oneRun P O x y z"
			`(exp (Lsyl (Lsyl anr (bi1i lnWithAt)) (Lsyl (!! ioInd v1 w1 (lnWithStep Lid)) (iand (iand anl
				(Lsyl (bi2i lnWithAt) (iand (Lsyl lnGets0 ,refl) (orld (orld ,(snd 'anr)))))) ,(fst 'anr))))))
		(theorem F lnEndGo ((P O class) (s e t set) (Q wff)) #"s = mz /\ lm_go P O s e t -> Q" (invert 0 #false))
		(theorem F lnNoStep ((P O class) (s e t set) (Q wff)) #"s = mz /\ pr s (pr e t) e. lm_stepLimited P O -> Q"
			(cases* '(Lsyl lnLimitedStep anr)
				(cases* 'anr
					`(Lsyl lnEndGo (iand ,(fst (up 2)) anr))
					`(sylc absurd ,(fst (fst '(Lsyl (!! lnErrorIs f2 u2 m2 n2) anr))) ,(fst (up 2))))
				`(sylc absurd ,(fst 'anr) ,(fst (up 1)))))
		(theorem F lnEndStop ((P O class) (y z h set)) #"lm_gets P O y z /\ y = pr mz h -> z = y"
			(open '(Lsyl (!! io_chainHead t1) anl)
				(list '() 'anr)
				(list '(t1)
					(open `(Lsyl ioRunAt ,(fst 'anr))
						(list '(s1 h1 u1 k1)
							(note (fst `(xInjD xSetS xSetS ,(num-set 0) xSetS ,(tr2 (fst (fst 'anr)) (snd (up 2)))))
								(open (snd (at 2 1))
									(list '(e1)
										(cases* 'anr `(Lsyl lnNoStep (iand ,(at 3 1) ,(fst 'anr))) '(sylc absurd (La1i lnNoUb) (Lsyl anl anr)))))))))))
		(theorem F pub lm_endsOnce ((P O class) (x y z h j set))
			#"(lm_clearTable P /\ lm_clearTable O) /\ lm_allClear P O x -> lm_gets P O x y /\ lm_gets P O x z -> y = pr mz h /\ z = pr mz j -> h = j \/ lm_part P O x y z"
			(let ((same (λ (p) `(orld ,(snd `(xInjD ,(num-set 0) xSetS ,(num-set 0) xSetS ,p))))) (y= (fst (at 3 1))) (z= (snd (at 3 1))))
				`(exp (exp ,(cases* '(Lsyl (imp lm_runsOnce) anl)
					(cases* 'anr
						(same (tr2 y= (tr (sym `(Lsyl lnEndStop (iand anr ,y=))) z=)))
						(same (tr2 y= (tr `(Lsyl lnEndStop (iand anr ,z=)) z=))))
					'(orrd anr))))))))
