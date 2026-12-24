# Arguments bind parameters in 1 way
(define-library (frontend lisp source binds)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source once) grows same-out same-of same-in)
		(prefix (only (frontend lisp source once) F) frontend/lisp/source/once:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/source/binds"))
		(import-unit F frontend/lisp/source/once:F)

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
			'(sylc lnBinds (Lsyl (!! lnBindsSet i1 x1 j1 y1 z1 u1) anl) Lid))))
