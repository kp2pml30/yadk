# What the names of a frame are: the environment, the continuation and the values that wait
(define-library (frontend lisp push saves)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp source once) same-in)
		(prefix (only (frontend lisp push silent) F) frontend/lisp/push/silent:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/saves"))
		(import-unit F frontend/lisp/push/silent:F)
		# -- The arguments with 1 more: `w` is the value of `k`
		(theorem F lpsArgsC ((D A class) (i v j w set) (bound x set)) #"i = j /\ v = w -> (E. x (pr i x e. A /\ pr x v e. D) <-> E. x (pr j x e. A /\ pr x w e. D))" (proof (by congr)))
		(theorem F lpsArgsAt ((D A class) (i v set) (bound x set)) #"pr i v e. yb_args D A <-> E. x (pr i x e. A /\ pr x v e. D)" (same-in 'lpsArgsC))
		(define (as x= p) `(sylc xElL (sylc xPairEq ,x= ,refl) ,p))
		(define set-of '(lpnSetOf xSetS xSetS))
		(theorem F lpsMoreAt ((D A F n w class) (k i v set) (bound x y set) (hw #"xSet w"))
			#"lpm_fresh D F /\ pr k w e. D -> (E. x (pr i x e. yb_set A n k /\ pr x v e. D) <-> (i = n /\ v = w \/ ~ i = n /\ pr i v e. yb_args D A))"
			`(ibid
				(Lcom12 ,(el-ex '(x)
					(leaf
						(cases* `(Lsyl ,set-of ,(fst 'anr))
							`(orld (iand ,(fst 'anr)
								(Lsyl (lpnFreshOne xSetS hw) (iand ,(fst (up 2)) (iand ,(as (snd 'anr) (snd (at 2 1))) ,(snd (up 2)))))))
							`(orrd (iand ,(fst 'anr) (Lsyl (bi2i (!! lpsArgsAt x)) (Lsyl (!! iex x) (iand ,(snd 'anr) ,(snd (at 2 1)))))))))))
				(exp
					,(cases* 'anr
						`(!! xPut x xSetS
							(iand (Lsyl (lpnSetIn xSetS xSetS) (orld (iand ,(fst (at 2 1)) anr)))
								(sylc xElL (sylc xPairEq ,(sym 'anr) ,(sym (snd (at 2 1)))) ,(snd (up 3)))))
						(el `(Lsyl (bi1i (!! lpsArgsAt y)) ,(snd 'anr))
							(el-ex '(y)
								(leaf
									`(!! xPut x xSetS
										(iand (Lsyl (lpnSetIn xSetS xSetS) (orrd (iand ,(fst (at 3 1)) (sylc xElL (sylc xPairEq ,refl ,(sym 'anr)) ,(fst (at 3 2))))))
											,(as (sym 'anr) (snd (at 3 2))))))))))))
		(theorem F lpsMore ((D A F n w class) (k set) (hw #"xSet w")) #"lpm_fresh D F /\ pr k w e. D -> yb_args D (yb_set A n k) = yb_set (yb_args D A) n w"
			(with-dummies (x1 y1) '(!! mAbsCond p (!! exeqd i1 (!! exeqd v1 (aneq2d (lpsMoreAt hw)))))))

		# -- The types with 1 more
		(def F local lpsType ((N I T class)) wff
			#"((I = mz /\ T = ll_value) \/ (I = u1 /\ T = ll_env)) \/ ((I = u2 /\ T = ll_cont) \/ ((pNat I /\ (paLT u2 I /\ paLT I N)) /\ T = ll_value))")
		(theorem F lpsTypeC ((N I T J S class)) #"I = J /\ T = S -> (lpsType N I T <-> lpsType N J S)" (proof (by congr)))
		(theorem F lpsTypeAt ((N class) (i t set)) #"iterEdge i t (lpg_rest N) <-> lpsType N i t"
			`(!! relationAt a b (exp (Lsyl lpsTypeC (iand ,(eqs 'anl) ,(eqs 'anr))))))
		(theorem F lpsLtOr ((Y N class)) #"pNat Y -> pNat N -> paLT Y (ms N) -> Y = N \/ paLT Y N"
			'(exp @ exp @ Lmpd (sylc ordSuccBound anll anr)
				(orimd (bi1d (sylc pPeano2 anll anlr)) (bi1d (sylc ordSucc anll anlr)))))
		# in the case T of P, 2 more facts than before: what K, LAST make of it; WAYS puts a proof of a case back
		(define (types p k last) (cases* p (cases* 'anr (k 0) (k 1)) (cases* 'anr (k 2) last)))
		(define ways (list (λ (p) `(orld (orld ,p))) (λ (p) `(orld (orrd ,p))) (λ (p) `(orrd (orld ,p))) (λ (p) `(orrd (orrd ,p)))))
		(theorem F lpsTypesAt ((N class) (i t set))
			#"pNat N /\ paLT u2 N -> (lpsType (ms N) i t <-> (i = N /\ t = ll_value \/ ~ i = N /\ pr i t e. lpg_rest N))"
			(lets ((in (λ (p) `(Lsyl (bi1i xEdge) (Lsyl (bi2i lpsTypeAt) ,p)))) (out (λ (p) `(Lsyl (bi1i lpsTypeAt) (Lsyl (bi2i xEdge) ,p))))
					# not N, for the number K below 3
					(small (λ (k)
						`(Lsyl inot (exp (sylc absurd (La1i ,(if (= k 2) `(ordIrrefl ,(nat 2)) `(sxrLtAsym ,(nat k) ,(lt k 2))))
							(mpbid (Lsyl ordLtCongR ,(tr (sym 'anr) (fst (at 2 1)))) ,(snd (up 4))))))))
					(below (snd (snd (fst 'anr)))) (number (fst (fst 'anr))))
				`(ibid
					(exp ,(types 'anr
						(λ (k) `(orrd (iand ,(small k) ,(in ((lref ways k) 'anr)))))
						(cases* `(Lmpd ,below (sylc lpsLtOr ,number ,(fst (up 3))))
							`(orld (iand anr ,(snd (at 2 1))))
							`(orrd (iand
								(Lsyl inot (exp (sylc absurd (Lsyl lpnLtNot ,(fst (up 5))) (mpbid (Lsyl word_ltCongL anr) ,(at 2 1)))))
								,(in `(orrd (orrd (iand (iand ,(fst (fst (at 2 1))) (iand ,(fst (snd (fst (at 2 1)))) anr)) ,(snd (at 2 1)))))))))))
					(exp ,(cases* 'anr
						`(orrd (orrd (iand (iand (mpbird (Lsyl bNatCong ,(fst 'anr)) ,(fst (up 2)))
							(iand (mpbird (Lsyl ordLtCongR ,(fst 'anr)) ,(snd (up 2)))
								(mpbird (Lsyl word_ltCongL ,(fst 'anr)) (Lsyl lpnLtSelf ,(fst (up 2)))))) ,(snd 'anr))))
						(types (out (snd 'anr))
							(λ (k) ((lref ways k) 'anr))
							`(orrd (orrd (iand (iand ,number (iand ,(fst (snd (fst 'anr))) (Lsyl lpnLtS (iand (iand ,number ,(fst (up 4))) ,below)))) ,(snd 'anr))))))))))
		(theorem F lpsTypes ((N class)) #"pNat N /\ paLT u2 N -> lpg_rest (ms N) = yb_set (lpg_rest N) N ll_value"
			'(!! mAbsCond p (!! exeqd i1 (!! exeqd t1 (aneq2d lpsTypesAt)))))))
