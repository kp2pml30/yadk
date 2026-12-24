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
		(theorem F lpsMoreAt ((D A F class) (n k w i v set) (bound x y set))
			#"lpm_fresh D F /\ pr k w e. D -> (E. x (pr i x e. yb_set A n k /\ pr x v e. D) <-> (i = n /\ v = w \/ ~ i = n /\ pr i v e. yb_args D A))"
			`(ibid
				(Lcom12 ,(el-ex '(x)
					(leaf
						(cases* `(Lsyl ,set-of ,(fst 'anr))
							`(orld (iand ,(fst 'anr)
								(Lsyl (lpnFreshOne xSetS xSetS) (iand ,(fst (up 2)) (iand ,(as (snd 'anr) (snd (at 2 1))) ,(snd (up 2)))))))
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
		(theorem F lpsMore ((D A F class) (n k w set)) #"lpm_fresh D F /\ pr k w e. D -> yb_args D (yb_set A n k) = yb_set (yb_args D A) n w"
			(with-dummies (x1 y1) '(!! mAbsCond p (!! exeqd i1 (!! exeqd v1 (aneq2d lpsMoreAt))))))))
