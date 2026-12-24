(define-library (logic nat forever)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(logic zf context)
		(prefix (only (logic nat orbit) F) logic/nat/orbit:))
	(export F)
	(begin
		(define F (unit "logic/nat/forever"))
		(import-unit F logic/nat/orbit:F)
		(def F local fvSer ((C R class) (dummy y w set)) wff #"A. y (y ec. C -> E. w (w ec. C /\ iterEdge y w R))")
		(def F local fvNext ((C R class) (s y set) (dummy w set)) wff #"E. w ((w es. s /\ w ec. C) /\ iterEdge y w R)")
		(def F local fvFor ((C R class) (v s set) (dummy y set)) wff #"A. y (y es. v /\ y ec. C -> fvNext C R s y)")
		(def F local fvAll ((C R class) (v set) (dummy s set)) class #"{s | fvFor C R v s}")
		(def F local fvTo ((C R class) (y set) (dummy s set)) class #"{s | fvNext C R s y}")
		(theorem F fvNextL ((C R class) (a b y set) (bound w set)) #"a =s b -> (fvNext C R a y <-> fvNext C R b y)" '(!! exeqd w (aneq1d (aneq1d lvMemR))))
		(theorem F fvForL ((C R class) (a b s set) (bound y set)) #"a =s b -> (fvFor C R a s <-> fvFor C R b s)" '(!! aleqd y (imeq1d (aneq1d lvMemR))))
		(theorem F fvAllAt ((C R class) (v s set) (bound x u y w set)) #"s ec. fvAll C R v <-> fvFor C R v s" '(!! lvBeta x u (!! aleqd y (imeq2d (!! fvNextL w)))))
		(theorem F fvToAt ((C R class) (y s set) (bound x u w set)) #"s ec. fvTo C R y <-> fvNext C R s y" '(!! lvBeta x u (!! fvNextL w)))
		(theorem F fvUse ((C R class) (v s y set)) #"fvFor C R v s -> y es. v /\ y ec. C -> fvNext C R s y"
			(named '(!! get x (bi1d (imeqd (aneqd elemEq lvMemC) (!! exeqd w (aneq2d edgeL)))))))

		# The least level that has a next one for each member of a set
		(def F local fvMin ((C R class) (v s set)) wff #"lvMin (fvAll C R v) s")
		(theorem F fvUp ((C R class) (s t y set)) #"lvLevel s /\ t es. s -> fvNext C R t y -> fvNext C R s y"
			(named `(exp ,(uses '(w) 'anr `(Lsyl (!! iex w) (iand (iand ,(by (by `(Lsyl levelTrans ,(fst (up 2))) (snd (up 2))) (fst (fst 'anr))) ,(snd (fst 'anr))) ,(snd 'anr)))))))
		(def F local fvLev ((C R class) (y set) (dummy t set)) wff #"E. t (lvLevel t /\ t ec. fvTo C R y)")
		(theorem F fvHere ((C R class) (y w set)) #"w ec. C /\ iterEdge y w R -> fvLev C R y"
			(named (uses '(t) '(La1i (!! levelEvery t))
				`(Lsyl (!! iex t) (iand ,(fst 'anr) (Lsyl (bi2i (!! fvToAt x1 u1 w1)) (!! put w1 (exp
					(iand (iand (mpbird (Lsyl elemEq anl) ,(snd (snd 'anr))) (mpbird (Lsyl lvMemC anl) ,(fst (fst 'anr)))) (mpbird (Lsyl edgeR anl) ,(snd (fst 'anr))))))))))))
		(theorem F fvChosen ((C R class) (s y set) (bound t set)) #"lvLevel s -> E. t (t es. s /\ lvMin (fvTo C R y) t) -> fvNext C R s y"
			(named `(Lcom12 (!! eex t (Lcom12 (exp ,(by `(Lsyl fvUp (iand anl ,(fst 'anr))) `(Lsyl (bi1i (!! fvToAt x1 u1 w1)) ,(snd (fst (snd 'anr)))))))))))
		(def F local fvDone ((C R class) (a s set) (dummy y set)) wff #"A. y (y es. a -> fvNext C R s y)")
		(def F local fvCap ((C R class) (a set) (dummy s set)) wff #"E. s (lvLevel s /\ fvDone C R a s)")
		(theorem F fvCapOf ((C R class) (a set) (bound y t s set)) #"A. y (y es. a -> fvLev C R y) -> fvCap C R a"
			(named `(Lsyl (!! eximi s (iand anl (Lsyl Lid (imp (!! alimd y (exp (exp (Lmpd (Lmpd anr anlr) (Lsyl (!! fvChosen t) anll)))))))))
				(!! levelChoose y t s))))
		(theorem F fvSerAt ((C R class) (bound y w set)) #"fvSer C R -> y ec. C -> fvLev C R y" (named '(syl6 (!! eex w fvHere) (!! eal y))))
		(theorem F fvSome ((C R class) (v set)) #"fvSer C R -> lvSome (fvAll C R v)"
			(named (uses '(a) '(La1i (!! lvPartSome a y))
				(uses '(s) `(Lsyl (!! fvCapOf y t s) (!! iald y (exp ,(by `(Lsyl (!! fvSerAt y w) ,(up 2)) (snd `(mpbid (Lsyl (!! lvPartAt z) ,(at 2 1)) anr))))))
					`(Lsyl lvLeastOf (iand ,(fst 'anr) (Lsyl (bi2i (!! fvAllAt x1 u1 y1 w1)) (!! iald y (exp
						,(by (all 'y (snd (at 3 2))) `(mpbird (Lsyl (!! lvPartAt z) ,(at 3 1)) anr)))))))))))
		(theorem F fvAllL ((C R class) (a b s set) (bound x u y w set)) #"a =s b -> (s ec. fvAll C R a <-> s ec. fvAll C R b)"
			'(bitrd (La1i (!! fvAllAt x u y w)) (bitr4d (!! fvForL y) (La1i (!! fvAllAt x u y w)))))
		(theorem F fvMinL ((C R class) (a b s set) (bound u x v y w set)) #"a =s b -> (fvMin C R a s <-> fvMin C R b s)"
			'(aneqd (aneq2d (!! fvAllL x v y w)) (!! aleqd u (imeq2d (imeq2d (noteqd (!! fvAllL x v y w)))))))
		(def F local fvStep ((C R class) (dummy v s set)) class #"relationClass v s (fvMin C R v s)")
		(theorem F fvEdge ((C R class) (a b set) (bound v s set)) #"iterEdge a b (fvStep C R) <-> fvMin C R a b"
			(named '(!! relationAt v s (exp (bitrd (Lsyl (!! fvMinL u1 x1 v1 y1 w1) anl) (Lsyl (!! lvMinC u1 h1 x1) anr))))))
		(theorem F fvOne ((C R class)) #"rightUnique (fvStep C R)"
			(named '(!! ax_gen x (!! ax_gen u (!! ax_gen v (exp (Lsyl levelMinOne (iand (Lsyl (bi1i (!! fvEdge v1 s1)) anl) (Lsyl (bi1i (!! fvEdge v1 s1)) anr)))))))))

		# What the orbit of the set of x has in the class
		(def F local fvOn ((R class) (z y set) (dummy w set)) wff #"E. w (w es. z /\ iterEdge y w R)")
		(def F local fvEnd ((R class) (x set) (dummy z y set)) wff #"E. z (x es. z /\ A. y (y es. z -> fvOn R z y))")
		(theorem F fvOf ((C R class) (x set)) #"x ec. C /\ fvSer C R -> fvEnd R x"
			(named (let ((mem (λ (d i) `(Lsyl (!! orbUnMem x1 z1) ,(at d i)))) (cut (λ (d) `(Lsyl (!! lvPartAt z1) ,(at d 4)))))
				(uses '(a) '(La1i (!! pairExists a))
					(uses '(Z) '(La1i (ax_mp fvOne (!! orbit Z)))
						(uses '(T) '(La1i (!! orbUnSome T))
							(uses '(z) '(La1i (!! lvPartSome z y1))
								`(Lsyl (!! iex z) (iand
									(mpbird ,(cut 4) (iand (mpbird ,(mem 4 3) (Lsyl (!! lvInUI z1) (iand (Lsyl (!! lvPairL z1) ,(at 4 1)) ,(fst (at 4 2))))) ,(fst (up 4))))
									(!! iald y (exp
										,(note `(mpbid ,(cut 5) ,(at 5 5))
											(uses '(v) `(mpbid ,(mem 6 3) ,(fst (at 6 6)))
												(uses '(s) `(Lsyl fvSome ,(snd (up 7)))
													(uses '(w) (by `(Lsyl fvUse (Lsyl (bi1i (!! fvAllAt x2 u2 y2 w2)) ,(snd (fst (at 8 8))))) `(iand ,(fst (at 8 7)) ,(snd (at 8 6))))
														`(Lsyl (!! iex w) (iand (mpbird ,(cut 9) (iand (mpbird ,(mem 9 3) (Lsyl (!! lvInUI z1) (iand ,(fst (fst (at 9 9)))
															,(by (by `(Lsyl (!! orbGo v s) ,(snd (at 9 2))) (snd (at 9 7))) `(Lsyl (bi2i (!! fvEdge v1 s1)) ,(at 9 8)))))) ,(snd (fst (at 9 9)))))
															,(snd (at 9 9)))))))))))))))))))
		(theorem F pub foreverSet ((C R class) (x set) (bound z y w set)) #"x ec. C /\ A. y (y ec. C -> E. w (w ec. C /\ iterEdge y w R)) -> E. z (x es. z /\ A. y (y es. z -> E. w (w es. z /\ iterEdge y w R)))"
			'fvOf)
))
