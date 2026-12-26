# From the end of the second loop back to its start: the text is a program, and the blocks are good for it
(define-library (frontend lisp reader proof reads)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp push ops) use-all)
		(only (frontend lisp push over) over-classes)
		(only (frontend sx source tac) tset the meet at-of)
		(only (frontend sx source match) ind-by)
		(only (frontend lisp reader proof scopes) step-at)
		(prefix (only (frontend lisp reader proof rows) F) frontend/lisp/reader/proof/rows:)
		(prefix (only (frontend lisp push others) F) frontend/lisp/push/others:)
		(prefix (only (logic bytes sets) F) logic/bytes/sets:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/reads"))
		(import-unit F frontend/lisp/reader/proof/rows:F)
		(import-unit F logic/bytes/sets:F)
		(import-unit F frontend/lisp/push/others:F)

		# -- The lambdas of a set are a set
		(def F local lraMapPart ((B Y Z K C Q D N S E T class)) wff
			#"Y = pr K (lra_read C Q D N S) /\ ((lt_expr N D E /\ lraScope B S T) /\ Z = pr K (lpr_lambda C Q E T))")
		(theorem F lraMapPartC ((B Y Z K C Q D N S E T K2 C2 Q2 D2 N2 S2 E2 T2 class))
			#"(K = K2 /\ (C = C2 /\ Q = Q2)) /\ ((D = D2 /\ (N = N2 /\ S = S2)) /\ (E = E2 /\ T = T2)) -> (lraMapPart B Y Z K C Q D N S E T <-> lraMapPart B Y Z K2 C2 Q2 D2 N2 S2 E2 T2)"
			(proof (by congr)))
		(def F local lraMapOf ((b y z set) (dummy k c q d n s e t set)) wff #"E. k E. c E. q E. d E. n E. s E. e E. t lraMapPart b y z k c q d n s e t")
		(theorem F lraMapOfC ((b y z x w set)) #"y = x /\ z = w -> (lraMapOf b y z <-> lraMapOf b x w)" (proof (by congr)))
		(theorem F lraMapOnce ((b y z w set)) #"lraMapOf b y z /\ lraMapOf b y w -> z = w" (proof (by decide lt_expr lraScope lraExprSame lraScopeFun)))
		(theorem F lraMapThere ((b y z set) (bound w set)) #"lraMapOf b y z -> E. w lraMapOf b y w" `(!! xPut w xSetS (mpbird (Lsyl lraMapOfC (iand ,refl anr)) anl)))
		(theorem F lraMapFun ((b set) (bound x y z w set)) #"A. y E. x A. z (lraMapOf b y z -> z =s x)"
			`(!! ax_gen y (cases
				,(el-ex '(w) `(!! xPut x xSetS (!! iald z (exp (Lsyl (bi1i mSetEq) ,(tr `(Lsyl lraMapOnce (iand ,(at 2 2) ,(up 2))) (sym (at 2 1))))))))
				(!! xPut x (! xSetS y) (!! iald z (exp (sylc absurd ,(up 2) (Lsyl (!! lraMapThere w) anr))))))))
		(def F local lraImage ((b x set) (dummy y z set)) wff #"A. z (z es. x <-> E. y (y es. b /\ lraMapOf b y z))")
		(theorem F lraMapOfC2 ((b y z w set)) #"z = w -> (lraMapOf b y z <-> lraMapOf b y w)" (proof (by congr)))
		(theorem F lraImageC ((b x z w set) (bound y set)) #"z = w -> ((z ec. x <-> E. y (y es. b /\ lraMapOf b y z)) <-> (w ec. x <-> E. y (y es. b /\ lraMapOf b y w)))"
			'(bieqd (Lsyl xClel (bi1i mSetEq)) (!! exeqd y (aneq2d lraMapOfC2))))
		(theorem F lraImageOf ((b x w set) (bound y set)) #"lraImage b x -> E. y (y es. b /\ lraMapOf b y w) -> w ec. x"
			'(Lsyl bi2 (Lsyl (!! get z (exp (mpbid (Lsyl lraImageC (Lsyl (bi2i mSetEq) anl)) (bitrd (La1i mMember) anr)))) Lid)))
		(theorem F lraMapEdge ((b t set) (bound k u set)) #"t ec. lraMap b -> E. k E. u (zOp k u t /\ lraIs b k u)" '(bi1i (!! relationBit k u)))
		(theorem F lraMapIn ((b x t set)) #"lraImage b x /\ t ec. lraMap b -> t ec. x"
			(open '(Lsyl (!! lraMapEdge k1 u1) anr)
				(list '(k1 u1)
					(open (snd 'anr)
						(list '(c1 q1 d1 n1 s1 e1 t1)
							`(Lmpd
								(!! xPut y ,(tset '(k1 (c1 . q1) d1 n1 . s1)) (iand
									(Lsyl (bi1i mMember) (Lsyl sx_elAt (sylc xElL ,(sym 'anr) ,(down (fst (fst 'anr))))))
									,(foldr (λ (x p) `(!! xPut ,x xSetS ,p))
										`(mpbird (Lsyl lraMapPartC (iand (iand ,(at 8 1) (iand ,(at 8 2) ,(at 8 3))) (iand (iand ,(at 8 4) (iand ,(at 8 5) ,(at 8 6))) (iand ,(at 8 7) ,(at 8 8)))))
											(iand ,(at 9 1) (iand ,(downs 9 (snd (fst 'anr))) ,(tr (downs 9 `(Lsyl (bi1i xOp) ,(fst (snd 'anl)))) `(sylc xPairEq ,refl ,(downs 9 (snd 'anr)))))))
										'(k2 c2 q2 d2 n2 s2 e2 t2))))
								(Lsyl (!! lraImageOf y) ,(downs 2 'anl))))))))
		(theorem F lraMapSet ((b set)) #"xSet (lraMap b)"
			`(ax_mp (ax_mp (!! lraMapFun x y z w) (! ax_rep x y z b _)) (!! eex x (Lsyl (!! bsSep s t) (!! iald t (exp (Lsyl (bi1i mMember) lraMapIn)))))))

		# -- Each lambda that was read is good
		(theorem F lraNoMz ((A class)) #"~ A e. mz" '(ax_mp (Lsyl xNone (iand (La1i mEqId) Lid)) inot))
		(theorem F lraNoEntry ((A X Y class)) #"A e. mz -> X = Y" '(sylc absurd (La1i lraNoMz) Lid))
		(theorem F lraNoRead ((A P B K C Q R D N S class)) #"A e. mz -> lraBody P B K C Q R D N S" '(sylc absurd (La1i lraNoMz) Lid))
		(define F (fold (over-classes '(P B C)) F (list (list 'lraGoodOf '(k w) "lraGoods P B C -> lraGoodAt P B C k w"))))
		(theorem F lraBodyRead ((P B class) (k c q d n s set) (bound r set)) #"lraGoods P B mz /\ pr k (lra_read c q d n s) e. B -> E. r lraBody P B k c q r d n s"
			(let ((read '((c . q) d n . s)))
				(open `(Lmpd anr (Lsyl (lraGoodOfAt xSetS ,(tset read)) anl))
					(list '() `(!! xPut r (xSetN pZeroNat) (Lsyl lraNoRead ,(down 'anr))))
					(list '(c1 q1 r1 d1 n1 s1)
						(let ((is (at-of (meet read '((c1 . q1) d1 n1 . s1) (fst 'anr)))))
							`(!! xPut r xSetS (mpbird (Lsyl lraBodyC (iand ,refl (iand ,(down (is 'c)) (iand ,(down (is 'q)) (iand anr (iand ,(down (is 'd)) (iand ,(down (is 'n)) ,(down (is 's)))))))))
								,(down (snd 'anr)))))))))
		(def F local lraGoodLambda ((P M K U N Q E S T J class)) wff
			#"(U = lpr_lambda N Q E S /\ lpg_takes Q N T) /\ (lpg_block P K lpd_body J /\ lpg_expr P M E (lpr_args T S) mz u1 u2 J)")
		(theorem F lraGoodLambdaC ((P M K U N Q E S T J A C D F G H class))
			#"N = A /\ (Q = C /\ (E = D /\ (S = F /\ (T = G /\ J = H)))) -> (lraGoodLambda P M K U N Q E S T J <-> lraGoodLambda P M K U A C D F G H)" (proof (by congr)))
		(theorem F lraLambdaOf ((P B class) (k u set) (bound n q e s t j set))
			(flat #"(lraFun B /\ lraGoods P B mz) /\ pr k u e. lraMap B -> lpr_only (lraMap B) k u /\ E. n E. q E. e E. s E. t E. j lraGoodLambda P (lraMap B) k u n q e s t j")
			(open '(Lsyl (bi1i lraMapAt) anr)
				(list '(c1 q1 d1 n1 s1 e1 t1)
					(open `(Lsyl (!! lraBodyRead r1) (iand ,(snd (fst 'anl)) ,(fst (fst 'anr))))
						(list '(r1)
							(open 'anr
								(list '(e2 j2)
									(let* ((read (snd (up 2))) (fun (fst (fst (up 3))))
											(same `(Lsyl lraExprSame (iand (iand (iand ,(snd (fst 'anr)) ,(fst (snd (fst read)))) ,refl) ,refl))))
										`(iand (Lsyl lraOnly (iand ,fun (Lsyl (bi1i lraMapAt) ,(snd (up 3)))))
											,(foldr (λ (x p) `(!! xPut ,x xSetS ,p))
												`(mpbird (Lsyl lraGoodLambdaC (iand ,(at 6 1) (iand ,(at 6 2) (iand ,(at 6 3) (iand ,(at 6 4) (iand ,(at 6 5) ,(at 6 6)))))))
													,(downs 6 `(iand
														(iand ,(tr (snd read) `(sylc xPairEq ,refl (sylc xPairEq ,refl (sylc xPairEq ,(sym same) ,refl)))) ,(fst (fst 'anr)))
														(iand ,(fst (snd 'anr)) (Lsyl (lraDoesOf ,(tset '((0 . r1) . t1)))
															(iand ,(snd (snd 'anr)) (iand ,fun (Lsyl lraScopeInArgs ,(snd (snd (fst read)))))))))))
												'(n q e s t j)))))))))))

		# -- The start
		(define body-types
			(let ((cons-set (λ (a b) `(ax_mp ,b (ax_mp ,a sxd_consSet))))) (the 'lpd_body (cons-set (tset '(4 . 0)) (cons-set (tset '(5 . 0)) (num-set 0))))))
		(theorem F lraFunsNone () #"lraFuns mz" '(!! ax_gen k1 (!! ax_gen x1 (!! ax_gen y1 (Lsyl lraNoEntry anl)))))
		(theorem F lraMainC ((P M E J K class))
			#"J = K -> (lpg_block P mz lpd_body J /\ lpg_expr P M E mz mz u1 u2 J <-> lpg_block P mz lpd_body K /\ lpg_expr P M E mz mz u1 u2 K)" (proof (by congr)))
		(def F local lraIsProgram ((P E M class) (dummy j set)) wff #"lpg_lambdas P M /\ E. j (lpg_block P mz lpd_body j /\ lpg_expr P M E mz mz u1 u2 j)")
		(define does `(Lsyl lcnDoesC (iand Lid ,refl)))
		(theorem F lraProgramIs ((P E class) (bound m set)) #"lpg_only P /\ E. m lraIsProgram P E m -> lpg_program P E" 'Lid)
		(theorem F lraInC ((X M N class)) #"M = N -> (X e. M <-> X e. N)" (proof (by congr)))
		(theorem F lraBodiesC ((P M N class) (bound b u n q e s t j set)) #"M = N -> (lpg_lambdas P M <-> lpg_lambdas P N)"
			`(!! aleqd b (!! aleqd u (imeqd lraInC (aneqd lcnOnlyByC ,(all '(n q e s t j) `(aneqd (La1i biid) (aneqd (La1i biid) ,does))))))))
		(theorem F lraIsProgramC ((P E M N class)) #"M = N -> (lraIsProgram P E M <-> lraIsProgram P E N)"
			`(aneqd (!! lraBodiesC b1 u1 n1 q1 e1 s1 t1 j2) (!! exeqd j1 (aneq2d ,does))))
		(theorem F lraProgramC ((L P E D class)) #"E = D -> (lt_forms L E /\ lpg_program P E <-> lt_forms L D /\ lpg_program P D)" (proof (by congr)))
		(theorem F lraFromStart ((l z b set) (bound e set)) #"lraWell z b (lra_start l) -> E. e (lt_forms l e /\ lpg_program z e)"
			(let* ((end `((7 0 ,body-types . 0) . 0)) (well `(Lsyl (lraWellOutAt ,@(map tset (list (cons '(0 (1 . l) 0 1 . 2) end) 0 0 0 0 0))) Lid)))
				(open `(Lsyl ,(cons 'lraDoAt (map tset (list '(1 . l) 0 1 2 end 0 0 0))) ,(fst well))
					(list '(e1 j1 p1)
						(let* ((held (down (snd well))) (funs (snd (fst held))) (none '(La1i lraFunsNone)) (fun `(iand (Lmpd ,none ,(snd funs)) (La1i lraMapSet))) (says (fst 'anr))
								(block (fst `(Lsyl ,(cons 'lraClosedAt (map tset (list 0 body-types 0 0 'p1 0 0 'j1))) (iand ,(fst (snd says)) ,(snd 'anr)))))
								(main `(!! xPut j2 xSetS (mpbird (Lsyl lraMainC anr)
											,(down `(iand ,block (Lsyl (lraDoesOf ,(tset 0)) (iand ,(snd (snd says)) (iand ,fun (La1i lraScope0)))))))))
								(lambdas `(!! iald k1 (!! iald u1 (exp (Lsyl (!! lraLambdaOf n1 q1 e2 s1 t1 j3) (iand ,(down `(iand ,fun ,(snd held))) anr)))))))
							`(!! xPut e xSetS (mpbird (Lsyl lraProgramC anr) ,(down
								`(iand (Lsyl (lraFmOfAt ,(tset 0) xSetS xSetS) ,(fst says))
									(Lsyl (!! lraProgramIs m1) (iand (Lmpd ,none ,(fst funs)) (!! xPut m1 lraMapSet (mpbird (Lsyl lraIsProgramC anr) ,(down `(iand ,lambdas ,main)))))))))))))))

		# -- The steps, from the last one back
		(define ends-step #"E. o E. n E. s y = lra_st mz o n s p m \/ E. x E. z ((z e. i /\ lra_step x z) /\ y = x)")
		(def F local lraEndsStep ((p m i y set) (dummy o n s x z set)) wff ends-step)
		(theorem F lraEndsStepC ((p m i y j x set)) #"i = j /\ y = x -> (lraEndsStep p m i y <-> lraEndsStep p m j x)" (proof (by congr)))
		(theorem F lraEndsAt ((p m i y set)) #"iterEdge i y (lra_endsRule p m) <-> lraEndsStep p m i y" (with-dummies (n1 n2 n3 n4 n5) (step-at 'lraEndsStepC)))
		(theorem F lraHeldAll ((P B class)) #"lraHeld P B P B"
			(let ((all (λ (p) `(!! ax_gen k1 (!! ax_gen w1 ,p)))))
				`(iani (iani (iani ,(all 'Lid) ,(all 'Lid)) (iani Lid Lid)) ,(all 'orl))))
		(theorem F lraMemberHas ((bound z set) (P T class) (i set)) #"A. z (z es. i -> z ec. P) /\ T e. i -> T e. P"
			(open '(Lsyl (bi1i (!! df_clel u)) anr)
				(list '(u) `(sylc xElL ,(fst 'anr) (Lsyl sx_elOf (sylc (!! sx_hypAt z) ,(down 'anl) (Lsyl (bi1i mMember) ,(snd 'anr))))))))
		(theorem F lraEndsBack ((p m i y set) (bound x z set)) #"A. z (z es. i -> z ec. {x | lraWell p m x}) /\ iterEdge i y (lra_endsRule p m) -> lraWell p m y"
			(open '(Lsyl (bi1i lraEndsAt) anr)
				(list '(o1 n1 s1) `(mpbird (Lsyl lraWellC anr) (La1i (ax_mp (iani lraNone lraHeldAll) (lraWellInAt ,@(map tset '(0 o1 n1 s1 p m)))))))
				(list '(x1 z1)
					`(mpbird (Lsyl lraWellC ,(snd 'anr)) (Lsyl lraWellStep (iand ,(snd (fst 'anr)) (Lsyl (Lsyl (!! sx_abE x o lraWellC) (!! lraMemberHas z)) (iand ,(down 'anl) ,(fst (fst 'anr))))))))))
		(theorem F lraEndsWell ((p m set) (Y class) (bound x o i y z set)) #"lra_ends p m Y -> lraWell p m Y" (ind-by 'lraWellC '(!! lraEndsBack x z)))
		(theorem F pub lra_program ((l z b set) (bound e set)) #"lra_ends z b (lra_start l) -> E. e (lt_forms l e /\ lpg_program z e)"
			'(Lsyl (!! lraFromStart e) (!! lraEndsWell x1 o1 i1 y1 z1)))
	))
