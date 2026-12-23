# A decoded program gives at most 1 value at an input, so `sxm_run` of it is a set, the result of its one run
(define-library (frontend sx source det)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(frontend sx source tac)
		(prefix (only (frontend sx source dec) F) frontend/sx/source/dec:)
		(prefix (only (frontend sx source states) F) frontend/sx/source/states:))
	(export F)
	(begin
		(define F (unit "frontend/sx/source/det"))
		(import-unit F frontend/sx/source/dec:F)
		(import-unit F frontend/sx/source/states:F)

		# -- Decoded programs
		(theorem F pub srd_rowsMap ((R class)) #"sx_isList sxt_SRow R -> srd_map (srd_rows R)" '(Lsyl srdTableMap srdRowsTable))
		(theorem F pub srd_progMap ((P class)) #"sx_isList sxt_SFun P -> srd_map (srd_prog P)" '(Lsyl srdTableMap srdProgTable))
		(theorem F pub srd_progAt ((P class) (n p set) (bound f set))
			#"sx_isList sxt_SFun P -> pr n p e. srd_prog P -> E. f (sx_isSFun f /\ p = srd_fun f)"
			'(exp (Lsyl srdFunsAt (iand (Lsyl srdProgFuns anl) anr))))

		# -- Input and output
		(theorem F pub srd_natFun ((n v w set)) #"sxm_nat n v -> sxm_nat n w -> v = w" 'srdNatFun)
		(theorem F pub srd_natInj ((n m v set)) #"sxm_nat n v -> sxm_nat m v -> n = m" 'srdNatInj)
		(theorem F pub srd_natsFun ((s v w set)) #"sxm_nats s v -> sxm_nats s w -> v = w" 'srdListFun)
		(theorem F pub srd_natsInj ((s t v set)) #"sxm_nats s v -> sxm_nats t v -> s = t" 'srdListInj)
		(theorem F pub srd_outFun ((v f g set)) #"sxm_out v f -> sxm_out v g -> f = g"
			# the facts P of a value ('ok W) and Q of another constructor exclude each other
			(lets ((p1 (down 'anr)) (p2 'anr)
					(apart (λ (w p t u q) `(sylc absurd ,(snd (fst q)) ,((at-of (meet (cons t u) `(5 ,w . 0) (tr2 (fst (fst q)) (fst (fst p))))) t)))))
				`(exp ,(open 'anl
					(list '(s1 w1)
						(open (down 'anr)
							(list '(s2 w2)
								(let ((w ((at-of (meet '(5 w1 . 0) '(5 w2 . 0) (tr2 (fst (fst p1)) (fst (fst p2))))) 'w1)))
									(to (tr (snd p1)
											(tcong '(0 . s1)
												(λ (_) `(sylc srdListInj ,(snd (fst p1)) (mpbird (Lsyl sx_indCong (sylc xPairEq ,refl ,w)) ,(snd (fst p2)))))))
										(snd p2))))
							(list '(t2 w2) (apart 'w1 p1 't2 'w2 p2))))
					(list '(t1 w1)
						(open (down 'anr)
							(list '(s2 w2) (apart 'w2 p2 't1 'w1 p1))
							(list '(t2 w2) (to (snd p1) (snd p2)))))))))

		# -- Runs. What is at each step: a good state from which U is still reached
		(def F local srdReach ((P class) (u set) (dummy c a set)) class #"relationClass c a (srdOk a /\ io_chain a (sxm_step P) u)")
		(theorem F srdReachAt ((P class) (u n s set)) #"iterEdge n s (srdReach P u) <-> srdOk s /\ io_chain s (sxm_step P) u"
			`(!! relationAt c1 a1 @ exp @ aneqd (Lsyl srdOkC ,(eqs 'anr)) (!! exeqd n1 (Lsyl foldInit anr))))
		(theorem F srdChainAt ((R class) (s t u set)) #"s = t -> (io_chain s R u <-> io_chain t R u)" `(!! exeqd n1 (Lsyl foldInit (bi1i mSetEq))))
		(theorem F srdReachStable ((P class) (s u v set))
			#"(sx_isList sxt_SFun P /\ u = sxm_rt v mz) /\ (srdOk s /\ io_chain s (sxm_step (srd_prog P)) u) -> foldStable s (sxm_step (srd_prog P)) (srdReach (srd_prog P) u)"
			(lets ((here '(Lsyl (bi1i srdReachAt) (Lsyl anr anl))) (typed '(Lsyl anl (Lsyl anl (Lsyl anl anl)))) (step 'anr))
				`(iand (!! iald e1 @ a1d @ Lsyl (bi2i srdReachAt) anr)
					(!! iald n1 @ !! iald m1 @ !! iald a1 @ !! iald b1 @ exp @ a1d @ exp @ Lsyl (bi2i srdReachAt) @
						iand (Lsyl srdKeep (iand (iand (Lsyl srdProgFuns ,typed) ,(fst here)) ,step))
							,(open `(Lsyl (!! io_chainHead t1) ,(snd here))
								(list '() `(Lsyl srdRtEnd (iand ,(tr '(opsSym anr) (down '(Lsyl anr (Lsyl anl (Lsyl anl anl))))) ,(down step))))
								(list '(t1)
									`(mpbid (Lsyl srdChainAt (Lsyl srdDet
												(iand (iand (Lsyl srd_progMap ,(down typed)) ,(down (fst here))) (iand ,(fst 'anr) ,(down step)))))
										,(snd 'anr))))))))
		(theorem F srdRun ((P class) (s t u v w set))
			#"(sx_isList sxt_SFun P /\ srdOk s) /\ ((t = sxm_rt v mz /\ sxm_to (srd_prog P) s t) /\ (u = sxm_rt w mz /\ sxm_to (srd_prog P) s u)) -> v = w"
			(open (snd (fst 'anr))
				(list '(n1)
					(note
						`(Lsyl (bi1i srdReachAt) (sylc foldInduction
							(Lsyl srdReachStable (iand (iand ,(down '(Lsyl anl anl)) ,(down (fst (snd 'anr)))) (iand ,(down '(Lsyl anr anl)) ,(down (snd (snd 'anr)))))) anr))
						(open `(Lsyl (!! io_chainHead t1) ,(snd 'anr))
							(list '() ((at-of (meet '(1 v . 0) '(1 w . 0) (tr2 (downs 3 (fst (fst 'anr))) (tr (sym 'anr) (downs 3 (fst (snd 'anr))))))) 'v))
							(list '(t1) `(Lsyl srdRtEnd (iand ,(downs 3 (fst (fst 'anr))) ,(fst 'anr)))))))))
		(theorem F pub srd_givesFun ((P class) (w v u set))
			#"sx_isList sxt_SFun P -> sxm_gives (srd_prog P) w v -> sxm_gives (srd_prog P) w u -> v = u"
			(lets ((g1 (down 'anr)) (g2 'anr) (s1 (fst (fst g1))))
				`(exp (exp ,(open '(Lsyl anr anl)
					(list '(s1 t1)
						(open (down 'anr)
							(list '(s2 t2)
								`(Lsyl srdRun (iand (iand ,(downs 2 '(Lsyl anl anl)) (Lsyl srdStart ,s1))
									(iand (iand ,(snd (fst g1)) ,(snd g1))
										(iand ,(snd (fst g2)) (mpbid (Lsyl srdChainAt ,(to (fst (fst g2)) s1)) ,(snd g2))))))))))))))

		# -- The result
		(theorem F srdGivesC ((P V W U X class)) #"V = W /\ U = X -> (sxm_gives P V U <-> sxm_gives P W X)"
			`(!! exeqd s1 @ !! exeqd t1 @ aneq1d @ aneqd
				(Lsyl Teqeq2 @ sylc xPairEq ,refl @ sylc xPairEq ,refl @ sylc xPairEq (Lsyl smSetC (iand (iand ,refl ,refl) anl)) ,refl)
				(Lsyl Teqeq2 @ sylc xPairEq ,refl @ sylc xPairEq anr ,refl)))
		(theorem F srdOutC ((V W F G class)) #"V = W /\ F = G -> (sxm_out V F <-> sxm_out W G)"
			(let ((e '(aneqd (aneq1d (Lsyl Teqeq1 anl)) (Lsyl Teqeq1 anr)))) `(oreqd (!! exeqd s1 @ !! exeqd w1 ,e) (!! exeqd t1 @ !! exeqd w1 ,e))))
		(theorem F srdRunC ((P I J class)) #"I = J -> sxm_run P I = sxm_run P J"
			`(!! mAbsCond x1 @ !! exeqd w1 @ !! exeqd v1 @ !! exeqd f1 @ aneq1d @ aneq1d @ Lsyl sx_indCong (sylc xPairEq Lid ,refl)))
		(define run-at '(!! mBeta u1 @ !! exeqd w1 @ !! exeqd v1 @ !! exeqd f1 @ aneq2d elemEq))
		(theorem F pub srd_runIs ((P class) (i w v f set))
			#"sx_isList sxt_SFun P -> sxm_nats i w -> sxm_gives (srd_prog P) w v -> sxm_out v f -> sxm_run (srd_prog P) i = f"
			(lets ((typed '(Lsyl anl (Lsyl anl anl))) (in '(Lsyl anr (Lsyl anl anl))) (gives '(Lsyl anr anl))
					(p 'anr) (w= `(sylc srdListFun ,(down in) ,(fst (fst p))))
					(v= `(Lmpd (mpbird (Lsyl srdGivesC (iand ,w= ,refl)) ,(fst (snd (fst p)))) (sylc srd_givesFun ,(down typed) ,(down gives))))
					(f= `(sylc srd_outFun ,(down 'anr) (mpbird (Lsyl srdOutC (iand ,v= ,refl)) ,(snd (snd (fst p)))))))
				(exps 3 `(Lsyl (bi2i (!! df_cleq x1)) (!! iald x1 (bitrd (La1i ,run-at) (bitrd (ibid
					(Lcom12 ,(el-ex '(w1 v1 f1) (leaf `(mpbird (Lsyl xElem2 (Lsyl (bi1i mSetEq) ,f=)) ,(snd p)))))
					(exp (!! xPut w1 (! xSetS w) (!! xPut v1 (! xSetS v) (!! xPut f1 (! xSetS f)
						(iand
							(iand (mpbird (Lsyl sx_indCong (sylc xPairEq ,refl ,(at 3 1))) ,(downs 4 in))
								(iand (mpbird (Lsyl srdGivesC (iand ,(at 3 1) ,(at 3 2))) ,(downs 4 gives))
									(mpbird (Lsyl srdOutC (iand ,(at 3 2) ,(at 3 3))) ,(downs 4 'anr))))
							(mpbird (Lsyl xElem2 (Lsyl (bi1i mSetEq) anr)) ,(downs 3 'anr))))))))
					(La1i (ax_mp mMember bicom)))))))))
		# where the program has no result, the set is empty
		(theorem F pub srd_runSet ((P class) (i set)) #"sx_isList sxt_SFun P -> xSet (sxm_run (srd_prog P) i)"
			`(casesd
				(Lcom12 ,(el-ex '(w1 v1 f1)
					(leaf
						`(!! xPut a (! xSetS f1) ,(to 'anr
							`(Lmpd ,(down (snd (snd 'anr))) (Lmpd ,(down (fst (snd 'anr))) (sylc srd_runIs ,(down 'anl) ,(down (fst 'anr))))))))))
				(exp @ !! xPut a ,(num-set 0) ,(to 'anr
					`(Lsyl (bi2i (!! df_cleq x1)) (!! iald x1 (binthd
						(mtbird (La1i ,run-at) (mtd ,(down 'anr) (La1i (!! eximi w1 @ !! eximi v1 @ !! eximi f1 anl))))
						(La1i mNoBits))))))))
		(theorem F pub srd_runAt ((P class) (a set) (bound i f set)) #"sx_isList sxt_SFun P -> E. f io_at i (sxm_run (srd_prog P) i) a f"
			`(Lsyl (!! eximi f (!! iald i (exp ,(tr 'anl '(Lsyl srdRunC (opsSym anr)))))) srd_runSet))))
