# What is not held has the counts of the objects, and all places between them
(define-library (backend collector proof tallied)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) all inst)
		(prefix (only (backend collector proof heaped) F) backend/collector/proof/heaped:)
		(prefix (only (backend collector proof grown) F) backend/collector/proof/grown:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/tallied"))
		(import-unit F backend/collector/proof/heaped:F)
		(import-unit F backend/collector/proof/grown:F)
		(define str string-append)
		(define one `(La1i ,(bkM-nat 1)))
		(define base #"((cgc_rest Y L C A I T G /\ obl_space Y G N) /\ (cgd_void I /\ pNat T))")
		(define part "(cgd_part Y (cgd_rest (cgd_held I G N)))")

		# --The word of the counts of 1 object
		(theorem F cgd_sizeNat ((Y L C A I T G N class)) (str base " -> pNat N") (named (pth 'anl 'anr 'anl 'anr)))
		(theorem F cgd_headOf ((Y L C A I T G N class) (bound v r b s d h set))
			(str base #" /\ cgc_obj I v r b s d -> E. h (cgc_headAt " part #" v h /\ cgc_head r b h)")
			(let* ((old (mps '(!! cgi_oldAt v r b s d h n) '(Lsyl anl (Lsyl anl (Lsyl cgd_keptOf anl))) 'anr)) (reg (λ (d) (at d 1))))
				(named `(Lmpd (Lsyl (!! cgi_bodyRegion u n) ,(fst old)) ,(elim '(u n)
					`(Lmpd (Lsyl ,(snd old) anl) (!! eximd h (exp (iand
						(Lmpd (Lsyl (!! cgs_headE z) (Lsyl anl anr)) ,(elim '(z)
							`(Lmpd ,(mps 'cgc_headNat `(iand (Lsyl anl (Lsyl anl (Lsyl anl ,(reg 3)))) (Lsyl obl_regionNz ,(reg 3))) '(Lsyl anl anr))
								(exp (Lsyl cgs_headI (iand anr (iand (Lsyl anl anlr) (Lsyl (imp cga_sameWord) (iand
									(Lsyl cgd_partSlice (Lsyl (!! cgd_wordHead x v r b s d u n w c f t e p l z q m i k g j)
										(iand (iand (Lsyl cgd_keptOf (Lsyl anl ,(up 4))) (iand (Lsyl anr ,(up 4)) ,(reg 4)))
											(iand (Lsyl cgd_sizeNat (Lsyl anl ,(up 4))) (iand anr (Lsyl anl anlr))))))
									(Lsyl anr anlr))))))))))
						(Lmpd (Lsyl anr anr) (eord (exp (Lsyl cgc_noneCopy (iand anr (Lsyl anr ,(up 3))))) (exp (Lsyl anr anr)))))))))))))

		# --1 place of no object
		(theorem F cgd_oneLe_ ((A X class)) #"(pNat A /\ pNat X) /\ paLT X (pAdd A u1) -> ~ paLT A X" (proof (by lia :cert ((0 1)))))
		(theorem F cgd_oneWin ((A class) (x set)) #"pNat A /\ seq_win A u1 x -> x = A"
			'(Lsyl cgm_between (iand (iand (Lsyl anl cgr_winNat) anl) (iand (Lsyl anl (Lsyl anr cgr_winNat)) (Lsyl cgd_oneLe_ (iand (iand anl (Lsyl anl cgr_winNat)) (Lsyl anr (Lsyl anr cgr_winNat))))))))
		(theorem F cgd_atE ((A K X class)) #"cgd_at A K X -> pNat X /\ (~ paLT X A /\ paLT X (pAdd A K))" 'Lid)
		(theorem F cgd_usedOf ((I class) (x set) (bound v r b s d u n set)) #"cgd_ofObj I x -> cgm_used I x"
			(let ((names '(v r b s d u n)) (nats '(Lsyl obl_regionNat (Lsyl anr anl))) (in '(Lsyl cgd_atE (Lsyl cgd_inRegion (iand (Lsyl anr anl) anr)))))
				`(Lsyl ,(foldr (λ (x p) `(!! eex ,x ,p)) `(Lsyl (!! cge_usedI ,@names) ,(ex names `(iand anl (Lsyl cgr_winI (iand
						(iand (Lsyl anl ,nats) (iand (Lsyl anl ,in) (Lsyl anr ,nats))) (Lsyl anr ,in)))))) names)
					(!! cgd_ofObjE ,@names))))
		(theorem F cgd_heldOne ((T G U I class) (bound m set)) #"cgu_held T G U /\ ((pNat T /\ pNat G) /\ (pNat I /\ (~ paLT I T /\ paLT I G))) -> mem_raw_readable U I u1"
			(let ((g (λ path (apply pth (append (list 'anl 'anr) path)))))
				(named `(Lmpd anl (!! opsElim m (exp ,(mps 'abp_winRead (g 'anl 'anl) (g 'anr 'anl) one (g 'anr 'anr 'anl)
					`(mpbird (noteqd (Lsyl word_ltCongL (Lsyl anr anr))) (Lsyl cge_step_ (iand (iand ,(g 'anr 'anl) ,(g 'anl 'anr)) ,(g 'anr 'anr 'anr)))) '(Lsyl anl anr))))))))
		(define given (str base #" /\ cgu_held T G Y"))
		(theorem F cgd_placeOf ((Y L C A I T G N class) (bound i j v r b s d u n m set))
			(str "(" given #") /\ (pNat i /\ (~ paLT i T /\ paLT i G)) -> mem_raw_readable " part #" i u1 \/ cgm_used I i")
			(let ((free `(mtd anr (exp (Lmpd (Lsyl (bi1i cgd_heldAt) anr) (eord
					(exp (Lsyl (!! cgd_usedOf v r b s d u n) anr))
					(exp (sylc absurd (Lsyl anl (Lsyl anr (Lsyl cgd_atE anr))) (Lsyl anr (Lsyl anr (Lsyl anr ,(up 3)))))))))))
					(here (λ (d) `(Lsyl anr ,(up d)))))
				`(casesd (exp (orrd anr)) (exp (orld ,(mps 'cga_sameRead
					`(Lsyl cgd_partSlice (Lsyl (!! cgd_withinI j) ,(all '(j) `(exp (Lsyl (bi2i cgd_restAt) (mtd (Lsyl ,free anl)
						(exp (sylc xElL (Lsyl cgd_oneWin (iand (Lsyl anl ,(here 3)) anlr)) anr))))))))
					`(Lsyl (!! cgd_heldOne m) (iand (Lsyl anr (Lsyl anl ,(up 1))) (iand (Lsyl anr (Lsyl cgd_keptOf (Lsyl anl (Lsyl anl ,(up 1))))) ,(here 1))))))))))
		(theorem F pub cgd_countsOf ((Y L C A I T G N class)) (str given " -> cgm_counts " part " I T G")
			(named `(Lsyl (!! cge_countsI v r b s d h i) (iand
				,(all '(v r b s d) '(exp (Lsyl (!! cgd_headOf v r b s d h) (iand (Lsyl anl anl) anr))))
				,(all '(i) '(exp (!! cgd_placeOf i j v r b s d u n m)))))))
	))
