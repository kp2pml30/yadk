# The blocks `two` and `made-two`: a new object with a word and 2 slots, a pair or a value with a type
(define-library (frontend lisp lower proof pairs)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) ANY BV64 look enter word-of run-let run-do set-of-body)
		(only (frontend lisp lower proof makes) body-of has run-make)
		(only (frontend lisp lower proof answers) run-to)
		(only (frontend lisp lower proof tests) stores lit-nat const-let world-cont)
		(prefix (only (frontend lisp lower proof cells) F) frontend/lisp/lower/proof/cells:)
		(prefix (only (frontend lisp lower proof codes) F) frontend/lisp/lower/proof/codes:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/pairs"))
		(import-unit F frontend/lisp/lower/proof/cells:F)
		(import-unit F frontend/lisp/lower/proof/codes:F)
		(define V 'xSetS)

		# -- What the object is

		(def F lz_isTwo ((W R A B class)) wff #"W = lz_isPair /\ R = lm_pair A B \/ W = lz_isTyped /\ R = lp_typed A B")
		(theorem F lzTwoOnce ((H X N K class)) #"N = K -> (lz_word H X N <-> lz_word H X K)" (proof (by congr)))
		(theorem F lzTwoInC ((Y C H X P V class) (a z set)) #"a = z -> (lz_slot H X P a /\ lz_rep Y C H a V <-> lz_slot H X P z /\ lz_rep Y C H z V)" (proof (by congr)))
		(theorem F lzTwoSlot ((Y C H X P V class) (z set) (bound a set)) #"lz_slot H X P z /\ lz_rep Y C H z V -> lz_repIn Y C H X P V"
			'(!! opsUse a (La1i xSetS) (Lsyl (!! iex a) (mpbird (Lsyl lzTwoInC anr) anl))))
		(theorem F lzTwoIs ((Y C H X N R A B class) (hX #"xSet X") (hA #"xSet A") (hB #"xSet B"))
			#"lz_isTwo N R A B /\ (lz_word H X N /\ (lz_repIn Y C H X mz A /\ lz_repIn Y C H X u1 B)) -> lz_rep Y C H X R"
			(let ((one (λ (thm) `(mpbird (Lsyl lzRepAt ,(snd 'anr)) (Lsyl ,thm (iand (mpbid (Lsyl lzTwoOnce ,(fst 'anr)) ,(pth 'anl 'anr 'anl)) ,(pth 'anl 'anr 'anr)))))))
				(split 'anl (one '(lz_pairIs hX hA hB)) (one '(lz_typedIs hX hA hB)))))

		# -- `made-two`

		(define at-end "(lm_rt (lm_one R) c)")
		(define given (str "((" world-cont " /\\ (lz_isTwo N R a b /\\ (lz_rep Y C H x a /\\ lz_rep Y C H y b))) /\\ (pNat N /\\ paLT N word_mod64))"))
		(define env18 "(sxd_from1 (sxd_cons (pr yo_any (yo_ofObj o)) (sxd_cons (pr (yb_bv u40) N) (sxd_cons (pr yo_any x) (sxd_cons (pr yo_any y) (sxd_cons (pr yo_any k) (sxd_cons (pr yo_any z) mz)))))))")
		(define any-of-set (cons ANY `(La1i ,V)))
		(define object `(xSetP ,(num 1) ,V))
		(define k18 (body-of 18))
		(define empty-set `(ax_mp (iani ,(bkM-nat 2) (xSetP ,(num 1) ,(num 0))) skv_repSet))
		(theorem F lzMadeTwoAt ((U I T P Y C L M N R class) (H class) (o j x y a b k z c set) (bound g d e1 set) (hN #"xSet N") (hR #"xSet R"))
			(str "(lz_hasRuntime P /\\ yo_makes H u2 u8 o j) /\\ " given " -> lz_goes U I T P Y C L j M " env18 " lzb_18 " at-end)
			(let*
				((q (λ path (λ (n) (apply pth (cons (up n) path))))) (world (q 'anr 'anl 'anl 'anl)) (cont (q 'anr 'anl 'anl 'anr)) (two (q 'anr 'anl 'anr 'anl)) (reps (q 'anr 'anl 'anr 'anr)) (word (q 'anr 'anr))
					(env (λ (n) (enter (list (cons ANY `(La1i ,object)) (word-of (fst (word n))) any-of-set any-of-set any-of-set any-of-set))))
					(new (λ (n) `(Lsyl lzMakingNew (iand ,((q 'anl 'anr) n) (La1i ,(bkM-nat 2))))))
					(set0 `(La1i ,empty-set)) (set1 `(Lsyl skvSetSet (iand ,set0 (La1i (iani ,(num 0) ,V))))) (set2 `(Lsyl skvSetSet (iand ,set1 (La1i (iani ,(num 1) ,V)))))
					(made0 (λ (n) `(Lsyl lzMakingSet (iand ,(new n) (iand ,set0 (La1i ,V))))))
					(made1 (λ (n) `(Lsyl lzMakingSet (iand ,(made0 n) (iand ,set1 (La1i ,V))))))
					(made2 (λ (n) `(Lsyl lzMakingSet (iand ,(made1 n) (iand ,set2 (La1i ,V))))))
					(write-slot
						(λ (env d i c made)
							`(Lsyl (skv_opWriteSlot ,(num 1) ,(num (+ 7 i)) ,(num c))
								(iand anr (iand
									(iand (iand ,(look (env d) 1) ,(snd (made d))) (iand (iand ,(look (env d) (+ 7 i)) (La1i ,(bkM-lt i 2))) ,(look (env d) c)))
									(La1i (iani ,(num i) ,V))))))))
				`(!! iald g (skr_sets
					,(const-let k18 1 64 0 env (λ (k env) (const-let k 1 64 1 env (λ (k env)
						(uses '(d) `(Lsyl (!! skv_wordStored d) ,(word 1))
							(let ((worded (λ (n) `(Lsyl lz_worded (iand (La1i (iani lzZeros (iani ,(bkM-nat 0) lzEight0))) ,(at n 2))))))
								(run-do k
									`(Lsyl (skv_opWriteOctets ,(num 1) ,(num 7) ,(num 2) ,(num 8) ,(num 64) lzEight8)
										(iand anlr (iand
											(iand (iand ,(look (env 2) 1) ,(snd (new 2))) (iand (iand ,(look (env 2) 7) ,(look (env 2) 2)) anr))
											(iand (iand (La1i ,(num 0)) (La1i hN)) (La1i ,V)))))
									(let* ((k1 (caddr k)) (k2 (caddr k1)))
										`(skr_sets ,(run-do k1 (write-slot env 3 0 3 made0)
											`(skr_sets ,(run-do k2 (write-slot env 4 1 4 made1)
												(note `(Lsyl lz_madeWorld (iand (iand ,(world 4) ,(made2 4))
														(Lsyl (lz_wholeSet ,(num 1) ,V) (Lsyl (lz_wholeSet ,(num 0) ,V) (Lsyl lz_wholeNew (iand (La1i ,(bkM-nat 2)) ,(fst (worded 4))))))))
													(let*
														((obj (snd (made2 5))) (kept (λ (rep) `(Lmpd ,rep (Lsyl lz_repKeep ,(snd 'anr)))))
															(slot (λ (i is rep) `(Lsyl (!! lzTwoSlot e1) (iand (Lsyl lz_objectSlot (iand ,obj (iand (La1i ,(bkM-lt i 2)) ,is))) ,(kept rep)))))
															(slot1 `(La1i (ax_mp (iani ,(num 1) ,V) skv_here)))
															(slot0 `(Lsyl skv_there (iand (La1i ,(ne 0 1)) (La1i (ax_mp (iani ,(num 0) ,V) skv_here))))))
														(all-of '(g) `(Lsyl (lz_toReturn ,(num 1) ,(num 5) ,(num 6) ,object ,V ,V hR ,V)
															(iand ,((q 'anl 'anl) 5)
																(iand
																	(iand ,(fst 'anr)
																		(iand
																			(Lsyl (lzTwoIs ,object ,V ,V) (iand ,(two 5) (iand
																				(Lsyl lz_objectWord (iand ,obj ,(snd (worded 5))))
																				(iand ,(slot 0 slot0 (fst (reps 5))) ,(slot 1 slot1 (snd (reps 5)))))))
																			(Lmpd ,(cont 5) (Lsyl lz_contKeep ,(snd 'anr)))))
																	(iand (iand ,(look (env 5) 1) ,(look (env 5) 5)) ,(look (env 5) 6))))))))))))))))))))))))

		# -- `two`

		(define k17 (body-of 17))
		(define given17 (str "(lz_hasRuntime P /\\ lz_stops U I T P Y C L " at-end ") /\\ (" given " /\\ "
			"(((skv_is G u1 (pr (yb_bv u40) N) /\\ skv_is G u2 (pr yo_any x)) /\\ skv_is G (Tb1 u1) (pr yo_any y)) /\\ (skv_is G u4 (pr yo_any k) /\\ skv_is G (Tb1 u2) (pr yo_any z)))) -> "
			"lz_goes U I T P Y C L H M G lzb_17 " at-end))
		(theorem F lzTwoAt ((U I T P Y C L H M G N R class) (x y a b k z c set) (bound g o j g1 d e1 set) (hN #"xSet N") (hR #"xSet R")) given17
			(let*
				((q (λ path (λ (n) (apply pth (cons (up n) path)))))
					(env (λ (n) `((1 ,((q 'anr 'anr 'anl 'anl 'anl) n) #f) (2 ,((q 'anr 'anr 'anl 'anl 'anr) n) #f) (3 ,((q 'anr 'anr 'anl 'anr) n) #f) (4 ,((q 'anr 'anr 'anr 'anl) n) #f) (5 ,((q 'anr 'anr 'anr 'anr) n) #f))))
					(vals (list (word-of ((q 'anr 'anl 'anr 'anl) 1)) any-of-set any-of-set any-of-set any-of-set)) (rt ((q 'anl 'anl) 1)))
				`(!! iald g (skr_sets
					,(const-let k17 1 64 2 env (λ (k env) (const-let k 1 64 8 env (λ (k env)
						(run-make 'o 'j k (env 1) (num 2) (num 8) vals (set-of-body k18) (has 18 rt) (has 1 rt)
							(all-of '(g) `(Lsyl lz_stopsAt ,((q 'anl 'anr) 1)))
							(all-of '(g) `(Lsyl (!! lzMadeTwoAt g1 d e1 hN hR) (iand (iand ,((q 'anl 'anl) 2) anr) ,((q 'anr 'anl) 2)))))))))))))
		(theorem F pub lz_makesTwo ((U I T P Y C L H M G N R class) (x y a b k z c set) (hN #"xSet N") (hR #"xSet R")) given17 (named '(lzTwoAt hN hR)))
))
