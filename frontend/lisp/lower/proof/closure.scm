# A closure: the cut, then the word, the code and the environment of the new object
(define-library (frontend lisp lower proof closure)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) ANY set-of-types)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp push over) over-classes)
		(only (frontend lisp lower proof within) step-of)
		(only (frontend lisp lower proof cells) set-code-set set-slot-set name-it-set)
		(prefix (only (frontend lisp lower proof cells) F) frontend/lisp/lower/proof/cells:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/closure"))
		(import-unit F frontend/lisp/lower/proof/cells:F)
		(define V 'xSetS)
		(define VALUE (pS (num 3) (num 0)))
		(define object (pS (num 1) V))
		(define sig-set (set-of-types (list ANY ANY ANY)))

		(def F lz_cutAt ((P N S M Z J class)) wff #"(lz_handed Z N /\ lz_pairs S) /\ skv_is P M (pr (lz_cutTypes S) J)")
		(def F lz_inBody ((U I T A O W P Y C L N class)) wff
			(flat #"(lz_follows I T (ll_step A O W) /\ lz_stopsAll U I T P Y C L (ll_step A O W)) /\ (pNat N /\ skv_is P u1 (pr (sxd_from1 mz) lzb_1))"))
		(def F lz_cloWord ((Q V class)) wff #"lz_ofCount Q V /\ (pNat V /\ paLT V word_mod64)")
		(def F lz_cloCode ((P C W B R E class)) wff #"(lz_hasBody W B -> pr (lz_ofBody B) R e. C) /\ skv_is P R (pr lz_sig E)")

		(define F (fold (over-classes '(A O W)) F
			(list (list 'lz_closureStep '(s e t d x n b g j) (step-of "yb_let x (ll_closure n b g) j" "lz_closureTo W t d x n b g j")))))
		(define F (fold (over-classes '(N K)) F
			(list (list 'lzFreeNot '(x) "((pNat N /\\ ~ paLT K (lz_free N)) /\\ paLT x N) -> ~ lz_free x = K"))))
		(theorem F lzClosureToE ((W T D N Q B G K class) (bound v set))
			#"lz_closureTo W T D N Q B G K -> E. v ((yb_at D G ll_env v /\ lz_hasBody W B) /\ T = ll_run (yb_set D N (pr ll_value (lm_clo Q B mz v))) K)" 'Lid)

		# -- Without memory
		(theorem F lzStopsAllAt ((U I T P Y C L M class) (bound s set)) #"lz_stopsAll U I T P Y C L M /\ lz_mayStop M s -> lz_stops U I T P Y C L s"
			'(Lmpd anr (Lsyl (!! eal s) anl)))
		(theorem F lzGoesAt ((U I T P Y C L H M G K S class) (bound g set)) #"lz_goes U I T P Y C L H M G K S -> skr_run I T P (lz_sim U P Y C L) H M G K (pr S (pr g g))"
			'(!! eal g))
		(theorem F lzGoesHere ((A O W class) (s class) (bound e t set)) #"E. e E. t ll_go A O W s e t -> ll_goes A O W s" 'Lid)
		(theorem F lzStopsHere ((U I T P Y C L A O W H M G class) (bound s e t g set))
			(flat #"lz_stopsAll U I T P Y C L (ll_step A O W) /\ ll_go A O W s e t -> skr_run I T P (lz_sim U P Y C L) H M G lzb_1 (pr s (pr g g))")
			`(Lsyl (!! lzGoesAt g) (Lsyl lz_stopsAt (Lsyl (!! lzStopsAllAt s) (iand anl (Lsyl lz_mayStopAt (orld (Lsyl (!! lzGoesHere e t) ,(ex '(e t) 'anr)))))))))

		# -- The finished closure
		(theorem F lzTakesWordC ((H X Q W class) (w set)) #"w = W -> (lz_word H X w /\ lz_ofCount Q w <-> lz_word H X W /\ lz_ofCount Q W)" (proof (by congr)))
		(theorem F lzTakesI ((H X Q W class) (bound w set) (hW #"xSet W")) #"lz_word H X W /\ lz_ofCount Q W -> lz_takes H X Q"
			`(!! opsUse w (La1i hW) (Lsyl (!! iex w) (mpbird (Lsyl lzTakesWordC anr) anl))))
		(theorem F lzCodeRowC ((C B Z R class) (q set)) #"q = R -> (pr B q e. C /\ Z = yo_ofCode lz_sig q <-> pr B R e. C /\ Z = yo_ofCode lz_sig R)" (proof (by congr)))
		(theorem F lzCodeI ((C B Z R class) (bound q set) (hR #"xSet R")) #"pr B R e. C /\ Z = yo_ofCode lz_sig R -> lz_code C B Z"
			`(!! opsUse q (La1i hR) (Lsyl (!! iex q) (mpbird (Lsyl lzCodeRowC anr) anl))))
		(theorem F lzMadeClosure ((Y C H G Q B V R D Z class) (o set)
				(hQ #"xSet Q") (hB #"xSet B") (hG #"xSet G") (hV #"xSet V") (hR #"xSet R") (hZ #"xSet Z"))
			(flat #"(skv_obj H o u2 u8 (yb_set (yb_set (lz_empty u2) mz (yo_ofCode lz_sig R)) u1 Z) D /\ mem_raw_loadRel D mz u8 V) /\
				((lz_ofCount Q V /\ pr (lz_ofBody B) R e. C) /\ lz_env Y C H Z G) -> lz_rep Y C H (yo_ofObj o) (lm_clo Q B mz G)")
			(let ((slot (λ (n under p) `(Lsyl lz_objectSlot (iand ,(fst 'anl) (La1i (iani ,under ,p)))))) (code (pS (num 0) sig-set 'hR)))
				`(Lsyl (lz_closureIs ,object hQ hB ,(num 0) hG hG hZ ,code)
					(iand
						(iand (Lsyl (!! lzTakesI w hV) (iand (Lsyl lz_objectWord anl) ,(pth 'anr 'anl 'anl)))
							(iand ,(slot 0 (bkM-lt 0 2) `(ax_mp (iani ,(ne 0 1) (ax_mp (iani ,(num 0) ,code) skv_here)) skv_there))
								(Lsyl (!! lzCodeI q hR) (iand ,(pth 'anr 'anl 'anr) (La1i mEqId)))))
						(iand (La1i (ax_mp (iani mEqId mEqId) orl))
							(iand ,(slot 1 (bkM-lt 1 2) `(ax_mp (iani ,(num 1) hZ) skv_here)) ,(snd 'anr)))))))

		# -- The run
		(theorem F lzRunFrom ((I T P X H M G J D K class) (g t set)) #"t = ll_run D K -> (skr_run I T P X H M G J (pr t (pr g g)) <-> skr_run I T P X H M G J (pr (ll_run D K) (pr g g)))"
			(proof (by congr)))
		(theorem F pub lz_closureRuns ((U I T A O W P Y C L N S M Z Q B G V R E K J class)
				(hN #"xSet N") (hS #"xSet S") (hM #"xSet M") (hZ #"xSet Z") (hQ #"xSet Q") (hB #"xSet B") (hG #"xSet G") (hV #"xSet V")
				(hR #"xSet R") (hE #"xSet E") (hK #"xSet K") (hJ #"xSet J"))
			(flat #"(lz_inBody U I T A O W P Y C L N /\
					(lz_cutAt P N S M Z (lz_tag N V (lz_setCode N R (lz_setSlot (lz_free N) u1 (lz_free G) (lz_nameIt N J)))) /\ (lz_cloWord Q V /\ lz_cloCode P C W B R E))) /\
					lz_runs U I T P (lz_sim U P Y C L) Y C L (ms N) (yb_set S N yo_any) K J ->
				lz_runs U I T P (lz_sim U P Y C L) Y C L N S (yb_let N (ll_closure Q B G) K) (lz_new N u2 M Z)")
			(let*
				# P of the premises and the state of the relation, with D facts behind them
				((of (λ (d . path) `(Lsyl ,(apply pth path) ,(up d))))
					(body (λ (d . path) (apply of (append (list d 'anl 'anl 'anl) path)))) (cut (λ (d . path) (apply of (append (list d 'anl 'anl 'anr 'anl) path))))
					(word (λ (d . path) (apply of (append (list d 'anl 'anl 'anr 'anr 'anl) path)))) (code (λ (d . path) (apply of (append (list d 'anl 'anl 'anr 'anr 'anr) path))))
					(nat (λ (d) (body d 'anr 'anl))) (world (λ (d) (of d 'anr 'anl))) (named (λ (d) (of d 'anr 'anr 'anl))) (rt (λ (d) (of d 'anr 'anr 'anr 'anl)))
					(typed (λ (d) (of d 'anr 'anr 'anr 'anr)))
					(clo (pS (num 3) (pS 'hQ 'hB) (num 0) V)) (code-set (pS (num 0) sig-set 'hR))
					(lt2 (λ (n) (bkM-lt n 2))) (bits (λ (n) `(ax_mp (iani ,(bkM-nat n) ,(bkM-lt n (expt 2 64))) skxBits)))
					# the steps, each 1 fact: 6 the cut, 7 the code, 8 the slot, 9 the name
					(new (λ (d . path) (apply pth (cons (at d 6) path)))) (made-7 (λ (d) (fst (at d 7)))) (made-8 (λ (d) (fst (at d 8))))
					(keep-7 (λ (d) (snd (at d 7)))) (keep-8 (λ (d) (snd (at d 8)))) (then (λ (p q) `(Lsyl lz_carriesTrans (iand ,p ,q))))
					(set-name (name-it-set 'hJ)) (set-slot (set-slot-set 'ldrAddSet (num 1) 'ldrAddSet set-name))
					(at-g (λ (d) (fst (fst (at d 4))))) (env (λ (d) (at d 5)))
					(under (λ (d) `(Lsyl anl (Lsyl (lz_namedAtAt hG ,(pS (num 4) (num 0)) ,V) (iand ,(named d) ,(at-g d)))))))
				`(!! iald h (!! iald m (!! iald z (!! iald e (!! iald d (!! iald g (exp
					(!! lzBySeen d g s e1 t1 h1 y ,(pS (num 5) 'hN (pS (num 15) (num 2) 'hQ 'hB 'hG) 'hK) ,(body 0 'anl 'anl)
						,(note `(Lsyl (lz_closureStepAt ,V ,V ,V ,V hN hQ hB hG hK) (iand ,(snd 'anl) anr))
							(uses '(v1) `(Lsyl (!! lzClosureToE v1) ,(snd 'anr))
								(uses '(z1) `(Lsyl (!! lz_envAt z1 hG ,V) (iand ,(named 4) ,(fst (fst 'anr))))
									`(!! lz_newRun o1 i1 d1 f1 ,V hN ,(num 2) hM hZ hS ,(set-code-set 'hR set-slot) hV ,V
										(iand (iand ,(typed 5) ,(rt 5)) (iand (iand ,(nat 5) (La1i (iani ,(bkM-nat 2) ,(bits 2)))) ,(word 5 'anr)))
										,(cut 5 'anl)
										(iand ,(cut 5 'anr) ,(body 5 'anr 'anr))
										(Lsyl (!! lzTakes s e1 t1 g) (iand (iand ,(body 6 'anl 'anl) ,(at 6 2)) (iand ,(fst (at 6 3))
											(mpbird (Lsyl lzRunFrom ,(snd (at 6 4)))
												(!! lz_codeRun h2 f2 ,V hN hR ,sig-set hE ,set-slot
													(iand (iand ,(new 6 'anr 'anl 'anl) ,(new 6 'anl 'anl)) (iand ,(nat 6) (iand ,(code 6 'anr) (La1i ,(lt2 0)))))
													(!! lz_slotRun h3 f3 ,V ldrAddSet ,(num 1) ldrAddSet ,V ,set-name
														(iand (iand (Lsyl (lzCarriesOne ,(pS ANY object)) (iand ,(keep-7 7) ,(new 7 'anr 'anl 'anl))) ,(made-7 7))
															(iand (iand ,(nat 7) (Lsyl lzFreeOk ,(nat 7)))
																(iand (La1i (iani ,(bits 1) ,(lt2 1)))
																	(iand
																		(Lsyl (lz_keptAt hG ,(pS (num 4) (num 0)) ,V ,(pS ANY V))
																			(iand (iand ,(named 7) (Lsyl lzKeepsTrans (iand ,(new 7 'anr 'anr) (Lsyl lzCarriesKeeps ,(keep-7 7)))))
																				(iand ,(at-g 7) ,(fst (env 7)))))
																		(Lsyl (lzFreeNotAt hG) (iand (iand ,(nat 7) (Lsyl lzFreeOk ,(nat 7))) ,(under 7)))))))
														(!! lz_nameRun f4 ,V hN ,object hJ
															(iand (Lsyl (lzCarriesOne ,(pS ANY object)) (iand ,(then (keep-7 8) (keep-8 8)) ,(new 8 'anr 'anl 'anl))) ,(nat 8))
															,(note
																`(Lsyl lz_madeWorld (iand (iand ,(world 9) ,(made-8 9))
																	(Lsyl (lz_wholeSet ,(num 1) ,V) (Lsyl (lz_wholeSet ,(num 0) ,code-set) (Lsyl lz_wholeNew (iand (La1i ,(bkM-nat 2)) ,(new 9 'anl 'anr 'anr)))))))
																(note
																	`(Lsyl (!! lzMadeClosure hQ hB ,V hV hR ,V)
																		(iand (iand (Lsyl anr ,(made-8 10)) ,(new 10 'anl 'anr 'anl))
																			(iand (iand ,(word 10 'anl) (Lmpd ,(snd (fst (at 10 4))) ,(code 10 'anl))) (Lmpd ,(snd (env 10)) (Lsyl lz_envKeep ,(snd 'anr))))))
																	(let ((kept (then (then (keep-7 11) (keep-8 11)) (fst (at 11 9)))))
																		`(Lmpd
																			(iand ,(fst (at 11 10))
																				(Lsyl (lz_madeName ,VALUE ,clo ,object)
																					(iand
																						(iand (iand (iand ,(named 11) ,(typed 11)) (iand ,(nat 11) ,(snd (at 11 10))))
																							(iand (Lsyl lzKeepsTrans (iand ,(new 11 'anr 'anr) (Lsyl lzCarriesKeeps ,kept)))
																								(iand (Lsyl (lzCarriesTwo ,(pS ANY V)) (iand ,kept ,(new 11 'anr 'anl 'anr))) ,(snd (at 11 9)))))
																						(orld (iand ,refl anr)))))
																			(Lsyl (lzRunsAt ,V ,V ,V ,V (ax_mp (iani ,V (iani hN ,(pS VALUE clo))) skvSetSet) ,V) ,(of 11 'anl 'anr)))))))))))))
										(Lsyl (!! lzStopsHere s e1 t1 g) (iand ,(body 5 'anl 'anr) ,(at 5 2)))))))))))))))))
		))
