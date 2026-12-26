# The environment with a frame of 1 value more: the cut, then the word, the environment and the value of the new object
(define-library (frontend lisp lower proof bind)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(only (frontend sx source tac) tset)
		(only (frontend sx baseline proof exec) ANY)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp push over) over-classes)
		(only (frontend lisp lower proof within) step-of)
		(only (frontend lisp lower proof cells) set-slot-set name-it-set)
		(prefix (only (frontend lisp lower proof closure) F) frontend/lisp/lower/proof/closure:)
		(prefix (only (frontend lisp lower proof frame) F) frontend/lisp/lower/proof/frame:)
		(prefix (only (frontend lisp lower proof beside) F) frontend/lisp/lower/proof/beside:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/bind"))
		(import-unit F frontend/lisp/lower/proof/closure:F)
		(import-unit F frontend/lisp/lower/proof/frame:F)
		(import-unit F frontend/lisp/lower/proof/beside:F)
		(define V 'xSetS)
		(define VALUE (tset '(3 . 0)))
		(define ENV (tset '(4 . 0)))
		(define nil (tset '(0 . 0)))
		(define object (pS (num 1) V))

		# -- The step
		(def F lz_bindTo ((T D N G X K class) (dummy g v set)) wff
			(flat #"E. g E. v ((yb_at D G ll_env g /\ yb_at D X ll_value v) /\
				T = ll_run (yb_set D N (pr ll_env (lm_pair (ll_args (lm_one v)) g))) K)"))
		(theorem F lzBindToE ((T D N G X K class) (bound g v set))
			(flat #"lz_bindTo T D N G X K -> E. g E. v ((yb_at D G ll_env g /\ yb_at D X ll_value v) /\
				T = ll_run (yb_set D N (pr ll_env (lm_pair (ll_args (lm_one v)) g))) K)") 'Lid)
		(def F local lzBindIs ((D G X Z class) (dummy g v set)) wff
			#"E. g E. v ((yb_at D G ll_env g /\ yb_at D X ll_value v) /\ Z = pr ll_env (lm_pair (ll_args (lm_one v)) g))")
		(theorem F lzBindIsE ((D G X Z class) (bound g v set))
			#"lzBindIs D G X Z -> E. g E. v ((yb_at D G ll_env g /\ yb_at D X ll_value v) /\ Z = pr ll_env (lm_pair (ll_args (lm_one v)) g))" 'Lid)
		(theorem F lzBindOp ((W class) (d f g y z set)) #"f = ll_bind g y /\ ll_op W d f z -> lzBindIs d g y z"
			'(:steps (by decide ll_look ll_enters yb_at yb_argsOk yb_args (same lfAtC lfLookC lfEntersC lfArgsOkC))))
		(theorem F pub lz_bindStep ((A O W class) (s e t d x g y j set)) (step-of "yb_let x (ll_bind g y) j" "lz_bindTo t d x g y j")
			`(!! opsUse f1 (La1i ,(tset '(15 6 g . y)))
				,(note '(Lsyl lfLetStep (iand (mEqTrd (Lsyl anl anl) (Lsyl lfLetC (opsSym anr))) (Lsyl anr anl)))
					`(iand ,(fst 'anr) ,(uses '(w1) `(Lsyl (!! lfLetToE w1) ,(snd 'anr))
						(uses '(g1 v1) `(Lsyl (!! lzBindIsE g1 v1) (Lsyl lzBindOp (iand ,(at 3 1) ,(fst 'anr))))
							(ex '(g1 v1) `(iand ,(fst 'anr) (mEqTrd ,(snd (at 4 3)) (Lsyl lfRunC ,(snd 'anr)))))))))))
		(define F (fold (over-classes '(A O W)) F
			(list (list 'lz_bindStep '(s e t d x g y j) (step-of "yb_let x (ll_bind g y) j" "lz_bindTo t d x g y j")))))

		# -- The frame of 1 value
		(theorem F lzBindUnder ((a n m t set)) #"ll_drop a n lm_nil /\ ll_drop a m t -> ltkGap t m n" (named '(Lsyl ltkGapI ll_dropUnder)))
		(define F (fold (over-classes '()) F (list (list 'lzBindUnder '(a n m t) #"ll_drop a n lm_nil /\ ll_drop a m t -> ltkGap t m n"))))
		(theorem F lzBindOne ()"T. -> ms mz = u1" (proof (by lia)))
		(theorem F lzBindEnds ((v set)) "T. -> ll_drop (lm_one v) u1 lm_nil"
			`(mpbid (Lsyl ldrDropC (iand ,refl (iand lzBindOne ,refl)))
				(Lsyl (ll_dropNextAt ,V ,nil ,(num 0) ,nil) (iand (La1i ,(bkM-nat 0)) (La1i (ll_dropFirstAt ,nil))))))
		(theorem F lzBindNone ((D class)) #"pNat D /\ paLT D u1 -> D = mz" '(sylc ordLtOne anl (mpbird (La1i (ordLtCongR (ax_mp tru lzBindOne))) anr)))
		(theorem F lzBindLeft ((I D class)) #"((pNat I /\ pNat D) /\ pAdd I D = u1) /\ ~ paLT D u1 -> pNat I /\ paLT I u1" (proof (by lia :cert (#false ((0 1) (1 1))))))
		(theorem F lzBindSame ((v w t set)) "lm_pair w t = lm_one v -> v = w" (proof (by decide)))
		(theorem F lzBindFirst ((v i w t set) (bound d set)) #"ll_drop (lm_one v) i (lm_pair w t) -> i = mz /\ v = w"
			(let ((one (tset '(2 v 0 . 0))) (pair (tset '(2 w . t))) (nat (λ (a t p) `(Lsyl (ll_dropNatAt ,a ,V ,t) ,p))))
				(uses '(d) `(Lsyl (!! ltkGapE d) (Lsyl (lzBindUnderAt ,one ,(num 1) ,V ,pair) (iand (Lsyl lzBindEnds (La1i tru)) Lid)))
					(split '(La1i em)
						`(sylc absurd (La1i ,(ne 0 1)) (Lsyl ltkNoPair (Lsyl (ltkZeroAt ,pair ,nil) (mpbid (Lsyl ldrDropC (iand ,refl (iand (Lsyl lzBindNone (iand ,(nat pair nil (snd (at 2 1))) anr)) ,refl))) ,(snd (at 2 1))))))
						(note `(Lsyl lzBindNone (Lsyl lzBindLeft (iand (iand (iand ,(nat one pair (up 2)) ,(nat pair nil (snd (at 2 1)))) ,(fst (at 2 1))) anr)))
							`(iand anr (Lsyl lzBindSame (Lsyl (ltkZeroAt ,one ,pair) (mpbid (Lsyl ldrDropC (iand ,refl (iand anr ,refl))) ,(up 3))))))))))
		(theorem F lzBindInC ((Y C H X P Q V W class)) #"P = Q /\ V = W -> (lz_repIn Y C H X P V <-> lz_repIn Y C H X Q W)" (proof (by congr)))
		(theorem F lzBindPlace ((I class)) "I = mz -> u1 = pAdd u1 I" (proof (by lia :cert ((0 -1)))))
		(theorem F lzBindItems ((Y C H X class) (v set) (bound i w t d set)) "lz_repIn Y C H X u1 v -> lz_listIn Y C H X u1 (lm_one v)"
			`(!! iald i (!! iald w (!! iald t (exp ,(note '(Lsyl (!! lzBindFirst d) anr)
				`(mpbid (Lsyl lzBindInC (iand (Lsyl lzBindPlace ,(fst 'anr)) ,(snd 'anr))) ,(up 2))))))))
		(theorem F lzBindWord ()#"T. -> pNat (lz_isArgs u1) /\ paLT (lz_isArgs u1) word_mod64" (proof (by lia)))
		(theorem F lzMadeBind ((Y C H G Z E D class) (o v set) (bound i w t d set) (hG #"xSet G") (hZ #"xSet Z") (hE #"xSet E"))
			(flat #"(skv_obj H o u2 u8 (yb_set (yb_set (lz_empty u2) mz Z) u1 E) D /\ mem_raw_loadRel D mz u8 (lz_isArgs u1)) /\
				(lz_env Y C H Z G /\ lz_rep Y C H E v) -> lz_env Y C H (yo_ofObj o) (lm_pair (ll_args (lm_one v)) G)")
			(let ((slot (λ (under p) `(Lsyl lz_objectSlot (iand ,(fst 'anl) (La1i (iani ,under ,p)))))))
				`(Lsyl (lz_frameIs ,object ,(tset '(2 v 0 . 0)) hG ,(num 1) hZ)
					(iand
						(iand (iand (Lsyl lz_objectWord anl) (Lsyl lzBindEnds (La1i tru)))
							(iand ,(slot (bkM-lt 0 2) `(ax_mp (iani ,(ne 0 1) (ax_mp (iani ,(num 0) hZ) skv_here)) skv_there)) ,(fst 'anr)))
						(Lsyl (!! lzBindItems i w t d) (Lsyl (lz_inSlot hE) (iand ,(slot (bkM-lt 1 2) `(ax_mp (iani ,(num 1) hE) skv_here)) ,(snd 'anr))))))))

		# -- The run
		(theorem F pub lz_bindRuns ((U I T A O W P Y C L N S M Z G X K J class)
				(hN #"xSet N") (hS #"xSet S") (hM #"xSet M") (hZ #"xSet Z") (hG #"xSet G") (hX #"xSet X") (hK #"xSet K") (hJ #"xSet J"))
			(flat #"(lz_inBody U I T A O W P Y C L N /\
					lz_cutAt P N S M Z (lz_tag N (lz_isArgs u1) (lz_setSlot (lz_free N) mz (lz_free G) (lz_setSlot (lz_free N) u1 (lz_free X) (lz_nameIt N J))))) /\
					lz_runs U I T P (lz_sim U P Y C L) Y C L (ms N) (yb_set S N yo_any) K J ->
				lz_runs U I T P (lz_sim U P Y C L) Y C L N S (yb_let N (ll_bind G X) K) (lz_new N u2 M Z)")
			(let*
				# P of the premises and the state of the relation, with D facts behind them
				((of (λ (d . path) `(Lsyl ,(apply pth path) ,(up d)))) (body (λ (d . path) (apply of (append (list d 'anl 'anl 'anl) path))))
					(cut (λ (d . path) (apply of (append (list d 'anl 'anl 'anr) path)))) (nat (λ (d) (body d 'anr 'anl))) (world (λ (d) (of d 'anr 'anl)))
					(named (λ (d) (of d 'anr 'anr 'anl))) (rt (λ (d) (of d 'anr 'anr 'anr 'anl))) (typed (λ (d) (of d 'anr 'anr 'anr 'anr)))
					(bits (λ (n) `(La1i (ax_mp (iani ,(bkM-nat n) ,(bkM-lt n (expt 2 64))) skxBits)))) (any-object (pS ANY object)) (bound-env (tset '(2 (0 2 w1 0 . 0) . v1)))
					# the steps, each 1 fact: 4 the dialect, 5 the environment, 6 the value, 7 the cut, 8 and 9 the slots, 10 the name
					(new (λ (d . path) (apply pth (cons (at d 7) path)))) (made (λ (d k) (fst (at d k)))) (keep (λ (d k) (snd (at d k))))
					(then (λ (p q) `(Lsyl lz_carriesTrans (iand ,p ,q)))) (keeps (λ (d carries) `(Lsyl lzKeepsTrans (iand ,(new d 'anr 'anr) (Lsyl lzCarriesKeeps ,carries)))))
					(set-name (name-it-set 'hJ)) (set-value (set-slot-set 'ldrAddSet (num 1) 'ldrAddSet set-name)) (set-env (set-slot-set 'ldrAddSet (num 0) 'ldrAddSet set-value))
					(at-env (λ (d) (fst (fst (at d 4))))) (at-value (λ (d) (snd (fst (at d 4))))) (env (λ (d) (at d 5))) (value (λ (d) (at d 6)))
					(not-free (λ (d hyp type at-it) `(Lsyl (lzFreeNotAt ,hyp) (iand (iand ,(nat d) (Lsyl lzFreeOk ,(nat d))) (Lsyl anl (Lsyl (lz_namedAtAt ,hyp ,type ,V) (iand ,(named d) ,at-it)))))))
					# what the slot K needs: the object, the free name, and that the name of HYP is still what it was
					(slot-of (λ (d k hyp type at-it held object-is keeps-is)
						`(iand ,object-is (iand (iand ,(nat d) (Lsyl lzFreeOk ,(nat d))) (iand (iand ,(bits k) (La1i ,(bkM-lt k 2)))
							(iand (Lsyl (lz_keptAt ,hyp ,type ,V ,(pS ANY V)) (iand (iand ,(named d) ,keeps-is) (iand ,at-it ,(fst held)))) ,(not-free d hyp type at-it))))))))
				`(!! iald h (!! iald m (!! iald z (!! iald e (!! iald d (!! iald g (exp
					(!! lzBySeen d g s e1 t1 h1 y ,(pS (num 5) 'hN (pS (num 15) (num 6) 'hG 'hX) 'hK) ,(body 0 'anl 'anl)
						,(note `(Lsyl (lz_bindStepAt ,V ,V ,V ,V hN hG hX hK) (iand ,(snd 'anl) anr))
							(uses '(v1 w1) `(Lsyl (!! lzBindToE v1 w1) ,(snd 'anr))
								(uses '(z1) `(Lsyl (!! lz_envAt z1 hG ,V) (iand ,(named 4) ,(at-env 4)))
									(uses '(z2) `(Lsyl (!! lz_valueAt z2 hX ,V) (iand ,(named 5) ,(at-value 5)))
										`(!! lz_newRun o1 i1 d1 f1 ,V hN ,(num 2) hM hZ hS ,set-env ldrAddSet ,V
											(iand (iand ,(typed 6) ,(rt 6)) (iand (iand ,(nat 6) (iand (La1i ,(bkM-nat 2)) ,(bits 2))) (Lsyl lzBindWord (La1i tru))))
											,(cut 6 'anl)
											(iand ,(cut 6 'anr) ,(body 6 'anr 'anr))
											(Lsyl (!! lzTakes s e1 t1 g) (iand (iand ,(body 7 'anl 'anl) ,(at 7 2)) (iand ,(fst (at 7 3))
												(mpbird (Lsyl lzRunFrom ,(snd (at 7 4)))
													(!! lz_slotRun h2 f2 ,V ldrAddSet ,(num 0) ldrAddSet ,V ,set-value
														,(slot-of 7 0 'hG ENV (at-env 7) (env 7) `(iand ,(new 7 'anr 'anl 'anl) ,(new 7 'anl 'anl)) (new 7 'anr 'anr))
														(!! lz_slotRun h3 f3 ,V ldrAddSet ,(num 1) ldrAddSet ,V ,set-name
															,(slot-of 8 1 'hX VALUE (at-value 8) (value 8)
																`(iand (Lsyl (lzCarriesOne ,any-object) (iand ,(keep 8 8) ,(new 8 'anr 'anl 'anl))) ,(made 8 8)) (keeps 8 (keep 8 8)))
															(!! lz_nameRun f4 ,V hN ,object hJ
																(iand (Lsyl (lzCarriesOne ,any-object) (iand ,(then (keep 9 8) (keep 9 9)) ,(new 9 'anr 'anl 'anl))) ,(nat 9))
																,(note
																	`(Lsyl lz_madeWorld (iand (iand ,(world 10) ,(made 10 9))
																		(Lsyl (lz_wholeSet ,(num 1) ,V) (Lsyl (lz_wholeSet ,(num 0) ,V) (Lsyl lz_wholeNew (iand (La1i ,(bkM-nat 2)) ,(new 10 'anl 'anr 'anr)))))))
																	(note
																		`(Lsyl (!! lzMadeBind i2 w2 t2 d2 ,V ,V ,V)
																			(iand (iand (Lsyl anr ,(made 11 9)) ,(new 11 'anl 'anr 'anl))
																				(iand (Lmpd ,(snd (env 11)) (Lsyl lz_envKeep ,(snd 'anr))) (Lmpd ,(snd (value 11)) (Lsyl lz_repKeep ,(snd 'anr))))))
																		(let ((kept (then (then (keep 12 8) (keep 12 9)) (fst (at 12 10)))))
																			`(Lmpd
																				(iand ,(fst (at 12 11))
																					(Lsyl (lz_madeName ,ENV ,bound-env ,object)
																						(iand
																							(iand (iand (iand ,(named 12) ,(typed 12)) (iand ,(nat 12) ,(snd (at 12 11))))
																								(iand ,(keeps 12 kept) (iand (Lsyl (lzCarriesTwo ,(pS ANY V)) (iand ,kept ,(new 12 'anr 'anl 'anr))) ,(snd (at 12 10)))))
																							(orrd (orld (iand ,refl anr))))))
																				(Lsyl (lzRunsAt ,V ,V ,V ,V (ax_mp (iani ,V (iani hN ,(pS ENV bound-env))) skvSetSet) ,V) ,(of 12 'anl 'anr)))))))))))))
											(Lsyl (!! lzStopsHere s e1 t1 g) (iand ,(body 6 'anl 'anr) ,(at 6 2))))))))))))))))))
		))
