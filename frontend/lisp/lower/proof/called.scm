# When its slots and its word are written, a frame is the environment of a body
(define-library (frontend lisp lower proof called)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(only (frontend sx source tac) tset)
		(prefix (only (frontend lisp lower proof loop) F) frontend/lisp/lower/proof/loop:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/called"))
		(import-unit F frontend/lisp/lower/proof/loop:F)
		(define V 'xSetS)
		(define nil (tset '(0 . 0)))
		(define pair (tset '(2 v . t)))

		(theorem F lzEndArith ((I D N class)) #"(pNat I /\ (pNat D /\ paLT mz D)) /\ pAdd I D = N -> paLT I N" (proof (by lia :cert ((0 1) (1 1)))))
		(define (end n) (str "ll_drop a " n " lm_nil /\\ ll_drop a i (lm_pair v t) -> pNat i /\\ paLT i " n))
		(theorem F lzEnd1 ((a n i v t set) (bound d u set)) (end "n")
			`(!! opsUse u (La1i ,pair)
				,(uses '(d) `(Lsyl (!! ll_dropUnder d) (iand ,(fst 'anl) (mpbird (Lsyl ldrDropC (iand ,refl (iand ,refl anr))) ,(snd 'anl))))
					(note `(iand (Lsyl (ltkNatAt ,V ,V ,pair) ,(snd (up 2))) (Lsyl (ltkNatAt ,V ,V ,nil) ,(snd 'anr)))
						`(iand ,(fst 'anr) (Lsyl lzEndArith (iand (iand ,(fst 'anr) (iand ,(snd 'anr) (sylc ordNonzero ,(snd 'anr)
							(Lsyl inot (exp (sylc absurd (La1i ,(ne 0 1)) (Lsyl ltkNoPair (mEqTrd
								(Lsyl (ltkZeroAt ,V ,nil) (mpbid (Lsyl ldrDropC (iand ,refl (iand anr ,refl))) ,(snd (at 3 1)))) ,(at 4 1)))))))))
							,(fst (at 2 1)))))))))
		(theorem F lzEndAtC ((N class) (a n i v t set)) (str "n = N -> ((" (end "n") ") <-> (" (end "N") "))") (proof (by congr)))
		(theorem F lz_endAbove ((N class) (a i v t set) (hN #"xSet N")) (end "N")
			(named `(ax_mp tru (!! opsUse q1 (La1i hN) (mpbid (Lsyl lzEndAtC anr) (La1i (!! lzEnd1 q2 q3)))))))

		(theorem F lzSlotIn ((I N R class)) #"(pNat I /\ paLT I N) /\ (pNat R /\ paLT N R) -> paLT (ms I) R /\ paLT mz R" (proof (by lia :cert (((0 1) (1 1)) ((0 1) (1 1))))))
		(theorem F lzFirstIn ((N R class)) #"pNat N /\ (pNat R /\ paLT N R) -> paLT mz R" (proof (by lia :cert ((0 1)))))
		(theorem F lzSlotOne ((I class)) #"pNat I -> pAdd u1 I = ms I" (proof (by lia)))
		(theorem F lzCalledList ((Y C K H R S D N class) (c o set) (bound i v t x i1 v1 t1 set) (hN #"xSet N"))
			#"((lz_grows K H /\ skv_obj H o R u8 S D) /\ (ll_drop c N lm_nil /\ (pNat R /\ paLT N R))) /\ lz_argsIn Y C K S c -> lz_listIn Y C H (yo_ofObj o) u1 c"
			(let ((under `(Lsyl (lz_endAbove hN) (iand ,(pth (up 2) 'anl 'anr 'anl) ,(at 2 1)))))
				`(!! iald i (!! iald v (!! iald t (exp
					,(uses '(x) `(Lmpd anr (Lsyl (!! lzArgAt x i1 v1 t1 ,V) ,(snd 'anl)))
						`(mpbird (Lsyl lzInC (Lsyl lzSlotOne ,(fst under)))
							(Lsyl (lz_inSlot ,V) (iand
								(Lsyl lz_objectHas (iand ,(pth (up 2) 'anl 'anl 'anr) (iand ,(fst `(Lsyl lzSlotIn (iand ,under ,(pth (up 2) 'anl 'anr 'anr)))) ,(fst 'anr))))
								(Lmpd ,(snd 'anr) (Lsyl lz_repKeep ,(pth (up 2) 'anl 'anl 'anl)))))))))))))
		(theorem F lzCalledListAt ((Y C K H R S D N class) (c o set) (hN #"xSet N"))
			#"((lz_grows K H /\ skv_obj H o R u8 S D) /\ (ll_drop c N lm_nil /\ (pNat R /\ paLT N R))) /\ lz_argsIn Y C K S c -> lz_listIn Y C H (yo_ofObj o) u1 c"
			(named '(lzCalledList hN)))
		(theorem F pub lz_called ((U Y C L B K H M Z R S D N W E class) (c h z o set) (hN #"xSet N"))
			(str "((lz_world U Y C L B M Z /\\ lz_cont Y C B W E) /\\ ((lz_storeOnce K /\\ lz_storeOk K) /\\ lz_grows B K)) /\\ "
				"((lz_making K H R S D o /\\ (lz_whole R u8 S D /\\ mem_raw_loadRel D mz u8 (lz_isArgs N))) /\\ "
					"((ll_drop c N lm_nil /\\ (pNat R /\\ paLT N R)) /\\ (lz_argsIn Y C K S c /\\ (pr mz z e. S /\\ lz_env Y C B z h)))) -> "
				"lz_world U Y C L H M Z /\\ (lz_env Y C H (yo_ofObj o) (lm_pair (ll_args c) h) /\\ lz_cont Y C H W E)")
			(let*
				((old (λ (d . path) (apply pth (append (list (up d) 'anl) path)))) (made (λ (d . path) (apply pth (append (list (up d) 'anr 'anl) path))))
					(args (λ (d . path) (apply pth (append (list (up d) 'anr 'anr) path)))))
				(note `(iand
						(Lsyl lz_newStore (iand (iand ,(old 0 'anr 'anl) ,(made 0 'anl 'anl)) (iand ,(made 0 'anl 'anr) ,(made 0 'anr 'anl))))
						(Lsyl lzGrowsNew ,(made 0 'anl 'anl 'anl)))
					(note `(Lsyl lz_growsThen (iand ,(old 1 'anr 'anr) ,(snd 'anr)))
						`(iand
							(Lsyl lz_worldKeep (iand (iand ,(old 2 'anl 'anl) anr) ,(fst (at 2 1))))
							(iand
								(Lsyl (lz_frameIs ,(pS (num 1) V) ,V ,V hN ,V) (iand
									(iand
										(iand (Lsyl lz_objectWord (iand ,(made 2 'anl 'anr) ,(made 2 'anr 'anr))) ,(args 2 'anl 'anl))
										(iand
											(Lsyl lz_objectHas (iand ,(made 2 'anl 'anr) (iand
												(Lsyl lzFirstIn (iand (Lsyl (ltkNatAt ,V hN ,nil) ,(args 2 'anl 'anl)) ,(args 2 'anl 'anr))) ,(args 2 'anr 'anr 'anl))))
											(Lmpd ,(args 2 'anr 'anr 'anr) (Lsyl lz_envKeep anr))))
									(Lsyl (lzCalledListAt hN) (iand (iand (iand ,(snd (at 2 1)) ,(made 2 'anl 'anr)) ,(args 2 'anl)) ,(args 2 'anr 'anl)))))
								(Lmpd ,(old 2 'anl 'anr) (Lsyl lz_contKeep anr))))))))
))
