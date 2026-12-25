# The block `get`: the call of read, and the object that takes what it got
(define-library (frontend lisp lower proof taken)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) ANY BV64 look put-word run-let enter const-op word-op set-of-op set-of-body)
		(only (frontend lisp lower proof makes) run-make body-of has)
		(only (frontend lisp lower proof answers) run-to BIT pow)
		(only (frontend lisp lower proof tests) stores lit-nat put branch)
		(only (frontend lisp lower proof failed) ERR NIL pair-set symbol-set)
		(prefix (only (frontend lisp lower proof gets) F) frontend/lisp/lower/proof/gets:)
		(prefix (only (frontend lisp lower proof onread) F) frontend/lisp/lower/proof/onread:)
		(prefix (only (frontend lisp lower proof rests) F) frontend/lisp/lower/proof/rests:)
		(prefix (only (frontend lisp lower proof platform) F) frontend/lisp/lower/proof/platform:))
	(export F GET-SET)
	(begin
		(define F (unit "frontend/lisp/lower/proof/taken"))
		(import-unit F frontend/lisp/lower/proof/gets:F)
		(import-unit F frontend/lisp/lower/proof/onread:F)
		(import-unit F frontend/lisp/lower/proof/rests:F)
		(import-unit F frontend/lisp/lower/proof/platform:F)
		(define V 'xSetS)
		(define ADD 'ldrAddSet)
		(define WORD (cons BV64 `(La1i ,V)))
		(define SET (cons ANY `(La1i ,V)))
		(define SOME (pair-set (pair-set (symbol-set "Ok") (pair-set (pS (num 4) V) NIL)) NIL))

		# -- The size of the object: whole words, 1 for the word of the object and 1 for the octets that are left

		(define size "pAdd (pMul x u8) u10")
		(define cut "((pNat x /\\ pNat y) /\\ (r = pAdd (pMul u8 x) y /\\ paLT y u8)) /\\ (pNat r /\\ ~ paLT u10000 r) -> ")
		(theorem F lzTakenLeft ((x y r set)) (str cut "paLT x word_mod64") (proof (by lia :cert ((0 -1) (2 1)))))
		(theorem F lzTakenWhole ((x y r set)) (str cut "paLT (pMul x u8) word_mod64") (proof (by lia :cert ((0 -1) (2 1)))))
		(theorem F lzTakenSize ((x y r set)) (str cut "paLT (" size ") word_mod64") (proof (by lia :cert ((0 -1) (2 1)))))
		(theorem F lzTakenFits ((x y r set)) (str cut "~ paLT (" size ") (pAdd u8 r)") (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F lzTakenLow ((r set)) #"pNat r /\ ~ paLT u10000 r -> paLT r u8000000" (proof (by lia :cert ((0 1)))))
		(theorem F lzTakenEnd ((u r set)) #"(pNat u /\ paLT u u800000000000) /\ (pNat r /\ ~ paLT u10000 r) -> paLT (pAdd u r) word_mod64" (proof (by lia :cert ((0 1) (1 1)))))

		# -- The memory, and the event

		(theorem F lzTakenMemC ((X U N W class) (m set)) #"m = X -> (lz_buffer m U /\ skm_buf m U N W <-> lz_buffer X U /\ skm_buf X U N W)" (proof (by congr)))
		(theorem F lzTakenOctC ((M A N D class) (q set)) #"q = D -> (skm_buf M A N q <-> skm_buf M A N D)" (proof (by congr)))
		(theorem F lzTakenWorldC ((Y C L H M Z class) (q set)) #"q = M -> (lz_world lz_linuxBuffer Y C L H q Z <-> lz_world lz_linuxBuffer Y C L H M Z)" (proof (by congr)))
		(def F local lzMaybeOver ((M A N Q class) (dummy w set)) wff #"Q = M \/ E. w (bytes_seq w N /\ Q = seq_write M A w N)")
		(theorem F lzWorldAfter ((Y C L H M Z class) (n q set) (bound u w set))
			#"((lz_world lz_linuxBuffer Y C L H M Z /\ lz_word H Z u) /\ (lz_buffer M u /\ ~ paLT u10000 n)) -> (lzMaybeOver M u n q -> lz_world lz_linuxBuffer Y C L H q Z)"
			`(eord
				(exp (mpbird (Lsyl lzTakenWorldC anr) ,(pth 'anl 'anl 'anl)))
				,(case-ex '(w)
					`(Lsyl (!! lz_worldRefilled u) (iand ,(pth 'anl 'anl)
						(Lsyl anl (mpbird (Lsyl lzTakenMemC ,(snd 'anr)) (Lsyl lz_refilled (iand ,(pth 'anl 'anr 'anl) (iand ,(fst 'anr) ,(pth 'anl 'anr 'anr)))))))))))
		(theorem F lzFailedC ((E F G X class) (h set)) #"h = X -> (pr F (pr G h) e. E <-> pr F (pr G X) e. E)" '(Lsyl skrElL (Lsyl xEq2 xEq2)))
		(def F local lzFailsAll ((E D class) (dummy g h set)) wff #"A. g A. h (D = mz /\ h = g \/ ~ D = mz /\ h = pr D g -> pr lm_inFailed (pr g h) e. E)")
		(theorem F lzFailedCalls ((E class) (e set) (bound g h set))
			#"lzFailsAll E e -> (e = mz -> pr lm_inFailed (pr g g) e. E) /\ (~ e = mz -> pr lm_inFailed (pr g (pr e g)) e. E)"
			(let ((half (λ (now side) `(exp (!! opsUse h (La1i ,now) (mpbid (Lsyl lzFailedC anr) (Lmpd (,side (iand ,(at 2 1) ,(at 2 2))) ,(all-of '(g h) (up 2)))))))))
				`(iand ,(half V 'orld) ,(half `(xSetP ,V ,V) 'orrd))))
		(def F local lzGotAll ((E M A N R Q D class) (dummy w g set)) wff
			#"E. w ((bytes_seq w N /\ Q = seq_write M A w N) /\ (~ D = mz /\ A. g pr (lm_in (bytes_slice w mz R)) (pr g (pr D g)) e. E))")
		(theorem F lzGotAllE ((E M A N R Q D class) (bound w g set))
			#"lzGotAll E M A N R Q D -> E. w ((bytes_seq w N /\ Q = seq_write M A w N) /\ (~ D = mz /\ A. g pr (lm_in (bytes_slice w mz R)) (pr g (pr D g)) e. E))" 'Lid)
		(theorem F lzTookCases ((E M A N R Q D class))
			#"lz_tookIn E M A N R Q D -> pNat R /\ (~ paLT N R /\ lzGotAll E M A N R Q D \/ paLT N R /\ (lzMaybeOver M A N Q /\ lzFailsAll E D))" 'Lid)
		(theorem F lzHandsRt ((s v c set)) #"s = lm_rt v c -> ll_hands s" '(:steps (by decide)))
		(theorem F lzTakenRtC ((X K class) (x set)) #"x = X -> lm_rt X K = lm_rt x K" (proof (by congr)))
		(theorem F lzTakenRt ((X K class) (x set)) #"x = X -> pr (Tb1 mz) (pr X K) = lm_rt x K" (quote lzTakenRtC))
		(theorem F lzTakenStopC ((M S class) (s set)) #"s = S -> (lz_mayStop M s <-> lz_mayStop M S)" (proof (by congr)))
		(theorem F lzTakenStops ((U I T P Y C L Q O W X class) (c set) (bound s x s1 set) (hX #"xSet X"))
			#"lz_ready U I T P Y C L (ll_step Q O W) -> lz_hasRuntime P /\ lz_stops U I T P Y C L (lm_rt X c)"
			(let ((state (pS (num 1) 'hX V)))
				`(Lsyl (!! lzReadyStop s1 ,state) (iand Lid
					,(wits `((x hX) (s ,state))
						`(mpbid (Lsyl lzTakenStopC ,(at 2 2)) (Lsyl lz_mayStopAt (orrd (Lsyl lzHandsRt (mEqTrd ,(at 2 2) (Lsyl lzTakenRt ,(at 2 1))))))))))))

		# -- `get`

		(define MACHINE "(ll_step Q lp_operations W)")
		(define CALLS (str "(lz_callStep E0 " MACHINE ")"))
		(define (given-of n)
			(str "(((lz_ready lz_linuxBuffer I " CALLS " P Y C L " MACHINE " /\\ (lz_linked Y C L /\\ lz_isGet f E0 P)) /\\ (lz_running s a c /\\ a = la_op ln_read (lm_one (lp_nat l)))) /\\ "
				"(((lz_world lz_linuxBuffer Y C L H M z /\\ lz_cont Y C H k c) /\\ (paLT mz l /\\ finiteNat l)) /\\ ((pNat " n " /\\ paLT mz " n ") /\\ (~ paLT l " n " /\\ ~ paLT u10000 " n ")))) /\\ "
				"((skv_is G u1 (pr (yb_bv u40) " n ") /\\ skv_is G u2 (pr yo_any k)) /\\ skv_is G (Tb1 u1) (pr yo_any z))"))
		(define goal (str " -> lz_goes lz_linuxBuffer I " CALLS " P Y C L H M G (lz_getBlock f) s"))
		(define (given n) (str (given-of n) goal))
		(define (after n k) (if (= n 0) k (after (- n 1) (if (eq? (car k) 'oDo) (caddr k) (cadddr k)))))
		(define (part . path) (λ (d) (apply pth (cons (up d) path))))
		(define ready (part 'anl 'anl 'anl 'anl))
		(define linked (part 'anl 'anl 'anl 'anr 'anl))
		(define is-get (part 'anl 'anl 'anl 'anr 'anr))
		(define action (part 'anl 'anl 'anr))
		(define world (part 'anl 'anr 'anl 'anl 'anl))
		(define cont (part 'anl 'anr 'anl 'anl 'anr))
		(define limit (part 'anl 'anr 'anl 'anr))
		(define nat-n (part 'anl 'anr 'anr 'anl 'anl))
		(define some-n (part 'anl 'anr 'anr 'anl))
		(define in-limit (part 'anl 'anr 'anr 'anr 'anl))
		(define in-buffer (part 'anl 'anr 'anr 'anr 'anr))
		(define (runtime d) `(Lsyl anr (Lsyl lz_readyHas ,(ready d))))
		(define (env0 d) (list (list 1 ((part 'anr 'anl 'anl) d) #false) (list 2 ((part 'anr 'anl 'anr) d) #false) (list 3 ((part 'anr 'anr) d) #false)))
		(define rest (after 3 (body-of 45)))
		# the proof that the body K is a set, with the op of `get` as it is given
		(define (set-get k)
			(pS (num 5) (num (cadr k)) (if (= (cadr k) 6) V (set-of-op (caddr k))) ((if (= (cadr k) 6) set-of-body set-get) (cadddr k))))
		(define GET-SET (set-get (body-of 45)))
		(define (let-get k op go)
			`(skr_let ,(num (cadr k)) ,(set-of-op (caddr k)) ,(set-get (cadddr k)) (iand ,op (La1i (xPairNe ,BV64))) ,go))
		# facts: 1 the stores, 2 the buffer at u, 3 what the call did, 4 its case
		(define (buffer d) (fst (snd (at d 2))))
		(define (nr d) (fst (at d 3)))
		(define (env6 env) (put 6 (pS BV64 V) env))
		# further facts of a read that failed: 5 the world after it, 6 whether it was a call; then 7 the stores
		(define (when-failed env)
			(let*
				((now ((put 7 (pS BIT (num 1)) (env6 env)) 7)) (here (enter (list SET SET))) (names (list V (pS (num 5) (num 0)) (pS (num 1) (pair-set ERR NIL) V) V))
					(step `(iand (Lsyl lz_readFailed (iand ,(action 6) ,(limit 6))) (La1i (xPairNe ,(num 5)))))
					(calls `(Lsyl (!! lzFailedCalls g y) ,(pth (at 6 4) 'anr 'anr)))
					(go
						`(!! iald g1 (skr_sets ,(run-let rest BIT
							`(Lsyl (skv_opLtu ,(num 64)) (iand ,(at 7 7) (iand (iand (iand ,(look ((env6 env) 7) 1) ,(look ((env6 env) 7) 6)) (iand ,(nat-n 7) ,(nr 7)))
								(orld (iand ,(fst (at 7 4)) ,refl)))))
							(branch (after 1 rest) #true (λ (_) now) 7 (λ (k)
								(run-to 43 (map num '(2 3)) (map (λ (x) (look now x)) '(2 3)) (list SET SET) (runtime 7)
									(all-of '(g1) `(Lsyl lz_ioFailed
										(iand (iand ,(runtime 7) ,(linked 7)) (iand (iand ,(at 7 5) ,(cont 7)) (iand ,(look here 1) ,(look here 2))))))))))))))
				(note `(Lmpd ,(pth (at 4 4) 'anr 'anl) (Lsyl (!! lzWorldAfter u w) (iand (iand ,(world 4) ,(snd (snd (at 4 2)))) (iand ,(buffer 4) ,(in-buffer 4)))))
					`(casesd
						(exp (orld (iand anr (Lsyl (lz_silentGoes ,@names) (iand (iand ,step (Lmpd anr ,(fst calls))) ,go)))))
						(exp (orrd (Lsyl (!! lz_eventGoes d ,@names ,V) (iand (iand ,step (iand anr (Lmpd anr ,(snd calls)))) ,go))))))))
		# further facts of a read: 5 its parts, 6 the buffer after it, 7 the world after it, 8 and 9 the octets read, 10 that the buffer has
		# them; then 11 the stores, 12 the parts of the count
		(define (seq d) (pth (at d 5) 'anl 'anl))
		(define (when-got env)
			(let*
				((count (λ (d) `(iand ,(nr d) ,(fst (at d 4))))) (small (λ (d) `(Lsyl lzHeadFit (iand (iand ,(nat-n d) (iand (La1i ,(bkM-nat 65536)) ,(nr d))) (iand ,(in-buffer d) ,(fst (at d 4)))))))
					(k (after 2 rest)) (no (cadddr k)) (env7 (put 7 (pS BIT (num 0)) (env6 env)))
					(nx `(Lsyl indNatCv ,(pth (at 12 12) 'anl 'anl))) (ny `(Lsyl indNatCv ,(pth (at 12 12) 'anl 'anr)))
					(facts `(iand (iand (iand ,nx ,ny) ,(snd (at 12 12))) (iand ,(nr 12) ,(small 12))))
					(whole-nat `(sylc pMulNat ,nx ,(lit-nat 8))) (whole `(iand ,whole-nat (Lsyl lzTakenWhole ,facts)))
					(size-nat `(sylc pAddNat ,whole-nat ,(lit-nat 16))) (size `(iand ,size-nat (Lsyl lzTakenSize ,facts)))
					(env8 (put 8 (pS BV64 V) env7)))
				(foldr note
					`(!! opsUse q (Lsyl lzSet (Lsyl x_seqView (Lsyl skmTakeSeq (iand ,(seq 7) ,(count 7)))))
						,(note `(mpbird (Lsyl xSeqC ,(at 8 8)) (Lsyl skmTakeSeq (iand ,(seq 8) ,(count 8))))
							(note `(mpbird (Lsyl lzTakenOctC ,(at 9 8)) (Lsyl lz_bufHead (iand ,(snd (at 9 6)) (iand ,(seq 9) ,(count 9)))))
								`(orrd (Lsyl (!! lz_eventGoes d ,V ,(pS (num 3) V) ,(pS (num 1) SOME V) ,V ,V)
									(iand
										(iand
											(iand (Lsyl (lz_readGot ,V) (iand (iand ,(action 10) ,(limit 10)) (iand ,(at 10 9)
													(Lsyl lzHeadFit (iand (iand ,(nat-n 10) (iand (Lsyl indNatCv ,(snd (limit 10))) ,(nr 10))) (iand ,(in-limit 10) ,(fst (at 10 4)))))))) (La1i (xPairNe ,(num 3))))
											(iand ,(pth (at 10 5) 'anr 'anl) (mpbird (Lsyl skrElL (Lsyl xEq1 (Lsyl xEq2 ,(at 10 8)))) ,(all-of '(g) (pth (at 10 5) 'anr 'anr)))))
										(!! iald g1 (skr_sets ,(run-let rest BIT
											`(Lsyl (skv_opLtu ,(num 64)) (iand ,(at 11 11) (iand (iand (iand ,(look ((env6 env) 11) 1) ,(look ((env6 env) 11) 6)) (iand ,(nat-n 11) ,(nr 11)))
												(orrd (iand ,(fst (at 11 4)) ,refl)))))
											(branch (after 1 rest) #false env7 11 (λ (k)
												(uses '(y x) `(Lsyl (!! lz_cutSome x y) (iand ,(nr 11) (La1i (iani ,(bkM-nat 8) ,(bkM-lt 0 8)))))
													(run-let k BV64
														`(Lsyl (skv_opLshr ,(num 3) ,(num 64)) (iand ,(at 12 11) (iand (iand ,(look (env7 12) 6) ,(nr 12))
															(iand (Lsyl skxBits (iand ,nx (Lsyl lzTakenLeft ,facts)))
																(Lsyl (lzDivPow ,(pow 3)) (Lsyl lz_cutDiv (iand (iand ,(lit-nat 8) (iand ,nx ,(pth (at 12 12) 'anl 'anr))) ,(snd (at 12 12)))))))))
														(run-let (after 1 k) BV64
															`(Lsyl (skv_opShl ,(num 3) ,(num 64)) (iand ,(at 12 11) (iand (iand ,(look (env8 12) 8) ,nx)
																(iand (Lsyl skxBits ,whole) (Lsyl (lzShlRem ,(pow 3)) (iand ,refl ,whole))))))
															(let* ((env (λ (d) (cons (list 9 `(Lsyl skxWord ,whole-nat) #true) (env8 d)))) (env10 (λ (d) (put-word 10 (lit-nat 16) (env d))))
																	(env11 (put-word 11 size-nat (env10 12))))
																(run-let (after 2 k) BV64 (const-op (at 12 11) 16)
																	(run-let (after 3 k) BV64
																		(word-op 'skv_opAdd (at 12 11) (look (env10 12) 9) (look (env10 12) 10) whole-nat (lit-nat 16) size-nat (snd size) `(Lsyl skxRemSelf ,size))
																		(run-make 'o 'j (after 4 k) env11 (num 0) ADD (list WORD WORD SET SET) (set-of-body (body-of 46)) (has 46 (runtime 12)) (has 1 (runtime 12))
																			(all-of '(g1) `(Lsyl lz_stopsAt ,(snd `(Lsyl (!! lzTakenStops s1 x1 s2 ,SOME) ,(ready 12)))))
																			(all-of '(g1) `(Lsyl lz_got (iand
																				(iand (iand (iand ,(runtime 13) ,(linked 13)) ,(snd `(Lsyl (!! lzTakenStops s1 x1 s2 ,SOME) ,(ready 13))))
																					(iand (iand (iand ,(at 13 7) ,(cont 13)) (iand ,(at 13 9) ,(at 13 10)))
																						(iand (Lsyl lzTakenLow (iand ,(nr 13) ,(small 13))) (Lsyl lzTakenEnd (iand ,(fst (buffer 13)) (iand ,(nr 13) ,(small 13)))))))
																				(iand (iand (Lsyl ,size-nat anl) (Lsyl lzTakenFits (Lsyl ,facts anl))) anr))))))))))))))))))))))
					(list
						`(mpbird (Lsyl lzTakenMemC ,(snd (fst (at 5 5)))) (Lsyl lz_refilled (iand ,(buffer 5) (iand ,(seq 5) ,(in-buffer 5)))))
						`(Lsyl (!! lz_worldRefilled u) (iand (iand ,(world 6) ,(snd (snd (at 6 2)))) ,(fst (at 6 6))))))))
		(theorem F lzGet ((I P Y C L H M G Q W E0 class) (s a c z k l n f set) (bound g u r m v i e d w q g1 y x o j s1 x1 s2 i1 b1 t1 j1 k1 q1 m1 set)) (given "n")
			(let* ((k45 (body-of 45)) (k5 (after 1 k45)) (env (λ (d) (put-word 4 (lit-nat 0) (env0 d)))) (env5 (put 5 (pS BV64 V) env)) (looks (λ (n) (look (env5 2) n))))
				`(!! iald g (skr_sets
					,(let-get k45 (const-op (stores 1) 0)
						(uses '(u) `(Lsyl (!! lzWorldBuffer u m1) (iand ,(snd (stores 1)) ,(world 1)))
							(let-get k5
								`(Lsyl (lz_opWord ,(num 3) ,(num 4) ,V) (iand (iand ,(stores 2) ,(fst (at 2 2))) (iand (iand ,(look (env 2) 3) ,(look (env 2) 4)) ,(snd (snd (at 2 2))))))
								`(!! lz_letGet r v i m e d ,(num 6) ,V ,(set-of-body rest)
									(Lsyl anr ,(is-get 2))
									(iand (iand (iand ,(looks 4) ,(looks 5)) ,(looks 1))
										(iand (iand ,(pth (buffer 2) 'anl 'anl) ,(some-n 2)) (iand ,(in-buffer 2)
											(Lsyl (!! skmReadHead i1 b1 t1 j1 k1 q1) (iand (iand ,(pth (buffer 2) 'anl 'anl) (iand (iand ,(nat-n 2) ,(lit-nat 65536)) ,(in-buffer 2))) ,(snd (buffer 2)))))))
									(Lsyl ,(split '(Lsyl anr anr) (uses '(w) '(Lsyl (!! lzGotAllE w g) (Lsyl anr anr)) (when-got env5)) (when-failed env5)) (iand anl (Lsyl lzTookCases anr)))))))))))
		(theorem F lzGetC ((I P Y C L H M G Q W N E0 class) (s a c z k l n f set)) (str "n = N -> (" (given-of "n") " <-> " (given-of "N") ")") (proof (by congr)))
		(theorem F lzGetFor ((I P Y C L H M G Q W N E0 class) (s a c z k l f set) (bound n g u r m v i e d w q g1 y x o j s1 x1 s2 i1 b1 t1 j1 k1 q1 m1 set) (hN #"xSet N")) (given "N")
			'(!! opsUse n (La1i hN) (Lsyl (!! lzGet g u r m v i e d w q g1 y x o j s1 x1 s2 i1 b1 t1 j1 k1 q1 m1) (mpbird (Lsyl lzGetC anr) anl))))
		(theorem F pub lz_get ((I P Y C L H M G Q W N E0 class) (s a c z k l f set) (hN #"xSet N")) (given "N")
			(with-dummies (n1 g1 u3 r1 m1 v1 i1 e1 d1 w1 q1 g2 y1 x1 o1 j1 s1 x2 s2 i2 b1 t1 j2 k1 q2 m2) '(lzGetFor hN)))
))
