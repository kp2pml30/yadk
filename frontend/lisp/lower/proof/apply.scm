# The blocks `apply` and `apply-rest`: a call goes to a primitive, into the block of a closure, or ends with an error
(define-library (frontend lisp lower proof apply)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) ANY BV64 look put-word run-let enter set-of-body)
		(only (frontend sx source tac) tset)
		(only (frontend lisp lower proof makes) body-of)
		(only (frontend lisp lower proof answers) run-to BIT pow)
		(only (frontend lisp lower proof tests) stores width put const-let bits-let branch eq-op ltu-op trunc-let)
		(only (frontend lisp lower proof into) tail)
		(prefix (only (frontend lisp lower proof callees) F) frontend/lisp/lower/proof/callees:)
		(prefix (only (frontend lisp lower proof leaves) F) frontend/lisp/lower/proof/leaves:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/apply"))
		(import-unit F frontend/lisp/lower/proof/callees:F)
		(import-unit F frontend/lisp/lower/proof/leaves:F)
		(define V 'xSetS)
		(define WORD (cons BV64 `(La1i ,V)))
		(define SET (cons ANY `(La1i ,V)))
		(define REF (pS (num 1) V))
		(define OBJ (cons ANY `(La1i ,REF)))
		(define nil (tset '(0 . 0)))

		(define ready "lz_ready U I T P Y C L (ll_step Q O W)")
		(define goes (λ (m env b) (str "lz_goes U I T P Y C L j " m " " env " " b " s")))
		(define (env-of . xs) (str "(sxd_from1 " (foldr (λ (x r) (str "(sxd_cons (pr " x ") " r ")")) "mz" xs) ")"))
		(define callee (λ (n) (str "lz_callee U I T P Y C L H M f k z c s a " n)))
		(theorem F lzCalleeCountC ((U I T P Y C L H M N R class) (f k z c s a set)) (str "N = R -> (" (callee "N") " <-> " (callee "R") ")") (proof (by congr)))
		(theorem F lzOneCount ((E M class)) #"E = u1 -> ll_count E M = ll_count u1 M" (proof (by congr)))
		(define called "(s = lm_ap v a c /\\ v = lm_clo q b r g)")
		(define counted "((q = ll_count e m /\\ (pNat m /\\ (e = mz \\/ e = u1))) /\\ paLT (pAdd (pMul u2 m) e) word_mod64)")
		(define world "((lz_world U Y C L H M z /\\ lz_cont Y C H k c) /\\ pr u1 lm_nil e. L)")
		(define framed (λ (h) (str "((((lz_storeOnce j /\\ lz_storeOk j) /\\ lz_grows " h " j) /\\ "
			"(lz_making " h " j (ms (ms n)) t d o /\\ (lz_whole (ms (ms n)) u8 t d /\\ mem_raw_loadRel d mz u8 (lz_isArgs n)))) /\\ "
			"((pNat n /\\ paLT n u8000000) /\\ (ll_drop a n lm_nil /\\ lz_argsIn Y C " h " t a)))")))

		# a word that the let K shifts to the right by W, from the name A: the quotient has the parts NAT and is one by DIV
		(define (lshr-let k w d a na nat div env go)
			(run-let k BV64
				`(Lsyl (skv_opLshr ,(num w) ,(num 64)) (iand ,(stores d) (iand (iand ,(look (env d) a) ,(na d)) (iand (Lsyl skxBits ,(nat d)) ,(div d)))))
				(go (cadddr k) (λ (d) (cons (list (cadr k) `(Lsyl skxWord ,(fst (nat d))) #t) (env d))))))
		# the branch K by the bit E that EQ proves to be 1 or 0
		(define (by-bit k yes? env d eq go)
			`(,(if yes? 'skr_branch1 'skr_branch0) ,(num (cadr k)) ,(set-of-body (caddr k)) ,(set-of-body (cadddr k)) (mpbid (Lsyl sklIsC ,eq) ,(look (env d) (cadr k)))
				,(go ((if yes? caddr cadddr) k))))
		# parts of the premise and of the I-th fact behind it, at a depth
		(define X (λ path (λ (d) (apply pth (cons (up d) path)))))
		(define (fact i) (λ path (λ (d) (apply pth (cons (at d i) path)))))

		# -- `apply-rest`

		(define k62 (body-of 62))
		(define env62 (env-of "(yb_bv u40) (pAdd (pMul u2 m) e)" "(yb_bv u40) n" "yo_any f" "yo_any (yo_ofObj o)" "yo_any k" "yo_any z"))
		(define SUM (cons BV64 '(La1i ldrAddSet)))
		(define vals62 (list SUM WORD SET OBJ SET SET))
		(define rest-text (str "(((" ready " /\\ " called ") /\\ (" counted " /\\ ~ (e = mz /\\ m = n))) /\\ ((" world " /\\ " (framed "H") ") /\\ "
			(callee "q") ")) -> " (goes "M" env62 "lzb_62")))
		(theorem F lzRestCall ((U I T P Y C L Q O W H M class) (s v a c q b r g e m n f k z o j t d set) (bound g1 l w1 set)) rest-text
			(let*
				((ready (X 'anl 'anl 'anl)) (called (X 'anl 'anl 'anr)) (count (X 'anl 'anr 'anl)) (other (X 'anl 'anr 'anr))
					(old (X 'anr 'anl 'anl 'anl)) (has-nil (X 'anr 'anl 'anl 'anr)) (frame (λ path (apply X (append '(anr anl anr) path))))
					(callee (X 'anr 'anr))
					(new (frame 'anl 'anl)) (making (frame 'anl 'anr 'anl)) (n-nat (frame 'anr 'anl 'anl)) (n-low (frame 'anr 'anl)) (drop (frame 'anr 'anr 'anl)) (args (frame 'anr 'anr 'anr))
					(nm (X 'anl 'anr 'anl 'anl 'anr 'anl)) (bit (X 'anl 'anr 'anl 'anl 'anr 'anr))
					(half (λ path (apply (fact 3) path))) (e-nat (λ (d) (at d 2))) (m-word (half 'anl))
					(p-nat (half 'anr 'anl)) (sum (half 'anr 'anr)) (env0 (λ (d) (enter vals62)))
					(wrong (λ (d env miss)
						(all-of '(g1) `(Lsyl (lz_toWrongCount ,V ,(num 6) ,V)
							(iand (iand ,(ready d) (iand
								(Lsyl lz_failCount (iand ,(called d) (Lsyl lz_miss (iand (iand ,(count d) ,(drop d)) ,miss))))
								(Lsyl lz_worldKeep (iand (iand ,(fst (old d)) ,(snd (new d))) ,(fst (new d))))))
								,(look (env d) 6))))))
					(good (λ (k env d)
						(const-let k d 64 1 env (λ (k env)
							(uses '(l) `(Lsyl (!! lzInPart l) (Lsyl (lzConstantAt ,(num 1) ,nil) (iand ,(fst (old d)) ,(has-nil d))))
								(let ((d (+ d 1)))
									(run-let k ANY
										`(Lsyl (lz_opSlot ,(num 6) ,(num 10) ,(num 1)) (iand (iand ,(stores d) ,(fst (new d)))
											(iand (iand ,(look (env d) 6) ,(look (env d) 10)) (Lmpd ,(fst 'anr) (Lsyl lzSlotKeep ,(snd (new d)))))))
										(let* ((names '(11 2 8 3 4 5 6)) (env ((put 11 (pS ANY V) env) d)) (stop `(Lsyl (!! lzReadyStop w1 ,V) (iand ,(ready d) (Lsyl lz_callStops ,(fst (called d)))))))
											(run-to 63 (map num names) (map (λ (x) (look env x)) names) (list SET WORD WORD SET OBJ SET SET) `(Lsyl anr (Lsyl lz_readyHas ,(ready d)))
												(all-of '(g1) `(Lsyl (lz_restRuns ,V ,V ,V)
													(iand
														(iand (iand ,stop (iand (iand ,(nm d) (iand ,(drop d) ,(snd (n-low d)))) ,(args d)))
															(Lsyl (lz_restDoneRuns ,V ,V ,V)
																(iand (iand ,(old d) ,(args d))
																	(iand (iand (iand ,(nm d) ,(n-nat d)) (iand ,(at d 5) ,(snd (n-low d))))
																		(mpbid (Lsyl lzCalleeCountC (mEqTrd ,(pth (count d) 'anl 'anl) (Lsyl lzOneCount ,(at d 4)))) ,(callee d))))))
														(iand
															(iand (iand ,(fst (new d)) (Lsyl lz_lessGrows ,(pth (making d) 'anl 'anl)))
																(iand ,(snd (making d)) (Lmpd ,(snd 'anr) (Lsyl lz_repKeep (Lsyl lz_lessGrows ,(pth (making d) 'anl 'anl))))))
															,(at d 5)))))))))))))))
				`(!! iald g1 (skr_sets
					,(note `(Lsyl lzBitNat ,(bit 1))
						(note `(Lsyl lzHalfNums (iand (iand (iand ,(nm 2) ,(fst (e-nat 2))) ,(snd (e-nat 2))) ,((X 'anl 'anr 'anl 'anr) 2)))
							(trunc-let k62 1 3 1 p-nat (λ (d) (fst (e-nat d))) (λ (d) `(lzRemOfQuo ,(nm d),(sum d) ,(snd (e-nat d)))) env0
								(λ (k env d) (lshr-let k 1 d 1 p-nat m-word (λ (d) `(Lsyl (!! lzQuo2 w1 ,V) (iand ,(e-nat d) ,(sum d)))) env
									(λ (k env)
										(split (bit d)
											(note `(iand anr (Lsyl inot (exp (sylc absurd ,(other (+ d 2)) (iand ,(snd 'anl) anr)))))
												(bits-let k (+ d 2) (ltu-op 64 2 8 n-nat nm) env
													(λ (k few? env d) (by-bit k #false env d (at d 4) (λ (k) (wrong d env `(orld ,(at d (- d 1)))))))))
											(bits-let k (+ d 1) (ltu-op 64 2 8 n-nat nm) env
												(λ (k few? env d) (by-bit k #true env d (at d 4)
													(λ (k) (branch k few? env d (λ (k) (if few? (wrong d env '(orrd anr)) (good k env d)))))))))))))))))))
		(theorem F lz_restCall ((U I T P Y C L Q O W H M class) (s v a c q b r g e m n f k z o j t d set)) rest-text (named 'lzRestCall))

		# -- `apply`

		(theorem F lzGrowsSame ((H class)) #"lz_grows H H" (named '(ax_mp (!! ax_gen q1 (!! ax_gen q2 Lid)) (!! lzGrowsI q1 q2))))
		(theorem F lzRoom ((N class)) #"pNat N -> pNat (ms (ms N)) /\ paLT N (ms (ms N))" (proof (by lia)))
		(theorem F lzCountNat ((M E class)) #"pNat M /\ pNat E -> pNat (pAdd (pMul u2 M) E)" (proof (by lia)))
		(theorem F lzArgsSet ((N class)) #"xSet (lz_isArgs N)" 'ldrAddSet)
		(theorem F lzStateC ((U I T P Y C L H M G K A B class)) #"A = B -> (lz_goes U I T P Y C L H M G K A <-> lz_goes U I T P Y C L H M G K B)" (proof (by congr)))
		(theorem F lzPrimsC2 ((U I T P Y C L X Z class) (h j m z a k e r n set))
			(let ((row (λ (x) (str "((lz_world U Y C L h m z /\\ lz_newArgs Y C h j " x " a) /\\ (lz_cont Y C h k e /\\ ((pNat r /\\ pNat n) /\\ ll_drop a n lm_nil)) -> "
					"lz_goes U I T P Y C L j m " (env-of "(yb_bv u40) r" "(yb_bv u40) n" (str "yo_any " x) "yo_any k" "yo_any z") " lzb_7 (lm_ap (lm_prim r) a e))"))))
				(str "X = Z -> (" (row "X") " <-> " (row "Z") ")")) (proof (by congr)))
		(define k6 (body-of 6))
		(define vals6 (list SET OBJ SET SET))
		(define given6 (str "((" ready " /\\ lz_refuses U I T P Y C L (ll_step Q O W) lzb_50) /\\ ((lz_entered C W /\\ pr u1 lm_nil e. L) /\\ (lz_prims U I T P Y C L /\\ lz_bodies U I T P Y C L W)))"))
		(define at-call (str "(((lz_world U Y C L h u z /\\ lz_cont Y C h k c) /\\ (lz_newArgs Y C h j (yo_ofObj o) a /\\ lz_rep Y C h f v)) /\\ "
			"((s = lm_ap v a c /\\ lz_word h f w) /\\ " (framed "h") "))"))
		(define call-text (str given6 " /\\ " at-call " -> lz_leaves U I T P Y C L j u " (env-of "yo_any f" "yo_any (yo_ofObj o)" "yo_any k" "yo_any z") " lzb_6 s"))
		(theorem F lzApplyAt ((U I T P Y C L Q O W class) (s v a c h j f k z u o t d n w set) (bound g x r i q b r3 g3 e m z1 y1 q1 j1 h1 x2 k2 c2 h4 set)) call-text
			(let*
				((ready (X 'anl 'anl 'anl)) (errors (X 'anl 'anl)) (entered (X 'anl 'anr 'anl 'anl)) (has-nil (X 'anl 'anr 'anl 'anr)) (prims (X 'anl 'anr 'anr 'anl)) (bodies (X 'anl 'anr 'anr 'anr))
					(old (X 'anr 'anl 'anl)) (new-args (X 'anr 'anl 'anr 'anl)) (rep (X 'anr 'anl 'anr 'anr)) (state (X 'anr 'anr 'anl 'anl)) (word (X 'anr 'anr 'anl 'anr))
					(frame (λ path (apply X (append '(anr anr anr) path)))) (new (frame 'anl 'anl)) (making (frame 'anl 'anr 'anl)) (loaded (frame 'anl 'anr 'anr 'anr))
					(n-nat (frame 'anr 'anl 'anl)) (drop (frame 'anr 'anr 'anl)) (args (frame 'anr 'anr 'anr))
					(nums (λ path (apply (fact 2) path))) (w-nat ((fact 3) 'anl)) (w-word ((fact 3))) (world-j (λ (d) (at d 4))) (object (λ (d) (at d 5)))
					(lit (λ (n) (λ (d) `(La1i ,(bkM-nat n))))) (heap (expt 2 31))
					(env0 (λ (d) (enter vals6)))
					(rem (λ (eq pair) `(mpbird (Lsyl skxRemC ,eq) (Lsyl skxRemSelf ,pair))))
					(load-let (λ (k d a set env nat is go)
						(run-let k BV64 `(Lsyl (lz_opWord ,(num a) ,(num 5) ,set) (iand (iand ,(stores d) ,(fst (new d))) (iand (iand ,(look (env d) a) ,(look (env d) 5)) ,(is d))))
							(go (cadddr k) (λ (d) (cons (list (cadr k) `(Lsyl skxWord ,(nat d)) #t) (env d)))))))
					(sub-let (λ (k d a na z eq env go)
						(run-let k BV64
							`(Lsyl (skv_opSub ,(num 64)) (iand ,(stores d) (iand (iand (iand ,(look (env d) a) ,(look (env d) 7)) (iand ,(na d) ,((lit heap) d)))
								(iand (Lsyl skxBits ,(z d)) ,(rem (eq d) `(iand ,(na d) ,((if (= a 8) (nums 'anl 'anl 'anl 'anr) ((fact 3) 'anr)) d)))))))
							(go (cadddr k) (λ (d) (cons (list (cadr k) `(Lsyl skxWord ,(fst (z d))) #t) (env d)))))))
					(no-proc (λ (d env not-one)
						(all-of '(g) `(Lsyl (lz_toNoProcedure ,V ,(num 4) ,V)
							(iand (iand ,(errors d) (iand (Lsyl lz_failNoProc (iand ,(state d) ,not-one)) ,(world-j d))) ,(look (env d) 4))))))
					# the last W bits of the word at 11, and (YES K ENV D PROC) where they are 3, so that something is called
					(kind (λ (k w told env d yes)
						(uses '(r) `(Lsyl (ax_mp ,(bkM-lt 0 (expt 2 w)) (ax_mp ,(bkM-nat (expt 2 w)) (!! word_remTotal r))) ,(w-nat d))
							(let* ((d (+ d 1)) (nr (λ (e) `(Lsyl indNatCv ,(fst (at e 7))))) (rem (λ (e) (snd (at e 7))))
									(said (λ (e) `(Lsyl ,told (iand ,(object e) (iand ,(nr e) (iand ,(at e 6) ,(rem e))))))))
								(trunc-let k w d 11 w-nat nr rem env
									(λ (k env d) (const-let k d w 3 env
										(λ (k env) (bits-let k d (eq-op w 13 14 nr (lit 3)) env
											(λ (k three? env d) (branch k three? env d
												(λ (k) (if three? (yes k env d `(mpbid ,(said d) anr)) (no-proc d env `(mtd anr (exp (mpbird (Lsyl ,(said d) anl) anr)))))))))))))))))
					(prim (λ (k env d proc)
						(uses '(i) `(Lsyl (!! lz_lowPrim i) (iand (iand ,(object d) ,(at d 6)) ,proc))
							(note `(Lsyl lzPrimNums (iand ,(fst 'anr) (iand ,(pth 'anr 'anr 'anr) ,(snd (w-word (+ d 1))))))
								(let* ((d (+ d 2)) (is (λ path (apply pth (cons (at d (- d 1)) path)))))
									(lshr-let k 3 d 11 w-nat (λ (d) (fst 'anr)) (λ (d) `(Lsyl (!! lzQuo8 x2) ,(snd 'anr))) env
										(λ (k env)
											(run-to 7 (map num '(16 10 2 3 4)) (map (λ (x) (look (env d) x)) '(16 10 2 3 4)) (list WORD WORD OBJ SET SET) `(Lsyl anr (Lsyl lz_readyHas ,(ready d)))
												(all-of '(g) `(mpbird (Lsyl lzStateC (Lsyl lzCallIs (iand ,(state d) ,(is 'anr 'anl))))
													(Lmpd (iand (iand ,(fst (old d)) ,(new-args d)) (iand ,(snd (old d)) (iand (iand ,(is 'anl) ,(n-nat d)) ,(drop d))))
														(!! opsUse x (La1i ,REF) (mpbid (Lsyl lzPrimsC2 anr) (Lsyl lz_primsAt ,(prims (+ d 1))))))))))))))))
					(clo (λ (k env d proc)
						(uses '(q b r3 g3 e m) `(Lsyl (!! lz_highClo q b r3 g3 e m) (iand (iand ,(object d) ,(at d 6)) ,proc))
							(let* ((base d) (is (λ (d . path) (apply pth (cons (at d (+ base 1)) path)))) (c-nums (λ path (apply (fact (+ base 3)) path)))
									(bit (λ (d) (at d (+ base 2)))) (nm (λ (d) (is d 'anr 'anl 'anr 'anl))) (d (+ d 4))
									(callee (λ (d) (at d (+ base 4)))) (called (λ (d) `(iand ,(state d) ,(is d 'anl)))))
								(note `(Lsyl lzBitNat ,(pth 'anr 'anr 'anl 'anr 'anr))
									(note `(Lsyl lzCloNums (iand (Lsyl lzCountNat (iand ,(nm (+ base 2)) ,(fst 'anr))) (iand ,(is (+ base 2) 'anr 'anr) ,(snd (w-word (+ base 2))))))
										(note `(Lsyl lz_canEnter (iand (iand (iand ,(bodies (+ base 3)) ,(entered (+ base 3))) (Lsyl anl (Lsyl lz_readyHas ,(ready (+ base 3))))) (iand ,(called (+ base 3)) ,(rep (+ base 3)))))
											(sub-let k d 11 w-nat (c-nums 'anl 'anl) (c-nums 'anr 'anl) env
												(λ (k env) (lshr-let k 4 d 16 (c-nums 'anl 'anl 'anl) (c-nums 'anl 'anr) (λ (d) `(Lsyl (!! lzQuo16By3 x2) ,((c-nums 'anr 'anr) d))) env
													(λ (k env)
														(run-let k BV64
															`(Lsyl (skv_opShl ,(num 1) ,(num 64)) (iand ,(stores d) (iand (iand ,(look (env d) 10) ,(n-nat d))
																(iand (Lsyl skxBits ,((nums 'anr 'anl 'anr) d)) ,(rem `(mEqTrd (La1i (Tmuleq2 abp_pow1)) ,((nums 'anr 'anr) d)) ((nums 'anr 'anl 'anr) d))))))
															(let ((env (λ (d) (cons (list 18 `(Lsyl skxWord ,((nums 'anr 'anl 'anr 'anl) d)) #t) (env d)))))
																(bits-let (cadddr k) d (eq-op 64 17 18 (c-nums 'anl 'anr 'anl) (nums 'anr 'anl 'anr 'anl)) env
																	(λ (k fits? env d) (branch k fits? env d
																		(λ (k)
																			(if fits?
																				(tail k (env d) 1 2 5 6 V V V
																					`(iand
																						(iand (iand ,(old d) (iand (Lsyl anl (Lsyl lzWorldE ,(fst (old d)))) (La1i lzGrowsSame))) (iand ,(making d) ,((frame 'anl 'anr 'anr) d)))
																						(iand (iand (iand ,(drop d) (Lsyl lzRoom ,(n-nat d))) ,(args d))
																							(iand ,(callee d) (Lsyl lz_takesAll (iand
																								(iand ,(is d 'anr 'anl 'anl) (Lsyl lzCountEven (iand (iand (iand ,(nm d) ,(n-nat d)) ,(is d 'anr 'anl 'anr 'anr)) anr)))
																								,(drop d)))))))
																				(let ((names '(17 10 1 2 3 4)))
																					(run-to 62 (map num names) (map (λ (x) (look (env d) x)) names) vals62 `(Lsyl anr (Lsyl lz_readyHas ,(ready d)))
																						(all-of '(g) `(Lsyl lz_restCall
																							(iand
																								(iand (iand ,(ready d) ,(called d))
																									(iand (iand ,(is d 'anr 'anl) ,(snd ((c-nums 'anl 'anr) d))) (Lsyl lzCountOther (iand ,(n-nat d) anr))))
																								(iand (iand (iand ,(old d) ,(has-nil d)) ,((frame) d)) ,(callee d))))))))))))))))))))))))))
				`(Lsyl (lz_leavesConst ,(num (cadr k6)) ,(num 64) ,(num 0) ,(set-of-body (cadddr k6)))
					(iand (La1i (ax_mp (iani ,(bkM-nat 0) ,(bkM-lt 0 (expt 2 64))) skxBits)) (!! iald g (skr_sets
					,(note `(Lsyl lzFrameNums ,((frame 'anr 'anl) 1))
						(note `(Lsyl lzCallWord ,(word 2))
							(note `(Lsyl lz_worldKeep (iand (iand ,(fst (old 3)) ,(snd (new 3))) ,(fst (new 3))))
								(note `(iand (Lsyl anl (Lsyl anl (Lsyl lzWorldE ,(fst (old 4))))) (iand ,(rep 4) ,(word 4)))
									(const-let (cadddr k6) 5 64 1 (λ (d) (put-word (cadr k6) ((lit 0) d) (env0 d))) (λ (k env) (const-let k 5 64 heap env (λ (k env)
										(load-let k 5 2 'lzArgsSet env (nums 'anl 'anl 'anl 'anl) (λ (d) `(Lsyl lz_objectWord (iand ,(snd (making d)) ,(loaded d))))
											(λ (k env) (sub-let k 5 8 (nums 'anl 'anl 'anl 'anl) (nums 'anl 'anl 'anr) (nums 'anl 'anr 'anl) env
												(λ (k env) (lshr-let k 4 5 9 (nums 'anl 'anl 'anr 'anl) (nums 'anr 'anl 'anl) (λ (d) `(Lsyl (!! lzQuo16By9 x2) ,((nums 'anl 'anr 'anr) d))) env
													(λ (k env) (load-let k 5 1 V env w-nat (λ (d) `(Lmpd ,(word d) (Lsyl lzWordKeep ,(snd (new d)))))
														(λ (k env) (bits-let k 5 (ltu-op 64 11 7 w-nat (lit heap)) env
															(λ (k small? env d) (branch k small? env d
																(λ (k) (if small? (kind k 3 'lz_wordPrim env d prim) (kind k 4 'lz_wordClosure env d clo))))))))))))))))))))))))))))

		(theorem F lz_applyAt ((U I T P Y C L Q O W class) (s v a c h j f k z u o t d n w set)) call-text (named 'lzApplyAt))
		(theorem F lzArgsAtC ((Y C X Z class) (h j a set)) #"X = Z -> (lz_newArgs Y C h j X a <-> lz_newArgs Y C h j Z a)" (proof (by congr)))
		(define (all-text x s) (str given6 " /\\ ((lz_world U Y C L h m z /\\ lz_newArgs Y C h j x a) /\\ (lz_rep Y C h f v /\\ lz_cont Y C h k c)) -> "
			"lz_leaves U I T P Y C L j m (lz_anys4 f " x " k z) lzb_6 " s))
		(theorem F lzAnysC ((U I T P Y C L X Z S R class) (j m f k z set))
			#"X = Z /\ S = R -> (lz_leaves U I T P Y C L j m (lz_anys4 f X k z) lzb_6 S <-> lz_leaves U I T P Y C L j m (lz_anys4 f Z k z) lzb_6 R)" (proof (by congr)))
		(theorem F lzApplyAll ((U I T P Y C L Q O W class) (h j m z f x k v a c set) (bound s o t d n w set)) (all-text "x" "(lm_ap v a c)")
			(uses '(o t d n) `(Lsyl (!! lz_frame o t d n) ,(pth 'anr 'anl 'anr))
				(uses '(w) `(Lsyl (!! lz_hasWord w) ,(pth (up 1) 'anr 'anr 'anl))
					`(!! opsUse s (La1i ,(tset '(2 v a . c)))
						(mpbird (Lsyl lzAnysC (iand ,(pth (at 3 1) 'anl 'anl 'anl) (opsSym anr)))
							(Lsyl lz_applyAt (iand ,(fst (up 3))
								(iand
									(iand (iand ,(pth (up 3) 'anr 'anl 'anl) ,(pth (up 3) 'anr 'anr 'anr))
										(iand (mpbid (Lsyl lzArgsAtC ,(pth (at 3 1) 'anl 'anl 'anl)) ,(pth (up 3) 'anr 'anl 'anr)) ,(pth (up 3) 'anr 'anr 'anl)))
									(iand (iand anr ,(at 3 2)) (iand (iand ,(pth (at 3 1) 'anl 'anl 'anr) ,(pth (at 3 1) 'anl 'anr)) ,(snd (at 3 1))))))))))))
		(theorem F pub lz_apply ((U I T P Y C L Q O W class) (h j m z f x k v a c set)) (all-text "x" "(lm_ap v a c)") (named 'lzApplyAll))
))
