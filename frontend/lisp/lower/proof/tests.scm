# How the tests of a primitive end: with a bit that says whether P, with a part of the argument, or with an error
(define-library (frontend lisp lower proof tests)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) ANY BV64 look put-word run-let enter const-op set-of-body word-of)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend lisp lower proof makes) body-of)
		(only (frontend lisp lower proof answers) run-to BIT pow)
		(only (frontend lisp lower proof rows) lit)
		(prefix (only (frontend lisp lower proof rows) F) frontend/lisp/lower/proof/rows:))
	(export F stores lit-nat width put const-let bits-let branch eq-op ltu-op trunc-let says-jump asked allows world-cont runtime-of)
	(begin
		(define F (unit "frontend/lisp/lower/proof/tests"))
		(import-unit F frontend/lisp/lower/proof/rows:F)
		(define V 'xSetS)
		(define (lemma name n) (string->symbol (str name n)))
		(define F
			(fold
				(λ (u n)
					(lets ((k (lit n)) (m (lit (expt 2 n)))
							(u (add-theorem u (lemma "lzWidth" n) '() (str "(pNat " k " /\\ paLT mz " k ") /\\ ~ paLT u40 " k) '(:steps (by lia))))
							(u (add-theorem u (lemma "lzPow" n) '() (str "pow2 " k " = " m) (pow n))))
						(add-theorem u (lemma "lzBits" n) '((X class)) (str "pNat X /\\ paLT X " m " -> yb_bits " k " X")
							`(iand (La1i ,(lemma "lzWidth" n)) (iand anl (mpbird (La1i (ordLtCongR ,(lemma "lzPow" n))) anr))))))
				F '(1 3 4)))

		# -- Runs of literal bodies. The stores are the 1st fact behind the premise, D is the depth of the context, and ENV gives the
		# -- environment at a depth

		(define (stores d) (at d 1))
		(define (lit-nat n) `(La1i ,(bkM-nat n)))
		(define (width n) (pS (num 0) (num n)))
		(define (put k set env) (λ (d) (cons (list k (if (procedure? set) (set d) `(La1i ,set)) #true) (env d))))
		# the let K of the constant N, and GO in the environment with it
		(define (const-let k d w n env go)
			(if (= w 64)
				(run-let k BV64 (const-op (stores d) n) (go (cadddr k) (λ (d) (put-word (cadr k) (lit-nat n) (env d)))))
				(run-let k (width w) `(Lsyl (skv_opConst ,(num w)) (iand ,(stores d) (La1i (ax_mp (iani ,(bkM-nat n) ,(bkM-lt n (expt 2 w))) ,(lemma "lzBits" w)))))
					(go (cadddr k) (put (cadr k) (pS (width w) (num n)) env)))))
		# an op of the let that asks for the bit whether its fact holds, which is then the end of the context
		(define (test-of rule)
			(λ (w a b na nb)
				(λ (env d yes?)
					`(Lsyl (,rule ,(num w)) (iand ,(stores d) (iand (iand (iand ,(look (env d) a) ,(look (env d) b)) (iand ,(na d) ,(nb d))) (,(if yes? 'orld 'orrd) (iand anr ,refl))))))))
		(define eq-op (test-of 'skv_opEq))
		(define ltu-op (test-of 'skv_opLtu))
		# (GO K YES? ENV D) for both cases of the test
		(define (bits-let k d op env go)
			(let ((half (λ (yes?)
						(run-let k BIT (op env (+ d 1) yes?) (go (cadddr k) yes? (put (cadr k) (pS BIT (num (if yes? 1 0))) env) (+ d 1))))))
				(split '(La1i em) (half #true) (half #false))))
		# the branch K by a bit that is known, with (GO K)
		(define (branch k yes? env d go)
			`(,(if yes? 'skr_branch1 'skr_branch0) ,(num (cadr k)) ,(set-of-body (caddr k)) ,(set-of-body (cadddr k)) ,(look (env d) (cadr k)) ,(go ((if yes? caddr cadddr) k))))
		# the let K of the last W bits, R by REM, of the word at A
		(define (trunc-let k w d a na nr rem env go)
			(run-let k (width w)
				`(Lsyl (skv_opTrunc ,(num w) ,(num 64)) (iand ,(stores d) (iand (iand ,(look (env d) a) (iand ,(na d) (La1i (ax_mp ,(lemma "lzWidth" w) anr))))
					(iand (Lsyl ,(lemma "lzBits" w) (iand ,(nr d) (Lsyl lzRemLt ,(rem d)))) (mpbird (La1i (ax_mp ,(lemma "lzPow" w) sklRemBitC)) ,(rem d))))))
				(go (cadddr k) (put (cadr k) (pS (width w) V) env) d)))

		# -- The answer

		(define goes "lz_goes U I T P Y C L H M G ")
		(define asked "(lz_ready U I T P Y C L W /\\ lz_asks W s c R)")
		(define world-cont "(lz_world U Y C L H M z /\\ lz_cont Y C H k c)")
		(define allows "((P -> lp_true e. R) /\\ (~ P -> lm_false e. R))")
		(define TRUE (pS (num 7) (num 0)))
		(define FALSE (pS (num 1) (num 0)))
		(define (runtime-of p) `(Lsyl anr (Lsyl lz_readyHas ,p)))
		(theorem F pub lz_says ((U I T P1 Y C L H M G W R N A B X class) (s c k z set) (P wff) (hN #"xSet N") (hA #"xSet A") (hB #"xSet B"))
			(str "((lz_ready U I T P1 Y C L W /\\ lz_asks W s c R) /\\ " allows ") /\\ ((" world-cont " /\\ (P /\\ X = u1 \\/ ~ P /\\ X = mz)) /\\ "
				"((skv_is G N (pr (yb_bv u1) X) /\\ skv_is G A (pr yo_any k)) /\\ skv_is G B (pr yo_any z))) -> "
				"lz_goes U I T P1 Y C L H M G (yb_jump (Tb1 (Tb1 (Tb1 u2))) (sxd_from1 (sxd_cons N (sxd_cons A (sxd_cons B mz))))) s")
			(let
				((one (λ (set allowed side)
							(let ((asks `(iand ,(pth 'anl 'anl 'anl) (Lmpd ,(fst 'anr) ,allowed))))
								`(Lsyl (lz_asksGoes ,V ,set ,V) (iand ,asks (Lsyl (lz_toAnswer hN hA hB ,V ,V ,set ,V)
									(iand (Lsyl (lz_asksStop ,set ,V) ,asks) (iand (iand ,(pth 'anl 'anr 'anl 'anl) (,side (iand ,(snd 'anr) ,refl))) ,(pth 'anl 'anr 'anr))))))))))
				(split (pth 'anr 'anl 'anr) (one TRUE (pth 'anl 'anl 'anr 'anl) 'orld) (one FALSE (pth 'anl 'anl 'anr 'anr) 'orrd))))
		# the jump to `answer` with the bit at N, by the parts of lz_says
		(define (says-jump n a b env d asks world bit)
			(all-of '(g) `(Lsyl (lz_says ,(num n) ,(num a) ,(num b)) (iand ,asks (iand (iand ,world ,bit) (iand (iand ,(look (env d) n) ,(look (env d) a)) ,(look (env d) b)))))))

		# -- `small-kind`

		(define k14 (body-of 14))
		(define env14 "((skv_is G u1 (pr (yb_bv (Tb1 u1)) K) /\\ skv_is G u2 (pr (yb_bv u40) w)) /\\ (skv_is G (Tb1 u1) (pr yo_any k) /\\ skv_is G u4 (pr yo_any z)))")
		(theorem F lzKindAt ((U I T P1 Y C L H M G W R K class) (s c k z w set) (bound g r set) (P Q wff)
				(low #"Q /\ (pNat r /\ (paLT w u80000000 /\ paRem w u8 r)) -> (r = K <-> P)") (high #"Q /\ ~ paLT w u80000000 -> ~ P"))
			(str "((lz_ready U I T P1 Y C L W /\\ lz_asks W s c R) /\\ " allows ") /\\ (((" world-cont " /\\ (pNat w /\\ pNat K)) /\\ Q) /\\ " env14 ") -> "
				"lz_goes U I T P1 Y C L H M G lzb_14 s")
			(let*
				((q (λ path (λ (d) (apply pth (cons (up d) path))))) (nw (q 'anr 'anl 'anl 'anr 'anl)) (nk (q 'anr 'anl 'anl 'anr 'anr)) (given (q 'anr 'anl 'anr))
					(env0 (λ (d) (let ((e (λ path ((apply q (cons 'anr (cons 'anr path))) d)))) `((1 ,(e 'anl 'anl) #f) (2 ,(e 'anl 'anr) #f) (3 ,(e 'anr 'anl) #f) (4 ,(e 'anr 'anr) #f)))))
					(end (λ (n env d bit) (says-jump n 3 4 env d ((q 'anl) d) ((q 'anr 'anl 'anl 'anl) d) bit))))
				`(!! iald g (skr_sets
					,(const-let k14 1 64 (expt 2 31) env0
						(λ (k env) (bits-let k 1 (ltu-op 64 2 5 nw (λ (d) (lit-nat (expt 2 31)))) env
							(λ (k small? env d) (branch k small? env d
								(λ (k)
									(if small?
										(uses '(r) `(Lsyl (ax_mp ,(bkM-lt 0 8) (ax_mp ,(bkM-nat 8) (!! word_remTotal r))) ,(nw d))
											(let* ((d (+ d 1)) (nr (λ (e) `(Lsyl indNatCv ,(fst (at e d))))) (rem (λ (e) (snd (at e d)))) (said (λ (e) `(Lsyl low (iand ,(given e) (iand ,(nr e) (iand ,(at e (- d 1)) ,(rem e))))))))
												(trunc-let k 3 d 2 nw nr rem env
													(λ (k env d) (bits-let k d (eq-op 3 7 1 nr nk) env
														(λ (k same? env d)
															(end 8 env d (if same? `(orld (iand (mpbid ,(said d) anr) ,refl))
																`(orrd (iand (mtd anr (exp (mpbird (Lsyl ,(said d) anl) anr))) ,refl))))))))))
										(end 6 env d `(orrd (iand (Lsyl high (iand ,(given d) anr)) ,refl))))))))))))))
		(theorem F pub lz_smallKind ((U I T P1 Y C L H M G W R K class) (s c k z w set) (bound r set) (P Q wff)
				(low #"Q /\ (pNat r /\ (paLT w u80000000 /\ paRem w u8 r)) -> (r = K <-> P)") (high #"Q /\ ~ paLT w u80000000 -> ~ P"))
			(str "((lz_ready U I T P1 Y C L W /\\ lz_asks W s c R) /\\ " allows ") /\\ (((" world-cont " /\\ (pNat w /\\ pNat K)) /\\ Q) /\\ " env14 ") -> "
				"lz_goes U I T P1 Y C L H M G lzb_14 s")
			(named '(!! lzKindAt q1 r low high)))

		# -- `part`

		(define k9 (body-of 9))
		(define (env9 bit) (str "(((skv_is G u1 (pr (yb_bv u1) " bit ") /\\ skv_is G u2 (pr (yb_bv u40) K)) /\\ skv_is G (Tb1 u1) (pr yo_any x)) /\\ (skv_is G u4 (pr yo_any k) /\\ skv_is G (Tb1 u2) (pr yo_any z)))"))
		(define (names9 p) `((1 ,(pth p 'anl 'anl 'anl) #f) (2 ,(pth p 'anl 'anl 'anr) #f) (3 ,(pth p 'anl 'anr) #f) (4 ,(pth p 'anr 'anl) #f) (5 ,(pth p 'anr 'anr) #f)))
		(theorem F lzInPart ((Y C H X K V class) (bound a set)) #"lz_repIn Y C H X K V -> E. a (lz_slot H X K a /\ lz_rep Y C H a V)" 'Lid)
		(theorem F lzPartYes ((U I T P Y C L H M G W R K class) (s c k z x y set) (bound g a set) (hK #"xSet K"))
			(str "((" asked " /\\ y e. R) /\\ (" world-cont " /\\ lz_repIn Y C H x K y)) /\\ " (env9 "u1") " -> " goes "lzb_9 s")
			(let* ((env (λ (d) (names9 (snd (up d))))) (world (λ (d) (pth (up d) 'anl 'anr 'anl))))
				`(!! iald g (skr_sets ,(branch k9 #true env 1
					(λ (k)
						(uses '(a) `(Lsyl (!! lzInPart a) ,(pth (up 1) 'anl 'anr 'anr))
							(run-let k ANY
								`(Lsyl (lz_opSlot ,(num 3) ,(num 2) hK) (iand (iand ,(stores 2) (Lsyl anl (Lsyl lzWorldE ,(fst (world 2)))))
									(iand (iand ,(look (env 2) 3) ,(look (env 2) 2)) ,(fst 'anr))))
								(let ((env ((put 6 (pS ANY V) env) 2)))
									(all-of '(g) `(Lsyl (lz_asksGoes ,V ,V ,V) (iand ,(pth (up 2) 'anl 'anl) (Lsyl (lz_toReturn ,(num 6) ,(num 4) ,(num 5) ,V ,V ,V ,V ,V)
										(iand ,(runtime-of (pth (up 2) 'anl 'anl 'anl 'anl)) (iand (iand ,(fst (world 2)) (iand ,(snd 'anr) ,(snd (world 2))))
											(iand (iand ,(look env 6) ,(look env 4)) ,(look env 5)))))))))))))))))
		(theorem F lzPartNo ((U I T P Y C L H M G W R K class) (s c k z x set) (bound g y set))
			(str "((" asked " /\\ ~ E. y y e. R) /\\ lz_world U Y C L H M z) /\\ " (env9 "mz") " -> " goes "lzb_9 s")
			(let ((env (λ (d) (names9 (snd (up d))))))
				`(!! iald g (skr_sets ,(branch k9 #false env 1
					(λ (k) (all-of '(g) `(Lsyl (lz_toWrongArgument ,V ,(num 5) ,V)
						(iand (iand ,(pth (up 1) 'anl 'anl 'anl 'anl) (iand (Lsyl (!! lz_asksFail y) (iand ,(pth (up 1) 'anl 'anl 'anl 'anr) ,(pth (up 1) 'anl 'anl 'anr))) ,(pth (up 1) 'anl 'anr)))
							,(look (env 1) 5))))))))))
		(theorem F pub lz_partYes ((U I T P Y C L H M G W R K class) (s c k z x y set) (hK #"xSet K"))
			(str "((" asked " /\\ y e. R) /\\ (" world-cont " /\\ lz_repIn Y C H x K y)) /\\ " (env9 "u1") " -> " goes "lzb_9 s") (named '(lzPartYes hK)))
		(theorem F pub lz_partNo ((U I T P Y C L H M G W R K class) (s c k z x set) (bound y set))
			(str "((" asked " /\\ ~ E. y y e. R) /\\ lz_world U Y C L H M z) /\\ " (env9 "mz") " -> " goes "lzb_9 s") (named '(!! lzPartNo q1 y)))
))
