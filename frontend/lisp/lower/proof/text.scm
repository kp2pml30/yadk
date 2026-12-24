# The blocks `say-text`, `say-octets` and `say-error`: a text in a value becomes the message that ends the program
(define-library (frontend lisp lower proof text)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(except (frontend sx baseline proof exec) F)
		(only (frontend lisp lower proof answers) run-to)
		(only (frontend lisp lower proof makes) body-of has)
		(only (frontend lisp lower proof tests) stores lit-nat width put const-let bits-let branch eq-op ltu-op trunc-let)
		(only (frontend lisp lower proof carry) slot-let load-let test-let)
		(prefix (only (frontend lisp lower proof talk) F) frontend/lisp/lower/proof/talk:)
		(prefix (only (frontend lisp lower proof onlinux) F) frontend/lisp/lower/proof/onlinux:)
		(prefix (only (frontend lisp lower proof carry) F) frontend/lisp/lower/proof/carry:)
		(prefix (only (frontend lisp lower proof tells) F) frontend/lisp/lower/proof/tells:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/text"))
		(import-unit F frontend/lisp/lower/proof/talk:F)
		(import-unit F frontend/lisp/lower/proof/onlinux:F)
		(import-unit F frontend/lisp/lower/proof/carry:F)
		(import-unit F frontend/lisp/lower/proof/tells:F)
		(define V 'xSetS)
		(define any (cons ANY `(La1i ,V)))
		(define two31 (expt 2 31))
		(define HEAD 9071462425195109)
		(define head-seq '(ax_mp lz_headIs anr))
		(define types5 (set-of-types (list ANY BV64 BV64 BV64 ANY)))

		(theorem F pub lz_mayQuit ((M class) (s set)) #"lz_mayStop M s -> lz_canQuit (lz_callStep lz_linuxCalls M) s"
			(named `(!! iald q1 (!! iald q2 (!! iald q3 (!! iald q4 (exp
				(Lsyl (lz_exitsWith ,(pS (num 4) (num 0)) ,(num 2) (xPairNe ,(num 4))) (iand anl (Lsyl lz_gaveUpAfter anr))))))))))

		# -- What the dialect may do, by the value

		(theorem F lzTextTyped ((v t set)) #"v = lp_utf8 t -> lz_aTyped v" '(:steps (by decide)))
		(theorem F lzTextName ((v n b t set)) #"v = lp_typed n b /\ v = lp_utf8 t -> n = ln_utf8" '(:steps (by decide)))
		(theorem F lzTextInner ((v b t set)) #"v = lp_typed ln_utf8 b /\ v = lp_utf8 t -> b = lp_bytes t" '(:steps (by decide)))
		(theorem F lzTextBytesC ((c t set)) #"c = t -> lp_bytes t = lp_bytes c" (proof (by congr)))
		(theorem F lzTextHas ((b t set) (bound c set)) #"b = lp_bytes t -> E. c b = lp_bytes c" (put-as 'c V '(mEqTrd anl (Lsyl lzTextBytesC anr))))
		(theorem F lzTextWhole ((v b c set)) #"v = lp_typed ln_utf8 b /\ b = lp_bytes c -> v = lp_utf8 c" '(:steps (by decide)))
		(define a-text "E. t E. n (v = lp_utf8 t /\\ bytes_seq t n)")
		(theorem F lzTextNone ((W class) (s v set) (bound t n set)) (str "lz_tellsText W s v /\\ ~ " a-text " -> lz_mayFail W s") (let ((p (pth 'anl 'anr 'anr))) `(Lmpd anr ,p)))
		(theorem F lzTextMay ((W class) (s v set) (bound t n set)) #"lz_tellsText W s v /\ (v = lp_utf8 t /\ bytes_seq t n) -> pr s (pr (lm_err t) mz) e. W"
			`(Lmpd anr ,(all-of '(t n) (pth 'anl 'anr 'anl))))
		(theorem F lzTextStop ((W class) (s v set)) #"lz_tellsText W s v -> lz_mayStop W s" (with-dummies (d1 d2) 'anl))
		(define (no-text tell not) `(Lsyl (!! lzTextNone t n) (iand ,tell (mtd anr ,(case-ex '(t n) not)))))
		(theorem F lzTextUntyped ((W class) (s v set) (bound t n set)) #"lz_tellsText W s v /\ ~ lz_aTyped v -> lz_mayFail W s"
			(no-text 'anl `(Lsyl lzTextTyped ,(fst 'anr))))
		(theorem F lzTextOther ((W class) (s v r b set) (bound t n set)) #"(lz_tellsText W s v /\ v = lp_typed r b) /\ ~ r = ln_utf8 -> lz_mayFail W s"
			(no-text (fst 'anl) `(Lsyl lzTextName (iand ,(pth 'anl 'anl 'anr) ,(fst 'anr)))))
		(theorem F lzTextNoBytes ((W class) (s v b set) (bound t n c set)) #"(lz_tellsText W s v /\ v = lp_typed ln_utf8 b) /\ ~ E. c b = lp_bytes c -> lz_mayFail W s"
			(no-text (fst 'anl) `(Lsyl (!! lzTextHas c) (Lsyl lzTextInner (iand ,(pth 'anl 'anl 'anr) ,(fst 'anr))))))
		(theorem F lzTextZero () #"pAdd (pMul u8 mz) u1 = u1" (proof (by lia)))
		(theorem F lzTextFew () #"pNat mz /\ paLT mz u10000000" `(iani ,(bkM-nat 0) ,(bkM-lt 0 #x10000000)))
		(theorem F lzTextIsC ((W A B class) (P wff)) #"A = B -> ((W = A <-> P) <-> (W = B <-> P))" (proof (by congr)))
		(theorem F lzTextNamed ((Y C L H W class) (x v set)) #"lz_linked Y C L /\ (lz_storeOnce H /\ (lz_rep Y C H x v /\ lz_word H x W)) -> (W = u1 <-> v = ln_utf8)"
			`(mpbid (La1i (ax_mp lzTextZero lzTextIsC)) (Lsyl lz_wordNamed
				(iand (iand ,(pth 'anl 'anr 'anl 'anl) (iand ,(pth 'anl 'anr 'anl 'anr 'anl 'anl) (La1i lzTextFew))) anr))))

		# -- Block 57: `error: ` goes to the buffer, and the loop `say` starts

		(define may "((lz_hasRuntime P /\\ lz_canPut V P) /\\ (lz_mayTell V P T s c g /\\ lz_canQuit T s))")
		(define text "((paLT n u8000000 /\\ lz_word y x w) /\\ (w = lz_isBytes n /\\ (lz_octets y x c n /\\ bytes_seq c n)))")
		(define (run58 i k h) (str "skr_run I T P R y m (sxd_from1 (sxd_cons (pr yo_any x) (sxd_cons (pr (yb_bv u40) " i ") (sxd_cons (pr (yb_bv u40) " k
			") (sxd_cons (pr (yb_bv u40) u) (sxd_cons (pr yo_any z) mz)))))) lzb_58 (pr s (pr g " h "))"))
		(theorem F lzTextRunC ((I T P R A B K N class) (y m x z u s g h set)) (str "(A = B /\\ K = N) /\\ h = g -> (" (run58 "A" "K" "h") " <-> " (run58 "B" "N" "g") ")") (proof (by congr)))
		(theorem F lzTextLineC ((t d j c set)) #"(d = lz_head /\ t = mz) /\ j = mz -> (io_cat t d = io_cat lz_head (seq_take c j) <-> io_cat mz lz_head = io_cat lz_head (seq_take c mz))"
			(proof (by congr)))
		(theorem F lzTextAt ((j set)) #"j = mz -> pAdd u8 j = u8" (proof (by lia :cert ((0 1)))))
		(theorem F lzTextNoneYet ((n j set)) #"pNat n /\ j = mz -> pNat j /\ ~ paLT n j" (proof (by lia :cert (#false ((0 1))))))
		(theorem F lzTextStart ((V I T P R class) (bound s c g x z n u w j y m d t h set))
			(str "((" may " /\\ " text ") /\\ (((lz_storeOnce y /\\ lz_storeOk y) /\\ ((pNat u /\\ paLT u u800000000000) /\\ lz_word y z u)) /\\ skm_buf m u u10000 lz_head)) -> "
				(run58 "u8" "(Tb1 (Tb1 u1))" "g"))
			(wits `((d (ax_mp (ax_mp ,head-seq x_seqView) lzSet)) (t ,(num 0)) (j ,(num 0)) (h ,V))
				(let* ((f (λ path (apply pth (cons (up 4) path)))) (text (λ path (apply f (append '(anl anr) path)))) (seq (text 'anr 'anr 'anr)))
					`(mpbid
						(Lsyl lzTextRunC (iand (iand (Lsyl lzTextAt ,(at 4 3)) (mEqTrd (Lsyl lzTalkLenC ,(at 4 1)) (La1i (ax_mp ,head-seq x_seqLength)))) ,(at 4 4)))
						(Lsyl (!! lz_talks s c g x z n u w j y m d t h)
							(iand
								(iand ,(f 'anl 'anl) (iand (iand (iand ,seq ,(text 'anl 'anl)) ,(text 'anr 'anl)) ,(f 'anr 'anl 'anr 'anl)))
								(iand
									(iand ,(f 'anr 'anl 'anl) (iand (iand ,(text 'anr 'anr 'anl) ,(text 'anl 'anr)) ,(f 'anr 'anl 'anr 'anr)))
									(iand (mpbird (Lsyl lzBufAt ,(at 4 1)) ,(f 'anr 'anr))
										(iand
											(iand (mpbird (Lsyl lzSeqTC ,(at 4 2)) (La1i lzNilSeq)) (Lsyl lzWritesNil (iand ,(at 4 2) ,(at 4 4))))
											(iand (Lsyl lzTextNoneYet (iand (Lsyl bytes_nat ,seq) ,(at 4 3)))
												(mpbird (Lsyl lzTextLineC (iand (iand ,(at 4 1) ,(at 4 2)) ,(at 4 3))) (Lsyl lz_lineStart ,seq))))))))))))
		(define b57 (body-of 57))
		(define (after k) (if (eq? (car k) 'oDo) (caddr k) (cadddr k)))
		(theorem F lzTextError ((V I T P R class) (bound s c g x z n u w y m e j d t h set))
			(str "((" may " /\\ " text ") /\\ lz_hasBuffer y m z u) -> skr_run I T P R y m (sxd_from1 (sxd_cons (pr yo_any x) (sxd_cons (pr yo_any z) mz))) lzb_57 (pr s (pr g g))")
			(let*
				((buf (λ (d . path) (apply pth `(,(up d) anr anr anl ,@path)))) (order (λ (d) (pth (up d) 'anr 'anl))) (word (λ (d) (pth (up d) 'anr 'anr 'anr)))
					(e0 (λ (d) (enter (list any any)))) (nu (λ (d) (buf d 'anl 'anl))))
				`(skr_sets ,(const-let b57 1 64 0 e0 (λ (k env)
					(run-let k BV64 `(Lsyl (lz_opWord ,(num 2) ,(num 3) ,V) (iand (iand ,(stores 1) ,(order 1)) (iand (iand ,(look (env 1) 2) ,(look (env 1) 3)) ,(word 1))))
						(const-let (after k) 1 64 HEAD (λ (d) (put-word 4 (nu d) (env d))) (λ (k env)
							(uses '(e) `(Lsyl (!! lz_headStored e) (iand ,(snd 'anr) ,(buf 1)))
								(let* ((st `(iand ,(fst (stores 2)) (La1i ,V))) (k6 (after k)) (k7 (after k6)) (env0 (env 2)) (env (put-word 7 (lit-nat 8) (put-word 6 (lit-nat 7) env0))))
									(run-do k
										`(Lsyl (skv_opStore ,(num 4) ,(num 5) ,(num 8) ,(num 64) skv64)
											(iand ,(stores 2) (iand (iand (iand ,(look env0 4) ,(look env0 5)) ,(fst 'anr)) (iand (iand (Lsyl abpD_natSet ,(nu 2)) (Lsyl abpD_natSet ,(lit-nat HEAD))) (La1i ,V)))))
										(run-let k6 BV64 (const-op st 7) (run-let k7 BV64 (const-op st 8)
											(run-jump 58 env (caddr (after k7)) (list any (word-of (lit-nat 8)) (word-of (lit-nat 7)) (word-of (nu 2)) any)
												types5 (set-of-body (body-of 58)) (has 58 (pth (up 2) 'anl 'anl 'anl 'anl))
												`(Lsyl (!! lzTextStart s c g x z n u w j y e d t h)
													(iand ,(fst (up 2)) (iand (iand ,(order 2) (iand ,(buf 2 'anl) ,(word 2))) ,(snd 'anr))))))))))))))))))

		# -- The blocks 56 and 55 on Linux

		(define T "(lz_callStep lz_linuxCalls W)")
		(define fixed "((((lz_hasRuntime P /\\ lz_hasLinux P) /\\ lz_linked Y C L) /\\ lz_tellsText W s v) /\\ lz_world lz_linuxBuffer Y C L y m z)")
		(define (fact . path) (λ (d) (apply pth `(,(up d) anl ,@path))))
		(define runtime (fact 'anl 'anl 'anl 'anl))
		(define linux (fact 'anl 'anl 'anl 'anr))
		(define linked (fact 'anl 'anl 'anr))
		(define tells (fact 'anl 'anr))
		(define world (fact 'anr))
		(define (once d) `(Lsyl anl (Lsyl anl (Lsyl lzWorldE ,(world d)))))
		(define (goes env n) (str " -> lz_goes lz_linuxBuffer I " T " P Y C L y m " env " lzb_" n " s"))
		(define (wrong rt env d fails)
			(all-of '(g) `(Lsyl (!! lz_goWrongArgument s ,(num rt)) (iand (iand ,(runtime d) (Lsyl (!! lz_linuxCanTell s) (iand ,(linux d) ,fails))) (iand ,(world d) ,(look (env d) rt))))))
		(define slots "(skv_is G u1 (pr yo_any x) /\\ skv_is G u2 (pr yo_any z))")
		(theorem F lzTextOctets ((I P Y C L W class) (bound s v x z y m g r c n u w e j d t h a b set))
			(str "(" fixed " /\\ ((v = lp_typed ln_utf8 b /\\ lz_rep Y C y a b) /\\ lz_word y a w))" (goes "(sxd_from1 (sxd_cons (pr yo_any a) (sxd_cons (pr (yb_bv u40) w) (sxd_cons (pr yo_any z) mz))))" 56))
			(let*
				((q (λ path (λ (d) (apply pth `(,(up d) anr ,@path))))) (typed (q 'anl 'anl)) (rep (q 'anl 'anr)) (word (q 'anr)) (nw (λ (d) `(Lsyl lz_wordNat ,(word d))))
					(object (λ (d) `(iand ,(once d) (iand ,(rep d) ,(word d))))) (env0 (λ (d) (enter (list any (word-of (nw d)) any))))
					(nr (λ (d) `(Lsyl indNatCv ,(fst (at d 2))))) (rem (λ (d) (snd (at d 2))))
					(iff (λ (d high) `(Lsyl (!! lz_wordBytes c) (iand ,(object d) (iand ,(nr d) (iand ,high ,(rem d)))))))
					(no-bytes (λ (d p) `(Lsyl (!! lzTextNoBytes t n c) (iand (iand ,(tells d) ,(typed d)) ,p)))))
				`(!! iald g (skr_sets
					,(uses '(r) `(Lsyl (ax_mp ,(bkM-lt 0 16) (ax_mp ,(bkM-nat 16) (!! word_remTotal r))) ,(nw 1))
						(const-let (body-of 56) 2 64 two31 env0 (λ (k env)
							(bits-let k 2 (ltu-op 64 2 4 nw (λ (_) (lit-nat two31))) env (λ (k low? env d)
								(trunc-let k 4 d 2 nw nr rem env (λ (k env d)
									(const-let k d 4 5 env (λ (k env)
										(bits-let k d (eq-op 4 6 7 nr (λ (_) (lit-nat 5))) env (λ (k five? env d)
											(branch k low? env d (λ (k)
												(if low?
													(wrong 3 env d (no-bytes d `(Lsyl (!! lz_lowBytes c) (iand ,(object d) ,(at d 3)))))
													(branch k five? env d (λ (k)
														(if five?
															(uses '(c) `(mpbid ,(iff d (at d 3)) anr)
																(let ((d (+ d 1)))
																	(uses '(n) `(Lsyl (!! lz_bytesAt n) (mpbid (Lsyl lzValueSame anr) ,(rep d)))
																		(let* ((d (+ d 1)) (seq `(Lsyl lz_copySeq ,(snd 'anr))) (whole `(Lsyl lzTextWhole (iand ,(typed d) ,(at d (- d 1))))))
																			(uses '(u) `(Lsyl (!! lz_worldBuffer u) (iand ,(snd (stores d)) ,(world d)))
																				(let* ((e (+ d 1)) (l (λ (p) `(Lsyl ,p anl))) (is-n (pth (at e d) 'anl 'anr)))
																					(run-to 57 (map num (caddr k)) (map (λ (x) (look (env e) x)) (caddr k)) (list any any) (runtime e)
																						`(Lsyl (!! lzTextError s c g a z n u w y m e j d t h)
																							(iand
																								(iand
																									(iand (iand ,(runtime e) (Lsyl lz_linuxPut ,(linux e)))
																										(iand
																											(Lsyl (!! lz_linuxTell s c g) (iand ,(linux e) (iand (Lsyl (!! lzTextMay c n) (iand ,(tells e) (iand ,(l whole) ,(l seq)))) ,(l seq))))
																											(Lsyl lz_mayQuit (Lsyl lzTextStop ,(tells e)))))
																									(iand (iand ,(pth (at e d) 'anl 'anl) ,(word e))
																										(iand (Lsyl lz_wordOnce (iand ,(once e) (iand ,(word e) ,is-n))) (iand ,(snd (at e d)) ,(l seq)))))
																								anr)))))))))
															(wrong 3 env d (no-bytes d `(mtd anr (exp (mpbird (Lsyl ,(iff d (at d 3)) anl) anr))))))))))))))))))))))))))
		(theorem F lzTextSay ((I P Y C L W G class) (bound s v x z y m g r c n u w e j d t h a b o w1 w2 q set))
			(str "(" fixed " /\\ (lz_rep Y C y x v /\\ " slots "))" (goes "G" 55))
			(let* ((rep (λ (d) (pth (up d) 'anr 'anl))) (env0 (λ (d) (list (list 1 (pth (up d) 'anr 'anr 'anl) #false) (list 2 (pth (up d) 'anr 'anr 'anr) #false)))) (object (λ (d p i) `(iand ,(once d) (iand ,p ,(at d i))))))
				`(!! iald g (skr_sets
					,(const-let (body-of 55) 1 64 0 env0 (λ (k env) (const-let k 1 64 1 env (λ (k env)
						(load-let k 1 'w1 world (rep 1) env (λ (k env d)
							(test-let k d (+ two31 7) 5 (λ (d) `(Lsyl lz_wordNat ,(at d 2))) (λ (d) `(Lsyl lzTypedIff (Lsyl lz_wordTyped ,(object d (rep d) 2)))) env
								(λ (k yes? env d typed)
									(if yes?
										(uses '(r b) `(Lsyl (!! lzTypedParts r b) ,(typed d))
											(let* ((dt (+ d 1)) (parts (λ (d) (snd `(Lsyl lz_typedAt (mpbid (Lsyl lzValueSame ,(at d dt)) ,(rep d)))))))
												(slot-let k dt 'o 0 world (fst (parts dt)) env (λ (k env dn)
													(load-let k dn 'w2 world (snd (at dn dn)) env (λ (k env dw)
														(bits-let k dw (eq-op 64 9 4 (λ (d) `(Lsyl lz_wordNat ,(at d dw))) (λ (_) (lit-nat 1))) env (λ (k text? env d)
															(let ((iff (λ (d) `(Lsyl lzTextNamed (iand ,(linked d) ,(object d (snd (at d dn)) dw))))))
																(branch k text? env d (λ (k)
																	(if text?
																		(let ((dy d))
																			(slot-let k d 'a 1 world (snd (parts d)) env (λ (k env da)
																				(load-let k da 'w world (snd 'anr) env (λ (k env d)
																					(run-to 56 (map num (caddr k)) (map (λ (x) (look (env d) x)) (caddr k)) (list any (word-of '(Lsyl lz_wordNat anr)) any) (runtime d)
																						(all-of '(g) `(Lsyl (!! lzTextOctets s v x z y m g r c n u w e j d t h a b)
																							(iand ,(fst (up d))
																								(iand (iand (mEqTrd ,(at d dt) (Lsyl lzActionC (mpbid ,(iff d) ,(at d dy)))) ,(snd (at d da))) anr))))))))))
																		(wrong 2 env d
																			`(Lsyl (!! lzTextOther t n) (iand (iand ,(tells d) ,(at d dt)) (mtd anr (exp (mpbird (Lsyl ,(iff d) anl) anr))))))))))))))))))
										(wrong 2 env d `(Lsyl (!! lzTextUntyped t n) (iand ,(tells d) ,(typed d)))))))))))))))))
		(theorem F pub lz_sayText ((I P Y C L W G class) (bound s v x z h m set))
			(str "(((lz_hasRuntime P /\\ lz_hasLinux P) /\\ lz_linked Y C L) /\\ lz_tellsText W s v) /\\ ((lz_world lz_linuxBuffer Y C L h m z /\\ lz_rep Y C h x v) /\\ " slots ") -> "
				"lz_goes lz_linuxBuffer I " T " P Y C L h m G lzb_55 s")
			`(Lsyl (!! lzTextSay s v x z h m g r c n u w e j d t y a b o w1 w2 q) (iand (iand anl ,(pth 'anr 'anl 'anl)) (iand ,(pth 'anr 'anl 'anr) ,(snd 'anr)))))
		))
