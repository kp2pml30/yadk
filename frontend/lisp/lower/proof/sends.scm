# What the dialect does in the operation `write`, by the calls of the platform
(define-library (frontend lisp lower proof sends)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend sx text terms) nth-or)
		(frontend sx baseline proof tac)
		(only (frontend lisp lower proof failed) symbol-set two-set)
		(prefix (only (frontend lisp source rows) F) frontend/lisp/source/rows:)
		(prefix (only (frontend lisp lower proof hosts) F) frontend/lisp/lower/proof/hosts:)
		(prefix (only (frontend lisp lower proof acts) F) frontend/lisp/lower/proof/acts:))
	(export F ALL-SENT IO-ERROR one-set)
	(begin
		(define F (unit "frontend/lisp/lower/proof/sends"))
		(import-unit F frontend/lisp/source/rows:F)
		(import-unit F frontend/lisp/lower/proof/hosts:F)
		(import-unit F frontend/lisp/lower/proof/acts:F)
		(define V 'xSetS)
		(define NIL (pS (num 0) (num 0)))
		(define (one-set a) (pS (num 2) a NIL))
		(define ALL-SENT (two-set (symbol-set "Ok") NIL))
		(define IO-ERROR (two-set (symbol-set "Err") (symbol-set "io")))

		# -- What the writes took is a sequence

		(def F local lzSendTook ((Y class) (dummy t k set)) wff #"E. t E. k (Y = pr t k /\ x_seq t)")
		(def F local lzSendSome ((dummy y set)) class #"{y | lzSendTook y}")
		(theorem F lzSendTookC ((X Y class)) #"X = Y -> (lzSendTook X <-> lzSendTook Y)" (proof (by congr)))
		(theorem F lzSendTookI ((y t k set) (bound t1 k1 set)) #"y = pr t k /\ x_seq t -> lzSendTook y"
			(wits `((t1 ,V) (k1 ,V)) (ex '(t1 k1) `(iand (mEqTrd ,(fst (up 2)) (opsSym ,(cong2 (at 2 1) (at 2 2)))) (mpbird (Lsyl ioSeqC ,(at 2 1)) ,(snd (up 2)))))))
		(theorem F lzSendTookE ((y t k set) (bound t1 k1 set)) #"y = pr t k /\ lzSendTook y -> x_seq t"
			(uses '(t1 k1) 'anr `(mpbird (Lsyl ioSeqC ,(fst `(xInjD ,V ,V ,V ,V ,(tr2 (fst (up 1)) (fst 'anr))))) ,(snd 'anr))))
		(theorem F lzSendIn ((x set) (bound y set)) #"x ec. lzSendSome <-> lzSendTook x" '(!! mBeta y (Lsyl lzSendTookC (bi2i mSetEq))))
		(theorem F lzSendMore ((S class) (v w set) (bound t b n r g u k t1 k1 x set)) #"(T. /\ v ec. lzSendSome) /\ iterEdge v w (lk_write u1 S) -> w ec. lzSendSome"
			(uses '(t b n r g) '(Lsyl (bi1i lzWriteAt) anr)
				(let ((seq `(Lsyl ioCatSeq (iand
							(Lsyl (!! lzSendTookE t1 k1) (iand ,(pth 'anr 'anr 'anl) (Lsyl (bi1i (!! lzSendIn x)) ,(pth (up 1) 'anl 'anr))))
							(Lsyl ioTakeSeq (iand ,(pth 'anr 'anl 'anl 'anr 'anl) ,(pth 'anr 'anl 'anr)))))))
					`(!! opsUse u (Lsyl lzSet ,seq) (!! opsUse k (La1i ,(pS (pS (num 1) (num 1) V V) V))
						(Lsyl (bi2i (!! lzSendIn x)) (Lsyl (!! lzSendTookI t1 k1) (iand
							(mEqTrd ,(pth (up 2) 'anr 'anr 'anr) (opsSym ,(cong2 (at 2 1) (at 2 2))))
							(mpbird (Lsyl ioSeqC ,(at 2 1)) (Lsyl ,seq ,(up 2)))))))))))
		(theorem F lzSendSeq ((S class) (t g h set) (bound x y v w m0 t1 k1 t2 b n r g1 u k x1 set)) #"lk_writes u1 S t g h -> x_seq t"
			(uses '(x y) 'Lid
				`(!! opsUse m0 (La1i ,(num 0))
					(Lsyl (!! lzSendTookE t1 k1) (iand ,(pth (up 1) 'anr 'anl 'anr) (Lsyl (bi1i (!! lzSendIn x1))
						(Lsyl (!! ioInd v w (!! lzSendMore t2 b n r g1 u k t1 k1 x1)) (iand
							(iand (La1i tru) (Lsyl (bi2i (!! lzSendIn x1)) (Lsyl (!! lzSendTookI t1 k1)
								(iand (mEqTrd ,(pth (up 1) 'anr 'anl 'anl) ,(cong2 '(opsSym anr) refl)) (mpbird (Lsyl ioSeqC anr) (La1i ioSeqNil))))))
							,(pth (up 1) 'anr 'anr)))))))))

		# -- A step of the dialect: t of the octets c are written, and the program gets the value w

		(define ends #"(t = c /\ w = lm_one (lp_ok lm_nil) \/ ~ t = c /\ w = lm_one lp_errIo)")
		(theorem F lzSendRow ((n b f w set) (bound c k t set))
			(str #"(n = ln_write /\ b = lm_one (lp_bytes c)) /\ ((f = lm_out c t /\ (bytes_seq c k /\ io_starts c t)) /\ " ends #") -> lp_operation n b f w")
			(with-dummies (d1)
				(nth-or 0 3 `(iand ,(fst 'anl) ,(ex '(c k t)
					`(iand (iand (iand ,(snd 'anl) ,(pth 'anr 'anl 'anr 'anl)) (iand ,(pth 'anr 'anl 'anl) ,(pth 'anr 'anl 'anr 'anr))) ,(snd 'anr)))))))
		(theorem F lzSendRowI ((n y set) (bound a e v set)) #"y = pr a (pr e v) /\ lp_operation n a e v -> rwOperation n y" (ex '(a e v) 'Lid))
		(theorem F lzSendRowIn ((n set) (bound b f w y set)) #"lp_operation n b f w -> pr n (pr b (pr f w)) e. lp_operations"
			(wits `((y ,(pS V V V)))
				`(mpbid (Lsyl skrElL (Lsyl xEq2 anr)) (Lsyl (bi1i xEdge) (Lsyl (bi2i rwOperationAt) (Lsyl (!! lzSendRowI b f w) (iand anr anl)))))))
		(theorem F lzSendActC ((N B class) (n b set)) #"n = N /\ b = B -> la_op n b = la_op N B" (proof (by congr)))
		(theorem F lzSendToC ((M Z class) (s f z set)) #"z = Z -> (pr s (pr f z) e. M <-> pr s (pr f Z) e. M)" (proof (by congr)))
		(define names #"((n = ln_write /\ b = lm_one (lp_bytes c)) /\ (f = lm_out c t /\ z = lm_rt w e))")
		(define running #"(lz_running s v e /\ v = la_op ln_write (lm_one (lp_bytes c)))")
		(define step-of (str "((" running " /\\ " names ") /\\ ((bytes_seq c k /\\ io_starts c t) /\\ (" ends #" /\ ~ w = mz)))"))
		(theorem F lzSendStep ((Q W class) (s v e n z set) (bound c k t b f w y set)) (str step-of " -> pr s (pr f z) e. ll_step Q lp_operations W")
			(let ((is (pth 'anl 'anr)))
				`(mpbird (Lsyl lzSendToC ,(pth is 'anr 'anr))
					(Lsyl lz_runOpGives (iand
						(iand ,(pth 'anl 'anl 'anl) (mEqTrd ,(pth 'anl 'anl 'anr) (opsSym (Lsyl lzSendActC ,(fst is)))))
						(iand
							(Lsyl (!! lzSendRowIn b f w y) (Lsyl (!! lzSendRow c k t) (iand ,(fst is) (iand (iand ,(pth is 'anr 'anl) ,(fst 'anr)) ,(pth 'anr 'anr 'anl)))))
							,(pth 'anr 'anr 'anr)))))))
		# the same after the calls of the event
		(define CALLS "lz_callStep E0 (ll_step Q lp_operations W)")
		(define (step w h) (str "pr (pr s (pr g " h ")) (pr mz (pr " w " (pr " h " " h "))) e. "))
		(theorem F lzSendDone ((Q W E0 class) (v e n set) (bound s f z g h c k t b w y set))
			(str step-of " /\\ pr f (pr g h) e. E0 -> " (step "z" "h") CALLS)
			`(Lsyl (!! lz_callEvent s f z g h) (iand
				(iand (Lsyl (!! lzSendStep c k t b f w y) anl) (mpbird (noteqd (Lsyl Teqeq1 ,(pth 'anl 'anl 'anr 'anr 'anl))) (La1i (xPairNe ,(num 2)))))
				anr)))

		# -- What `put` leaves to the block behind it: the steps after all writes, and after one that failed

		(define (to w) (str "(lm_rt (lm_one " w ") e)"))
		(define done (to "(lp_ok lm_nil)"))
		(define broke (to "lp_errIo"))
		(define fails #"(lk_writes u1 c t g i /\ lz_failsBy V u1 c t i h)")
		(def F lz_writeEnds ((V T class) (s c g e set) (dummy h t i set)) wff
			(str "A. h ((lk_writes u1 c c g h -> " (step done "h") "T) /\\ (E. t E. i " fails " -> " (step broke "h") "T))"))
		(theorem F lzSendZC ((M Z class) (s g h z set)) (str "z = Z -> (" (step "z" "h") "M <-> " (step "Z" "h") "M)") (proof (by congr)))
		(theorem F lzSendRtC ((A B class) (e set)) #"A = B -> lm_rt A e = lm_rt B e" (proof (by congr)))
		(theorem F lzSendFC ((M F class) (s f z set)) #"f = F -> (pr s (pr f z) e. M <-> pr s (pr F z) e. M)" (proof (by congr)))
		(theorem F lzSendHC ((E F G class) (k h set)) #"k = h -> (pr F (pr G k) e. E <-> pr F (pr G h) e. E)" '(Lsyl skrElL (Lsyl xEq2 xEq2)))
		(define asked (str "(" running " /\\ bytes_seq c k)"))
		# the premise of the step, in a context with the 5 facts what n, b, f, w and z are; ASKED, STARTS and CASE are proofs in it
		(define (is-step asked starts case)
			`(iand
				(iand ,(fst asked) (iand (iand ,(at 5 1) ,(at 5 2)) (iand ,(at 5 3) (mEqTrd ,(at 5 5) (opsSym (Lsyl lzSendRtC ,(at 5 4)))))))
				(iand (iand ,(snd asked) ,starts) (iand ,case (mpbird (noteqd (Lsyl Teqeq1 ,(at 5 4))) (La1i (xPairNe ,(num 2))))))))
		(define (with-names value body)
			(wits `((n ,(symbol-set "write")) (b ,(one-set (pS (num 4) V))) (f ,(pS (num 2) V V)) (w ,(one-set value)) (z ,(pS (num 1) (one-set value) V))) body))
		(define platform "lz_host E0 V0")
		(theorem F lzSendAll ((Q W E0 V0 class) (v e set) (bound s g h c k n b f w z t y k1 set))
			(str "(" platform " /\\ " asked ") /\\ lk_writes u1 c c g h -> " (step done "h") CALLS)
			`(!! opsUse t (La1i ,V) (!! opsUse k1 (La1i ,V) ,(with-names ALL-SENT
				`(mpbid (Lsyl lzSendZC ,(at 5 5))
					(Lsyl (!! lzSendDone s f z g h c k t b w y) (iand
						,(is-step (pth (up 7) 'anl 'anr)
							`(Lsyl ioStartsAll (iand (mpbird (Lsyl ioSeqC ,(at 7 1)) (Lsyl x_seqView ,(pth (up 7) 'anl 'anr 'anr))) (opsSym ,(at 7 1))))
							`(orld (iand ,(at 7 1) ,(at 5 4))))
						(mpbird (Lsyl skrElL (Lsyl xEq1 ,(at 5 3))) (mpbid (Lsyl lzSendHC ,(at 7 2))
							(Lmpd (iand (mpbird (Lsyl lzWritesU ,(at 7 1)) ,(snd (up 7))) (orld (iand ,(at 7 1) ,(at 7 2))))
								(Lsyl (!! lzHostOut c t g h k1) ,(pth (up 7) 'anl 'anl))))))))))))
		(define left #"(~ t = c /\ io_starts c t)")
		(theorem F lzSendLeft ((V class) (c k t i h set) (bound b n r e set)) (str #"(x_seq t /\ lz_failsBy V u1 c t i h) /\ bytes_seq c k -> " left)
			(uses '(b n r e) (snd 'anl)
				(let ((next `(iand ,(pth (up 1) 'anl 'anl) ,(pth 'anr 'anl 'anl))))
					`(iand (Lsyl lzNotAll (iand ,next ,(snd (up 1)))) (Lsyl lzStartsNext ,next)))))
		(theorem F lzSendBroke ((Q W E0 V0 class) (v e set) (bound c k s g h n b f w z t i y set))
			(str "(" platform " /\\ " asked ") /\\ ((lk_writes u1 c t g i /\\ lz_failsBy V0 u1 c t i h) /\\ " left ") -> " (step broke "h") CALLS)
			(let ((c (up 5)))
				(with-names IO-ERROR
					`(mpbid (Lsyl lzSendZC ,(at 5 5))
						(Lsyl (!! lzSendDone s f z g h c k t b w y) (iand
							,(is-step (pth c 'anl 'anr) (pth c 'anr 'anr 'anr) `(orrd (iand ,(pth c 'anr 'anr 'anl) ,(at 5 4))))
							(mpbird (Lsyl skrElL (Lsyl xEq1 ,(at 5 3)))
								(Lmpd (iand ,(pth c 'anr 'anl 'anl) (orrd (iand ,(pth c 'anr 'anr 'anl) ,(pth c 'anr 'anl 'anr)))) (Lsyl (!! lzHostOut c t g i h) ,(pth c 'anl 'anl))))))))))
		(define ends-of (str platform " /\\ " asked " -> lz_writeEnds V0 (" CALLS ") s c g e"))
		(theorem F lzSendEnds ((Q W E0 V0 class) (v e set) (bound c k s g h n b f w z t i y r q x v1 m0 t1 k1 t2 b1 n1 r1 g1 u k2 x1 set)) ends-of
			`(!! iald h (iand
				(exp (!! lzSendAll s g h c k n b f w z t y k1))
				,(case-ex '(t i)
					`(Lsyl (!! lzSendBroke c k s g h n b f w z t i y) (iand anl (iand anr
						(Lsyl (!! lzSendLeft q n r y) (iand (iand (Lsyl (!! lzSendSeq x y v1 w m0 t1 k1 t2 b1 n1 r1 g1 u k2 x1) ,(fst 'anr)) ,(snd 'anr)) ,(pth 'anl 'anr 'anr))))))))))
		(theorem F pub lz_hostWriteEnds ((Q W E0 V0 class) (v e set) (bound c k s g set)) ends-of (named `(!! lzSendEnds c k s g ,@(map (λ (i) (string->symbol (str "q" i))) (iota 1 1 25)))))

		# -- Each of its writes is allowed

		(theorem F lzSendOuts ((Q W class) (v e set) (bound s c k t q n b f w y set)) (str asked " -> lz_outs (ll_step Q lp_operations W) s c")
			(let*
				((c (up 5)) (half (λ (value side)
							(wits `((n ,(symbol-set "write")) (b ,(one-set (pS (num 4) V))) (f ,(pS (num 2) V V)) (w ,(one-set value)))
								(put-as 'q (pS (num 1) (one-set value) V)
									`(mpbid (Lsyl lzSendFC ,(at 5 3))
										(Lsyl (!! lzSendStep c k t b f w y) ,(is-step (pth c 'anl 'anl) (pth c 'anl 'anr) `(,side (iand ,(snd c) ,(at 5 4)))))))))))
				`(!! iald t (exp ,(split '(La1i em) (half ALL-SENT 'orld) (half IO-ERROR 'orrd))))))
		(define may (str "lz_hosts E0 V0 P /\\ " asked " -> lz_mayPut V0 P (" CALLS ") s u1 c g"))
		(theorem F lzSendMay ((Q W E0 V0 P class) (v e set) (bound s c k g t q n b f w y set)) may
			`(Lsyl (!! lz_hostMayOut s c g) (iand anl (iand (Lsyl (!! lzSendOuts s c k t q n b f w y) anr) ,(snd 'anr)))))
		(theorem F pub lz_hostMaySend ((Q W E0 V0 P class) (v e set) (bound s c k g set)) may (named '(!! lzSendMay s c k g q1 q2 q3 q4 q5 q6 q7)))
		))
