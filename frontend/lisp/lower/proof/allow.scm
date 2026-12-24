# Steps that the machine of 1 call at a time allows
(define-library (frontend lisp lower proof allow)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(only (frontend sx text terms) nth-or)
		(only (model amd64 mem sem) bkM-lt)
		(only (frontend sx baseline proof run) state-specs in-q lifted)
		(prefix (only (logic word lia) F) logic/word/lia:)
		(prefix (only (frontend lisp lower proof calls) F) frontend/lisp/lower/proof/calls:)
		(prefix (only (frontend sx baseline proof new) F) frontend/sx/baseline/proof/new:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/allow"))
		(import-unit F frontend/lisp/lower/proof/calls:F)
		(import-unit F frontend/sx/baseline/proof/new:F)
		(import-unit F logic/word/lia:F)
		(define V 'xSetS)
		(define Z (num 0))
		(define P3 (pS V V V))

		(theorem F pub lz_ahead ((I T S R A class) (bound b c set)) #"pr b (pr mz c) e. T -> skr_safe I T S R A c -> skr_safe I T S R A b"
			(with-dummies (x) `(exp (!! iald h (exp
				(Lmpd (Lsyl skrReachS (iand anr (Lsyl (xRunI ,V ,V ,Z ,V ,V) (iand ,(pth 'anl 'anl) (La1i (orl (iani mEqId mEqId)))))))
					(Lsyl (!! eal h) ,(pth 'anl 'anr))))))))

		(define ES (pS V V V))
		(define exit-event `(xSetP ,(num 60) ,V))
		(define code-type `(xSetP ,(num 0) ,(num 64)))
		(theorem F lzExitSet ((Q wff) (I T P R class) (h m g c b w set) (bound d p e c2 t k w2 set)
				(at #"Q -> skv_is g c (pr (yb_bv u40) w)") (ev #"Q -> E. d pr b (pr (linux_amd64_exitEvent w) d) e. T"))
			#"Q -> skr_safe I T (yo_step P) R (yo_state h m g (linux_amd64_exit c)) b"
			`(Lsyl (skr_step ,(pS V V V (num 4) (num 3) V) ,V) (Lsyl (bi2i (!! skrNextAt p e c2 d)) (iand
				,(put-as 'p `(xSetP ,exit-event ,(num 0))
					`(mpbird (Lsyl skrElL (Lsyl xEq2 anr)) (Lsyl (obp_exit ,V ,V ,V ,V ,V) (Lsyl skv_val (Lsyl at anl)))))
				(!! iald e @ !! iald c2 @ exp ,(wits `((k ,(pS (num 4) (num 3) V)) (t ,(pS V V)))
					(uses '(w2) `(sylc (!! obp_exitE w2) anlr
							,(renamed '((k . anlr) (t . anr)) (λ (lf rl eq) (rl '(wcel (pr (yo_state h m g k) t) (yo_step P)) (at 3 1)))))
						(note `(xInjD ,V ,V ,exit-event ,(num 0) (mEqTrd (opsSym ,(at 4 3)) ,(snd 'anr)))
							(note (snd `(Lsyl (skvTyped ,code-type ,V ,code-type ,V) (iand (Lsyl at ,(up 5)) ,(fst (at 2 1)))))
								`(orrd ,(map-ex '(d) `(Lsyl ev ,(up 6))
									`(iand
										(mpbird (Lsyl skrElL (Lsyl xEq2 (Lsyl xEq1 (mEqTrd ,(fst (at 3 1)) (Lsyl xEq2 ,(at 3 2)))))) anr)
										(Lmpd (La1i (!! skrEnd p2 s1 t1)) (Lsyl skr_safeEq (iand (opsSym ,(snd (at 3 1))) ,refl)))))))))))))))
		(theorem F lzExC ((B E T U class) (bound d set)) #"B = U -> (E. d pr B (pr E d) e. T <-> E. d pr U (pr E d) e. T)" '(!! exeqd d (Lsyl skrElL xEq1)))
		(theorem F lzExC2 ((B W X T class) (bound d set)) #"W = X -> (E. d pr B (pr (linux_amd64_exitEvent W) d) e. T <-> E. d pr B (pr (linux_amd64_exitEvent X) d) e. T)"
			'(!! exeqd d (Lsyl skrElL (Lsyl xEq2 (Lsyl xEq1 xEq2)))))
		(theorem F pub lz_exit ((Q wff) (I T P R H M G B C W class) (bound d set) (hC #"xSet C") (hW #"xSet W")
				(at #"Q -> skv_is G C (pr (yb_bv u40) W)") (ev #"Q -> E. d pr B (pr (linux_amd64_exitEvent W) d) e. T"))
			#"Q -> skr_run I T P R H M G (linux_amd64_exit C) B"
			(lifted '((c (La1i hC)) (w (La1i hW))) '(linux_amd64_exit c)
				(λ (k lf rl safe)
					`(!! lzExitSet d p e c2 t k w2 ,(rl '(skv_is g c (pr (yb_bv u40) w)) (in-q k 'at))
						(mpbird (Lsyl (!! lzExC d) ,(at 6 4)) (mpbird (Lsyl (!! lzExC2 d) ,(at 6 6)) ,(in-q k 'ev)))))))

		# -- The rows of `lz_callStep`

		(theorem F lzRowSilent ((E S class) (x y set) (bound s g h t set))
			#"x = pr s (pr g h) /\ ((pr s (pr mz t) e. S /\ h = g) /\ y = pr mz (pr t (pr g h))) -> lz_callRow E S x y"
			(with-dummies (d1 d2 d3 d4) `(orrd ,(ex '(s g h) `(iand anl (orld ,(ex '(t) 'anr)))))))
		(theorem F lzRowEvent ((E S class) (x y set) (bound s g h f t set))
			#"x = pr s (pr g h) /\ ((pr s (pr f t) e. S /\ ~ f = mz) /\ (pr f (pr g h) e. E /\ y = pr mz (pr t (pr h h)))) -> lz_callRow E S x y"
			(with-dummies (d1 d2 d3) `(orrd ,(ex (quote (s g h)) `(iand anl (orrd ,(ex (quote (f t)) `(iand ,(fst 'anr) (orld ,(snd 'anr))))))))))
		(theorem F lzRowCall ((E S class) (x y set) (bound s g h f t e i k set))
			#"x = pr s (pr g h) /\ ((pr s (pr f t) e. S /\ ~ f = mz) /\ (((~ e = mz /\ i = pr e h) /\ (pr f (pr g k) e. E /\ io_chain i io_adds k)) /\ y = pr e (pr s (pr g i)))) -> lz_callRow E S x y"
			`(orrd ,(ex '(s g h) `(iand anl (orrd ,(ex '(f t) `(iand ,(fst 'anr) (orrd ,(ex '(e i k) (snd 'anr))))))))))
		(define (step to row names . parts)
			(wits `((x ,P3) (y ,to))
				`(Lsyl (!! xRelI x y ,P3 ,to)
					,(ex '(x y) `(iand (iand ,(at 2 1) ,(at 2 2)) (Lsyl (!! ,row ,@names) (iand ,(at 2 1) ,(car parts))))))))
		(theorem F pub lz_callSilent ((E M class) (bound s t g h set))
			#"pr s (pr mz t) e. M /\ h = g -> pr (pr s (pr g h)) (pr mz (pr t (pr g h))) e. lz_callStep E M"
			(step `(xSetP ,Z ,P3) 'lzRowSilent '(s g h t) `(iand ,(up 2) ,(at 2 2))))
		(theorem F pub lz_callEvent ((E M class) (bound s f t g h set))
			#"(pr s (pr f t) e. M /\ ~ f = mz) /\ pr f (pr g h) e. E -> pr (pr s (pr g h)) (pr mz (pr t (pr h h))) e. lz_callStep E M"
			(step `(xSetP ,Z ,P3) 'lzRowEvent '(s g h f t) `(iand ,(fst (up 2)) (iand ,(snd (up 2)) ,(at 2 2)))))
		(theorem F pub lz_callDo ((E M class) (bound s f t g h e i k set))
			#"(pr s (pr f t) e. M /\ ~ f = mz) /\ ((~ e = mz /\ i = pr e h) /\ (pr f (pr g k) e. E /\ io_chain i io_adds k)) -> pr (pr s (pr g h)) (pr e (pr s (pr g i))) e. lz_callStep E M"
			(step `(xSetP ,V ,P3) 'lzRowCall '(s g h f t e i k) `(iand ,(fst (up 2)) (iand ,(snd (up 2)) ,(at 2 2)))))
		(theorem F lzCallsC ((E class) (f g h k set)) #"h = k -> (pr f (pr g h) e. E <-> pr f (pr g k) e. E)" (proof (by congr)))
		(theorem F pub lz_callLast ((E M class) (bound s f t g h e i set))
			#"(pr s (pr f t) e. M /\ ~ f = mz) /\ ((~ e = mz /\ i = pr e h) /\ pr f (pr g i) e. E) -> pr (pr s (pr g h)) (pr e (pr s (pr g i))) e. lz_callStep E M"
			`(!! opsUse k (La1i ,V)
				(Lsyl (!! lz_callDo s f t g h e i k)
					(iand ,(fst 'anl) (iand ,(pth 'anl 'anr 'anl) (iand (mpbird (Lsyl lzCallsC anr) ,(pth 'anl 'anr 'anr)) (Lsyl ioR0 anr)))))))

		# -- What is left of the octets c, of which t are written

		(theorem F lzLaterLt ((M L class) (i set)) #"((pNat M /\ pNat L) /\ ~ paLT M L) /\ word_below L i -> paLT i M" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F lzLater ((M L class) (i set)) #"((pNat M /\ pNat L) /\ ~ paLT M L) /\ word_below L i -> word_below M i"
			`(iand ,(fst 'anr) (Lsyl lzLaterLt Lid)))
		(theorem F lzOctetC ((C class) (i k b d set)) #"i = k /\ b = d -> (bytes_at C i b <-> bytes_at C k d)"
			(quote (bitrd (Lsyl edgeL (Lsyl (bi1i mSetEq) anl)) (Lsyl edgeR (Lsyl (bi1i mSetEq) anr)))))
		(theorem F lzStartsSeq ((S A class)) #"io_starts S A -> x_seq A" (with-dummies (i b) 'anl))
		(theorem F lzNat ((A class)) #"x_seq A -> pNat (x_len A)" (quote bytes_nat))
		(theorem F lzEnd ((C L class) (t set)) #"(io_starts C t /\ bytes_seq C L) /\ ~ paLT (x_len t) L -> t = C"
			(with-dummies ,(names-of 0)
				`(Lmpd (!! iald i @ !! iald b (iand
						,(let ((starts (pth 'anl 'anl 'anr))) `(Lsyl (!! eal b) (Lsyl (!! eal i) ,starts)))
						(exp ,(uses '(c)
							`(sylc bytes_total (Lsyl lzStartsSeq ,(pth 'anl 'anl 'anl))
								(Lsyl lzLater (iand (iand (iand (Lsyl lzNat (Lsyl lzStartsSeq ,(pth 'anl 'anl 'anl))) (Lsyl bytes_nat ,(pth 'anl 'anl 'anr))) ,(pth 'anl 'anr))
									,(fst `(sylc bytes_bound ,(pth 'anl 'anl 'anr) anr)))))
							`(mpbird (Lsyl lzOctetC (iand ,refl (Lsyl (bi2i mSetEq)
									(Lmpd
										(Lmpd anr (Lsyl (!! eal c) (Lsyl (!! eal i) ,(pth (up 2) 'anl 'anl 'anr))))
										(sylc bytes_unique ,(pth (up 2) 'anl 'anr) ,(at 2 1))))))
								anr)))))
					(sylc bytes_ext (Lsyl lzStartsSeq ,(pth 'anl 'anl)) ,(pth 'anl 'anr)))))
		(theorem F lzPlace ((N class) (i j m set)) #"(finiteNat m /\ m = N) /\ (j = mz /\ pAdd N j = i) -> i = m" (proof (by lia :cert ((0 -1) (2 -1) (1 1)))))
		(theorem F lzRest ((C L class) (t set) (bound b set))
			#"(io_starts C t /\ bytes_seq C L) /\ ~ t = C -> E. b (word_below word_mod8 b /\ io_starts C (io_cat t (bytes_one b)))"
			(let ((seq (λ (d) (pth (up d) 'anl 'anr))) (starts (λ (d) (pth (up d) 'anl 'anl))))
				`(casesd
					(exp (!! opsUseNat m (Lsyl lzNat (Lsyl lzStartsSeq ,(starts 1)))
						,(map-ex '(b) `(Lmpd (iand ,(fst 'anr) (mpbird (Lsyl word_ltCongL ,(snd 'anr)) ,(at 2 1))) (Lsyl bytes_total ,(seq 2)))
							(note (snd `(sylc bytes_bound ,(seq 3) anr))
								`(iand anr (iand (Lsyl ioCatSeq (iand (Lsyl lzStartsSeq ,(starts 4)) (Lsyl ioOneSeq anr)))
									(!! iald i @ !! iald c @ exp
										,(split-ex `(Lsyl (bi1i (!! bytes_catAt j)) anr)
											`(Lmpd anr (Lsyl (!! eal c) (Lsyl (!! eal i) (Lsyl anr ,(starts 6)))))
											'(j)
											(note `(Lsyl (bi1i bytes_oneAt) ,(fst 'anr))
												`(mpbird (Lsyl lzOctetC (iand (Lsyl lzPlace (iand ,(at 7 2) (iand ,(fst 'anr) ,(snd (at 7 6))))) ,(snd 'anr))) ,(at 7 3)))))))))))
					(exp (sylc absurd ,(snd 'anl) (Lsyl lzEnd (iand ,(fst 'anl) anr)))))))

		# -- Writes
		(theorem F lzSet ((A class)) #"x_seq A -> xSet A" '(Lsyl (!! seq_materialize s) (bi1i seq_bytes)))
		(theorem F lzNextC ((S T B N C D M class)) #"T = C /\ (B = D /\ N = M) -> (lk_next S T B N <-> lk_next S C D M)" (proof (by congr)))
		(def F local lzWriteP ((F S class) (x y set) (dummy t b n r g set)) wff
			#"E. t E. b E. n E. r E. g ((lk_next S t b n /\ io_moved n r) /\ (x = pr t g /\ y = pr (io_cat t (seq_take b r)) (pr (linux_amd64_writeEvent F b r) g)))")
		(theorem F lzWriteC ((F S class) (x y v w set)) #"x = v /\ y = w -> (lzWriteP F S x y <-> lzWriteP F S v w)" (proof (by congr)))
		(theorem F lzWriteAt ((F S class) (x y set)) #"iterEdge x y (lk_write F S) <-> lzWriteP F S x y"
			(with-dummies (d1 d2 d3 d4 d5) '(!! relationAt a1 b1 (exp (Lsyl lzWriteC (iand (Lsyl (bi2i mSetEq) anl) (Lsyl (bi2i mSetEq) anr)))))))

		(theorem F pub lz_wrote ((bound c t b n r g h set))
			#"(x_seq t /\ lk_writes u1 c t g h) /\ (lk_next c t b n /\ io_moved n r) -> lk_writes u1 c (io_cat t (seq_take b r)) g (pr (linux_amd64_writeEvent u1 b r) h)"
			`(!! opsUse u (Lsyl lzSet (Lsyl ioCatSeq (iand ,(fst 'anl) (Lsyl ioTakeSeq (iand ,(pth 'anr 'anl 'anr 'anl) ,(snd 'anr))))))
				,(uses '(x y) (pth (up 1) 'anl 'anr)
					(wits `((z (xSetP ,V (xSetP ,(pS (num 1) (num 1) V V) ,V))))
						(ex '(x z)
							`(iand (iand ,(pth (at 3 2) 'anl 'anl) (mEqTrd ,(at 3 3) (Lsyl xEq1 ,(at 3 1))))
								(Lsyl ioRS (iand ,(snd (at 3 2)) (Lsyl (bi2i lzWriteAt)
									,(ex '(t b n r h) `(iand ,(snd (up 3)) (iand ,(pth (at 3 2) 'anl 'anr) (mEqTrd ,(at 3 3) (Lsyl xEq1 ,(at 3 1)))))))))))))))
		# the 4th row, for an event that is no term of the names in it
		(theorem F lzEventOut ((e g k set) (bound c t h set))
			#"(e = lm_out c t /\ lk_writes u1 c t g h) /\ (t = c /\ k = h \/ ~ t = c /\ lk_fails u1 c t h k) -> lk_event e g k"
			(with-dummies (d1 d2 d3) (nth-or 3 6 (ex '(c t h) 'Lid))))
		(theorem F lzEventC1 ((F H class) (f g set)) #"f = F -> (lk_event f g H <-> lk_event F g H)" (proof (by congr)))
		(theorem F lzEventC3 ((F K class) (g k set)) #"k = K -> (lk_event F g k <-> lk_event F g K)" (proof (by congr)))
		(define out-set `(xSetP ,(num 2) (xSetP ,V ,V)))
		(define event-set (pS (num 1) (num 1) V V))
		(define (as-out p) `(mpbid (Lsyl lzEventC1 ,(at 2 1)) (mpbid (Lsyl lzEventC3 ,(at 2 2)) ,p)))
		(theorem F pub lz_outAll ((bound c t g h set)) #"lk_writes u1 c t g h /\ t = c -> lk_event (lm_out c t) g h"
			(wits `((e ,out-set) (k ,V))
				(as-out `(Lsyl (!! lzEventOut c t h) (iand (iand ,(at 2 1) ,(fst (up 2))) (orld (iand ,(snd (up 2)) ,(at 2 2))))))))
		(theorem F lzFails ((S T H class) (k set) (bound b n r set))
			#"(lk_next S T b n /\ (r = mz \/ linux_amd64_error r)) /\ k = pr (linux_amd64_writeEvent u1 b r) H -> lk_fails u1 S T H k" (ex '(b n r) 'Lid))
		(theorem F pub lz_outFailed ((bound c t b n r g h set))
			#"(lk_writes u1 c t g h /\ ~ t = c) /\ (lk_next c t b n /\ (r = mz \/ linux_amd64_error r)) -> lk_event (lm_out c t) g (pr (linux_amd64_writeEvent u1 b r) h)"
			(wits `((e ,out-set) (k (xSetP ,event-set ,V)))
				(as-out `(Lsyl (!! lzEventOut c t h) (iand (iand ,(at 2 1) ,(pth (up 2) 'anl 'anl))
					(orrd (iand ,(pth (up 2) 'anl 'anr) (Lsyl (!! lzFails b n r) (iand ,(snd (up 2)) ,(at 2 2))))))))))

		(def F lz_outs ((M class) (s c set) (dummy t q set)) wff #"A. t (io_starts c t -> E. q pr s (pr (lm_out c t) q) e. M)")
		(define ctx (str #"(((lz_outs M s c /\ bytes_seq c L) /\ (io_starts c t /\ lk_writes u1 c t g h)) /\ (lk_next c t b n /\ ~ t = c)) /\ "))
		(define (on-linux p) `(Lsyl (bi2i lz_linuxCallsAt) ,p))
		(define goal " -> pr (pr s (pr g h)) (pr e (pr s (pr g i))) e. lz_callStep lz_linuxCalls M")
		(define call #"(e = linux_amd64_writeEvent u1 b r /\ i = pr e h)")
		(define (not-end eq) `(mpbird (noteqd (Lsyl Teqeq1 ,eq)) (La1i (xPairNe ,(num 1)))))
		(define out-ne `(mpbird (noteqd (Lsyl Teqeq1 anr)) (La1i (xPairNe ,(num 2)))))
		(theorem F lzStepC ((M K class) (s f q set)) #"f = K -> (pr s (pr f q) e. M <-> pr s (pr K q) e. M)" (quote (Lsyl skrElL (Lsyl xEq2 xEq1))))
		(define of (λ (d . steps) (apply pth (cons (up d) steps))))
		# the state after the event `lm_out c U`, from the proof that U starts c
		(define (after d u starts body)
			(uses '(q) `(Lmpd ,starts (Lsyl (!! eal ,u) ,(of d 'anl 'anl 'anl 'anl)))
				(wits `((f (xSetP ,(num 2) ,(pS V V)))) body)))
		(define (is-event d) `(iand (mpbird (Lsyl lzStepC anr) ,(at (+ d 2) (+ d 1))) ,out-ne))
		(theorem F lzWriteFail ((M L class) (bound s c t b n r g h e i set))
			(str ctx "(" call #" /\ (r = mz \/ linux_amd64_error r))" goal)
			(after 0 't (of 0 'anl 'anl 'anr 'anl)
				`(Lsyl (!! lz_callLast s f q g h e i)
					(iand ,(is-event 0)
						(iand (iand ,(not-end (of 2 'anr 'anl 'anl)) ,(of 2 'anr 'anl 'anr))
							,(on-linux `(mpbird (Lsyl lzEventC1 anr) (mpbird (Lsyl lzEventC3 (mEqTrd ,(of 2 'anr 'anl 'anr) (Lsyl xEq1 ,(of 2 'anr 'anl 'anl))))
								(Lsyl (!! lz_outFailed c t b n r g h)
									(iand (iand ,(of 2 'anl 'anl 'anr 'anr) ,(of 2 'anl 'anr 'anr)) (iand ,(of 2 'anl 'anr 'anl) ,(of 2 'anr 'anr))))))))))))
		(theorem F lzWritesU ((U K class) (c u g set)) #"u = U -> (lk_writes u1 c u g K <-> lk_writes u1 c U g K)" (proof (by congr)))
		(theorem F lzWritesC2 ((K U class) (c g i set)) #"i = K -> (lk_writes u1 c U g i <-> lk_writes u1 c U g K)" (proof (by congr)))
		(theorem F lzNextR ((S T class) (b k n set)) #"(word_below word_mod8 b /\ io_starts S (io_cat T (bytes_one b))) /\ (k = bytes_one b /\ n = u1) -> lk_next S T k n"
			`(mpbird (Lsyl lzNextC (iand ,refl (iand ,(fst 'anr) ,(snd 'anr))))
				(iand (La1i ,(bkM-lt 0 1)) (iand (Lsyl ioOneSeq ,(fst 'anl)) ,(snd 'anl)))))
		(theorem F lzWriteSome ((M L class) (bound s c t b n r g h e i u set))
			(str "(" ctx "(" call #" /\ io_moved n r)) /\ u = io_cat t (seq_take b r)" goal)
			(note `(mpbird (Lsyl ioStartsC anr)
					(Lsyl ioStartsTake (iand (iand ,(of 1 'anl 'anr 'anl 'anr 'anr) (Lsyl lzStartsSeq ,(of 1 'anl 'anl 'anr 'anl)))
						(Lsyl ioTakeSeq (iand ,(of 1 'anl 'anr 'anl 'anr 'anl) ,(of 1 'anr 'anr))))))
				(note `(mpbird (Lsyl lzWritesC2 (mEqTrd ,(of 2 'anr 'anl 'anr) (Lsyl xEq1 ,(of 2 'anr 'anl 'anl))))
						(mpbird (Lsyl lzWritesU ,(at 2 1))
							(Lsyl (!! lz_wrote c t b n r g h) (iand (iand (Lsyl lzStartsSeq ,(of 2 'anl 'anl 'anr 'anl)) ,(of 2 'anl 'anl 'anr 'anr)) (iand ,(of 2 'anl 'anr 'anl) ,(of 2 'anr 'anr))))))
					(uses '(q) `(Lmpd ,(at 2 1) (Lsyl (!! eal u) ,(of 3 'anl 'anl 'anl 'anl)))
						(wits `((f (xSetP ,(num 2) ,(pS V V))))
							(let ((event (λ (d) `(iand (mpbird (Lsyl lzStepC ,(at d 4)) ,(at d 3)) (mpbird (noteqd (Lsyl Teqeq1 ,(at d 4))) (La1i (xPairNe ,(num 2)))))))
									(did (λ (d) `(iand ,(not-end (of (+ d 1) 'anr 'anl 'anl)) ,(of (+ d 1) 'anr 'anl 'anr)))))
								`(casesd
									(exp (Lsyl (!! lz_callLast s f q g h e i)
										(iand ,(event 5) (iand ,(did 5) ,(on-linux `(mpbird (Lsyl lzEventC1 ,(at 5 4)) (Lsyl (!! lz_outAll c u g i) (iand ,(at 5 2) anr))))))))
									(exp ,(uses '(o) `(Lsyl (!! lzRest o) (iand (iand ,(at 5 1) ,(of 6 'anl 'anl 'anl 'anr)) anr))
										(wits `((l (xOneSet ,V)) (m ,(num 1)) (z ,(num 0)) (j ,(pS (num 1) (num 1) V V)) (k ,(pS V V)))
											`(Lsyl (!! lz_callDo s f q g h e i k)
												(iand ,(event 11) (iand ,(did 11) (iand
													,(on-linux `(mpbird (Lsyl lzEventC1 ,(at 11 4)) (mpbird (Lsyl lzEventC3 (mEqTrd ,(at 11 11) (Lsyl xEq1 ,(at 11 10))))
														(Lsyl (!! lz_outFailed c u l m z g i) (iand (iand ,(at 11 2) ,(at 11 5))
															(iand (Lsyl lzNextR (iand ,(at 11 6) (iand ,(at 11 7) ,(at 11 8)))) (orld ,(at 11 9))))))))
													(Lsyl ioRS (iand (Lsyl ioR0 ,refl) (Lsyl (bi2i (!! ioAddAt j)) (Lsyl (!! iex j) ,(at 11 11)))))))))))))))))))
		(theorem F pub lz_callWrite ((M L class) (bound s c t b n r g h e i set))
			(str ctx "(" call #" /\ (io_moved n r \/ (r = mz \/ linux_amd64_error r)))" goal)
			(split (pth 'anr 'anr)
				`(!! opsUse u (Lsyl lzSet (Lsyl ioCatSeq (iand (Lsyl lzStartsSeq ,(of 1 'anl 'anl 'anr 'anl)) (Lsyl ioTakeSeq (iand ,(of 1 'anl 'anr 'anl 'anr 'anl) anr)))))
					(Lsyl (!! lzWriteSome s c t b n r g h e i u) (iand (iand ,(of 2 'anl) (iand ,(of 2 'anr 'anl) ,(at 2 1))) anr)))
				`(Lsyl (!! lzWriteFail s c t b n r g h e i) (iand ,(of 1 'anl) (iand ,(of 1 'anr 'anl) anr)))))

		# -- To give up

		(theorem F lzSeqC ((A N class) (m n set)) #"m = A /\ n = N -> (bytes_seq m n <-> bytes_seq A N)" (proof (by congr)))
		(theorem F lzTold0 ((m g j set)) #"m = mz /\ j = g -> lk_tells m g j"
			(with-dummies ,(names-of 0)
				(wits `((l ,V) (o ,V) (x ,(pS Z V)) (y ,(pS V V)))
					(ex '(l o)
						`(iand ,(ex '(x y)
								`(iand (iand ,(at 4 3) ,(at 4 4))
									(Lsyl ioR0 ,(to `(mEqTrd ,(at 4 4) ,(cong2 `(mEqTrd ,(at 4 1) ,(fst (up 4))) `(mEqTrd ,(at 4 2) ,(snd (up 4))))) (at 4 3)))))
							(orld (iand ,(at 4 1) (opsSym ,(at 4 2)))))))))
		(theorem F pub lz_gaveUp ((g set)) #"lk_event lm_gaveUp g (pr (linux_amd64_exitEvent u2) g)"
			(with-dummies (d1 d2 d3)
				`(ax_mp tru ,(wits `((n ,Z) (m ,Z) (j ,V))
					(nth-or 2 6 (ex '(n m j)
						`(iand (iand ,refl (iand (mpbird (Lsyl lzSeqC (iand ,(at 3 2) ,(at 3 1))) (La1i bytes_emptySeq)) (Lsyl lzTold0 (iand ,(at 3 2) anr))))
							(Lsyl xEq2 (opsSym anr)))))))))
))
