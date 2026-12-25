# A call of read: the event that it is, and the state of the dialect after it
(define-library (frontend lisp lower proof onread)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (frontend sx text terms) nth-or)
		(frontend sx baseline proof tac)
		(only (frontend lisp lower proof failed) ERR NIL pair-set symbol-set)
		(prefix (only (frontend lisp lower proof allow) F) frontend/lisp/lower/proof/allow:)
		(prefix (only (frontend lisp lower proof refilled) F) frontend/lisp/lower/proof/refilled:)
		(prefix (only (frontend lisp lower proof acts) F) frontend/lisp/lower/proof/acts:)
		(prefix (only (frontend lisp source machine) F) frontend/lisp/source/machine:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/onread"))
		(import-unit F frontend/lisp/lower/proof/allow:F)
		(import-unit F frontend/lisp/lower/proof/refilled:F)
		(import-unit F frontend/lisp/lower/proof/acts:F)
		(import-unit F frontend/lisp/source/machine:F)
		(define F (congr-lemmas F '((lk_event 3 #t) (lm_rt 2 #f) (la_op 2 #f) (lm_one 1 #f) (lp_nat 1 #f) (lp_ok 1 #f) (lm_in 1 #f) (io_moved 2 #t) (linux_amd64_error 1 #t))))
		(define V 'xSetS)
		(define T "(lz_callStep Z M)")

		# -- The machine of the calls

		(theorem F lzEventSteps ((Z M S F X A E class) (bound s f t g h e i set) (hS #"xSet S") (hF #"xSet F") (hX #"xSet X") (hA #"xSet A") (hE #"xSet E"))
			(str "(pr S (pr F X) e. M /\\ ~ F = mz) /\\ (~ E = mz /\\ pr F (pr A (pr E A)) e. Z) -> pr (pr S (pr A A)) (pr E (pr S (pr A (pr E A)))) e. " T
				" /\\ pr (pr S (pr A (pr E A))) (pr mz (pr X (pr (pr E A) (pr E A)))) e. " T)
			(with-sets '((s (La1i hS)) (f (La1i hF)) (t (La1i hX)) (g (La1i hA)) (h (La1i hA)) (e (La1i hE)) (i (La1i (xSetP hE hA))))
				(λ (d lf rl eq)
					(let*
						((c (up d)) (step `(iand ,(rl '(wcel (pr s (pr f t)) M) (pth c 'anl 'anl)) ,(rl '(not (= f mz)) (pth c 'anl 'anr))))
							(event (rl '(wcel (pr f (pr g i)) Z) (pth c 'anr 'anr))))
						`(iand
							,(lf '(wcel (pr (pr s (pr g h)) (pr e (pr s (pr g i)))) (lz_callStep Z M))
								`(Lsyl (!! lz_callLast s f t g h e i) (iand ,step (iand (iand ,(rl '(not (= e mz)) (pth c 'anr 'anl)) ,(rl '(= i (pr e h)) refl)) ,event))))
							,(lf '(wcel (pr (pr s (pr g i)) (pr mz (pr t (pr i i)))) (lz_callStep Z M))
								`(Lsyl (!! lz_callEvent s f t g i) (iand ,step ,event))))))))
		(theorem F lzSilentStep ((Z M S F X A class) (bound s f t g h set) (hS #"xSet S") (hF #"xSet F") (hX #"xSet X") (hA #"xSet A"))
			(str "(pr S (pr F X) e. M /\\ ~ F = mz) /\\ pr F (pr A A) e. Z -> pr (pr S (pr A A)) (pr mz (pr X (pr A A))) e. " T)
			(with-sets '((s (La1i hS)) (f (La1i hF)) (t (La1i hX)) (g (La1i hA)) (h (La1i hA)))
				(λ (d lf rl eq)
					(let ((c (up d)))
						(lf '(wcel (pr (pr s (pr g h)) (pr mz (pr t (pr h h)))) (lz_callStep Z M))
							`(Lsyl (!! lz_callEvent s f t g h) (iand
								(iand ,(rl '(wcel (pr s (pr f t)) M) (pth c 'anl 'anl)) ,(rl '(not (= f mz)) (pth c 'anl 'anr)))
								,(rl '(wcel (pr f (pr g h)) Z) (snd c)))))))))
		(theorem F lzAheadRuns ((I T P R H N G K A B class) (hA #"xSet A") (hB #"xSet B"))
			#"pr A (pr mz B) e. T /\ skr_run I T P R H N G K B -> skr_run I T P R H N G K A"
			`(exp (Lsyl (lzOnC hA hB) (iand ,(fst 'anl) (Lmpd (iand ,(fst 'anr) (iand ,(pth 'anr 'anr 'anl) (La1i hB))) ,(snd 'anl))))))
		(define (run at) (str "skr_run I T P (lz_sim U P Y C L) H N G K (pr S (pr " at " " at "))"))
		(theorem F lzGoesAtC ((U I T P Y C L H N G K S A class) (g set)) (str "g = A -> (" (run "g") " <-> " (run "A") ")") (proof (by congr)))
		(theorem F lzGoesFrom ((U I T P Y C L H N G K S A class) (bound g set) (hA #"xSet A")) (str "lz_goes U I T P Y C L H N G K S -> " (run "A"))
			(wits '((g hA)) `(mpbid (Lsyl lzGoesAtC anr) ,(all-of '(g) 'anl))))
		(theorem F lzCallToC ((B E A T class) (d set)) #"d = A -> (pr B (pr E d) e. T <-> pr B (pr E A) e. T)" '(Lsyl skrElL (Lsyl xEq2 xEq2)))
		(theorem F lzRunToC ((I T P R H N G K A class) (d set)) #"d = A -> (skr_run I T P R H N G K d <-> skr_run I T P R H N G K A)" (proof (by congr)))
		(define goes-text
			(str "((pr S (pr F X) e. M /\\ ~ F = mz) /\\ (~ E = mz /\\ pr F (pr A (pr E A)) e. Z)) /\\ lz_goes U I " T " P Y C L H N G K X -> "
				"E. d (pr (pr S (pr A A)) (pr E d) e. " T " /\\ skr_run I " T " P (lz_sim U P Y C L) H N G K d)"))
		(define silent-text (str "((pr S (pr F X) e. M /\\ ~ F = mz) /\\ pr F (pr A A) e. Z) /\\ lz_goes U I " T " P Y C L H N G K X -> skr_run I " T " P (lz_sim U P Y C L) H N G K (pr S (pr A A))"))
		(theorem F lzSilentGoes((U I Z P Y C L H N G K M S F X A class) (bound g s f t h set) (hS #"xSet S") (hF #"xSet F") (hX #"xSet X") (hA #"xSet A")) silent-text
			'(Lsyl (lzAheadRuns (xSetP hS (xSetP hA hA)) (xSetP hX (xSetP hA hA)))
				(iand (Lsyl (!! lzSilentStep s f t g h hS hF hX hA) anl) (Lsyl (!! lzGoesFrom g hA) anr))))
		(theorem F pub lz_silentGoes ((U I Z P Y C L H N G K M S F X A class) (hS #"xSet S") (hF #"xSet F") (hX #"xSet X") (hA #"xSet A")) silent-text
			(named '(!! lzSilentGoes q1 q2 q3 q4 q5 hS hF hX hA)))
		(theorem F lzEventGoes ((U I Z P Y C L H N G K M S F X A E class) (bound d g s f t h e i set) (hS #"xSet S") (hF #"xSet F") (hX #"xSet X") (hA #"xSet A") (hE #"xSet E")) goes-text
			(let ((now '(xSetP hE hA)) (steps `(Lsyl (!! lzEventSteps s f t g h e i hS hF hX hA hE) ,(fst 'anl))))
				(put-as 'd `(xSetP hS (xSetP hA ,now))
					`(iand (mpbird (Lsyl lzCallToC anr) ,(fst steps))
						(mpbird (Lsyl lzRunToC anr)
							(Lsyl (lzAheadRuns (xSetP hS (xSetP hA ,now)) (xSetP hX (xSetP ,now ,now)))
								(iand ,(snd steps) (Lsyl (!! lzGoesFrom g ,now) ,(snd 'anl)))))))))
		(theorem F pub lz_eventGoes ((U I Z P Y C L H N G K M S F X A E class) (bound d set) (hS #"xSet S") (hF #"xSet F") (hX #"xSet X") (hA #"xSet A") (hE #"xSet E")) goes-text
			(named '(!! lzEventGoes d q1 q2 q3 q4 q5 q6 q7 hS hF hX hA hE)))

		# -- The row of `read`

		(define READ (symbol-set "read"))
		(define NAT (pair-set (pS (num 8) V) NIL))
		(define OKS (pair-set (pair-set (symbol-set "Ok") (pair-set (pS (num 4) 'hS) NIL)) NIL))
		(def F local lzReadRow ((N Y class) (dummy a e v set)) wff #"E. a E. e E. v (Y = pr a (pr e v) /\ lp_operation N a e v)")
		(theorem F lzReadRowC ((N Y M X class)) #"N = M /\ Y = X -> (lzReadRow N Y <-> lzReadRow M X)" (proof (by congr)))
		(theorem F lzReadRowAt ((n y set) (bound n1 y1 set)) #"pr n y e. lp_operations <-> lzReadRow n y"
			(begin
				'(bitr (ax_mp xEdge bicom) (!! relationAt n1 y1 (exp (Lsyl lzReadRowC (iand (Lsyl (bi2i mSetEq) anl) (Lsyl (bi2i mSetEq) anr))))))))
		(theorem F lzReadRowI ((N Y class) (bound a e v set)) #"Y = pr a (pr e v) /\ lp_operation N a e v -> lzReadRow N Y" (ex '(a e v) 'Lid))
		(theorem F lzReadRowIn ((n set) (bound a e v y n1 y1 set)) #"lp_operation n a e v -> pr n (pr a (pr e v)) e. lp_operations"
			(wits `((y ,(pS V V V))) `(mpbid (Lsyl skrElL (Lsyl xEq2 anr)) (Lsyl (bi2i (!! lzReadRowAt n1 y1)) (Lsyl (!! lzReadRowI a e v) (iand anr anl))))))
		(define takes #"(N = ln_read /\ B = lm_one (lp_nat m)) /\ ((paLT mz m /\ finiteNat m) /\ ")
		(define args `(iand ,(snd 'anl) ,(fst 'anr)))
		(theorem F lzFailedRow ((N B E X class) (bound m s k t set)) (str takes "(E = lm_inFailed /\\ X = lm_one lp_errIo)) -> lp_operation N B E X")
			(with-dummies (d1 d2 d3) (nth-or 1 3 `(iand ,(fst 'anl) ,(ex '(m) `(iand ,args (orld ,(snd 'anr))))))))
		(theorem F lzGotRow ((N B E X class) (bound m s k t set))
			(str takes #"((bytes_seq s k /\ ~ paLT m k) /\ (E = lm_in s /\ X = lm_one (lp_ok (lp_bytes s))))) -> lp_operation N B E X")
			(with-dummies (d1) (nth-or 1 3 `(iand ,(fst 'anl) ,(ex '(m) `(iand ,args (orrd ,(ex '(s k) (snd 'anr)))))))))

		(theorem F lzReadFinC ((a b set)) #"a = b -> (finiteNat a <-> finiteNat b)" (quote (Lsyl bFin (bi1i mSetEq))))
		# the step of an event e that gives v; (ROW C W) proves from C what W names, or the row by the rewriting W
		(define (step row)
			(λ (d lf rl eq)
				(let ((c (up d)))
					(lf '(wcel (pr s (pr e (lm_rt v c))) (ll_step Q lp_operations W))
						`(Lsyl lz_runOpGives
							(iand (iand ,(row c 'running) ,(rl '(= a (la_op n b)) (row c 'action)))
								(iand (Lsyl (!! lzReadRowIn b e v y n1 y1) ,(row c rl)) ,(rl '(not (= v mz)) `(La1i (xPairNe ,(num 2)))))))))))
		(define (reads c rl last)
			`(iand (iand ,(rl (quote (= n ln_read)) refl) ,(rl (quote (= b (lm_one (lp_nat m)))) refl))
				(iand (iand ,(rl (quote (paLT mz m)) (pth c (quote anr) (quote anl))) (mpbid (Lsyl lzReadFinC ,(rl (quote (= l m)) refl)) ,(pth c (quote anr) (quote anr)))) ,last)))
		(define given #"(lz_running s a c /\ a = la_op ln_read (lm_one (lp_nat l))) /\ (paLT mz l /\ finiteNat l)")
		(define failed-text (str given " -> pr s (pr lm_inFailed (lm_rt (lm_one lp_errIo) c)) e. ll_step Q lp_operations W"))
		(theorem F lzReadFailed ((Q W class) (s a c l set) (bound n b e v m y s1 k t n1 y1 set)) failed-text
			(with-sets `((n (La1i ,READ)) (b (La1i ,NAT)) (e (La1i ,(pS (num 5) (num 0)))) (v (La1i ,(pair-set ERR NIL))) (m (La1i ,V)))
				(step (λ (c w)
					(case w
						((running) (pth c 'anl 'anl))
						((action) (pth c 'anl 'anr))
						(else `(Lsyl (!! lzFailedRow m s1 k t) ,(reads c w `(iand ,(w '(= e lm_inFailed) refl) ,(w '(= v (lm_one lp_errIo)) refl))))))))))
		(theorem F pub lz_readFailed ((Q W class) (s a c l set)) failed-text (named 'lzReadFailed))
		(define got-text (str "(" given #") /\ (bytes_seq S r /\ ~ paLT l r) -> pr s (pr (lm_in S) (lm_rt (lm_one (lp_ok (lp_bytes S))) c)) e. ll_step Q lp_operations W"))
		(theorem F lzReadGot ((Q W S class) (s a c l r set) (bound n b e v m u k y t n1 y1 set) (hS #"xSet S")) got-text
			(with-sets `((n (La1i ,READ)) (b (La1i ,NAT)) (e (La1i (xSetP ,(num 3) hS))) (v (La1i ,OKS)) (m (La1i ,V)) (u (La1i hS)) (k (La1i ,V)))
				(step (λ (c w)
					(case w
						((running) (pth c 'anl 'anl 'anl))
						((action) (pth c 'anl 'anl 'anr))
						(else `(Lsyl (!! lzGotRow m u k t) ,(reads `(Lsyl anl ,c) w
							`(iand (iand ,(w '(bytes_seq u k) (pth c 'anr 'anl)) ,(w '(not (paLT m k)) (pth c 'anr 'anr)))
								(iand ,(w '(= e (lm_in u)) refl) ,(w '(= v (lm_one (lp_ok (pr u4 u)))) refl)))))))))))
		(theorem F pub lz_readGot ((Q W S class) (s a c l r set) (hS #"xSet S")) got-text (named '(lzReadGot hS)))

		# -- The call of Linux

		(theorem F lzInFailedI ((E G H class) (bound n r set)) #"(E = lm_inFailed /\ H = pr (linux_amd64_readEvent mz n r mz) G) /\ (paLT mz n /\ linux_amd64_error r) -> lk_event E G H"
			(with-dummies (d1 d2 d3 d4) (nth-or 5 6 (ex '(n r) 'Lid))))
		(theorem F lzInI ((E G H class) (bound s n r set))
			#"(E = lm_in s /\ H = pr (linux_amd64_readEvent mz n r s) G) /\ (io_moved n r /\ bytes_seq s r \/ paLT mz n /\ (r = mz /\ s = mz)) -> lk_event E G H"
			(with-dummies (d1 d2 d3) (nth-or 4 6 (ex '(s n r) 'Lid))))
		(define failed-event #"paLT mz n /\ linux_amd64_error r -> lk_event lm_inFailed G (pr (linux_amd64_readEvent mz n r mz) G)")
		(theorem F lzInFailedEvent ((G class) (n r set) (bound m q set)) failed-event
			(with-sets `((m (La1i ,V)) (q (La1i ,V))) (λ (d lf rl eq)
				`(Lsyl (!! lzInFailedI m q)
					(iand (iand ,refl ,(rl '(= (pr (pr mz (pr mz (pr n (pr r mz)))) G) (pr (pr mz (pr mz (pr m (pr q mz)))) G)) refl))
						(iand ,(rl '(paLT mz m) (fst (up d))) ,(rl '(linux_amd64_error q) (snd (up d)))))))))
		(theorem F pub lz_inFailedEvent ((G class) (n r set)) failed-event (named 'lzInFailedEvent))
		(theorem F lzReadSeqC ((S N M class)) #"N = M -> (bytes_seq S N <-> bytes_seq S M)" (proof (by congr)))
		(theorem F lzBufferLow ((N class)) #"pNat N /\ ~ paLT u10000 N -> ~ paLT u100000000 N" (proof (by lia :cert ((0 1)))))
		(theorem F lzInHow ((S class) (n r set) (bound q1 q2 set))
			#"(pNat n /\ paLT mz n) /\ (~ paLT u10000 n /\ (~ paLT n r /\ bytes_seq S r)) -> io_moved n r /\ bytes_seq S r \/ paLT mz n /\ (r = mz /\ S = mz)"
			(let ((c (λ (d . path) (apply pth (cons (up d) path)))))
				`(casesd
					(exp (orrd (iand ,(c 1 'anl 'anr) (iand anr (Lsyl (!! skmNil q1 q2) (mpbid (Lsyl lzReadSeqC anr) ,(c 1 'anr 'anr 'anr)))))))
					(exp (orld (iand
						(iand (iand (Lsyl sklPos (iand (Lsyl bytes_nat ,(c 1 'anr 'anr 'anr)) anr)) ,(c 1 'anr 'anr 'anl))
							(mtd ,(c 1 'anr 'anr 'anl) (exp (Lsyl sklErrLt (iand (iand ,(c 2 'anl 'anl) (Lsyl lzBufferLow (iand ,(c 2 'anl 'anl) ,(c 2 'anr 'anl)))) anr)))))
						,(c 1 'anr 'anr 'anr)))))))
		(define in-text #"(pNat n /\ paLT mz n) /\ (~ paLT u10000 n /\ (~ paLT n r /\ bytes_seq S r)) -> lk_event (lm_in S) G (pr (linux_amd64_readEvent mz n r S) G)")
		(theorem F lzInEvent ((S G class) (n r set) (bound s m q q1 q2 set)) in-text
			(with-sets `((s (Lsyl lzSet (Lsyl x_seqView ,(pth 'anr 'anr 'anr)))) (m (La1i ,V)) (q (La1i ,V))) (λ (d lf rl eq)
				`(Lsyl (!! lzInI s m q)
					(iand (iand ,(rl '(= (lm_in S) (lm_in s)) refl) ,(rl '(= (pr (pr mz (pr mz (pr n (pr r S)))) G) (pr (pr mz (pr mz (pr m (pr q s)))) G)) refl))
						,(rl '(or (and (io_moved m q) (bytes_seq s q)) (and (paLT mz m) (and (= q mz) (= s mz)))) `(Lsyl (!! lzInHow q1 q2) ,(up d))))))))
		(theorem F pub lz_inEvent ((S G class) (n r set)) in-text (named 'lzInEvent))
))
