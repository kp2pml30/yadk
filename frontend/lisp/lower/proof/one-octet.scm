# A program that writes 1 octet, against `lz_callStep`
(define-library (frontend lisp lower proof one-octet)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (frontend lisp source primitives) flat)
		(only (frontend sx text terms) nth-or)
		(frontend sx baseline proof tac)
		(frontend sx baseline proof exec)
		(prefix (only (frontend lisp lower proof allow) F) frontend/lisp/lower/proof/allow:)
		(prefix (only (frontend sx baseline proof check) F) frontend/sx/baseline/proof/check:)
		(prefix (only (frontend sx baseline proof nums) F) frontend/sx/baseline/proof/nums:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/one-octet"))
		(import-unit F frontend/lisp/lower/proof/allow:F)
		(import-unit F frontend/sx/baseline/proof/check:F)
		(import-unit F frontend/sx/baseline/proof/nums:F)
		(define V 'xSetS)
		(define Z (num 0))
		(define P3 (pS V V V))
		(define BIT `(xSetP ,(num 0) ,(num 1)))
		(define BV8 `(xSetP ,(num 0) ,(num 8)))
		(define HIGH (expt 2 47))

		(def F lz_oneEnds () class #"yb_let u4 (yb_eq u4 u1) (yb_branch u4 (yb_let u4 (yb_const u40 mz) (linux_amd64_exit u4)) (linux_amd64_exit u1))")
		(def F lz_oneWrite () class
			#"yb_let u4 (yb_const u8 (Tb1 u20)) (yb_do (mem_raw_store u2 u1 u4) (yb_let u4 (linux_amd64_write u1 u2 u1) lz_oneEnds))")
		(def F lz_oneBlock () class (flat #"yb_let u1 (yb_const u40 u1) (yb_let u2 (linux_amd64_mmap u1) (yb_let (Tb1 u1) (yb_const u40 u800000000000)
			(yb_let (Tb1 u1) (yb_ltu u2 (Tb1 u1)) (yb_branch (Tb1 u1) lz_oneWrite (yb_let u4 (yb_const u40 u2) (linux_amd64_exit u4))))))"))
		(def F lz_one () class #"yb_set mz mz (pr mz lz_oneBlock)")
		(def F lz_ends ((M class) (s c set) (dummy t q r set)) wff
			(flat #"(lz_outs M s c /\ E. q pr s (pr lm_gaveUp q) e. M) /\
				A. t A. q (pr s (pr (lm_out c t) q) e. M -> (t = c -> E. r pr q (pr lm_ok r) e. M) /\ (~ t = c -> E. r pr q (pr lm_failed r) e. M))"))

		(def F lz_writer ((I M C class) (dummy s c set)) wff #"E. s s ec. I /\ A. s A. c (s ec. I /\ c = C -> lz_ends M s c)")
		(theorem F lzWriterStart ((I M C class) (bound s set)) #"lz_writer I M C -> E. s s ec. I" (named 'anl))
		(theorem F lzWriterEnds ((I M C class) (bound s c set)) #"lz_writer I M C -> A. s A. c (s ec. I /\ c = C -> lz_ends M s c)" (named 'anr))
		# -- The machine, from a state where all calls until now belong to events that are done

		(theorem F lzSameC ((K class) (s e i g h set)) #"h = g -> (pr (pr s (pr g h)) (pr e (pr s (pr g i))) e. K <-> pr (pr s (pr g g)) (pr e (pr s (pr g i))) e. K)"
			'(Lsyl skrElL (Lsyl xEq1 (Lsyl xEq2 xEq2))))
		(theorem F lzLastSame ((M class) (bound s f t g e i set))
			#"(pr s (pr f t) e. M /\ ~ f = mz) /\ ((~ e = mz /\ i = pr e g) /\ lk_event f g i) -> pr (pr s (pr g g)) (pr e (pr s (pr g i))) e. lz_callStep M"
			(wits `((h ,V))
				`(mpbid (Lsyl lzSameC anr)
					(Lsyl (!! lz_callLast s f t g h e i)
						(iand ,(fst 'anl) (iand (iand ,(pth 'anl 'anr 'anl 'anl) (mEqTrd ,(pth 'anl 'anr 'anl 'anr) (Lsyl xEq2 (opsSym anr)))) ,(pth 'anl 'anr 'anr)))))))
		# the last event E, which is an exit with W
		(theorem F lzExitLast ((M E W class) (bound s r g d set) (hE #"xSet E") (hW #"xSet W") (ne #"~ E = mz"))
			#"pr s (pr E r) e. M /\ lk_event E g (pr (linux_amd64_exitEvent W) g) -> E. d pr (pr s (pr g g)) (pr (linux_amd64_exitEvent W) d) e. lz_callStep M"
			(wits `((f hE) (e (xSetP ,(num 60) hW)) (i ,(pS V V)))
				(put-as 'd P3
					`(mpbird (Lsyl skrElL (Lsyl xEq2 (Lsyl xEq2 anr)))
						(mpbid (Lsyl skrElL (Lsyl xEq2 (Lsyl xEq1 ,(at 4 2))))
							(Lsyl (!! lzLastSame s f r g e i)
								(iand (iand (mpbird (Lsyl lzStepC ,(at 4 1)) ,(fst (up 4))) (mpbird (noteqd (Lsyl Teqeq1 ,(at 4 1))) (La1i ne)))
									(iand (iand (mpbird (noteqd (Lsyl Teqeq1 ,(at 4 2))) (La1i (xPairNe ,(num 60)))) ,(at 4 3))
										(mpbird (Lsyl lzEventC1 ,(at 4 1)) (mpbird (Lsyl lzEventC3 (mEqTrd ,(at 4 3) (Lsyl xEq1 ,(at 4 2)))) ,(snd (up 4))))))))))))
		(theorem F lzOkIs ((g set)) #"lk_event lm_ok g (pr (linux_amd64_exitEvent mz) g)"
			(with-dummies (d1 d2 d3 d4 d5 d6) `(ax_mp tru ,(nth-or 0 7 `(iand ,refl ,refl)))))
		(theorem F lzFailedIs ((g set)) #"lk_event lm_failed g (pr (linux_amd64_exitEvent u1) g)"
			(with-dummies (d1 d2 d3 d4 d5 d6) `(ax_mp tru ,(nth-or 1 7 `(iand ,refl ,refl)))))

		(theorem F lzEndsOuts ((M class) (s c set)) #"lz_ends M s c -> lz_outs M s c" (named (pth 'anl 'anl)))
		(theorem F lzEndsGive ((M class) (s c set) (bound q set)) #"lz_ends M s c -> E. q pr s (pr lm_gaveUp q) e. M" (named (pth 'anl 'anr)))
		(theorem F lzEndsLast ((M class) (s c set) (bound t q r set))
			#"lz_ends M s c -> A. t A. q (pr s (pr (lm_out c t) q) e. M -> (t = c -> E. r pr q (pr lm_ok r) e. M) /\ (~ t = c -> E. r pr q (pr lm_failed r) e. M))" (named 'anr))
		(theorem F lzOutsAt ((M class) (s c set) (bound t q set)) #"lz_outs M s c /\ io_starts c t -> E. q pr s (pr (lm_out c t) q) e. M" '(Lmpd anr (Lsyl (!! eal t) anl)))
		(theorem F lzMayGive ((M class) (c set) (bound s g d set)) #"lz_ends M s c -> E. d pr (pr s (pr g g)) (pr (linux_amd64_exitEvent u2) d) e. lz_callStep M"
			(uses '(q) '(!! lzEndsGive q)
				`(Lsyl (!! lzExitLast s q g d (xSetP ,(num 4) ,Z) ,(num 2) (xPairNe ,(num 4))) (iand anr (La1i lz_gaveUp)))))

		# -- 1 write of 1 octet

		(theorem F lzStartsMz ((S class)) #"io_starts S mz"
			(with-dummies ,(names-of 0) '(ax_mp tru (iand (La1i ioSeqNil) (!! iald i @ !! iald b @ exp (sylc absurd (La1i bytes_emptyAt) anr))))))
		(theorem F lzStartsNil ((S class) (t set)) #"t = mz -> io_starts S t" '(mpbird ioStartsC (La1i lzStartsMz)))
		(theorem F lzWritesNil ((F S class) (t g h set)) #"t = mz /\ h = g -> lk_writes F S t g h"
			(with-dummies ,(names-of 0)
				(wits `((x ,(pS Z V)) (y ,(pS V V)))
					(ex '(x y) `(iand (iand ,(at 2 1) ,(at 2 2)) (Lsyl ioR0 ,(to `(mEqTrd ,(at 2 2) ,(cong2 (fst (up 2)) (snd (up 2)))) (at 2 1))))))))
		(theorem F lzNextAll ((C class) (t b n set)) #"(t = mz /\ b = C) /\ (n = u1 /\ bytes_seq C u1) -> lk_next C t b n"
			`(mpbird (Lsyl lzNextC (iand ,(fst 'anl) (iand ,(snd 'anl) ,(fst 'anr))))
				(iand (La1i ,(bkM-lt 0 1)) (iand ,(snd 'anr)
					(mpbird (Lsyl ioStartsC (Lsyl ioCatNilL ,(snd 'anr))) (Lsyl ioStartsAll (iand (Lsyl x_seqView ,(snd 'anr)) ,refl)))))))
		(theorem F lzNotNil ((C class) (t set)) #"t = mz /\ bytes_seq C u1 -> ~ t = C"
			`(Lsyl inot (exp (sylc absurd (La1i ,(ne 1 0))
				(sylc bytes_lengthUnique (mpbid (Lsyl xSeqC (mEqTrd (opsSym anr) ,(fst 'anl))) ,(snd 'anl)) (La1i bytes_emptySeq))))))
		(define (event-of p) `(Lsyl xEq2 (Lsyl xEq2 (Lsyl xEq1 ,p))))
		(theorem F lzWriteSame ((M class) (bound s c r g e i set))
			#"(lz_ends M s c /\ bytes_seq c u1) /\ ((e = linux_amd64_writeEvent u1 c r /\ i = pr e g) /\ (io_moved u1 r \/ (r = mz \/ linux_amd64_error r))) -> pr (pr s (pr g g)) (pr e (pr s (pr g i))) e. lz_callStep M"
			(wits `((t ,Z) (b ,V) (n ,(num 1)) (h ,V))
				(let ((of (λ steps (apply pth (cons (up 4) steps)))))
					`(mpbid (Lsyl lzSameC anr)
						(Lsyl (!! lz_callWrite s c t b n r g h e i)
							(iand
								(iand
									(iand (iand (Lsyl lzEndsOuts ,(of 'anl 'anl)) ,(of 'anl 'anr))
										(iand (Lsyl lzStartsNil ,(at 4 1)) (Lsyl lzWritesNil (iand ,(at 4 1) ,(at 4 4)))))
									(iand (Lsyl lzNextAll (iand (iand ,(at 4 1) ,(at 4 2)) (iand ,(at 4 3) ,(of 'anl 'anr)))) (Lsyl lzNotNil (iand ,(at 4 1) ,(of 'anl 'anr)))))
								(iand
									(iand (mEqTrd ,(of 'anr 'anl 'anl) ,(event-of `(opsSym ,(at 4 2)))) (mEqTrd ,(of 'anr 'anl 'anr) (Lsyl xEq2 (opsSym ,(at 4 4)))))
									(mpbird (oreq1d (Lsyl ioMovedC (iand ,(at 4 3) ,refl))) ,(of 'anr 'anr)))))))))
		# the event that the write was: all was written, or nothing
		(theorem F lzAllOut ((bound c t r g i set))
			#"(bytes_seq c u1 /\ t = c) /\ (r = u1 /\ i = pr (linux_amd64_writeEvent u1 c r) g) -> lk_event (lm_out c t) g i"
			(wits `((u ,Z) (b ,V) (n ,(num 1)) (h ,V))
				(let* ((of (λ steps (apply pth (cons (up 4) steps)))) (seq (of 'anl 'anl)) (is (of 'anr 'anl)))
					`(Lsyl (!! lz_outAll c t g i)
						(iand
							(mpbird (Lsyl lzWritesU (mEqTrd ,(of 'anl 'anr) (opsSym (mEqTrd
									(Lsyl ioCatC (iand ,(at 4 1) (mEqTrd (Lsyl ioTakeC (iand ,(at 4 2) ,is)) (Lsyl ioTakeAll (iand ,seq (La1i ioOneMoved))))))
									(Lsyl ioCatNilL ,seq)))))
								(mpbird (Lsyl lzWritesC2 (mEqTrd ,(of 'anr 'anr) ,(cong2 (event-of `(opsSym ,(at 4 2))) `(opsSym ,(at 4 4)))))
									(Lsyl (!! lz_wrote c u b n r g h)
										(iand (iand (mpbird (Lsyl ioSeqC ,(at 4 1)) (La1i ioSeqNil)) (Lsyl lzWritesNil (iand ,(at 4 1) ,(at 4 4))))
											(iand (Lsyl lzNextAll (iand (iand ,(at 4 1) ,(at 4 2)) (iand ,(at 4 3) ,seq)))
												(mpbird (Lsyl ioMovedC (iand ,(at 4 3) ,is)) (La1i ioOneMoved)))))))
							,(of 'anl 'anr))))))
		(theorem F lzNoneOut ((bound c t r g i set))
			#"(bytes_seq c u1 /\ t = mz) /\ ((r = mz \/ linux_amd64_error r) /\ i = pr (linux_amd64_writeEvent u1 c r) g) -> lk_event (lm_out c t) g i"
			(wits `((b ,V) (n ,(num 1)) (h ,V))
				(let* ((of (λ steps (apply pth (cons (up 3) steps)))) (seq (of 'anl 'anl)))
					`(mpbird (Lsyl lzEventC3 (mEqTrd ,(of 'anr 'anr) ,(cong2 (event-of `(opsSym ,(at 3 1))) `(opsSym ,(at 3 3)))))
						(Lsyl (!! lz_outFailed c t b n r g h)
							(iand (iand (Lsyl lzWritesNil (iand ,(of 'anl 'anr) ,(at 3 3))) (Lsyl lzNotNil (iand ,(of 'anl 'anr) ,seq)))
								(iand (Lsyl lzNextAll (iand (iand ,(of 'anl 'anr) ,(at 3 1)) (iand ,(at 3 2) ,seq))) ,(of 'anr 'anl))))))))
		(def F local lzExits ((T B W class) (dummy d set)) wff #"E. d pr B (pr (linux_amd64_exitEvent W) d) e. T")
		(theorem F lzExitsI ((T B W class) (bound d set)) #"E. d pr B (pr (linux_amd64_exitEvent W) d) e. T -> lzExits T B W" 'Lid)
		(theorem F lzExitsE ((T B W class) (bound d set)) #"lzExits T B W -> E. d pr B (pr (linux_amd64_exitEvent W) d) e. T" 'Lid)
		# then the machine ends, by the case that CASE says
		(define (after-out side e-set w is)
			(map-ex '(q) `(Lsyl (!! lzOutsAt t q) (iand (Lsyl lzEndsOuts ,(pth 'anl 'anl)) ,(pth 'anl 'anr 'anl)))
				(wits `((f (xSetP ,(num 2) ,(pS V V))))
					`,(car (list
					`(iand
						(Lsyl (!! lz_callEvent s f q g i)
							(iand (iand (mpbird (Lsyl lzStepC anr) ,(at 2 1)) (mpbird (noteqd (Lsyl Teqeq1 anr)) (La1i (xPairNe ,(num 2)))))
								(mpbird (Lsyl lzEventC1 anr) ,(snd (up 2)))))
						,(uses '(r)
							`(Lmpd ,(pth (up 2) 'anl 'anr 'anr) ,(pth `(Lmpd ,(at 2 1) (Lsyl (!! eal q) (Lsyl (!! eal t) (Lsyl (!! lzEndsLast t q r) ,(pth (up 2) 'anl 'anl))))) side))
							`(Lsyl (!! lzExitsI d) (Lsyl (!! lzExitLast q r i d (xSetP ,e-set ,Z) ,w (xPairNe ,e-set)) (iand anr (La1i ,is)))))))))))
		(define (after-text case w)
			(str "(lz_ends M s c /\\ (io_starts c t /\\ " case ")) /\\ lk_event (lm_out c t) g i -> E. q (pr (pr s (pr g i)) (pr mz (pr q (pr i i))) e. lz_callStep M /\\ "
				"lzExits (lz_callStep M) (pr q (pr i i)) " w ")"))
		(theorem F lzAfterAll ((M class) (bound s c t g i q d set)) (after-text "t = c" "mz") (after-out 'anl Z Z 'lzOkIs))
		(theorem F lzAfterNone ((M class) (bound s c t g i q d set)) (after-text "~ t = c" "u1") (after-out 'anr (num 6) (num 1) 'lzFailedIs))

		# -- The program

		(theorem F lzAheadC ((I T S R A B C class) (hB #"xSet B") (hC #"xSet C")) #"pr B (pr mz C) e. T /\ skr_safe I T S R A C -> skr_safe I T S R A B"
			(with-sets '((b (La1i hB)) (c (La1i hC)))
				(λ (d lf rl eq)
					(lf '(skr_safe I T S R A b)
						`(sylc (!! lz_ahead b c) ,(rl '(wcel (pr b (pr mz c)) T) (fst (up d))) ,(rl '(skr_safe I T S R A c) (snd (up d))))))))
		(theorem F lzRunAhead ((Q wff) (I T P R H M G K B C class) (hB #"xSet B") (hC #"xSet C") (st #"Q -> pr B (pr mz C) e. T") (go #"Q -> skr_run I T P R H M G K C"))
			#"Q -> skr_run I T P R H M G K B"
			`(exp (Lsyl (lzAheadC hB hC) (iand (Lsyl st anl) (Lmpd (iand ,(fst 'anr) (iand ,(pth 'anr 'anr 'anl) (La1i hC))) (Lsyl go anl))))))
		(theorem F lzRunC ((I T P R H M G K B C class)) #"B = C -> (skr_run I T P R H M G K B <-> skr_run I T P R H M G K C)" (proof (by congr)))
		(define (let-const k x go) `(oLet ,k (oB (bConst 64 ,x)) ,go))
		(define ends '(oLet 4 (oB (bEq 4 1)) (oBranch 4 (oLet 4 (oB (bConst 64 0)) (oExit 4)) (oExit 1))))
		(define wrote `(oLet 4 (oB (bConst 8 65)) (oDo (oB (bStore 2 1 4)) (oLet 4 (oB (bWrite 1 2 1)) ,ends))))
		(define give '(oLet 4 (oB (bConst 64 2)) (oExit 4)))
		(define tested `(oLet 3 (oB (bConst 64 ,HIGH)) (oLet 3 (oB (bLtu 2 3)) (oBranch 3 ,wrote ,give))))
		(define start `(oLet 1 (oB (bConst 64 1)) (oLet 2 (oB (bMmap 1)) ,tested)))
		(define (rest k) (cadddr k))
		(define (known p) `(Lsyl ,p anl))
		(define (lit k) `(La1i ,(bkM-nat k)))
		(define (branch b k env go)
			`(,(if (= b 1) 'skr_branch1 'skr_branch0) ,(num (cadr k)) ,(set-of-body (caddr k)) ,(set-of-body (cadddr k)) ,(look env (cadr k)) ,go))
		(define word "(pr (yb_bv u40) ")

		# After the write. B is the machine before its event is done, C after
		(define (end-run b case go)
			(let* ((e1 (put-word 4 (known 'nr) `((1 ,(known 'g1) #f)))) (e2 (put-test 4 b e1)))
				`(lzRunAhead hB hC st (skr_sets
					,(run-let ends BIT (test-op 'skv_opEq 'anr (look e1 4) (look e1 1) (known 'nr) (lit 1) case)
						(branch b (rest ends) e2 (go e2)))))))
		(define (end-text w) (str "Q -> skr_run I T P R H M (yb_set G u4 " word "W)) lz_oneEnds B"))
		(theorem F lzEndAll ((Q wff) (I T P R H M G W B C class) (bound d set) (hB #"xSet B") (hC #"xSet C") (g1 #"Q -> skv_is G u1 (pr (yb_bv u40) u1)") (nr #"Q -> pNat W") (is #"Q -> W = u1")
				(st #"Q -> pr B (pr mz C) e. T") (ev #"Q -> E. d pr C (pr (linux_amd64_exitEvent mz) d) e. T"))
			(end-text "mz")
			(end-run 1 `(orld (iand ,(known 'is) ,refl))
				(λ (env) (run-let (caddr (rest ends)) BV64 (const-op 'anr 0) `(!! lz_exit d ,(num 4) ,Z ,(look (put-word 4 (lit 0) env) 4) ,(known 'ev))))))
		(theorem F lzEndNone ((Q wff) (I T P R H M G W B C class) (bound d set) (hB #"xSet B") (hC #"xSet C") (g1 #"Q -> skv_is G u1 (pr (yb_bv u40) u1)") (nr #"Q -> pNat W") (is #"Q -> ~ W = u1")
				(st #"Q -> pr B (pr mz C) e. T") (ev #"Q -> E. d pr C (pr (linux_amd64_exitEvent u1) d) e. T"))
			(end-text "u1")
			(end-run 0 `(orrd (iand ,(known 'is) ,refl)) (λ (env) `(!! lz_exit d ,(num 1) ,(num 1) ,(look env 1) ,(known 'ev)))))

		# The write itself, of an octet of memory at U
		(theorem F lzLeC ((X Y class)) #"X = Y -> mem_raw_le u1 X = mem_raw_le u1 Y" (proof (by congr)))
		(theorem F lzOneC ((X Y class)) #"X = Y -> bytes_one X = bytes_one Y" (proof (by congr)))
		(define (at65 cong k) `(mpbird (Lsyl ,cong anr) (La1i ,k)))
		(define below65 `(iand (Lsyl lit_fin ,(at65 'bNatCong (bkM-nat 65))) ,(at65 'word_ltCongL (bkM-lt 65 256))))
		(theorem F lzLe65 () #"mem_raw_le u1 (Tb1 u20) = bytes_one (Tb1 u20)"
			`(ax_mp tru ,(wits `((x ,(num 65))) `(mEqTrd (Lsyl lzLeC (opsSym anr)) (mEqTrd (Lsyl sknLe1 ,below65) (Lsyl lzOneC anr))))))
		(theorem F lzSeq65 () #"bytes_seq (bytes_one (Tb1 u20)) u1"
			`(ax_mp tru ,(wits `((x ,(num 65))) `(mpbid (Lsyl xSeqC (Lsyl lzOneC anr)) (Lsyl ioOneSeq ,below65)))))
		(theorem F lzStored ((M A E class)) #"pNat A /\ mem_raw_storeRel M A u1 (Tb1 u20) E -> mem_raw_readable E A u1 /\ bytes_slice E A u1 = bytes_one (Tb1 u20)"
			(note '(sylc mem_raw_storeLoad anl anr) `(iand ,(pth 'anr 'anl 'anr) (mEqTrd ,(pth 'anr 'anr 'anr) (La1i lzLe65)))))
		(theorem F lzEight () #"pMul u8 u1 = u8" (proof (by lia)))
		(theorem F lzRunWrite ((Q wff) (I T P R H M G U B class) (bound r w v i e d set)
				(g1 #"Q -> skv_is G u1 (pr (yb_bv u40) u1)") (g2 #"Q -> skv_is G u2 (pr (yb_bv u40) U)") (nu #"Q -> pNat U") (wr #"Q -> mem_raw_writable M U u1")
				(go #"Q /\ (e = linux_amd64_writeEvent u1 (bytes_one (Tb1 u20)) r /\ (linux_amd64_count u1 r \/ linux_amd64_error r)) -> E. d (pr B (pr e d) e. T /\ skr_run I T P R H w (yb_set (yb_set G u4 (pr (yb_bv u8) (Tb1 u20))) u4 (pr (yb_bv u40) r)) lz_oneEnds d)"))
			#"Q -> skr_run I T P R H M G lz_oneWrite B"
			(let* ((q (λ (d p) `(Lsyl ,p ,(up d))))
					(env (λ (d) `((4 (La1i (xSetP ,BV8 ,(num 65))) #t) (1 ,(q d 'g1) #f) (2 ,(q d 'g2) #f))))
					(stores (at 2 1)))
				`(skr_sets
					,(run-let wrote BV8 `(Lsyl (skv_opConst ,(num 8)) (iand anr (La1i (ax_mp (iani ,(bkM-nat 65) ,(bkM-lt 65 256)) skn_bits8))))
						(uses '(w) `(Lsyl (!! sklStoreSome m w) (iand ,(snd 'anr) (iand (iand ,(q 1 'nu) ,(q 1 'wr)) (La1i (iani ,(bkM-nat 65) ,(bkM-lt 65 256))))))
							(let ((stored `(Lsyl lzStored (iand ,(q 2 'nu) anr))))
								(run-do (rest wrote)
									`(Lsyl (skv_opStore ,(num 2) ,(num 4) ,(num 1) ,(num 8) lzEight)
										(iand ,stores (iand (iand (iand ,(look (env 2) 2) ,(look (env 2) 4)) anr) (iand (iand (Lsyl abpD_natSet ,(q 2 'nu)) (La1i ,(num 65))) (La1i ,V)))))
									`(!! skr_letWrite r m v i e d ,(num 4) ,(num 1) ,(num 2) ,(num 1) ,(set-of-body ends)
										(iand (iand ,(look (env 2) 1) ,(look (env 2) 2)) ,(look (env 2) 1))
										(iand (iand ,(lit 1) ,(q 2 'nu)) (iand ,(lit 1) ,(fst stored)))
										(Lsyl go (iand ,(up 3)
											(iand (mEqTrd ,(pth 'anr 'anr 'anl) ,(event-of (snd `(Lsyl ,stored anl)))) ,(pth 'anr 'anr 'anr))))))))))))

		# After mmap, whose answer is U
		(define env2 (str "(yb_set (yb_set G u1 " word "u1)) u2 " word "U))"))
		(define TESTED (str "(yb_let (Tb1 u1) (yb_const u40 u800000000000) (yb_let (Tb1 u1) (yb_ltu u2 (Tb1 u1)) (yb_branch (Tb1 u1) lz_oneWrite (yb_let u4 (yb_const u40 u2) (linux_amd64_exit u4)))))"))
		(define (mapped nr) (put-word 2 nr (put-word 1 (lit 1) '())))
		(define (after-mmap nr case b go)
			(let* ((e1 (put-word 3 (lit HIGH) (mapped nr))) (e2 (put-test 3 b e1)))
				`(skr_sets ,(run-let tested BV64 (const-op 'anr HIGH)
					(run-let (rest tested) BIT (test-op 'skv_opLtu 'anr (look e1 2) (look e1 3) nr (lit HIGH) case)
						(branch b (rest (rest tested)) e2 (go e2)))))))
		(theorem F lzErrHigh ((R class)) #"linux_amd64_error R -> ~ paLT R u800000000000" (named 'sklErrHigh))
		(theorem F lzNewNat ((M N R M2 class)) #"linux_amd64_mmapRel M N R M2 -> pNat R" (named 'sklNewNat))
		(theorem F lzRunGive ((Q wff) (I T P R H M G U B class) (bound d set) (er #"Q -> linux_amd64_error U") (ev #"Q -> E. d pr B (pr (linux_amd64_exitEvent u2) d) e. T"))
			(str "Q -> skr_run I T P R H M " env2 " " TESTED " B")
			(after-mmap `(Lsyl sklErrNat ,(known 'er)) `(orrd (iand (Lsyl lzErrHigh ,(known 'er)) ,refl)) 0
				(λ (env) (run-let give BV64 (const-op 'anr 2) `(!! lz_exit d ,(num 4) ,(num 2) ,(look (put-word 4 (lit 2) env) 4) ,(known 'ev))))))
		(theorem F lzLow ((U class)) #"pNat U /\ ~ paLT u800000000000 (pAdd U u1) -> paLT U u800000000000" (proof (by lia :cert ((0 1)))))
		(theorem F lzRunMapped ((Q wff) (I T P R H M G U B class) (nu #"Q -> pNat U") (lo #"Q -> ~ paLT u800000000000 (pAdd U u1)")
				(go #"Q -> skr_run I T P R H M (yb_set (yb_set (yb_set (yb_set G u1 (pr (yb_bv u40) u1)) u2 (pr (yb_bv u40) U)) (Tb1 u1) (pr (yb_bv u40) u800000000000)) (Tb1 u1) (pr (yb_bv u1) u1)) lz_oneWrite B"))
			(str "Q -> skr_run I T P R H M " env2 " " TESTED " B")
			(after-mmap (known 'nu) `(orld (iand (Lsyl lzLow (iand ,(known 'nu) ,(known 'lo))) ,refl)) 1 (λ (env) (known 'go))))

		(theorem F lzCount ((R class)) #"linux_amd64_count u1 R \/ linux_amd64_error R -> pNat R" `(eori anl sklErrNat))
		(theorem F lzNoMore ((R class)) #"pNat R /\ paLT R u1 -> ~ paLT mz R" (proof (by lia :cert ((0 1)))))
		(theorem F lzCount1 ((R class)) #"(pNat R /\ ~ paLT u1 R) /\ ~ R = u1 -> R = mz"
			(let ((nat (λ (d) `(Lsyl anl (Lsyl anl ,(up d))))))
				`(casesd (exp anr) (exp
					,(split `(sylc word_compare (La1i ,(bkM-nat 1)) ,(nat 1))
						(split `(bytes_leCases ,(nat 2) anr) `(sylc absurd ,(snd (up 3)) anr)
							`(sylc absurd (Lsyl lzNoMore (iand ,(nat 3) anr)) (Lsyl sklPos (iand ,(nat 3) ,(at 3 1)))))
						`(sylc absurd (Lsyl anr (Lsyl anl ,(up 2))) anr))))))
		(theorem F lzCountNone ((R class)) #"(linux_amd64_count u1 R \/ linux_amd64_error R) /\ ~ R = u1 -> R = mz \/ linux_amd64_error R"
			(split 'anl '(orld (Lsyl lzCount1 (iand anr anlr))) '(orrd anr)))
		(define Q0 #"(lz_ends M s c /\ c = bytes_one (Tb1 u20))")
		(define before "(pr s (pr g g))")
		# what the write gives, for the answer r
		(theorem F lzWroteAt ((I M P R H G class) (w set) (bound e r s c g d t q i set))
			(str Q0 " /\\ (e = linux_amd64_writeEvent u1 (bytes_one (Tb1 u20)) r /\\ (linux_amd64_count u1 r \\/ linux_amd64_error r)) /\\ skv_is G u1 " word "u1) -> "
				"E. d (pr " before " (pr e d) e. lz_callStep M /\\ skr_run I (lz_callStep M) P R H w (yb_set G u4 " word "r)) lz_oneEnds d)")
			(wits `((i ,(pS V V)))
				(put-as 'd P3
					(let* ((of (λ (k . steps) (apply pth (cons (up k) steps)))) (B2 P3) (C2 P3)
							(octet (λ (k) (of k 'anl 'anl 'anr))) (seq (λ (k) `(mpbird (Lsyl xSeqC ,(octet k)) (La1i lzSeq65)))) (ends-at (λ (k) (of k 'anl 'anl 'anl)))
							(e-is (λ (k) `(mEqTrd ,(of k 'anl 'anr 'anl) ,(event-of `(opsSym ,(octet k))))))
							(i-is (λ (k) `(mEqTrd ,(at k 1) (Lsyl xEq1 ,(e-is k)))))
							(count (λ (k) (of k 'anl 'anr 'anr)))
							(none (λ (k) `(Lsyl lzCountNone (iand ,(count k) ,(at k 3)))))
							(finish (λ (after t-set starts case event rule)
								(wits `((t ,t-set))
									(uses '(q) `(Lsyl (!! ,after s c t g i q d2) (iand (iand ,(ends-at 4) (iand ,starts ,case)) ,event))
										`(mpbird (Lsyl lzRunC ,(at 5 2))
											(!! ,rule d2 ,B2 ,C2 ,(of 5 'anr) (Lsyl lzCount ,(count 5)) ,(at 5 3) ,(fst 'anr) (Lsyl (!! lzExitsE d2) ,(snd 'anr)))))))))
						`(iand
							(mpbird (Lsyl skrElL (Lsyl xEq2 (Lsyl xEq2 anr)))
								(Lsyl (!! lzWriteSame s c r g e i)
									(iand (iand ,(ends-at 2) ,(seq 2)) (iand (iand ,(e-is 2) ,(at 2 1))
										(casesd
											(exp (orld (mpbird (Lsyl ioMovedC (iand ,refl anr)) (La1i ioOneMoved))))
											(exp (orrd ,(none 3))))))))
							(casesd
								(exp ,(finish 'lzAfterAll V `(mpbird (Lsyl ioStartsC anr) (Lsyl ioStartsAll (iand (Lsyl x_seqView ,(seq 4)) ,refl))) 'anr
									`(Lsyl (!! lzAllOut c t r g i) (iand (iand ,(seq 4) anr) (iand ,(at 4 3) ,(i-is 4)))) 'lzEndAll))
								(exp ,(finish 'lzAfterNone Z '(Lsyl lzStartsNil anr) `(Lsyl lzNotNil (iand anr ,(seq 4)))
									`(Lsyl (!! lzNoneOut c t r g i) (iand (iand ,(seq 4) anr) (iand (Lsyl lzCountNone (iand ,(count 4) ,(at 4 3))) ,(i-is 4)))) 'lzEndNone))))))))
		(theorem F lzOneRun ((I M P R H K G class) (bound s c g set))
			(str Q0 " -> skr_run I (lz_callStep M) P R H K G lz_oneBlock " before)
			`(skr_sets
				,(run-let start BV64 (const-op 'anr 1)
					(let* ((q (λ (d) `(Lsyl anl ,(up d)))) (nu `(Lsyl lzNewNat ,(at 2 1)))
							(buf `(Lsyl (!! skm_bufNew i1 b1 t1 j1 k1 q1) (iand (iand ,(at 2 1) anr) ,(lit 1)))))
						`(!! skr_letMmap a m v i e d ,(num 2) ,(num 1) ,(set-of-body tested) (iand ,(look (put-word 1 (lit 1) '()) 1) ,(lit 1))
							(casesd
								(exp (!! lzRunGive d anr (Lsyl (!! lzMayGive s g d) (Lsyl anl ,(q 2)))))
								(exp (lzRunMapped ,nu ,(snd buf)
									,(let ((env (put-test 3 1 (put-word 3 (lit HIGH) (mapped nu)))))
										`(!! lzRunWrite r w v i e d ,(look env 1) ,(look env 2) ,nu ,(pth buf 'anl 'anr 'anl)
											(Lsyl (!! lzWroteAt e r s c g d t q i) (iand (iand ,(q 3) anr)
												(Lsyl ,(look `((4 (La1i (xSetP ,BV8 ,(num 65))) #t) . ,env) 1) anl)))))))))))))

		# -- The theorem

		(define store "(yb_set mz mz (yo_object yo_refKind mz mz mz mz))")
		(define store-set `(ax_mp (iani ,Z (iani ,Z ,(pS (num 7) Z Z Z Z))) skvSetSet))
		(define (first k) (str "(yo_state " store " mz mz " k ")"))
		(theorem F lzFirstAt ((P class) (a set) (bound k set)) (str "a ec. yo_start P <-> E. k (pr mz (pr mz k) e. P /\\ a = " (first "k") ")")
			'(!! mBeta s (!! exeqd k (aneq2d (Lsyl Teqeq1 (bi2i mSetEq))))))
		(define block-set (set-of-body start))
		(theorem F lzBlockAt () #"skv_is lz_one mz (pr mz lz_oneBlock)" `(ax_mp (iani ,Z (xSetP ,Z ,block-set)) skv_here))
		(theorem F lzZero ((k set)) #"pr mz (pr mz k) e. lz_one -> k = lz_oneBlock"
			`(!! opsUse w (La1i (xSetP ,Z ,V))
				,(snd `(xInjD ,Z ,V ,Z ,block-set (mEqTrd (opsSym anr)
					(Lsyl skv_only (iand (La1i lzBlockAt) (mpbird (Lsyl skrElL (Lsyl xEq2 anr)) anl))))))))
		(theorem F lzStartIn ((I class) (b set) (bound s set)) #"E. s (s ec. I /\ b = pr s (pr mz mz)) -> b ec. lz_callStart I"
			`(bi2i (!! mBeta x (!! exeqd s (aneq2d (Lsyl Teqeq1 (bi2i mSetEq)))))))
		(define goal-of "lz_writer I M (bytes_one (Tb1 u20))")
		(theorem F lzSafe ((I J M class) (bound s c g set)) (str goal-of " /\\ (s ec. I /\\ g = mz) -> skr_safe J (lz_callStep M) (yo_step lz_one) mz " (first "lz_oneBlock") " (pr s (pr g g))")
			(wits `((c (xOneSet ,(num 65))))
				`(Lmpd (La1i (iani (iani ,store-set ,Z) (iani ,Z ,P3)))
					(Lsyl (!! lzOneRun s c g)
						(iand (Lmpd (iand ,(pth 'anl 'anr 'anl) anr) (Lsyl (!! eal c) (Lsyl (!! eal s) (Lsyl (!! lzWriterEnds s c) ,(fst 'anl))))) anr)))))
		(theorem F lzRefines ((I M class)) (str goal-of " -> refines (yo_traces lz_one) (traces (lz_callStart I) (lz_callStep M))")
			`(!! skr_refines a b
				(exp (!! xPut a (xSetP ,store-set (xSetP ,Z (xSetP ,Z ,block-set)))
					(Lsyl (bi2i (!! lzFirstAt k)) (!! xPut k ,block-set
						(iand (mpbird (Lsyl skrElL (Lsyl xEq2 (Lsyl xEq2 anr))) (La1i (ax_mp lzBlockAt skv_val))) (mEqTrd ,(at 2 1) (Lsyl xEq2 (Lsyl xEq2 (Lsyl xEq2 (opsSym anr))))))))))
				(exp ,(uses '(k) '(Lsyl (bi1i (!! lzFirstAt k)) anr)
					(uses '(s) `(Lsyl (!! lzWriterStart s) ,(fst 'anl))
						(wits `((g ,Z))
							(put-as 'b P3
								`(iand
									(Lsyl (!! lzStartIn s) (Lsyl (!! iex s) (iand ,(at 3 1) (mEqTrd anr (Lsyl xEq2 ,(cong2 (at 3 2) (at 3 2)))))))
									(Lmpd (Lsyl (!! lzSafe s c g) (iand (Lsyl anl (Lsyl anl ,(up 3))) (iand ,(at 3 1) ,(at 3 2))))
										(Lsyl skr_safeEq (iand (opsSym (mEqTrd ,(snd (at 4 1)) (Lsyl xEq2 (Lsyl xEq2 (Lsyl xEq2 (Lsyl lzZero ,(fst (at 4 1)))))))) (opsSym anr))))))))))
				(exp (sylc absurd (La1i skvNoMz) anr))))
		(theorem F pub lz_oneRefines ((I M class)) (str goal-of " -> refines (yo_traces lz_one) (lm_linux (traces I M))")
			'(sylc refines_trans lzRefines (La1i lz_callsRefine)))
))
