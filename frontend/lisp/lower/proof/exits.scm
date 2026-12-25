# The ends of a program: exits with 0, 1 and 2
(define-library (frontend lisp lower proof exits)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(frontend sx baseline proof tac)
		(except (frontend sx baseline proof exec) F)
		(only (frontend lisp lower proof blocks) block-of)
		(prefix (only (frontend lisp lower proof blocks) F) frontend/lisp/lower/proof/blocks:)
		(prefix (only (frontend lisp lower proof writes) F) frontend/lisp/lower/proof/writes:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/exits"))
		(import-unit F frontend/lisp/lower/proof/writes:F)
		(import-unit F frontend/lisp/lower/proof/blocks:F)
		(define V 'xSetS)
		(define P3 (pS V V V))

		(def F lz_exits ((T B W class) (dummy d set)) wff #"E. d pr B (pr (linux_amd64_exitEvent W) d) e. T")
		(theorem F lzExitsD ((T B W class) (bound d set)) #"lz_exits T B W -> E. d pr B (pr (linux_amd64_exitEvent W) d) e. T" 'Lid)

		# -- The blocks

		# block N, which has the exit with the constant X
		(define (exit-block n x)
			(let ((k (cadr (block-of n))))
				`(skr_sets ,(run-let k BV64 (const-op 'anr x)
					`(!! lz_exit d ,(num (cadr k)) ,(num x) ,(look (put-word (cadr k) `(La1i ,(bkM-nat x)) '()) (cadr k)) (Lsyl (!! lzExitsD d) anl))))))
		(define (exits-with n x)
			(str "lz_exits T B " x " -> skr_run I T P R H M G lzb_" n " B"))
		(theorem F lzGiveUp ((I T P R H M G B class) (bound d set)) (exits-with 1 "u2") (exit-block 1 2))
		(theorem F lzFinishD ((I T P R H M G B class) (bound d set)) (exits-with 5 "mz") (exit-block 5 0))
		(theorem F lzToldD ((I T P R H M G B class) (bound d set)) (exits-with 54 "u1") (exit-block 54 1))
		(theorem F pub lz_noMemory ((I T P R H M G B class)) #"lz_hasRuntime P /\ lz_exits T B u2 -> skr_run I T P R H M G (yb_jump u1 (sxd_from1 mz)) B"
			`(skr_jump ,(num 1) ,(set-of-args '()) ,(set-of-args '()) ,(set-of-body (cadr (block-of 1))) (La1i (ax_mp skv_okNil skv_okFrom)) (La1i skxNoArgs)
				(La1i skxNoTypes) (Lsyl lzHas_1 anl) (Lsyl (!! lzGiveUp d) anr)))
		(theorem F pub lz_finish ((I T P R H M G B class)) (exits-with 5 "mz") '(!! lzFinishD d))
		(theorem F pub lz_toldEnd ((I T P R H M G B class)) (exits-with 54 "u1") '(!! lzToldD d))

		# -- The exits that the calls K of a platform have

		(theorem F lzExitsWithD ((K M E W class) (bound s g h f t e i d set) (hE #"xSet E") (hW #"xSet W") (ne #"~ E = mz"))
			#"pr s (pr E mz) e. M /\ pr E (pr g (pr (linux_amd64_exitEvent W) h)) e. K -> lz_exits (lz_callStep K M) (pr s (pr g h)) W"
			(wits `((f hE) (t ,(num 0)) (e (xSetP ,(num 60) hW)) (i ,(pS V V)))
				(put-as 'd P3
					`(mpbird (Lsyl skrElL (Lsyl xEq2 (Lsyl xEq2 anr)))
						(mpbid (Lsyl skrElL (Lsyl xEq2 (Lsyl xEq1 ,(at 5 3))))
							(Lsyl (!! lz_callLast s f t g h e i)
								(iand
									(iand (mpbird (Lsyl skrElL (Lsyl xEq2 ,(cong2 (at 5 1) (at 5 2)))) ,(fst (up 5)))
										(mpbird (noteqd (Lsyl Teqeq1 ,(at 5 1))) (La1i ne)))
									(iand (iand (mpbird (noteqd (Lsyl Teqeq1 ,(at 5 3))) (La1i (xPairNe ,(num 60)))) ,(at 5 4))
										(mpbird (Lsyl skrElL ,(cong2 (at 5 1) `(Lsyl xEq2 (mEqTrd ,(at 5 4) (Lsyl xEq1 ,(at 5 3)))))) ,(snd (up 5)))))))))))
		(define with-stmt #"(pr s (pr E mz) e. M /\ pr E (pr g (pr (linux_amd64_exitEvent W) h)) e. K -> lz_exits (lz_callStep K M) (pr s (pr g h)) W)")
		(theorem F lzExitsWithC ((K M E W class) (s g h x y z set))
			(str #"(x = s /\ y = g) /\ z = h -> ((pr x (pr E mz) e. M /\ pr E (pr y (pr (linux_amd64_exitEvent W) z)) e. K -> lz_exits (lz_callStep K M) (pr x (pr y z)) W) <-> " with-stmt ")")
			(proof (by congr)))
		(theorem F lzExitsWithT ((K M E W class) (s g h set) (bound x y z set) (hE #"xSet E") (hW #"xSet W") (ne #"~ E = mz"))
			(str "T. -> " with-stmt)
			(wits `((x ,V) (y ,V) (z ,V))
				`(mpbid (Lsyl lzExitsWithC (iand (iand ,(at 3 1) ,(at 3 2)) ,(at 3 3))) (La1i (!! lzExitsWithD x y z f t e i d hE hW ne)))))
		(theorem F pub lz_exitsWith ((K M E W class) (s g h set) (hE #"xSet E") (hW #"xSet W") (ne #"~ E = mz"))
			#"pr s (pr E mz) e. M /\ pr E (pr g (pr (linux_amd64_exitEvent W) h)) e. K -> lz_exits (lz_callStep K M) (pr s (pr g h)) W"
			'(ax_mp tru (!! lzExitsWithT x y z hE hW ne)))

		(define ok-row "pr lm_ok (pr g (pr (linux_amd64_exitEvent mz) g)) e. K")
		(define stop-row #"(bytes_seq t n /\ lk_writes u2 t t g h -> pr lm_gaveUp (pr g (pr (linux_amd64_exitEvent u2) h)) e. K)")
		(def F lz_hasEnds ((K class) (dummy g t n h set)) wff (str "A. g " ok-row " /\\ A. t A. n A. g A. h " stop-row))
		(theorem F lzEndsOkB ((K class) (bound g set)) (str "lz_hasEnds K -> " ok-row) (with-dummies (t n h) `(Lsyl (!! eal g) anl)))
		(theorem F lzEndsOkC ((K class) (g i set)) (str "i = g -> (pr lm_ok (pr i (pr (linux_amd64_exitEvent mz) i)) e. K <-> " ok-row ")") (proof (by congr)))
		(theorem F lzEndsOkAt ((K class) (g set) (bound i set)) (str "lz_hasEnds K -> " ok-row) (wits `((i ,V)) '(mpbid (Lsyl lzEndsOkC anr) (Lsyl (!! lzEndsOkB i) anl))))
		(theorem F lzEndsOk ((K class) (g set)) (str "lz_hasEnds K -> " ok-row) '(!! lzEndsOkAt i))
		(theorem F lzEndsStop ((K class) (bound t n g h set)) (str "lz_hasEnds K -> " stop-row) (all-of '(t n g h) 'anr))
		(theorem F pub lz_exitsOk ((K M class) (s g set)) #"lz_hasEnds K /\ pr s (pr lm_ok mz) e. M -> lz_exits (lz_callStep K M) (pr s (pr g g)) mz"
			`(Lsyl (lz_exitsWith ,(pS (num 0) (num 0)) ,(num 0) (xPairNe ,(num 0))) (iand anr (Lsyl lzEndsOk anl))))
		(define quits #"bytes_seq t n /\ lk_writes u2 t t g h")
		(theorem F pub lz_exitsQuit ((K M class) (s set) (bound t n g h set))
			(str "(lz_hasEnds K /\\ lz_mayStop M s) /\\ (" quits ") -> lz_exits (lz_callStep K M) (pr s (pr g h)) u2")
			`(Lsyl (lz_exitsWith ,(pS (num 4) (num 0)) ,(num 2) (xPairNe ,(num 4))) (iand ,(snd 'anl) (Lmpd anr (Lsyl (!! lzEndsStop t n) ,(fst 'anl))))))
		(theorem F lzQuitNil ((t n g h set)) (str "(t = mz /\\ n = mz) /\\ h = g -> " quits)
			`(iand (mpbird (Lsyl lzSeqC anl) (La1i bytes_emptySeq)) (Lsyl lzWritesNil (iand ,(fst 'anl) anr))))
		(theorem F lzExitsStop ((K M class) (s set) (bound g h t n set)) #"(lz_hasEnds K /\ lz_mayStop M s) /\ h = g -> lz_exits (lz_callStep K M) (pr s (pr g h)) u2"
			(wits `((t ,(num 0)) (n ,(num 0))) `(Lsyl (!! lz_exitsQuit t n g h) (iand ,(fst (up 2)) (Lsyl lzQuitNil (iand (iand ,(at 2 1) ,(at 2 2)) ,(snd (up 2))))))))
		(theorem F lzExitsStopC ((K M class) (s g h set)) #"h = g -> (lz_exits (lz_callStep K M) (pr s (pr g h)) u2 <-> lz_exits (lz_callStep K M) (pr s (pr g g)) u2)" (proof (by congr)))
		(theorem F lzExitsStopAt ((K M class) (s set) (bound g h t n set)) #"lz_hasEnds K /\ lz_mayStop M s -> lz_exits (lz_callStep K M) (pr s (pr g g)) u2"
			(wits `((h ,V)) '(mpbid (Lsyl lzExitsStopC anr) (!! lzExitsStop g h t n))))
		(theorem F pub lz_exitsStop ((K M class) (s set) (bound g set)) #"lz_hasEnds K /\ lz_mayStop M s -> lz_exits (lz_callStep K M) (pr s (pr g g)) u2"
			(named '(!! lzExitsStopAt g q1 q2 q3)))
		(theorem F pub lz_stopGoes ((U I K P Y C L H M G W class) (s set))
			#"lz_hasEnds K /\ lz_mayStop W s -> lz_goes U I (lz_callStep K W) P Y C L H M G lzb_1 s"
			'(!! iald g (Lsyl (!! lzGiveUp d) (!! lz_exitsStop g))))
		))
