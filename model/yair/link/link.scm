(define-library (model yair link link)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(model yair link tac)
		(only (model yair link step) V vars inj iands state-eq)
		(only (model yair link match) out-set)
		(only (model yair link rel) state-set wait-set types-set row-set at-set ans-set ans-end or-in or-cases map-ex n-fits with-body)
		(prefix (only (model yair link rel) F) model/yair/link/rel:)
		(prefix (only (model yair link level) F) model/yair/link/level:))
	(export F)
	(begin
		(define F (unit "model/yair/link/link"))
		(import-unit F model/yair/link/rel:F)
		(import-unit F model/yair/link/level:F)
		(def F yl_ownEvents ((Q1 R1 Q R class) (dummy e set)) wff
			#"A. e (yl_eventOf Q1 R1 e -> ~ yl_low Q R e)")
		(def F yl_keeps ((K Q R class) (dummy u l e set)) wff
			#"pr mz mz e. K /\ A. u A. l A. e (pr u l e. K -> ~ yl_eventOf Q R e -> pr (pr e u) (pr e l) e. K)")
		(def F yl_until ((T K Z V Y class) (dummy x y s l set)) wff
			#"A. x A. y (x = Y -> io_chain x (yl_off (run_step T) Z) y -> y ec. Z \/ E. s E. l ((y = pr s l /\ ~ run_ub T s) /\ pr V l e. K))")
		(def F yl_answers ((P R K C H M G V class) (dummy y f k i n a t l set)) class
			#"{y | E. f E. k E. i E. n E. a E. t E. l ((y = pr t l /\ pr C (pr (yl_at H M G) (pr f (pr k (yl_at i n a)))) e. R) /\ (yl_back P G k i n a t /\ pr (pr f V) l e. K))}")
		(def F yl_does ((P T P2 N Q R K class) (dummy b c h m g j e u l s x y set)) wff
			#"A. b A. c A. h A. m A. g A. j A. e A. u A. l A. s ( (((pr b (pr (yb_types g) c) e. N /\ (yl_fun g /\ yo_enters P2 b g j)) /\ (pr c (pr (yl_at h m g) e) e. Q /\ yl_ready P R c (pr h m) g)) /\ pr u l e. K) /\ s = yo_state h m g j -> ~ run_ub T s /\ A. x A. y (x = pr s l /\ iterEdge x y (run_step T) -> yl_until T K (yl_answers P R K c h m g (pr e u)) (pr e u) y))")
		(def F yl_links ((P1 P2 N1 X1 Q1 R1 N X Q R K class)) wff
			#"yl_names P1 P2 N1 X1 Q1 R1 N X Q R /\ ((yl_ownEvents Q1 R1 Q R /\ yl_keeps K Q1 R1) /\ yl_does (yl_lo P1 P2 N) (yl_loStep P1 P2 N X Q R) P2 N1 Q1 R1 K)")
		# a machine S from I may be in the state A after the history U, by its states and by its states with histories
		(def F local ylVis ((I S class) (t set) (dummy s set)) wff #"E. s (s ec. I /\ io_chain s (yl_next S) t)")
		(def F local ylRun ((I S class) (y set) (dummy a x set)) wff #"E. a E. x ((a ec. I /\ x = pr a mz) /\ io_chain x (run_step S) y)")
		(def F local ylUR ((I S A U class) (dummy t y set)) wff #"E. t E. y ((t = A /\ y = pr A U) /\ (ylVis I S t /\ ylRun I S y))")
		# the call of C in the open program, which is now in the state W
		(def F local ylCall ((N1 X1 H M G W class) (c set) (dummy b set)) wff
			#"yl_fun G /\ E. b (pr b (pr (yb_types G) c) e. N1 /\ (W = mz /\ c ec. X1 \/ W = yo_state H M G (yl_wait (pr b c))))")
		# where the linked program may be: at a state related to one of the open program, or in the block of a call
		(def F local ylJa ((P1 P2 N1 X1 Q1 R1 N X Q R K Y class) (dummy s l t u set)) wff
			#"E. s E. l E. t E. u (Y = pr s l /\ ((ylUR (yl_start P1 (yl_or N1 N)) (yl_upStep P1 N1 X1 Q1 R1 N X Q R) t u /\ pr u l e. K) /\ yl_rel P2 N1 N t s))")
		(def F local ylJb ((P1 P2 N1 X1 Q1 R1 N X Q R K Y class) (dummy h m g c w v set)) wff
			#"E. h E. m E. g E. c E. w E. v ((ylCall N1 X1 h m g w c /\ ylUR (yl_start P1 (yl_or N1 N)) (yl_upStep P1 N1 X1 Q1 R1 N X Q R) w v) /\ yl_until (yl_loStep P1 P2 N X Q R) K (yl_answers (yl_lo P1 P2 N) R1 K c h m g v) v Y)")
		(define F (congr-lemmas F '((yl_until 5 #t) (yl_answers 8 #f) (ylUR 4 #t))))
		(define nil-set '(xSetN pZeroNat))

		# Runs of 1 machine
		(theorem F ylRunE ((S class) (s l x y set) (bound e t k set))
			#"(~ run_ub S s /\ x = pr s l) /\ iterEdge x y (run_step S) -> E. e E. t E. k (y = pr t k /\ (pr s (pr e t) e. S /\ (e = mz /\ k = l \/ ~ e = mz /\ k = pr e l)))"
			(let* ((e (inj V V V V (tr2 (snd (fst (up 3))) `(mEqTrd (opsSym ,(fst (at 3 1))) ,(fst (at 3 2)))))))
				(named (el `(Lsyl (!! xRelE x1 y1 ,V ,V) (Lsyl (bi1i xEdge) anr)) (el-ex '(x1 y1) (el-and (el-ex '(s1 l1 e1 t1 k1) (el-and (el-or
					(leaf (put-as 'e V (put-as 't V (put-as 'k V
						(let* ((es (inj V V V V (list 'Lsyl (tr2 (snd (fst (up 3))) `(mEqTrd (opsSym ,(fst (at 3 1))) ,(fst (at 3 2)))) (up 3)))) (l `(Lsyl Teqeq2 ,(snd es))))
							`(iand (mEqTrd (opsSym ,(snd (at 6 1))) (mEqTrd ,(snd (at 6 2)) (opsSym ,(cong2 (at 6 5) (at 6 6)))))
								(iand (sylc xElL (opsSym ,(cong2 (fst es) (cong2 (at 6 4) (at 6 5)))) ,(fst (at 6 3)))
									(mpbird (oreqd (aneqd (Lsyl Teqeq1 ,(at 6 4)) (Teqeqd ,(at 6 6) ,(snd es)))
											(aneqd (noteqd (Lsyl Teqeq1 ,(at 6 4))) (Teqeqd ,(at 6 6) ,(cong2 (at 6 4) (snd es)))))
										,(snd (at 6 3))))))))))
					(leaf `(sylc absurd ,(fst (fst (up 3))) (mpbird (Lsyl ylUbC ,(fst e)) ,(fst 'anr)))))))))))))
		(theorem F ylRunI ((S class) (s l e t k x y set))
			#"(pr s (pr e t) e. S /\ (e = mz /\ k = l \/ ~ e = mz /\ k = pr e l)) /\ (x = pr s l /\ y = pr t k) -> iterEdge x y (run_step S)"
			`(Lsyl (bi2i xEdge) (sylc xElL (opsSym ,(cong2 (fst 'anr) (snd 'anr))) (Lsyl (xRunI ,V ,V ,V ,V ,V) anl))))
		(define (set-eq p) `(Lsyl (bi1i mSetEq) ,p))
		(theorem F ylVisI ((I S class) (s t set)) #"s ec. I /\ t = s -> ylVis I S t"
			(named (put-as 's1 V `(iand (mpbird (Lsyl xClel ,(set-eq 'anr)) ,(fst 'anl)) (Lsyl ioR0 ,(to (snd 'anl) 'anr))))))
		(theorem F ylVisS ((I S class) (t c set)) #"ylVis I S t /\ iterEdge t c (yl_next S) -> ylVis I S c"
			(named (el 'anl (el-ex '(s1) (leaf (ex '(s1) `(iand ,(fst 'anr) (Lsyl ioRS (iand ,(snd 'anr) ,(snd (up 1)))))))))))
		(theorem F ylSafeE ((I S class) (a s set)) #"yl_safe I S -> a ec. I -> io_chain a (yl_next S) s -> ~ run_ub S s"
			`(Lsyl (!! get s0 (bi1d (imeq2d (imeqd ioRC (noteqd (Lsyl ylUbC (bi2i mSetEq)))))))
				(Lsyl (!! get a0 (bi1d (!! aleqd s0 (imeqd xClel (imeq1d ylChainL))))) (bi1i (!! ylSafeAt a0 s0)))))
		(theorem F ylVisOk ((I S class) (t set)) #"yl_safe I S /\ ylVis I S t -> ~ run_ub S t"
			(named (el 'anr (el-ex '(s1) (leaf `(Lmpd ,(snd 'anr) (sylc ylSafeE ,(fst (up 1)) ,(fst 'anr))))))))
		(theorem F ylRun0 ((I S class) (s y set)) #"s ec. I /\ y = pr s mz -> ylRun I S y"
			(named (put-as 'a1 V (put-as 'x1 (pS V nil-set)
				`(iand (iand (mpbird (Lsyl xClel ,(set-eq (at 2 1))) ,(fst (up 2))) (mEqTrd anr (Lsyl xEq1 (opsSym ,(at 2 1))))) (Lsyl ioR0 ,(to (snd (up 2)) 'anr)))))))
		(theorem F ylRunS ((I S class) (y z set)) #"ylRun I S y /\ iterEdge y z (run_step S) -> ylRun I S z"
			(named (el 'anl (el-ex '(a1 x1) (leaf (ex '(a1 x1) `(iand ,(fst 'anr) (Lsyl ioRS (iand ,(snd 'anr) ,(snd (up 1)))))))))))
		(theorem F ylRunTr ((I S class) (y a u set)) #"ylRun I S y /\ y = pr a u -> u ec. traces I S"
			(named (el 'anl (el-ex '(a1 x1) (el-and (el-ex '(n1) (leaf
				`(Lsyl (bi2i (!! xTracesAt a1 t1 x1 y1 n1))
					,(ex '(a1) (put-as 't1 V (ex '(x1) (put-as 'y1 V (ex '(n1)
										`(iand (iand ,(fst (at 4 1)) (iand ,(snd (at 4 1)) (mEqTrd anr (mEqTrd ,(snd (up 4)) (Lsyl xEq1 (opsSym ,(at 4 3)))))))
											(mpbird (Lsyl foldR ,(set-eq 'anr)) ,(at 4 2))))))))))))))))
		(theorem F ylURI ((I S class) (s set)) #"s ec. I -> ylUR I S s mz"
			(named (put-as 't1 V (put-as 'y1 (pS V nil-set)
				`(iand (iand ,(at 2 1) anr) (iand (Lsyl ylVisI (iand ,(up 2) ,(at 2 1))) (Lsyl ylRun0 (iand ,(up 2) anr))))))))
		(theorem F ylURS ((I S class) (a u e c v set))
			#"(ylUR I S a u /\ pr a (pr e c) e. S) /\ (e = mz /\ v = u \/ ~ e = mz /\ v = pr e u) -> ylUR I S c v"
			(named (el (fst 'anl) (el-ex '(t1 y1) (leaf (put-as 't2 V (put-as 'y2 (vars 2)
				(let ((step (snd (fst (up 3)))) (eqs (fst (at 3 1))) (runs (snd (at 3 1))))
					`(iand (iand ,(at 3 2) anr)
						(iand
							(Lsyl ylVisS (iand ,(fst runs) (Lsyl (bi2i (!! ylNextAt e1))
										,(put-as 'e1 V `(sylc xElL (opsSym ,(cong2 (fst (fst (at 4 1))) (cong2 'anr (at 4 2)))) ,(snd (fst (up 4))))))))
							(Lsyl ylRunS (iand ,(snd runs) (Lsyl ylRunI (iand (iand ,step ,(snd (up 3))) (iand ,(snd eqs) anr)))))))))))))))
		(theorem F ylURok ((I S class) (a u set)) #"yl_safe I S /\ ylUR I S a u -> ~ run_ub S a"
			(named (el 'anr (el-ex '(t1 y1) (leaf
				`(mpbid (noteqd (Lsyl ylUbC ,(fst (fst 'anr)))) (Lsyl ylVisOk (iand ,(fst (up 1)) ,(fst (snd 'anr))))))))))
		(theorem F ylURtr ((I S class) (a u set)) #"ylUR I S a u -> u ec. traces I S"
			(named (el 'Lid (el-ex '(t1 y1) (leaf `(Lsyl ylRunTr (iand ,(snd (snd 'anr)) ,(snd (fst 'anr)))))))))

		(theorem F ylUntilAt ((T K Z V Y class) (bound x y s l set))
			#"yl_until T K Z V Y <-> A. x A. y (x = Y -> io_chain x (yl_off (run_step T) Z) y -> y ec. Z \/ E. s E. l ((y = pr s l /\ ~ run_ub T s) /\ pr V l e. K))"
			'(ibii Lid Lid))
		(theorem F ylUntilE ((T K Z V class) (x y set) (bound s l set))
			#"yl_until T K Z V x -> io_chain x (yl_off (run_step T) Z) y -> y ec. Z \/ E. s E. l ((y = pr s l /\ ~ run_ub T s) /\ pr V l e. K)"
			`(Lmpd (La1i mEqId)
				(Lsyl (!! get y0 (bi1d (imeq2d (imeqd ioRC (oreqd xClel (!! exeqd s @ !! exeqd l @ aneq1d @ aneq1d @ Lsyl Teqeq1 (bi2i mSetEq)))))))
					(Lsyl (!! get x0 (bi1d (!! aleqd y0 (imeqd (Lsyl Teqeq1 (bi2i mSetEq)) (imeq1d ylChainL))))) (bi1i (!! ylUntilAt x0 y0 s l))))))
		(theorem F ylUntil0 ((T K Z V class) (x set) (bound s l set))
			#"yl_until T K Z V x -> x ec. Z \/ E. s E. l ((x = pr s l /\ ~ run_ub T s) /\ pr V l e. K)"
			'(Lmpd (Lsyl ioR0 (La1i mEqId)) (!! ylUntilE s l)))
		(theorem F ylUntilS ((T K Z V class) (x z set)) #"(yl_until T K Z V x /\ ~ x ec. Z) /\ iterEdge x z (run_step T) -> yl_until T K Z V z"
			`(Lsyl (bi2i (!! ylUntilAt x1 y1 s l)) @ !! iald x1 @ !! iald y1 @ exp @ exp
				(Lmpd (Lsyl ylCons (iand (Lsyl (bi2i ylOffAt) (iand ,(snd (up 2)) ,(snd (fst (up 2))))) (mpbid (Lsyl ylChainL ,(set-eq (at 2 1))) anr)))
					(Lsyl (!! ylUntilE s l) ,(fst (fst (up 2)))))))

		# The conditions of `yl_links`, at the names of their quantifiers
		(theorem F ylKeepE ((K Q R class) (bound u l e set))
			#"yl_keeps K Q R -> pr u l e. K -> ~ yl_eventOf Q R e -> pr (pr e u) (pr e l) e. K" (named (all-of '(u l e) (snd 'Lid))))
		(theorem F ylEventsE ((Q1 R1 Q R class) (bound e set)) #"yl_ownEvents Q1 R1 Q R -> yl_eventOf Q1 R1 e -> ~ yl_low Q R e" (named (all-of '(e) 'Lid)))
		(theorem F ylDoesE ((P T P2 N Q R K class) (bound b c h m g j e u l s x y set))
			#"yl_does P T P2 N Q R K /\ ((((pr b (pr (yb_types g) c) e. N /\ (yl_fun g /\ yo_enters P2 b g j)) /\ (pr c (pr (yl_at h m g) e) e. Q /\ yl_ready P R c (pr h m) g)) /\ pr u l e. K) /\ s = yo_state h m g j) -> ~ run_ub T s /\ (x = pr s l /\ iterEdge x y (run_step T) -> yl_until T K (yl_answers P R K c h m g (pr e u)) (pr e u) y)"
			(let ((all `(imp ,(all-of '(b c h m g j e u l s) 'Lid))))
				(named `(iand ,(fst all) ,(all-of '(x y) (snd all))))))
		(theorem F ylEvQ ((Q R X class) (c e set) (hx #"xSet X")) #"pr c (pr X e) e. Q -> yl_eventOf Q R e"
			(named (put-as 'c1 V (put-as 'x1 'hx `(orld (sylc xElL (opsSym ,(cong2 (at 2 1) `(Lsyl xEq1 ,(at 2 2)))) ,(up 2)))))))
		(theorem F ylEvR ((Q R X Y class) (c e set) (hx #"xSet X") (hy #"xSet Y")) #"pr c (pr X (pr e Y)) e. R -> yl_eventOf Q R e"
			(named (put-as 'c1 V (put-as 'x1 'hx `(orrd ,(put-as 'v1 'hy
							`(sylc xElL (opsSym ,(cong2 (at 3 1) (cong2 (at 3 2) `(Lsyl xEq2 ,(at 3 3))))) ,(up 3))))))))

		# The call of a name of `N1`
		(theorem F ylFitsHC ((P1 P2 N1 N S class) (b c set) (hs #"xSet S")) #"yl_fits P1 P2 N1 N /\ pr b (pr S c) e. N1 -> yl_has P2 b"
			(wits '((s hs)) `(sylc ylFitsH ,(fst 'anl) (sylc xElL (Lsyl xEq2 (Lsyl xEq1 (opsSym anr))) ,(snd 'anl)))))
		(theorem F ylRowN1 ((P1 P2 N1 N S class) (b c set) (hs #"xSet S"))
			#"(yl_fits P1 P2 N1 N /\ yl_has P2 b) /\ pr b (pr S c) e. yl_or N1 N -> pr b (pr S c) e. N1"
			(split (or-cases (pS V 'hs V) 'anr) 'anr
				`(Lmpd (Lsyl (yoHasI ,(pS 'hs V)) anr) (sylc ylFits2N ,(fst (fst 'anl)) ,(snd (fst 'anl))))))
		(theorem F ylCallE ((P1 P2 N1 X1 Q1 R1 N X Q R class) (h m g b d t set) (bound e w c set))
			#"((yl_names P1 P2 N1 X1 Q1 R1 N X Q R /\ yl_fun g) /\ pr b (pr (yb_types g) d) e. N1) /\ (t = yo_state h m g (yl_out b) /\ ~ run_ub (yl_upStep P1 N1 X1 Q1 R1 N X Q R) t) -> E. e E. w E. c (pr t (pr e w) e. (yl_upStep P1 N1 X1 Q1 R1 N X Q R) /\ ((pr b (pr (yb_types g) c) e. N1 /\ pr c (pr (yl_at h m g) e) e. Q1) /\ (w = mz /\ c ec. X1 \/ w = yo_state h m g (yl_wait (pr b c)))))"
			(named (wits `((k ,out-set))
				(note (with-body (fst (snd 'anl)) '(opsSym anr))
					`(Lmpd (Lsyl (!! ylDef e w) (iand ,(snd (snd (up 2))) anr)) (!! eximd e (!! eximd w (exp
						,(el `(Lsyl ylStepOut (iand ,(at 3 1) anr)) (el-ex '(b1 c1) (el-and (leaf
							(let* ((names (fst (fst (fst (up 5))))) (b (snd (inj (num 13) V (num 13) V (tr2 (at 5 1) (fst (at 5 4)))))) (fits (n-fits names)))
								(note `(Lsyl (ylRowN1 ,types-set)
										(iand (iand ,fits (Lsyl (ylFitsHC ,types-set) (iand ,fits ,(snd (fst (up 5)))))) (sylc xElL (Lsyl xEq1 (opsSym ,b)) ,(snd (at 5 4)))))
									(note `(Lsyl ylNotLo (iand ,(list 'Lsyl names 'anl) (Lsyl (ylRowI ,types-set) anr)))
										(put-as 'c V
											`(iand (sylc xElL (Lsyl xEq1 (opsSym ,(at 8 2))) ,(at 8 3))
												(iand
													(iand (sylc xElL (Lsyl xEq2 (Lsyl xEq2 (opsSym anr))) ,(at 8 6))
														(sylc xElL (Lsyl xEq1 (opsSym anr)) (Lsyl (ylOrNot2 ,(pS at-set V)) (iand ,(snd (fst (at 8 7))) ,(fst (at 8 5))))))
													,(split (snd (at 8 5))
														`(orld (iand ,(snd 'anr) (mpbird (Lsyl xClel ,(set-eq (at 9 8)))
																	,(split `(Lsyl (bi1i ylOrC) ,(fst 'anr)) 'anr `(sylc absurd ,(fst (fst (at 10 7))) anr)))))
														`(orrd ,(with-body (snd 'anr) `(Lsyl xEq2 ,(cong2 `(opsSym ,(list 'Lsyl b (up 4))) `(opsSym ,(at 9 8)))))))))))))))))))))))))
		(theorem F ylWaitReady ((P1 P2 N1 X1 Q1 R1 N X Q R class) (h m g k b c w set))
			#"(yl_names P1 P2 N1 X1 Q1 R1 N X Q R /\ ~ run_ub (yl_upStep P1 N1 X1 Q1 R1 N X Q R) w) /\ (w = yo_state h m g k /\ k = yl_wait (pr b c)) -> yl_ready (yl_up P1 N1 N) (yl_or R1 R) c (pr h m) g"
			(named (uses '(d q) `(Lsyl (!! ylDef d q) (iand ,(snd 'anl) ,(fst 'anr)))
				`(Lsyl ylReadyOf (iand ,(snd (snd 'anl)) (Lsyl (ylStepWait ,(vars 2)) (iand ,(snd (snd 'anl)) anr)))))))
		(define (own1 names) (fst (snd (snd names))))
		(theorem F ylCallReady ((P1 P2 N1 X1 Q1 R1 N X Q R class) (h m g b c w set))
			#"(yl_names P1 P2 N1 X1 Q1 R1 N X Q R /\ ~ run_ub (yl_upStep P1 N1 X1 Q1 R1 N X Q R) w) /\ (w = mz /\ c ec. X1 \/ w = yo_state h m g (yl_wait (pr b c))) -> yl_ready (yl_lo P1 P2 N) R1 c (pr h m) g"
			(split 'anr
				`(Lsyl (bi2i (!! ylReadyAt f k i n a o)) @ !! iald f @ !! iald k @ !! iald i @ !! iald n @ !! iald a @ exp
					(Lmpd (Lsyl (yoHasI ,ans-end) anr) (sylc ylOwnR ,(own1 (fst (fst (up 2)))) ,(snd (at 2 1)))))
				(wits `((k ,wait-set))
					`(Lsyl ylReady1 (iand ,(n-fits (fst (fst (up 2)))) (Lsyl ylWaitReady (iand ,(fst (up 2)) (iand ,(with-body (at 2 1) '(opsSym anr)) anr))))))))

		# The parts of `yl_links` and `yl_safe` from a proof P of both
		(define (l-names p) (fst (fst p)))
		(define (l-events p) (fst (fst (snd (fst p)))))
		(define (l-keeps p) (snd (fst (snd (fst p)))))
		(define (l-does p) (snd (snd (fst p))))
		(define (l-safe p) (snd p))
		(theorem F ylNotLow ((Q R class) (e set)) #"~ yl_low Q R e -> ~ e = mz" '(con3 (Lsyl orl orl)))
		(theorem F ylEnterJ ((P1 P2 N1 X1 Q1 R1 N X Q R K class) (t set) (bound s u l x y set))
			#"((yl_links P1 P2 N1 X1 Q1 R1 N X Q R K /\ yl_safe (yl_start P1 (yl_or N1 N)) (yl_upStep P1 N1 X1 Q1 R1 N X Q R)) /\ (ylUR (yl_start P1 (yl_or N1 N)) (yl_upStep P1 N1 X1 Q1 R1 N X Q R) t u /\ pr u l e. K)) /\ yl_enter P2 N1 t s -> ~ run_ub (yl_loStep P1 P2 N X Q R) s /\ (x = pr s l /\ iterEdge x y (run_step (yl_loStep P1 P2 N X Q R)) -> ylJb P1 P2 N1 X1 Q1 R1 N X Q R K y)"
			(let* ((lk (λ (d) (fst (fst (up d))))) (ur (λ (d) (fst (snd (fst (up d)))))) (uk (λ (d) (snd (snd (fst (up d)))))))
				(named (el 'anr (el-ex '(h m g b d j) (leaf
					(let ((fun (λ (n) (fst (snd (at n 1))))) (row (λ (n) (fst (snd (snd (at n 1)))))) (enters (λ (n) (snd (snd (snd (at n 1)))))))
						(uses '(e w c)
							`(Lsyl (!! ylCallE e w c)
								(iand (iand (iand ,(l-names (lk 1)) ,(fun 1)) ,(row 1)) (iand ,(fst (fst 'anr)) (Lsyl ylURok (iand ,(l-safe (lk 1)) ,(ur 1))))))
							(note `(Lmpd (Lsyl (ylEvQ ,at-set) ,(snd (fst (snd 'anr)))) (Lsyl (!! ylEventsE e) ,(l-events (lk 2))))
								(wits `((v ,(vars 2)))
									(note `(Lsyl ylURS (iand (iand ,(ur 4) ,(fst (at 4 2))) (orrd (iand (Lsyl ylNotLow ,(at 4 3)) anr))))
										(let ((call (λ (n) (snd (at n 2)))))
											(note
												`(Lsyl (!! ylDoesE b c h m g j e u l s x y)
													(iand ,(l-does (lk 5))
														(iand
															(iand
																(iand (iand ,(fst (fst (call 5))) (iand ,(fun 5) ,(enters 5)))
																	(iand ,(snd (fst (call 5)))
																		(Lsyl ylCallReady (iand (iand ,(l-names (lk 5)) (Lsyl ylURok (iand ,(l-safe (lk 5)) anr))) ,(snd (call 5))))))
																,(uk 5))
															,(snd (fst (at 5 1))))))
												`(iand ,(fst 'anr)
													(exp ,(ex '(h m g c w v)
															`(iand
																(iand (iand ,(fun 7) ,(ex '(b) `(iand ,(fst (fst (call 7))) ,(snd (call 7))))) ,(at 7 5))
																(mpbird (Lsyl congr_yl_until ,(iands same same `(Lsyl congr_yl_answers ,(iands same same same same same same same (at 7 4))) (at 7 4) same))
																	(Lmpd anr ,(snd (at 7 6)))))))))))))))))))))
		(theorem F ylAnswersAt ((P R K C H M G U class) (y set) (bound f k i n a t l set))
			#"y ec. yl_answers P R K C H M G U <-> E. f E. k E. i E. n E. a E. t E. l ((y = pr t l /\ pr C (pr (yl_at H M G) (pr f (pr k (yl_at i n a)))) e. R) /\ (yl_back P G k i n a t /\ pr (pr f U) l e. K))"
			'(!! mBeta z @ !! exeqd f @ !! exeqd k @ !! exeqd i @ !! exeqd n @ !! exeqd a @ !! exeqd t @ !! exeqd l @ aneq1d @ aneq1d @ Lsyl Teqeq1 (bi2i mSetEq)))
		(theorem F ylAnsJ ((P1 P2 N1 X1 Q1 R1 N X Q R K class) (y w v set) (bound h m g c set))
			#"((yl_links P1 P2 N1 X1 Q1 R1 N X Q R K /\ yl_safe (yl_start P1 (yl_or N1 N)) (yl_upStep P1 N1 X1 Q1 R1 N X Q R)) /\ (ylCall N1 X1 h m g w c /\ ylUR (yl_start P1 (yl_or N1 N)) (yl_upStep P1 N1 X1 Q1 R1 N X Q R) w v)) /\ y ec. yl_answers (yl_lo P1 P2 N) R1 K c h m g v -> ylJa P1 P2 N1 X1 Q1 R1 N X Q R K y"
			(let* ((lk (λ (d) (fst (fst (up d))))) (ur (λ (d) (snd (snd (fst (up d)))))))
				(named (el '(Lsyl (bi1i (!! ylAnswersAt f j i n a r l)) anr) (el-ex '(f j i n a r l) (leaf
					(el (fst (snd (fst (up 1)))) (el-and (el-ex '(b) (leaf
						(let ((ans (λ (n) (snd (fst (at n 1))))))
							(split (snd 'anr)
								`(Lmpd (Lsyl (yoHasI ,ans-end) ,(ans 4)) (sylc ylOwnR ,(own1 (l-names (lk 4))) ,(snd 'anr)))
								(wits `((k ,wait-set))
									(let ((state (with-body (at 5 4) '(opsSym anr))))
										(uses '(o)
											`(Lsyl (!! ylAnsUp h m g b c j i n a o)
												(iand
													(iand (iand ,(l-names (lk 5)) ,(at 5 2))
														(iand (iand anr ,(or-in 'orld row-set (fst (at 5 3))))
															(Lsyl ylWaitReady (iand (iand ,(l-names (lk 5)) (Lsyl ylURok (iand ,(l-safe (lk 5)) ,(ur 5)))) (iand ,state anr)))))
													(iand ,(or-in 'orld ans-set (ans 5)) ,(fst (snd (at 5 1))))))
											(wits `((u ,(vars 2)))
												(ex '(r l o u)
													`(iand ,(fst (fst (at 7 1)))
														(iand
															(iand
																(Lsyl ylURS
																	(iand (iand ,(ur 7) (sylc xElL (Lsyl xEq1 (opsSym ,(list 'Lsyl state (up 2)))) ,(fst (at 7 6))))
																		(orrd (iand (Lsyl ylNotLow (Lmpd (Lsyl (ylEvR ,at-set ,(pS V at-set)) ,(ans 7)) (Lsyl (!! ylEventsE f) ,(l-events (lk 7))))) anr))))
																(sylc xElL (Lsyl xEq1 (opsSym anr)) ,(snd (snd (at 7 1)))))
															,(snd (at 7 6)))))))))))))))))))))

		(define (iand2 a b) `(iand ,a ,b))
		(theorem F ylJaS ((P1 P2 N1 X1 Q1 R1 N X Q R K class) (bound y z set)) #"((yl_links P1 P2 N1 X1 Q1 R1 N X Q R K /\ yl_safe (yl_start P1 (yl_or N1 N)) (yl_upStep P1 N1 X1 Q1 R1 N X Q R)) /\ ylJa P1 P2 N1 X1 Q1 R1 N X Q R K y) /\ iterEdge y z (run_step (yl_loStep P1 P2 N X Q R)) -> ylJa P1 P2 N1 X1 Q1 R1 N X Q R K z \/ ylJb P1 P2 N1 X1 Q1 R1 N X Q R K z"
			(let*
				((lk (λ (d) (fst (fst (up d))))) (edge (λ (d) (snd (up d))))
					(ur (λ (d) (fst (fst (snd (at d 1)))))) (uk (λ (d) (snd (fst (snd (at d 1)))))) (rel (λ (d) (snd (snd (at d 1)))))
					(enter (λ (d) `(orrd (Lmpd (iand ,(fst (at d 1)) ,(edge d))
									,(snd `(Lsyl (!! ylEnterJ s u l y z) (iand (iand ,(lk d) ,(fst (snd (at d 1)))) anr))))))))
				(named (el (snd 'anl) (el-ex '(s l t u) (leaf
					(note `(Lsyl ylURok (iand ,(l-safe (lk 1)) ,(ur 1)))
						(el `(Lsyl yl_relGo (iand (iand ,(l-names (lk 2)) ,(rel 2)) anr)) (el-or
							(leaf (enter 3))
							(leaf (uses '(e r k) `(Lsyl (!! ylRunE e r k) (iand (iand anr ,(fst (at 3 1))) ,(edge 3)))
								(el `(Lsyl (!! yl_relTo o) (iand (iand (iand ,(l-names (lk 4)) ,(rel 4)) ,(at 4 2)) ,(fst (snd 'anr)))) (el-or
									(leaf (enter 5))
									(el-and (el-ex '(o) (leaf
										(let*
											((above (λ (d) (iand2 (ur d) (fst (at d 6))))) (above-rel (λ (d) (snd (at d 6)))))
											`(orld ,(split (snd (snd (at 6 4)))
													(ex '(r k o u)
														`(iand ,(fst (at 7 4))
															(iand (iand (Lsyl ylURS (iand ,(above 7) (orld (iand ,(fst 'anr) ,same)))) (sylc xElL (Lsyl xEq2 (opsSym ,(snd 'anr))) ,(uk 7)))
																,(above-rel 7))))
													(wits `((v ,(vars 2)))
														(ex '(r k o v)
															`(iand ,(fst (at 8 4))
																(iand
																	(iand (Lsyl ylURS (iand ,(above 8) (orrd (iand ,(fst (at 8 7)) anr))))
																		(sylc xElL (opsSym ,(cong2 'anr (snd (at 8 7))))
																			(Lmpd (inotda (sylc absurd (Lmpd anr (Lsyl (!! ylEventsE e) ,(l-events (lk 9)))) ,(at 9 5)))
																				(sylc (!! ylKeepE u l e) ,(l-keeps (lk 8)) ,(uk 8)))))
																	,(above-rel 8))))))))))))))))))))))))
		# a state of the invariant is defined, and a history of the open program explains it
		(theorem F ylJaOk ((P1 P2 N1 X1 Q1 R1 N X Q R K class) (y set) (bound s l v set)) #"(yl_links P1 P2 N1 X1 Q1 R1 N X Q R K /\ yl_safe (yl_start P1 (yl_or N1 N)) (yl_upStep P1 N1 X1 Q1 R1 N X Q R)) /\ ylJa P1 P2 N1 X1 Q1 R1 N X Q R K y -> E. s E. l (y = pr s l /\ (~ run_ub (yl_loStep P1 P2 N X Q R) s /\ E. v (v ec. traces (yl_start P1 (yl_or N1 N)) (yl_upStep P1 N1 X1 Q1 R1 N X Q R) /\ pr v l e. K)))"
			(named `(Lmpd anr (!! eximd s (!! eximd l
							,(case-ex '(t u)
								(let ((lk (λ (d) (fst (up d)))) (ur (fst (fst (snd (at 1 1))))) (ks (fst (snd (at 1 1)))))
									`(iand ,(fst 'anr)
										(iand
											,(split `(Lsyl yl_relGo (iand (iand ,(l-names (lk 1)) ,(snd (snd 'anr))) (Lsyl ylURok (iand ,(l-safe (lk 1)) ,ur))))
												(fst `(Lsyl (!! ylEnterJ s u l x0 y0) (iand (iand ,(lk 2) ,(list 'Lsyl ks 'anl)) anr)))
												'anr)
											,(put-as 'v V `(iand (mpbird (Lsyl xClel ,(set-eq 'anr)) (Lsyl ylURtr ,(list 'Lsyl ur 'anl))) (sylc xElL (Lsyl xEq1 (opsSym anr)) ,(snd (list 'Lsyl ks 'anl))))))))))))))
		(theorem F ylJbOk ((P1 P2 N1 X1 Q1 R1 N X Q R K class) (y set) (bound s l v set)) #"(yl_links P1 P2 N1 X1 Q1 R1 N X Q R K /\ yl_safe (yl_start P1 (yl_or N1 N)) (yl_upStep P1 N1 X1 Q1 R1 N X Q R)) /\ ylJb P1 P2 N1 X1 Q1 R1 N X Q R K y -> E. s E. l (y = pr s l /\ (~ run_ub (yl_loStep P1 P2 N X Q R) s /\ E. v (v ec. traces (yl_start P1 (yl_or N1 N)) (yl_upStep P1 N1 X1 Q1 R1 N X Q R) /\ pr v l e. K)))"
			(named (el 'anr (el-ex '(h m g c w v0) (leaf
				(el `(Lsyl (!! ylUntil0 s l) ,(snd 'anr)) (el-or
					(leaf `(Lsyl (!! ylJaOk s l v) (iand ,(fst (up 2)) (Lsyl (!! ylAnsJ h m g c) (iand (iand ,(fst (up 2)) ,(fst (at 2 1))) anr)))))
					`(Lcom12 (!! eximd s (!! eximd l (exp
						(iand ,(fst (fst 'anr))
							(iand ,(snd (fst 'anr))
								,(put-as 'v V `(iand (mpbird (Lsyl xClel ,(set-eq 'anr)) (Lsyl ylURtr ,(snd (fst (at 3 1))))) (sylc xElL (Lsyl xEq1 (opsSym anr)) ,(snd (at 3 2))))))))))))))))))
		(theorem F ylJbS ((P1 P2 N1 X1 Q1 R1 N X Q R K class) (bound y z set)) #"((yl_links P1 P2 N1 X1 Q1 R1 N X Q R K /\ yl_safe (yl_start P1 (yl_or N1 N)) (yl_upStep P1 N1 X1 Q1 R1 N X Q R)) /\ ylJb P1 P2 N1 X1 Q1 R1 N X Q R K y) /\ iterEdge y z (run_step (yl_loStep P1 P2 N X Q R)) -> ylJa P1 P2 N1 X1 Q1 R1 N X Q R K z \/ ylJb P1 P2 N1 X1 Q1 R1 N X Q R K z"
			(named (el (snd 'anl) (el-ex '(h m g c w v) (leaf
				(split '(La1i em)
					`(Lsyl (!! ylJaS y z) (iand (iand ,(fst (fst (up 2))) (Lsyl (!! ylAnsJ h m g c) (iand (iand ,(fst (fst (up 2))) ,(fst (at 2 1))) anr))) ,(snd (up 2))))
					`(orrd ,(ex '(h m g c w v) `(iand ,(fst (at 2 1)) (Lsyl ylUntilS (iand (iand ,(snd (at 2 1)) anr) ,(snd (up 2)))))))))))))

		(def F local ylJ ((P1 P2 N1 X1 Q1 R1 N X Q R K class) (dummy y set)) class #"{y | ylJa P1 P2 N1 X1 Q1 R1 N X Q R K y \/ ylJb P1 P2 N1 X1 Q1 R1 N X Q R K y}")
		(theorem F ylJaC ((P1 P2 N1 X1 Q1 R1 N X Q R K Y W class)) #"Y = W -> (ylJa P1 P2 N1 X1 Q1 R1 N X Q R K Y <-> ylJa P1 P2 N1 X1 Q1 R1 N X Q R K W)" (proof (by congr)))
		(theorem F ylJbC ((P1 P2 N1 X1 Q1 R1 N X Q R K Y W class)) #"Y = W -> (ylJb P1 P2 N1 X1 Q1 R1 N X Q R K Y <-> ylJb P1 P2 N1 X1 Q1 R1 N X Q R K W)" (proof (by congr)))
		(theorem F ylJAt ((P1 P2 N1 X1 Q1 R1 N X Q R K class) (y set)) #"y ec. ylJ P1 P2 N1 X1 Q1 R1 N X Q R K <-> ylJa P1 P2 N1 X1 Q1 R1 N X Q R K y \/ ylJb P1 P2 N1 X1 Q1 R1 N X Q R K y"
			'(!! mBeta z (oreqd (Lsyl ylJaC (bi2i mSetEq)) (Lsyl ylJbC (bi2i mSetEq)))))
		(theorem F ylJS ((P1 P2 N1 X1 Q1 R1 N X Q R K class) (bound v w set)) #"((yl_links P1 P2 N1 X1 Q1 R1 N X Q R K /\ yl_safe (yl_start P1 (yl_or N1 N)) (yl_upStep P1 N1 X1 Q1 R1 N X Q R)) /\ v ec. ylJ P1 P2 N1 X1 Q1 R1 N X Q R K) /\ iterEdge v w (run_step (yl_loStep P1 P2 N X Q R)) -> w ec. ylJ P1 P2 N1 X1 Q1 R1 N X Q R K"
			`(Lsyl (bi2i ylJAt)
				,(split '(Lsyl (bi1i ylJAt) (Lsyl anr anl))
					`(Lsyl (!! ylJaS v w) (iand (iand ,(fst (fst (up 1))) anr) ,(snd (up 1))))
					`(Lsyl (!! ylJbS v w) (iand (iand ,(fst (fst (up 1))) anr) ,(snd (up 1)))))))
		(theorem F ylJOk ((P1 P2 N1 X1 Q1 R1 N X Q R K class) (y set) (bound s l v set)) #"(yl_links P1 P2 N1 X1 Q1 R1 N X Q R K /\ yl_safe (yl_start P1 (yl_or N1 N)) (yl_upStep P1 N1 X1 Q1 R1 N X Q R)) /\ y ec. ylJ P1 P2 N1 X1 Q1 R1 N X Q R K -> E. s E. l (y = pr s l /\ (~ run_ub (yl_loStep P1 P2 N X Q R) s /\ E. v (v ec. traces (yl_start P1 (yl_or N1 N)) (yl_upStep P1 N1 X1 Q1 R1 N X Q R) /\ pr v l e. K)))"
			(split '(Lsyl (bi1i ylJAt) anr) `(Lsyl (!! ylJaOk s l v) (iand ,(fst (up 1)) anr)) `(Lsyl (!! ylJbOk s l v) (iand ,(fst (up 1)) anr))))

		# The start: block 0 is one of `P1`
		(theorem F ylInNone ((A class) (Q wff)) #"A e. mz -> Q" '(Lsyl xNone (iand (La1i mEqId) Lid)))
		(theorem F ylTypesNone () #"yb_types mz = mz"
			(named '(ax_mp tru (Lsyl (bi2i (!! df_cleq x)) @ !! iald x @ ibid
				(exp @ Lsyl (!! eex a @ !! eex b @ Lsyl (!! eex c ylInNone) anr) (Lsyl (bi1i relationBit) anr))
				(exp @ sylc absurd (La1i mNoBits) anr)))))
		(theorem F ylFunNone () #"yl_fun mz" (named '(!! ax_gen i (!! ax_gen x (!! ax_gen y ylInNone)))))
		(theorem F ylStoreSet () #"xSet (yb_set mz mz (yo_object yo_refKind mz mz mz mz))"
			`(yl_setSet ,nil-set ,(pS nil-set (num 1) nil-set nil-set nil-set nil-set)))
		(theorem F ylStartAt ((P class) (s set) (bound k set)) #"s ec. yo_start P <-> E. k (pr mz (pr mz k) e. P /\ s = yo_state (yb_set mz mz (yo_object yo_refKind mz mz mz mz)) mz mz k)"
			(named '(!! mBeta x (!! exeqd k (aneq2d (Lsyl Teqeq1 (bi2i mSetEq)))))))
		(define none-types `(yoTypesSetC ,nil-set))
		# a start of the program A is one of B, if the names of B match
		(theorem F ylStartTo ((A B M class) (s set) (bound t p q set))
			#"(yl_match A B M /\ yl_has B mz) /\ s ec. yo_start A -> E. t E. p E. q (t ec. yo_start B /\ ((t = yo_state (yb_set mz mz (yo_object yo_refKind mz mz mz mz)) mz mz p /\ s = yo_state (yb_set mz mz (yo_object yo_refKind mz mz mz mz)) mz mz q) /\ pr p (pr (yb_types mz) q) e. M))"
			(named (wits `((b ,nil-set)) (el '(Lsyl (bi1i (!! ylStartAt w1)) anlr) (el-ex '(w1) (leaf
				(uses '(v1)
					`(Lsyl (!! yoMatchE v1 ,none-types)
						(iand ,(fst (fst (fst (up 1))))
							(iand (mpbird (Lsyl congr_yl_has (iand ,same ,(snd (up 1)))) ,(snd (fst (fst (up 1)))))
								(sylc xElL (opsSym ,(cong2 (snd (up 1)) (cong2 '(La1i ylTypesNone) same))) ,(fst 'anr)))))
					(put-as 't (pS 'ylStoreSet nil-set nil-set V)
						(put-as 'p V (put-as 'q V
							`(iand
								(Lsyl (bi2i (!! ylStartAt k1)) ,(put-as 'k1 V `(iand (sylc xElL ,(cong2 (at 7 1) (cong2 '(La1i ylTypesNone) '(opsSym anr))) ,(fst (at 7 3)))
										(mEqTrd ,(at 7 4) ,(state-eq same same same '(opsSym anr))))))
								(iand
									(iand (mEqTrd ,(at 6 4) ,(state-eq same same same `(opsSym ,(at 6 5)))) (mEqTrd ,(snd (at 6 2)) ,(state-eq same same same '(opsSym anr))))
									(sylc xElL (opsSym ,(cong2 (at 6 5) (cong2 same 'anr))) ,(snd (at 6 3)))))))))))))))
		(theorem F ylHasMz ((P1 P2 N1 N class)) #"yl_fits P1 P2 N1 N -> yl_has (yl_up P1 N1 N) mz"
			(named (uses '(x) `(Lsyl (!! ylHasE x) ,(snd (snd 'Lid))) `(Lsyl (yoHasI ,V) (Lsyl (ylOpenL ,(pS nil-set V)) anr)))))
		(theorem F ylStartRel ((P1 P2 N1 X1 Q1 R1 N X Q R class) (s set) (bound t set))
			#"yl_names P1 P2 N1 X1 Q1 R1 N X Q R /\ s ec. yl_start (yl_or P1 P2) N -> E. t (t ec. yl_start P1 (yl_or N1 N) /\ yl_rel P2 N1 N t s)"
			(named (uses '(t1 p1 w1)
				`(Lsyl (!! ylStartTo t1 p1 w1)
					(iand (iand (Lsyl yl_matchLo (iand ,(n-fits 'anl) ,(snd (fst 'anl)))) (Lsyl ylHasMz ,(n-fits 'anl))) anr))
				(put-as 't V
					`(iand (mpbird (Lsyl xClel ,(set-eq 'anr)) ,(fst (at 2 1)))
						,(wits `((h ylStoreSet) (m ,nil-set))
							(let ((state (λ (p) `(mEqTrd ,p (opsSym ,(state-eq (at 4 3) (at 4 4) (at 4 4) same))))))
								`(Lsyl ylRelI
									(iand (iand ,(state `(mEqTrd ,(at 4 2) ,(fst (fst (snd (at 4 1)))))) ,(state (snd (fst (snd (at 4 1))))))
										(iand (mpbird (Lsyl congr_yl_fun ,(at 4 4)) (La1i ylFunNone))
											(Lsyl (yl_twinE (yoTypesSetC ,V))
												(sylc xElL (Lsyl xEq2 (Lsyl xEq1 (opsSym (Lsyl ylc_yb_types ,(at 4 4)))))
													,(snd (snd (at 4 1)))))))))))))))
		(theorem F ylStartBack ((P1 P2 N1 X1 Q1 R1 N X Q R class) (s set) (bound t set))
			#"yl_names P1 P2 N1 X1 Q1 R1 N X Q R /\ s ec. yl_start P1 (yl_or N1 N) -> E. t t ec. yl_start (yl_or P1 P2) N"
			(named (uses '(t1 p1 w1)
				`(Lsyl (!! ylStartTo t1 p1 w1)
					(iand (iand (Lsyl (!! yl_matchUp x1) ,(n-fits 'anl))
						,(wits `((b ,nil-set))
							`(mpbid (Lsyl congr_yl_has (iand ,same anr)) (sylc yl_hasUp ,(n-fits (fst 'anl)) (mpbird (Lsyl congr_yl_has (iand ,same anr)) (Lsyl ylHasMz ,(n-fits (fst 'anl))))))))
						anr))
				(put-as 't V `(mpbird (Lsyl xClel ,(set-eq 'anr)) ,(fst (at 2 1)))))))

		# The theorems
		(theorem F ylStartJ ((P1 P2 N1 X1 Q1 R1 N X Q R K class) (y set) (bound s set)) #"((yl_links P1 P2 N1 X1 Q1 R1 N X Q R K /\ yl_safe (yl_start P1 (yl_or N1 N)) (yl_upStep P1 N1 X1 Q1 R1 N X Q R)) /\ s ec. yl_start (yl_or P1 P2) N) /\ y = pr s mz -> y ec. ylJ P1 P2 N1 X1 Q1 R1 N X Q R K"
			(named (uses '(t) `(Lsyl (!! ylStartRel t) (iand ,(l-names (fst 'anl)) ,(snd 'anl)))
				(wits `((u ,nil-set))
					`(Lsyl (bi2i ylJAt) (orld ,(ex '(s) (put-as 'l1 nil-set (ex '(t u)
								(let ((lk (fst (fst (up 3)))))
									`(iand (mEqTrd ,(snd (up 3)) (Lsyl xEq2 (opsSym anr)))
										(iand
											(iand (mpbird (Lsyl congr_ylUR ,(iands same same same (at 3 2))) (Lsyl ylURI ,(fst (at 3 1))))
												(sylc xElL (opsSym ,(cong2 (at 3 2) 'anr)) ,(fst (l-keeps lk))))
											,(snd (at 3 1))))))))))))))

		(theorem F ylAllJ ((P1 P2 N1 X1 Q1 R1 N X Q R K class) (x y set) (bound s set)) #"((yl_links P1 P2 N1 X1 Q1 R1 N X Q R K /\ yl_safe (yl_start P1 (yl_or N1 N)) (yl_upStep P1 N1 X1 Q1 R1 N X Q R)) /\ s ec. yl_start (yl_or P1 P2) N) /\ (x = pr s mz /\ io_chain x (run_step (yl_loStep P1 P2 N X Q R)) y) -> y ec. ylJ P1 P2 N1 X1 Q1 R1 N X Q R K"
			`(Lsyl (!! ioInd v w ylJS) (iand (iand ,(fst 'anl) (Lsyl (!! ylStartJ s) (iand anl ,(fst 'anr)))) ,(snd 'anr))))

		(theorem F ylLinkNil ((P1 P2 N1 X1 Q1 R1 N X Q R K class) (h u set)) #"((yl_links P1 P2 N1 X1 Q1 R1 N X Q R K /\ yl_safe (yl_start P1 (yl_or N1 N)) (yl_upStep P1 N1 X1 Q1 R1 N X Q R)) /\ h = mz) /\ u ec. traces (yl_start P1 (yl_or N1 N)) (yl_upStep P1 N1 X1 Q1 R1 N X Q R) -> h ec. traces (yl_start (yl_or P1 P2) N) (yl_loStep P1 P2 N X Q R)"
			(named (el '(Lsyl (bi1i (!! xTracesAt s1 t1 x1 y1 n1)) anr) (el-ex '(s1 t1 x1 y1 n1) (leaf
				(uses '(t2) `(Lsyl (!! ylStartBack t2) (iand ,(l-names (fst (fst (up 1)))) ,(fst (fst 'anr))))
					`(Lsyl xTrace0 (iand anr ,(snd (fst (up 2)))))))))))
		(theorem F ylLinkAll ((P1 P2 N1 X1 Q1 R1 N X Q R K class) (h set)) #"(yl_links P1 P2 N1 X1 Q1 R1 N X Q R K /\ yl_safe (yl_start P1 (yl_or N1 N)) (yl_upStep P1 N1 X1 Q1 R1 N X Q R)) /\ h ec. traces (yl_start (yl_or P1 P2) N) (yl_loStep P1 P2 N X Q R) -> h ec. yl_img K (traces (yl_start P1 (yl_or N1 N)) (yl_upStep P1 N1 X1 Q1 R1 N X Q R))"
			(named (el '(Lsyl (bi1i (!! xTracesAt s1 t1 x1 y1 n1)) anr) (el-ex '(s1 t1 x1 y1 n1) (leaf
				(el
					`(Lsyl (!! ylJOk s l v)
						(iand ,(fst (up 1))
							(Lsyl (!! ylAllJ s1) (iand (iand ,(fst (up 1)) ,(fst (fst 'anr))) (iand ,(fst (snd (fst 'anr))) ,(ex '(n1) (snd 'anr)))))))
					(el-ex '(s l) (el-and (el-and (el-ex '(v) (leaf
						`(Lsyl (bi2i (!! ylImgAt v)) ,(ex '(v)
							`(iand ,(fst 'anr)
								(sylc xElL (Lsyl xEq2 ,(snd (inj V V V V (tr2 (at 4 2) (snd (snd (fst (at 4 1)))))))) ,(snd 'anr))))))))))))))))
		(define given '(La1i (iani links safe)))
		(theorem F pub yl_link ((P1 P2 N1 X1 Q1 R1 N X Q R K class) (links #"yl_links P1 P2 N1 X1 Q1 R1 N X Q R K") (safe #"yl_safe (yl_start P1 (yl_or N1 N)) (yl_upStep P1 N1 X1 Q1 R1 N X Q R)"))
			#"refines (yl_traces (yl_or P1 P2) N X Q R) (yl_img K (yl_traces P1 (yl_or N1 N) (yl_or X1 X) (yl_or Q1 Q) (yl_or R1 R)))"
			(named `(iani
				,(wits `((h ,nil-set))
					(el `(Lsyl (bi1i (!! ylImgAt u)) (Lsyl ylMem (iand anr anl))) (el-ex '(u) (leaf
						`(Lsyl (!! ylMemR h) (iand ,(at 2 1) (Lsyl ylLinkNil (iand (iand ,given ,(at 2 1)) ,(fst 'anr)))))))))
				(!! ax_gen h (Lsyl ylLinkAll (iand ,given Lid))))))

		(def F local ylJs ((P1 P2 N1 X1 Q1 R1 N X Q R K class) (dummy s l y set)) class #"{s | E. l E. y (y = pr s l /\ y ec. ylJ P1 P2 N1 X1 Q1 R1 N X Q R K)}")
		(theorem F ylJsAt ((P1 P2 N1 X1 Q1 R1 N X Q R K class) (s set) (bound l y set)) #"s ec. ylJs P1 P2 N1 X1 Q1 R1 N X Q R K <-> E. l E. y (y = pr s l /\ y ec. ylJ P1 P2 N1 X1 Q1 R1 N X Q R K)"
			(named '(!! mBeta s1 (!! exeqd l (!! exeqd y (aneq1d (Lsyl Teqeq2 (Lsyl xEq1 (bi2i mSetEq)))))))))
		(theorem F ylJsS ((P1 P2 N1 X1 Q1 R1 N X Q R K class) (bound v w set)) #"((yl_links P1 P2 N1 X1 Q1 R1 N X Q R K /\ yl_safe (yl_start P1 (yl_or N1 N)) (yl_upStep P1 N1 X1 Q1 R1 N X Q R)) /\ v ec. ylJs P1 P2 N1 X1 Q1 R1 N X Q R K) /\ iterEdge v w (yl_next (yl_loStep P1 P2 N X Q R)) -> w ec. ylJs P1 P2 N1 X1 Q1 R1 N X Q R K"
			(named (el '(Lsyl (bi1i (!! ylJsAt l y)) anlr) (el-ex '(l y) (leaf
				(uses '(e) `(Lsyl (bi1i (!! ylNextAt e)) ,(snd (up 1)))
					(let
						((go (λ (history side)
									`(Lsyl (bi2i (!! ylJsAt l2 y2)) ,(put-as 'l2 history (put-as 'y2 (vars 2)
												`(iand anr (Lsyl (!! ylJS y y2)
														(iand (iand ,(fst (fst (up 5))) ,(snd (at 5 1)))
															(Lsyl ylRunI (iand (iand ,(at 5 2) (,side (iand ,(at 5 3) ,(at 5 4)))) (iand ,(fst (at 5 1)) anr))))))))))))
						(split '(La1i em) (go V 'orld) (go (vars 2) 'orrd)))))))))
		(theorem F pub yl_linkSafe ((P1 P2 N1 X1 Q1 R1 N X Q R K class) (links #"yl_links P1 P2 N1 X1 Q1 R1 N X Q R K") (safe #"yl_safe (yl_start P1 (yl_or N1 N)) (yl_upStep P1 N1 X1 Q1 R1 N X Q R)"))
			#"yl_safe (yl_start (yl_or P1 P2) N) (yl_loStep P1 P2 N X Q R)"
			(named `(!! ax_gen a (!! ax_gen s (exp
				,(uses '(l y)
					`(Lsyl (bi1i (!! ylJsAt l y)) (Lsyl (!! ioInd v w ylJsS) (iand (iand ,given
									(Lsyl (bi2i (!! ylJsAt l1 y1)) ,(put-as 'l1 nil-set (put-as 'y1 (pS V nil-set)
											`(iand ,(to 'anr `(Lsyl xEq2 ,(at 2 1))) (Lsyl (!! ylStartJ a) (iand (iand ,given ,(fst (up 2))) anr)))))))
								anr)))
					(uses '(s1 l2) `(Lsyl (!! ylJOk s1 l2 v1) (iand ,given ,(snd 'anr)))
						`(mpbird (noteqd (Lsyl ylUbC ,(fst (inj V V V V (tr2 (fst (at 2 1)) (fst 'anr)))))) ,(fst (snd 'anr))))))))))
))
