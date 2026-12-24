(define-library (model yair link notrap)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(model yair link tac)
		(only (model yair link step) V vars inj iands)
		(only (model yair link run) nil-set set-eq)
		(only (model yair link rel) at-set)
		(prefix (only (model yair link link) F) model/yair/link/link:))
	(export F)
	(begin
		(define F (unit "model/yair/link/notrap"))
		(import-unit F model/yair/link/link:F)
		(define (str . xs) (foldr string-append "" xs))
		(define (sym p) `(opsSym ,p))
		(def F yl_clean ((T F class) (dummy h e set)) wff
			#"A. h A. e (h ec. T /\ io_has h e -> ~ e ec. F)")
		(def F yl_harmless ((C F class) (dummy f e set)) wff
			#"A. f A. e (pr f e e. C -> ~ e ec. F)")
		(def F yl_among ((Q W class) (dummy w c x e set)) class
			#"{w | w ec. Q /\ E. c E. x E. e (w = pr c (pr x e) /\ e ec. W)}")
		(def F yl_free ((K F class) (dummy w u l e set)) class
			#"{w | w ec. K /\ A. u A. l A. e (w = pr u l /\ io_has l e -> ~ e ec. F)}")
		(def F yl_noTrap ((P T P2 N Q R K W F class)) wff
			#"yl_does P T P2 N (yl_among Q W) R (yl_free K F)")
		(def F yl_owns ((K Q R class) (dummy u l e set)) wff
			#"A. u A. l A. e (pr u l e. K /\ yl_eventOf Q R e -> pr (pr e u) l e. K)")

		# The calls in W
		(theorem F ylAmongAt ((Q W class) (w set) (bound c x e set)) #"w ec. yl_among Q W <-> w ec. Q /\ E. c E. x E. e (w = pr c (pr x e) /\ e ec. W)"
			'(!! mBeta y @ aneqd xClel (!! exeqd c @ !! exeqd x @ !! exeqd e @ aneq1d (Lsyl Teqeq1 (bi2i mSetEq)))))
		(theorem F ylAmongI ((Q W X class) (c e set) (hX #"xSet X")) #"pr c (pr X e) e. Q /\ e ec. W -> pr c (pr X e) e. yl_among Q W"
			(named (wits `((w1 ,(pS V 'hX V)))
				`(Lsyl (!! ylMemR w1) (iand anr (Lsyl (bi2i (!! ylAmongAt c1 x1 e1)) (iand (Lsyl ylMem (iand anr ,(fst (up 1))))
					,(put-as 'c1 V (put-as 'x1 'hX (put-as 'e1 V
						`(iand (mEqTrd ,(at 4 1) ,(sym (cong2 (at 4 2) (cong2 (at 4 3) (at 4 4))))) (mpbird (Lsyl xClel ,(set-eq (at 4 4))) ,(snd (up 4))))))))))))))
		(theorem F ylAmongK ((Q W A class) (bound w set) (hA #"xSet A")) #"A e. yl_among Q W -> A e. Q"
			(named (wits '((w hA)) `(Lsyl (!! ylMemR w) (iand anr (Lsyl anl (Lsyl (bi1i (!! ylAmongAt c1 x1 e1)) (Lsyl ylMem (iand anr anl)))))))))
		(theorem F ylAmongW ((Q W X class) (c e set) (hX #"xSet X")) #"pr c (pr X e) e. yl_among Q W -> e ec. W"
			(named (wits `((w1 ,(pS V 'hX V)))
				(uses '(c1 x1 e1) '(Lsyl anr (Lsyl (bi1i (!! ylAmongAt c1 x1 e1)) (Lsyl ylMem (iand anr anl))))
					`(mpbird (Lsyl xClel ,(set-eq (snd (inj 'hX V V V (snd (inj V (list 'xSetP 'hX V) V (vars 2) (tr2 (at 2 1) (fst 'anr)))))))) ,(snd 'anr))))))

		# The pairs without an event of F
		(theorem F ylFreeAt ((K F class) (w set) (bound u l e set)) #"w ec. yl_free K F <-> w ec. K /\ A. u A. l A. e (w = pr u l /\ io_has l e -> ~ e ec. F)"
			'(!! mBeta y @ aneqd xClel (!! aleqd u @ !! aleqd l @ !! aleqd e @ imeq1d (aneq1d (Lsyl Teqeq1 (bi2i mSetEq))))))
		(def F local ylPure ((l set) (F class) (dummy e set)) wff #"A. e (io_has l e -> ~ e ec. F)")
		(theorem F ylPureE ((l e set) (F class)) #"ylPure l F -> io_has l e -> ~ e ec. F"
			(named '(!! get e1 (bi1d (imeqd (Lsyl ioHasC (bi2i mSetEq)) (noteqd (Lsyl xClel Lid)))))))
		(theorem F ylFreeI ((K F U class) (l set) (hU #"xSet U")) #"pr U l e. K /\ ylPure l F -> pr U l e. yl_free K F"
			(named (wits `((w1 (xSetP hU ,V)))
				`(Lsyl (!! ylMemR w1) (iand anr (Lsyl (bi2i (!! ylFreeAt u1 l1 e1)) (iand (Lsyl ylMem (iand anr ,(fst (up 1))))
					(!! iald u1 (!! iald l1 (!! iald e1 (exp
						(Lmpd (mpbird (Lsyl ioHasH ,(snd (inj 'hU V V V (tr2 (at 2 1) (fst 'anr))))) ,(snd 'anr)) (Lsyl ylPureE ,(snd (up 2)))))))))))))))
		(theorem F ylFreeK ((K F U class) (l set) (hU #"xSet U")) #"pr U l e. yl_free K F -> pr U l e. K"
			(named (wits `((w1 (xSetP hU ,V))) `(Lsyl (!! ylMemR w1) (iand anr (Lsyl anl (Lsyl (bi1i (!! ylFreeAt u1 l1 e1)) (Lsyl ylMem (iand anr anl)))))))))
		(theorem F ylFreeE ((K F U class) (l e set) (hU #"xSet U")) #"pr U l e. yl_free K F /\ io_has l e -> ~ e ec. F"
			(named (wits `((w1 (xSetP hU ,V)) (u1 hU) (l1 ,V) (e1 ,V))
				`(mpbid (noteqd (Lsyl xClel ,(set-eq (at 4 4))))
					(Lmpd (iand (mEqTrd ,(at 4 1) ,(sym (cong2 (at 4 2) (at 4 3)))) (mpbird (Lsyl ioHasC ,(at 4 4)) (mpbird (Lsyl ioHasH ,(at 4 3)) ,(snd (up 4)))))
						,(all-of '(u1 l1 e1) `(Lsyl anr (Lsyl (bi1i (!! ylFreeAt u1 l1 e1)) (Lsyl ylMem (iand ,(at 4 1) ,(fst (up 4))))))))))))
		(theorem F ylFreeNil ((K F class)) #"pr mz mz e. K -> pr mz mz e. yl_free K F"
			(named (wits `((l1 ,nil-set)) `(sylc xElL (Lsyl xEq2 anr) (Lsyl (ylFreeI ,nil-set) (iand (sylc xElL (Lsyl xEq2 (opsSym anr)) anl) (!! iald e1 (exp (Lsyl ioHasNil (iand ,(at 2 1) anr))))))))))
		# from l to the history k that has 1 event more
		(theorem F ylFreeS ((K F U W class) (l x k set) (hU #"xSet U") (hW #"xSet W"))
			#"(pr U l e. yl_free K F /\ (x = mz /\ k = l \/ ~ x = mz /\ k = pr x l)) /\ (pr W k e. K /\ (~ x = mz -> ~ x ec. F)) -> pr W k e. yl_free K F"
			(named `(Lsyl (ylFreeI hW) (iand ,(fst 'anr) (!! iald e1 (exp ,(split (snd (fst (up 1)))
				`(Lsyl (ylFreeE hU) (iand ,(fst (fst (up 2))) (mpbid (Lsyl ioHasH ,(snd 'anr)) ,(at 2 1))))
				(split `(Lsyl ioHasCons (iand ,(at 2 1) ,(snd 'anr)))
					`(mpbird (noteqd (Lsyl xClel ,(set-eq 'anr))) (Lmpd ,(fst (at 3 2)) ,(snd (snd (up 3)))))
					`(Lsyl (ylFreeE hU) (iand ,(fst (fst (up 3))) anr))))))))))
		(theorem F ylNoMz ((e set)) #"~ e ec. mz" (named `(ax_mp ,(wits '((z1 xSetS)) `(Lsyl ylInNone (Lsyl (!! ylMemR z1) (iand anr (mpbird (Lsyl xClel ,(set-eq 'anr)) anl))))) inot)))
		(theorem F ylFreeMz ((K class)) #"yl_free K mz = K"
			(named `(ax_mp tru (Lsyl (bi2i (!! df_cleq w)) (!! iald w (La1i (ibii (Lsyl anl (bi1i (!! ylFreeAt u1 l1 e1)))
				(Lsyl (bi2i (!! ylFreeAt u1 l1 e1)) (iand Lid (!! iald u1 (!! iald l1 (!! iald e1 (exp (La1i ylNoMz))))))))))))))

		# Relations that take the events of the interface
		(theorem F ylOwnsE ((K Q R U class) (l e set) (hU #"xSet U")) #"yl_owns K Q R /\ (pr U l e. K /\ yl_eventOf Q R e) -> pr (pr e U) l e. K"
			(named (wits '((u1 hU) (l1 xSetS) (e1 xSetS))
				`(sylc xElL ,(cong2 (cong2 (at 3 3) (at 3 1)) (at 3 2))
					(Lmpd (iand (sylc xElL ,(sym (cong2 (at 3 1) (at 3 2))) ,(fst (snd (up 3)))) (mpbird (Lsyl congr_yl_eventOf ,(iands same same (at 3 3))) ,(snd (snd (up 3)))))
						,(all-of '(u1 l1 e1) (fst (up 3))))))))
		(theorem F pub yl_ownsCause ((Q R C class)) #"yl_owns (yl_cause Q R C) Q R"
			(named '(!! ax_gen u (!! ax_gen l (!! ax_gen e (yl_causeOwn xSetS))))))
		(theorem F pub yl_ownsFree ((K Q R F class)) #"yl_owns K Q R -> yl_owns (yl_free K F) Q R"
			(named `(!! iald u (!! iald l (!! iald e (exp (Lsyl (ylFreeI ,(vars 2)) (iand
				(Lsyl (ylOwnsE xSetS) (iand anl (iand (Lsyl (ylFreeK xSetS) ,(fst 'anr)) ,(snd 'anr))))
				(!! iald e1 (exp (Lsyl (ylFreeE xSetS) (iand ,(fst (snd 'anl)) anr))))))))))))
		(define names '(b1 c1 h1 m1 g1 j1 e1 u1 l1 s1))
		(theorem F pub yl_doesOnly ((P T P2 N Q R K W class)) #"yl_does P T P2 N Q R K -> yl_does P T P2 N (yl_among Q W) R K"
			(named (foldr (λ (x p) `(!! iald ,x ,p))
				(let ((p '(Lsyl anl Lid)) (h (λ (q) `(iand (iand (iand ,(fst (fst (fst q))) (iand (Lsyl (!! ylAmongK w (xSetP ,V (xSetP ,at-set ,V))) ,(fst (snd (fst (fst q))))) ,(snd (snd (fst (fst q)))))) ,(snd (fst q))) ,(snd q)))))
					`(exp (Lmpd ,(h 'anr) ,(all-of names 'anl))))
				names)))

		(def F yl_quiet ((T Z F Y class) (dummy x y s l e r set)) wff
			#"A. x A. y A. s A. l A. e A. r ( ((x = Y /\ io_chain x (yl_off (run_step T) Z) y) /\ (y = pr s l /\ ~ y ec. Z)) /\ pr s (pr e r) e. T -> ~ e ec. F)")
		# After 1 step more a run before the answer is explained, or at the answer
		(theorem F ylFrom ((T K Z V class) (x z set) (bound t set)) #"A. t (iterEdge x t (run_step T) -> yl_until T K Z V t) -> iterEdge x z (run_step T) -> yl_until T K Z V z"
			`(!! get t (bi1d (imeqd edgeR (Lsyl congr_yl_until ,(iands same same same same '(bi2i mSetEq)))))))
		(def F local ylFineAt ((T K Z V class) (z set) (dummy s l set)) wff #"z ec. Z \/ E. s E. l ((z = pr s l /\ ~ run_ub T s) /\ pr V l e. K)")
		(theorem F ylNextFine ((T K Z V class) (x y z set) (bound t set))
			#"A. t (iterEdge x t (run_step T) -> yl_until T K Z V t) /\ ((io_chain x (yl_off (run_step T) Z) y /\ ~ y ec. Z) /\ iterEdge y z (run_step T)) -> ylFineAt T K Z V z"
			(named (split-ex `(Lsyl (!! ylHead t1) ,(fst (fst (snd 'Lid))))
				`(Lsyl (!! ylUntil0 s l) (Lmpd (mpbid (Lsyl edgeL ,(set-eq 'anr)) ,(snd (snd (up 1)))) (Lsyl (!! ylFrom t) ,(fst (up 1)))))
				'(t1)
				`(Lmpd (Lsyl ioRS (iand ,(snd 'anr) (Lsyl (bi2i ylOffAt) (iand ,(snd (snd (up 1))) ,(snd (fst (snd (up 1))))))))
					(Lsyl (!! ylUntilE s l) (Lmpd ,(fst `(Lsyl (bi1i ylOffAt) ,(fst 'anr))) (Lsyl (!! ylFrom t) ,(fst (up 1)))))))))
		(theorem F ylPutMz ((F class) (e set)) #"e = mz /\ e ec. F -> mz e. F"
			(named (wits `((z1 ,nil-set)) `(Lsyl (!! ylMemR z1) (iand anr (mpbird (Lsyl xClel ,(set-eq `(mEqTrd anr (opsSym ,(fst (up 1)))))) ,(snd (up 1))))))))
		(theorem F pub yl_noTrapQuiet ((P T P2 N Q R K W F class) (bound b c h m g j e u l s set))
			(str "(yl_noTrap P T P2 N Q R K W F /\\ ~ mz e. F) /\\ ((((pr b (pr (yb_types g) c) e. N /\\ (yl_fun g /\\ yo_enters P2 b g j)) /\\ ((pr c (pr (yl_at h m g) e) e. Q /\\ e ec. W) /\\ yl_ready P R c (pr h m) g)) /\\ pr u l e. yl_free K F) /\\ s = yo_state h m g j)"
				" -> yl_quiet T (yl_answers P R (yl_free K F) c h m g (pr e u)) F (pr s l)")
			(let*
				((call (λ (d) (snd (up d)))) (run (λ (d) (fst (at d 1))))
					(does `(iand ,(fst (fst (up 5))) (iand (iand (iand ,(fst (fst (fst (call 5)))) (iand (Lsyl (ylAmongI ,at-set) ,(fst (snd (fst (fst (call 5)))))) ,(snd (snd (fst (fst (call 5))))))) ,(snd (fst (call 5)))) ,(snd (call 5)))))
					# the event is in the history L, equal to k by EQ, of a pair with U that IN has in 4 + D
					(no (λ (d u eq in) `(Lsyl (ylFreeE ,u) (iand ,in (mpbird (Lsyl ioHasH ,eq) (Lsyl ioHasHere ,(at (+ 4 d) 3))))))))
				(named (foldr (λ (x p) `(!! iald ,x ,p))
					`(exp (inotda ,(wits `((k ,(vars 2)) (z ,(vars 2)))
						(el
							`(Lsyl (!! ylNextFine t3) (iand
								(!! iald t3 (exp (Lmpd (iand ,(fst (fst (run 5))) anr) ,(snd `(Lsyl (!! ylDoesE b c h m g j e u l s x2 t3) ,does)))))
								(iand (iand ,(snd (fst (run 4))) ,(snd (snd (run 4))))
									(Lsyl ylRunI (iand
										(iand ,(snd (at 4 1)) (orrd (iand (inotda (sylc absurd ,(snd (fst (up 5))) (Lsyl ylPutMz (iand anr ,(at 5 2))))) ,(at 4 3))))
										(iand ,(fst (snd (run 4))) ,(at 4 4)))))))
							(el-or (leaf (el '(Lsyl (bi1i (!! ylAnswersAt f4 k4 i4 n4 a4 t4 l4)) anr) (el-ex '(f4 k4 i4 n4 a4 t4 l4) (leaf
								(no 2 (vars 3) (snd (inj V V V V (tr2 (fst (fst 'anr)) (at 6 4)))) (snd (snd 'anr)))))))
							(el-ex '(s3 l3) (leaf
								(no 1 (vars 2) (snd (inj V V V V (tr2 (fst (fst 'anr)) (at 5 4)))) (snd 'anr)))))))))
					'(x2 y2 s2 l2 e2 r2)))))

		# The theorems
		(theorem F pub yl_cleanRefines ((T S F class)) #"refines T S -> yl_clean S F -> yl_clean T F"
			(named `(exp (!! iald h1 (!! iald e1 (exp (Lmpd (iand (Lmpd ,(fst 'anr) (Lsyl refines_at ,(fst (up 1)))) ,(snd 'anr)) ,(all-of '(h1 e1) (snd (up 1))))))))))
		(theorem F pub yl_cleanRows ((P1 P2 N1 X1 Q1 R1 C1 B1 N X Q R M Y O S F class) (links #"yl_linksRows P1 P2 N1 X1 Q1 R1 C1 B1 N X Q R")
				(part #"yl_part M Y O S (yl_or N1 N) (yl_or X1 X) (yl_or Q1 Q) (yl_or R1 R)") (safe #"yl_safe (yl_start P1 M) (yl_step P1 M Y O S)")
				(none #"yl_harmless (yl_flat C1) F") (clean #"yl_clean (yl_traces P1 M Y O S) F"))
			#"yl_clean (yl_traces (yl_or P1 P2) N X Q R) F"
			(named `(!! ax_gen h1 (!! ax_gen e1 ,(uses '(u1) '(Lsyl (bi1i (!! ylImgAt u1)) (Lsyl (ax_mp (yl_linkRows links part safe) refines_at) anl))
				(el `(Lsyl (!! yl_causeHas f1) (iand (Lsyl yl_rowsFlat ,(snd 'anr)) ,(snd (up 1)))) (el-or
					(leaf `(Lmpd (iand ,(fst (at 2 1)) anr) ,(all-of '(u1 e1) '(La1i clean))))
					(el-ex '(f1) (leaf `(Lmpd ,(snd 'anr) ,(all-of '(f1 e1) '(La1i none))))))))))))
		(theorem F pub yl_cleanLink ((P1 P2 N1 X1 Q1 R1 C1 N X Q R M Y O S F class) (links #"yl_links P1 P2 N1 X1 Q1 R1 C1 N X Q R")
				(part #"yl_part M Y O S (yl_or N1 N) (yl_or X1 X) (yl_or Q1 Q) (yl_or R1 R)") (safe #"yl_safe (yl_start P1 M) (yl_step P1 M Y O S)")
				(none #"yl_harmless C1 F") (clean #"yl_clean (yl_traces P1 M Y O S) F"))
			#"yl_clean (yl_traces (yl_or P1 P2) N X Q R) F"
			(named `(yl_cleanRows (ax_mp links (bi1i (!! yl_linksAre k))) part safe
				(!! ax_gen f1 (!! ax_gen e1 (Lsyl (ax_mp tru ,(all-of '(f1 e1) '(La1i none))) yl_flatAny))) clean)))
))
