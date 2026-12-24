(define-library (model yair link under)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(model yair link tac)
		(only (model yair link step) V vars inj iands state-eq clash)
		(only (model yair link match) out-set)
		(only (model yair link rel) state-set wait-set types-set row-set at-set ans-set ans-end or-in or-cases map-ex with-body)
		(only (model yair link run) nil-set set-eq)
		(prefix (only (model yair link notrap) F) model/yair/link/notrap:))
	(export F)
	(begin
		(define F (unit "model/yair/link/under"))
		(import-unit F model/yair/link/notrap:F)
		(define (str . xs) (foldr string-append "" xs))
		(define (sym p) `(opsSym ,p))
		(def F yl_via ((C1 Q R C class) (dummy w f e g set)) class
			#"{w | E. f E. e (w = pr f e /\ (pr f e e. C1 /\ ~ yl_eventOf Q R e \/ E. g ((pr f g e. C1 /\ yl_eventOf Q R g) /\ pr g e e. C)))}")
		# T is at s with the history L, not in Z, and its next steps stay explained until it is
		(def F local ylGoing ((T K Z V class) (s set) (L class) (dummy x z set)) wff
			#"(~ run_ub T s /\ pr V L e. K) /\ A. x A. z (x = pr s L -> iterEdge x z (run_step T) -> yl_until T K Z V z)")
		# the history of the call of e, and maybe of its answer
		(def F local ylOne ((Q1 R1 class) (e w set) (dummy f set)) wff
			#"w = pr e mz \/ E. f (w = pr f (pr e mz) /\ yl_eventOf Q1 R1 f)")
		# the event x of the linked program is one of the open program's history r, or none of F that a call in r causes
		(def F local ylBy ((Q R C O S F class) (r x set) (dummy d set)) wff
			#"(io_has r x /\ yl_low O S x) \/ E. d ((io_has r d /\ yl_eventOf Q R d) /\ (pr d x e. C /\ ~ x ec. F))")
		# a call that B may answer with an event of F is one of E
		(def F local ylCalls ((Q W E class) (dummy c x e set)) wff #"A. c A. x A. e (pr c (pr x e) e. Q -> e ec. W \/ e ec. E)")
		(theorem F ylCallIn ((Q W E X class) (c e set) (hX #"xSet X")) #"ylCalls Q W E -> pr c (pr X e) e. Q -> e ec. W \/ e ec. E"
			(named `(exp ,(wits '((x1 hX) (c1 xSetS) (e1 xSetS))
				(let ((ec `(Lsyl xClel ,(set-eq (at 3 3)))))
					`(mpbid (oreqd ,ec ,ec) (Lmpd (sylc xElL ,(sym (cong2 (at 3 2) (cong2 (at 3 1) (at 3 3)))) ,(snd (up 3))) ,(all-of '(c1 x1 e1) (fst (up 3))))))))))
		(def F local ylUnder ((A B Q1 R1 N X Q R C M Y O S W F E class)) wff
			#"(yl_names A B N X Q R M Y O S /\ (yl_ownEvents Q1 R1 (yl_or Q O) (yl_or R S) /\ yl_ownEvents Q R O S)) /\ (yl_noTrap (yl_lo A B M) (yl_loStep A B M Y O S) B N Q R (yl_cause Q R C) W F /\ ylCalls Q W E)")
		(theorem F ylGoingC ((T K Z V L W U J class) (s set)) #"Z = W /\ (V = U /\ L = J) -> (ylGoing T K Z V s L <-> ylGoing T K W U s J)" (proof (by congr)))
		# the history K is L with the event X, or L after a silent step
		(define (hist x l k) (str "(" x " = mz /\\ " k " = " l " \\/ ~ " x " = mz /\\ " k " = pr " x " " l ")"))
		(define HIST (hist "x" "l" "k"))

		(theorem F ylGoingOf ((T K Z V class) (x s l set)) #"yl_until T K Z V x /\ x = pr s l -> x ec. Z \/ ylGoing T K Z V s l"
			(named (split '(La1i em) '(orld anr)
				(el '(Lsyl (!! ylUntil0 s1 l1) anll) (el-or (leaf `(sylc absurd ,(at 2 1) anr))
					(el-ex '(s1 l1) (leaf
						(let ((e (inj V V V V (tr2 (fst (fst 'anr)) (snd (fst (up 1)))))))
							`(orrd (iand
								(iand (mpbid (noteqd (Lsyl ylUbC ,(fst e))) ,(snd (fst 'anr))) (sylc xElL (Lsyl xEq2 ,(snd e)) ,(snd 'anr)))
								(!! iald x1 @ !! iald z1 @ exp @ exp @ Lsyl ylUntilS @ iand (iand ,(fst (fst (up 3))) ,(snd (up 3)))
									(mpbid (Lsyl edgeL ,(set-eq (to (at 4 3) (snd (up 4))))) anr))))))))))))
		(theorem F ylGoingE ((T K Z V L class) (s x y set) (bound z set)) #"ylGoing T K Z V s L /\ x = pr s L -> iterEdge x y (run_step T) -> yl_until T K Z V y"
			(named `(exp ,(wits `((x1 ,V))
				`(Lmpd (mpbird (Lsyl edgeL ,(set-eq (at 1 1))) ,(snd (up 1)))
					(Lmpd (mEqTrd ,(at 1 1) ,(snd (fst (up 1))))
						(Lsyl (!! get z (bi1d (imeq2d (imeqd edgeR (Lsyl congr_yl_until ,(iands same same same same '(bi2i mSetEq)))))))
							(Lsyl (!! eal x1) ,(snd (fst (fst (up 1))))))))))))
		(theorem F ylGoingS ((T K Z V class) (s l x t k y set))
			(str "(ylGoing T K Z V s l /\\ pr s (pr x t) e. T) /\\ (" HIST " /\\ y = pr t k) -> y ec. Z \\/ ylGoing T K Z V t k")
			(wits `((v ,(vars 2)))
				`(Lsyl ylGoingOf (iand
					(Lmpd (Lsyl ylRunI (iand (iand ,(snd (fst (up 1))) ,(fst (snd (up 1)))) (iand anr ,(snd (snd (up 1))))))
						(Lsyl (!! ylGoingE z) (iand ,(fst (fst (up 1))) anr)))
					,(snd (snd (up 1)))))))
		(theorem F ylHistE ((x l set) (bound k set)) (str "T. -> E. k " HIST)
			(split '(La1i em) (put-as 'k V `(orld (iand ,(at 2 1) anr))) (put-as 'k (vars 2) `(orrd (iand ,(at 2 1) anr)))))
		(theorem F ylHistHas ((x l k set)) (str HIST " /\\ ~ x = mz -> io_has k x")
			(split 'anl `(sylc absurd ,(snd (up 1)) ,(fst 'anr)) `(Lsyl ioHasHere ,(snd 'anr))))

		# Causes
		(theorem F ylEvL ((Q R O S class) (e set)) #"yl_eventOf Q R e -> yl_eventOf (yl_or Q O) (yl_or R S) e"
			(named (el-ex '(c1 x1) (el-or (ex '(c1 x1) `(orld ,(or-in 'orld (vars 3) 'Lid)))
				(el-ex '(v1) (ex '(c1 x1) `(orrd ,(ex '(v1) (or-in 'orld (vars 4) 'Lid)))))))))
		(theorem F ylEvRt ((Q R O S class) (e set)) #"yl_eventOf O S e -> yl_eventOf (yl_or Q O) (yl_or R S) e"
			(named (el-ex '(c1 x1) (el-or (ex '(c1 x1) `(orld ,(or-in 'orrd (vars 3) 'Lid)))
				(el-ex '(v1) (ex '(c1 x1) `(orrd ,(ex '(v1) (or-in 'orrd (vars 4) 'Lid)))))))))
		(theorem F ylInOne ((w e x set)) #"io_has w x /\ w = pr e mz -> x = e"
			(wits `((n ,nil-set)) (split `(Lsyl ioHasCons (iand ,(fst 'anl) (mEqTrd ,(snd 'anl) (Lsyl xEq2 (opsSym anr))))) 'anr
				`(Lsyl ioHasNil (iand ,(at 2 1) anr)))))
		(theorem F ylInTwo ((w f e x set)) #"io_has w x /\ w = pr f (pr e mz) -> x = f \/ x = e"
			(wits `((v ,(pS V nil-set))) (split `(Lsyl ioHasCons (iand ,(fst 'anl) (mEqTrd ,(snd 'anl) (Lsyl xEq2 (opsSym anr))))) '(orld anr)
				`(orrd (Lsyl ylInOne (iand anr ,(at 2 1)))))))
		(theorem F ylEvIs ((Q R class) (x e set)) #"x = e /\ yl_eventOf Q R e -> yl_eventOf Q R x"
			`(mpbird (Lsyl congr_yl_eventOf ,(iands same same 'anl)) anr))
		(theorem F ylOneHas ((Q1 R1 class) (e w x set)) #"(ylOne Q1 R1 e w /\ yl_eventOf Q1 R1 e) /\ io_has w x -> yl_eventOf Q1 R1 x"
			(named (el (fst 'anl) (el-or
				(leaf `(Lsyl ylEvIs (iand (Lsyl ylInOne (iand ,(snd (up 1)) anr)) ,(snd (fst (up 1))))))
				(el-ex '(f1) (leaf (split `(Lsyl ylInTwo (iand ,(snd (up 1)) ,(fst 'anr)))
					`(Lsyl ylEvIs (iand anr ,(snd (at 2 1)))) `(Lsyl ylEvIs (iand anr ,(snd (fst (up 2))))))))))))
		(define (event-eq p) `(Lsyl congr_yl_eventOf ,(iands same same p)))
		(theorem F ylViaC ((C1 Q R C class) (f x a b set) (bound g set)) #"a = f /\ b = x -> ((pr a b e. C1 /\ ~ yl_eventOf Q R b \/ E. g ((pr a g e. C1 /\ yl_eventOf Q R g) /\ pr g b e. C)) <-> (pr f x e. C1 /\ ~ yl_eventOf Q R x \/ E. g ((pr f g e. C1 /\ yl_eventOf Q R g) /\ pr g x e. C)))"
			(let ((e (λ (a b) `(Lsyl ylElL ,(cong2 a b)))))
				`(oreqd (aneqd ,(e 'anl 'anr) (noteqd ,(event-eq 'anr))) (!! exeqd g (aneqd (aneq1d ,(e 'anl same)) ,(e same 'anr))))))
		(theorem F ylViaI ((C1 Q R C class) (f x set) (bound g set)) #"pr f x e. C1 /\ ~ yl_eventOf Q R x \/ E. g ((pr f g e. C1 /\ yl_eventOf Q R g) /\ pr g x e. C) -> pr f x e. yl_via C1 Q R C"
			(named (wits `((w ,(vars 2)))
				`(Lsyl (!! ylMemR w) (iand anr (Lsyl (bi2i (!! mBeta w0 (!! exeqd f0 (!! exeqd e0 (aneq1d (Lsyl Teqeq1 (bi2i mSetEq)))))))
					,(put-as 'f0 V (put-as 'e0 V
						`(iand (mEqTrd ,(at 3 1) ,(sym (cong2 (at 3 2) (at 3 3)))) (mpbird (Lsyl (!! ylViaC g) (iand ,(at 3 2) ,(at 3 3))) ,(up 3)))))))))))
		(def F local ylCaused ((D class) (w x set) (dummy f set)) wff #"E. f (io_has w f /\ pr f x e. D)")
		(theorem F ylEventsAt ((Q1 R1 Q R class) (e set) (bound f set)) #"yl_ownEvents Q1 R1 Q R -> yl_eventOf Q1 R1 e -> ~ yl_low Q R e"
			`(Lsyl (!! get f (bi1d (imeqd ,(event-eq '(bi2i mSetEq))
				(noteqd (oreqd (oreqd (Lsyl Teqeq1 (bi2i mSetEq)) (Lsyl congr_yl_sys (bi2i mSetEq))) ,(event-eq '(bi2i mSetEq))))))) Lid))
		(define (own1 h) `(La1i (ax_mp ,h (Lsyl anl (Lsyl anr anl)))))
		(define (own2 h) `(La1i (ax_mp ,h (Lsyl anr (Lsyl anr anl)))))
		# what the history above has, that no contract of the client's interface allows, a call in w causes
		(theorem F ylWhyIn ((Q1 R1 C1 class) (e w r x set))
			#"((ylOne Q1 R1 e w /\ yl_eventOf Q1 R1 e) /\ pr w r e. yl_cause Q1 R1 C1) /\ (io_has r x /\ ~ yl_eventOf Q1 R1 x) -> ylCaused C1 w x"
			(named (split `(Lsyl (!! yl_causeHas f1) (iand ,(snd 'anl) ,(fst 'anr)))
				`(sylc absurd ,(snd (snd (up 1))) (Lsyl ylOneHas (iand ,(fst (fst (up 1))) anr))) 'anr)))
		(theorem F ylLowR ((Q R O S class) (x set)) #"yl_low O S x -> yl_low (yl_or Q O) (yl_or R S) x" '(eori orl (Lsyl orr ylEvRt)))
		(theorem F ylLowL ((Q R O S class) (x set)) #"yl_eventOf Q R x -> yl_low (yl_or Q O) (yl_or R S) x" '(Lsyl orr ylEvL))
		# x is no event of an interface with OWN, by LOW, a proof that it is one below
		(define (none-of own low) `(inotda (sylc absurd (Lmpd anr (Lsyl (!! ylEventsAt f0) ,own)) ,(list 'Lsyl low 'anl))))
		(theorem F ylByVia ((A B Q1 R1 C1 N X Q R C M Y O S W F E class) (e w r x set) (h #"ylUnder A B Q1 R1 N X Q R C M Y O S W F E"))
			#"((ylOne Q1 R1 e w /\ yl_eventOf Q1 R1 e) /\ pr w r e. yl_cause Q1 R1 C1) /\ ylBy Q R C O S F r x -> ylCaused (yl_via C1 Q R C) w x"
			(named (el 'anr (el-or
				(leaf
					(map-ex 'f `(Lsyl ylWhyIn (iand ,(fst (up 1)) (iand ,(fst 'anr) ,(none-of (own1 'h) `(Lsyl ylLowR ,(snd 'anr))))))
						`(iand ,(fst 'anr) (Lsyl (!! ylViaI g) (orld (iand ,(snd 'anr) ,(none-of (own2 'h) (snd (at 2 1)))))))))
				(el-ex '(g) (leaf
					(map-ex 'f `(Lsyl ylWhyIn (iand ,(fst (up 1))
									(iand ,(fst (fst 'anr)) (inotda (sylc absurd (Lmpd anr (Lsyl (!! ylEventsAt f0) ,(own1 'h))) (Lsyl ylLowL ,(snd (fst (at 2 1)))))))))
						`(iand ,(fst 'anr) (Lsyl (!! ylViaI g) (orrd ,(ex '(g) `(iand (iand ,(snd 'anr) ,(snd (fst (at 2 1)))) ,(fst (snd (at 2 1)))))))))))))))

		# The history of the linked program after 1 event, before the answer and with it
		(define KEEP "~ x = mz -> ylCaused D w x")
		(theorem F ylAddOn ((Q1 R1 D class) (e u w x l k set))
			(str "((pr (pr e u) l e. yl_cause Q1 R1 D /\\ " HIST ") /\\ w = pr e mz) /\\ (" KEEP ") -> pr (pr e u) k e. yl_cause Q1 R1 D")
			(named (split (snd (fst 'anl)) `(sylc xElL (Lsyl xEq2 ,(sym (snd 'anr))) ,(fst (fst (fst (up 1)))))
				(uses '(f) `(Lmpd ,(fst 'anr) ,(snd (up 1)))
					`(sylc xElL (Lsyl xEq2 ,(sym (snd (at 2 1)))) (Lsyl (yl_causeMore ,V) (iand ,(fst (fst (fst (up 2))))
						(sylc xElL (Lsyl xEq1 (Lsyl ylInOne (iand ,(fst 'anr) ,(snd (fst (up 2)))))) ,(snd 'anr)))))))))
		(theorem F ylAddAns ((Q1 R1 D class) (e u w x l k g set))
			(str "((pr (pr e u) l e. yl_cause Q1 R1 D /\\ " HIST ") /\\ (w = pr g (pr e mz) /\\ yl_eventOf Q1 R1 g)) /\\ (" KEEP ") -> pr (pr g (pr e u)) k e. yl_cause Q1 R1 D")
			(named (wits `((v ,(vars 2)))
				(let*
					((base (λ (d) (fst (fst (fst (up d)))))) (hist (λ (d) (snd (fst (fst (up d)))))) (ev (λ (d) (snd (snd (fst (up d))))))
						(v (λ (d) `(Lsyl xEq2 ,(at d 1)))) (own (λ (d p) `(Lsyl (yl_causeOwn ,V) (iand ,p ,(ev d)))))
						(out (λ (d p) `(sylc xElL ,(cong2 (v d) (sym (snd (at d 2)))) ,p))))
					(note `(sylc xElL (Lsyl xEq1 ,(sym 'anr)) ,(base 1))
						(split (hist 2)
							`(sylc xElL ,(cong2 (v 3) (sym (snd 'anr))) ,(own 3 (at 3 2)))
							(uses '(f) `(Lmpd ,(fst 'anr) ,(snd (up 3)))
								(let ((end (λ (p) `(sylc xElL ,(cong2 (v 5) (sym (snd (at 5 3)))) ,p))))
									(split `(Lsyl ylInTwo (iand ,(fst 'anr) ,(fst (snd (fst (up 4))))))
										(end `(Lsyl (yl_causeMore ,V) (iand ,(own 5 (at 5 2)) (sylc xElL (Lsyl xEq1 anr) ,(snd (at 5 4))))))
										`(sylc xElL (Lsyl xEq1 ,(v 5)) ,(own 5 `(sylc xElL ,(cong2 (sym (at 5 1)) (sym (snd (at 5 3))))
											(Lsyl (yl_causeMore ,V) (iand ,(base 5) (sylc xElL (Lsyl xEq1 anr) ,(snd (at 5 4)))))))))))))))))

		# An answer: the open program is back in the client, so the linked one is
		(theorem F ylNoWait ((P N S B class) (k p set) (Q wff) (hs #"xSet S") (hb #"xSet B")) #"yl_plain P /\ (pr k (pr S p) e. yl_open P N /\ p = yl_wait B) -> Q"
			(named (wits '((s hs)) (split-ex `(Lsyl (!! ylOpenE s1 c1 ,(vars 2)) (sylc xElL (Lsyl xEq2 (Lsyl xEq1 ,(sym 'anr))) ,(fst (snd (up 1)))))
				`(Lsyl (ylBodyNo hb) (iand (sylc (!! ylPlainE b0 s0 k0 j c) ,(fst (up 2)) anr) (orrd ,(snd (snd (up 2))))))
				'(s1 c1)
				(clash 14 13 (snd (snd (up 2))) (snd (inj V V V out-set (fst 'anr))))))))
		(theorem F ylTwinRow ((P1 P2 N1 N S class) (k p q set) (hs #"xSet S"))
			#"(yl_fits P1 P2 N1 N /\ yl_plain P1) /\ (pr k (pr S p) e. yl_up P1 N1 N /\ yl_twinOf P2 N1 N p S q) -> pr k (pr S q) e. yl_lo P1 P2 N"
			(named (wits '((s hs))
				(let*
					((fits (λ (d) (fst (fst (up d))))) (plain (λ (d) (snd (fst (up d))))) (P3 (vars 3)) (PS (pS V 'hs V))
						(body (λ (d p) `(sylc (!! ylPlainE b0 s0 k0 j c) ,(plain d) ,p)))
						(same-name (λ (d p r) (snd (inj (num 13) V (num 13) V (tr2 p r)))))
						(row (λ (d) `(sylc xElL (Lsyl xEq2 (Lsyl xEq1 ,(sym (at d 1)))) ,(fst (snd (up d)))))))
					(split-ex `(Lsyl (!! ylOpenE s1 c1 ,(vars 2)) ,(row 1))
						# a block of P1
						(el (snd (snd (up 2))) (el-or
							(leaf `(Lsyl (ylOpenL ,PS) ,(or-in 'orld PS `(sylc xElL (Lsyl xEq2 ,(cong2 (at 3 1) (fst 'anr))) ,(at 3 2)))))
							(el-ex '(b1 c2) (leaf `(Lsyl (ylBodyNo ,V) (iand ,(body 3 (at 3 2)) (orld ,(fst (fst 'anr)))))))))
						'(s1 c1)
						# an open name
						(let* ((e (inj V V V out-set (fst (at 2 2)))) (out (λ (d) (list 'Lsyl (snd e) (up (- d 2))))) (r (λ (d) (snd (at d 2)))))
							(el (snd (snd (up 2))) (el-or
								(let*
									((q-out (λ (d) `(mEqTrd (opsSym ,(at d 3)) ,(out d))))
										(kinds (λ (mine)
												(split (or-cases P3 (r 4)) mine
													`(sylc xElL (Lsyl xEq2 ,(cong2 `(mEqTrd (opsSym ,(list 'Lsyl (fst e) (up 3))) ,(at 5 1)) (sym (q-out 5)))) (Lsyl (ylOpenR ,V) anr))))))
									(el-and (el-or
										(el-ex '(k1) (leaf (kinds
											`(Lsyl (ylBodyNo ,V) (iand (mpbid (Lsyl ylBodyC (Lsyl (bi1i mSetEq) ,(fst (at 5 4)))) ,(snd (at 5 4))) (orld ,(q-out 5)))))))
										(el-ex '(b1 c2) (leaf (kinds
											`(Lmpd (Lmpd (Lsyl (yoHasI ,(pS 'hs V)) ,(snd (at 5 4))) (Lsyl yoHasC ,(same-name 5 (fst (at 5 4)) (q-out 5))))
												(sylc ylFits2N ,(fits 5) (sylc ylFitsH ,(fits 5) anr)))))))))
								(el-ex '(b1 c2) (leaf
									`(Lsyl (ylOpenL ,PS) ,(or-in 'orrd PS
										`(sylc xElL (sylc xPairEq ,(same-name 3 (fst (fst 'anr)) (out 3)) (La1i mEqId)) ,(snd 'anr))))))))))))))

		(define (state-inj p set)
			(let* ((s (inj V (vars 3) V (pS V V set) p)) (m (inj V (vars 2) V (pS V set) (snd s))) (g (inj V V V set (snd m))))
				(list (fst s) (fst m) (fst g) (snd g))))
		(define (no-mz p) `(sylc absurd (La1i (xPairNe ,V)) ,p))
		(theorem F ylBackDown ((P1 P2 N1 N class) (g k i n a o t set))
			#"(yl_fits P1 P2 N1 N /\ yl_plain P1) /\ (yl_back (yl_up P1 N1 N) g k i n a o /\ yl_rel P2 N1 N o t) -> yl_back (yl_lo P1 P2 N) g k i n a t"
			(named (el `(Lsyl (bi1i (!! ylBackAt j q)) ,(fst 'anr)) (el-and (el-ex '(j q) (leaf
				(let ((names (λ (d) (fst (up d)))) (o-is (snd (at 2 2))) (enters (snd (fst (at 2 2)))))
					(el (snd (snd (up 2))) (el-or
						(leaf (no-mz `(mEqTrd (opsSym ,(list 'Lsyl o-is 'anl)) ,(fst 'anr))))
						(el-ex '(h1 m1 g1 p1 w1) (el-and (el-and
							(let ((e (state-inj (tr2 (list 'Lsyl o-is (up 2)) (fst (at 4 3))) V)) (enters4 (list 'Lsyl enters (up 3))))
								(el-or
									(leaf `(Lsyl (bi2i (!! ylBackAt j w1)) (iand ,(at 5 1) ,(ex '(j w1)
										`(iand
											(iand ,(fst (fst (at 5 2)))
												(Lsyl (ylTwinRow ,types-set) (iand ,(names 5) (iand ,enters4
													(mpbird (Lsyl congr_yl_twinOf ,(iands same same same (list 'Lsyl (cadddr e) 'anl) `(Lsyl ylc_yb_types ,(list 'Lsyl (caddr e) 'anl)) same)) anr)))))
											(mEqTrd ,(snd (at 5 3)) ,(sym (list 'Lsyl (state-eq (car e) (cadr e) (caddr e) same) 'anl))))))))
									(el-ex '(b1 c1) (leaf
										`(Lsyl (ylNoWait ,types-set ,(vars 2)) (iand ,(snd (names 5)) (iand ,enters4
											(mEqTrd ,(list 'Lsyl (cadddr e) 'anl) (mEqTrd ,(fst (fst 'anr)) ,(snd (fst 'anr)))))))))))))))))))))))
		(theorem F ylBackWait ((P1 N1 N X B class) (g k i n a o h m g1 c set) (W wff) (hb #"xSet B"))
			#"yl_plain P1 /\ (yl_back (yl_up P1 N1 N) g k i n a o /\ (o = mz /\ c ec. X \/ o = yo_state h m g1 (yl_wait B))) -> W"
			(named (el `(Lsyl (bi1i (!! ylBackAt j q)) ,(fst 'anr)) (el-and (el-ex '(j q) (leaf
				(split (snd (snd (up 2)))
					(no-mz `(mEqTrd (opsSym ,(snd (at 3 2))) ,(fst 'anr)))
					`(Lsyl (ylNoWait ,types-set hb) (iand ,(fst (up 3)) (iand ,(snd (fst (at 3 2)))
						,(cadddr (state-inj (tr2 (snd (at 3 2)) 'anr) `(xSetP ,(num 14) hb)))))))))))))
		(def F local ylOnly ((P2 N1 class) (dummy b s c set)) wff #"A. b (yl_has P2 b -> E. s E. c pr b (pr s c) e. N1)")
		(theorem F ylHasDown ((P1 P2 N1 N class) (j set))
			#"ylOnly P2 N1 -> yl_has (yl_lo P1 P2 N) j -> yl_has (yl_up P1 N1 N) j"
			(named `(exp ,(el '(Lsyl (!! ylHasE y) anr) (el-ex '(y) (leaf
				(el `(Lsyl (!! ylOpenE s1 c1 ,V) anr) (el-or
					(leaf (split (or-cases (vars 2) 'anr)
						`(Lsyl (yoHasI ,V) (Lsyl (ylOpenL ,(vars 2)) anr))
						(el `(Lmpd (Lsyl (yoHasI ,V) anr) (Lsyl (!! get b (bi1d (imeqd (Lsyl congr_yl_has (iand ,same (bi2i mSetEq)))
									(!! exeqd s (!! exeqd c (Lsyl ylElL (Lsyl xEq1 (bi2i mSetEq)))))))) ,(fst (up 3))))
							(el-ex '(s c) (leaf `(Lsyl (yoHasI ,(pS V out-set)) (Lsyl (ylOpenR ,V) ,(or-in 'orld (vars 3) 'anr))))))))
					(el-ex '(s1 c1) (leaf
						`(Lsyl (yoHasI ,(pS V out-set)) (Lsyl (ylOpenR ,V) ,(or-in 'orrd (vars 3) (snd 'anr))))))))))))))
		(theorem F ylReadyUp ((P1 P2 N1 N R class) (c h m g set))
			#"((yl_fits P1 P2 N1 N /\ yl_plain P1) /\ ylOnly P2 N1) /\ yl_ready (yl_lo P1 P2 N) R c (pr h m) g -> yl_ready (yl_up P1 N1 N) R c (pr h m) g"
			(named `(Lsyl (bi2i (!! ylReadyAt f k i n a o)) @ !! iald f @ !! iald k @ !! iald i @ !! iald n @ !! iald a @ exp
				,(el '(Lmpd anr (Lsyl (!! ylReadyE t) anlr)) (el-ex '(t) (list 'Lsyl
					(el-and (el-ex '(j q) (leaf
						(let ((enters (snd (fst 'anr))) (base (fst (fst (up 2)))))
							(uses '(p)
								`(Lsyl (!! yoMatchE p ,types-set) (iand (Lsyl yl_matchLo ,(fst base)) (iand (sylc ylHasDown ,(snd base) (Lsyl (yoEntersHas ,V ,V) ,enters)) ,enters)))
								(put-as 'o state-set
									`(Lsyl (bi2i (!! ylBackAt j p)) (iand ,(at 4 1) ,(ex '(j p) `(iand (iand ,(fst (fst (at 4 2))) ,(fst (at 4 3))) anr))))))))))
					'(bi1i (!! ylBackAt j q))))))))

		# The events of the linked machine
		(def F local ylState ((s set) (dummy h m g k set)) wff #"E. h E. m E. g E. k s = yo_state h m g k")
		(theorem F ylStepSt ((P N X Q R class) (s e t set)) #"pr s (pr e t) e. yl_step P N X Q R -> ylState s"
			(let ((is (λ (p body) (ex '(h m g) (put-as 'k body `(mEqTrd ,(sym (fst (at 4 1))) (mEqTrd ,(list 'Lsyl p 'anl) (Lsyl xEq2 (Lsyl xEq2 (Lsyl xEq2 (opsSym anr)))))))))))
				(named (el `(!! xRelE s1 t1 ,V ,(vars 2)) (el-ex '(s1 t1) (el-and (el-or
					(leaf (el `(Lsyl (!! xRelE s2 t2 ,V ,V) anr) (el-ex '(s2 t2) (el-and (el-ex '(h m g k e1 r1) (leaf
						(ex '(h m g k) `(mEqTrd ,(sym (fst (at 4 1))) (mEqTrd ,(sym (fst (at 4 3))) ,(fst (fst 'anr)))))))))))
					(el-ex '(h m g b1 c1) (el-and (el-or
						(el-ex '(e1) (leaf (is (fst (fst 'anr)) out-set)))
						(el-ex '(f1 k1 i1 n1 a1 r1) (leaf (is (fst (fst (fst 'anr))) wait-set)))))))))))))
		(theorem F ylLowStep ((P N X Q R class) (s e t set)) #"pr s (pr e t) e. yl_step P N X Q R -> yl_low Q R e"
			(named (uses '(h m g k) 'ylStepSt (el `(Lsyl ylStepE (sylc xElL (Lsyl xEq1 anr) anl)) (el-or
				(leaf '(orld (Lsyl ylYoLow anr))) (leaf '(orrd (Lsyl ylOutEv anr)))
				(el-ex '(b1 c1) (el-and (el-and (el-ex '(j1 i1 n1 a1) (leaf
					`(orrd (Lsyl (ylEvR ,at-set ,(pS V at-set)) ,(fst 'anr)))))))))))))

		# The linked program B with A, and the open one A, before the answer of the call of e that c, h, m and g describe
		(define Tu "(yl_upStep A N X Q R M Y O S)")
		(define Tl "(yl_loStep A B M Y O S)")
		(define Ku "(yl_free (yl_cause Q1 R1 C1) (yl_or F E))")
		(define Kl "(yl_free (yl_cause Q R C) F)")
		(define Kf "(yl_free (yl_cause Q1 R1 (yl_via C1 Q R C)) F)")
		(define Zu (str "(yl_answers (yl_up A N M) R1 " Ku " c h m g (pr e mz))"))
		(define Zf (str "(yl_answers (yl_lo A B M) R1 " Kf " c h m g (pr e u))"))
		# where the linked one may be: at a state related to one of the open program, or in B after a call of N
		(def F local ylBa ((B N M T K Z D V W Y class) (dummy s l t r set)) wff
			#"E. s E. l E. t E. r ((Y = pr s l /\ pr V l e. D) /\ (yl_rel B N M t s /\ ylGoing T K Z W t r))")
		(def F local ylBb ((N X Q R T K Z P U L D V W Y class) (dummy s l h m g c w r d k set)) wff
			#"E. s E. l E. h E. m E. g E. c E. w E. r E. d E. k ((Y = pr s l /\ pr V l e. D) /\ ((ylCall N X h m g w c /\ (io_has r d /\ yl_eventOf Q R d)) /\ (ylGoing T K Z W w r /\ ylGoing U L (yl_answers P R L c h m g (pr d mz)) (pr d mz) s k)))")
		(define (JA y) (str "ylBa B N M " Tu " " Ku " " Zu " " Kf " (pr e u) (pr e mz) " (symbol->string y)))
		(define (JB y) (str "ylBb N X Q R " Tu " " Ku " " Zu " (yl_lo A B M) " Tl " " Kl " " Kf " (pr e u) (pr e mz) " (symbol->string y)))
		# the 2 states of `ylBa`, explicit
		(define (BaAt s l t r) (str "(pr (pr e u) " l " e. " Kf " /\\ (yl_rel B N M " t " " s " /\\ ylGoing " Tu " " Ku " " Zu " (pr e mz) " t " " r "))"))
		(define h-names '(La1i (ax_mp hU (Lsyl anl anl))))
		(define h-does '(La1i (ax_mp hU (Lsyl anl anr))))
		(define h-calls '(La1i (ax_mp hU (Lsyl anr anr))))
		(define h-plain (snd (fst h-names)))
		(define h-own-n (fst (snd (snd h-names))))
		(define (kept going) (snd (fst going)))
		(define (defined going) (fst (fst going)))

		# the call of e from a history without any
		(theorem F ylDoes0 ((P T P2 N Q R K class) (bound b c h m g j e s set))
			#"yl_does P T P2 N Q R K /\ ((((pr b (pr (yb_types g) c) e. N /\ (yl_fun g /\ yo_enters P2 b g j)) /\ (pr c (pr (yl_at h m g) e) e. Q /\ yl_ready P R c (pr h m) g)) /\ (pr mz mz e. K /\ pr (pr e mz) mz e. K)) /\ s = yo_state h m g j) -> ylGoing T K (yl_answers P R K c h m g (pr e mz)) (pr e mz) s mz"
			(named (wits `((n1 ,nil-set) (n2 ,nil-set))
				(let ((G (λ (d) (up (+ d 2)))) (n (λ (d i) (at (+ d 2) i))))
					(let
						((run (λ (d) `(Lsyl (!! ylDoesE b c h m g j e n1 n2 s x1 z1) (iand ,(fst (G d)) (iand (iand ,(fst (fst (snd (G d))))
									(sylc xElL ,(sym (cong2 (n d 1) (n d 2))) ,(fst (snd (fst (snd (G d))))))) ,(snd (snd (G d)))))))))
						`(iand
							(iand ,(fst (run 0)) ,(snd (snd (fst (snd (G 0))))))
							(!! iald x1 @ !! iald z1 @ exp @ exp
								(mpbid (Lsyl congr_yl_until ,(iands same same `(Lsyl congr_yl_answers ,(iands same same same same same same same `(Lsyl xEq2 ,(n 2 1)))) `(Lsyl xEq2 ,(n 2 1)) same))
									(Lmpd (iand (mEqTrd ,(snd (up 1)) (Lsyl xEq2 ,(sym (n 2 2)))) anr) ,(snd (run 2)))))))))))

		# no event of the open program's history is one of F or E
		(theorem F ylNoOr ((F E class) (x set)) #"~ x ec. yl_or F E -> ~ x ec. F /\ ~ x ec. E" '(iand (con3 (Lsyl (bi2i ylOrC) orl)) (con3 (Lsyl (bi2i ylOrC) orr))))
		(theorem F ylByFree ((K Q R C O S F E U class) (r x set) (hU #"xSet U")) #"pr U r e. yl_free K (yl_or F E) /\ ylBy Q R C O S F r x -> ~ x ec. F"
			(named (el 'anr (el-or (leaf `(Lsyl anl (Lsyl ylNoOr (Lsyl (ylFreeE hU) (iand ,(fst (up 1)) ,(fst 'anr)))))) (el-ex '(d) (leaf (snd (snd 'anr))))))))

		# 1 event more below, before the answer
		(theorem F ylAddLow ((A B Q1 R1 C1 N X Q R C M Y O S W F E class) (e u r x l k set) (hU #"ylUnder A B Q1 R1 N X Q R C M Y O S W F E"))
			(str "((yl_eventOf Q1 R1 e /\\ pr (pr e mz) r e. " Ku ") /\\ (pr (pr e u) l e. " Kf " /\\ " HIST ")) /\\ (~ x = mz -> ylBy Q R C O S F r x) -> pr (pr e u) k e. " Kf)
			(named (wits `((w ,(pS V nil-set)))
				(let ((above (λ (d) (snd (fst (fst (up d)))))) (kept (snd (fst (up 1)))))
					`(Lsyl (ylFreeS ,(vars 2) ,(vars 2)) (iand ,kept (iand
						(Lsyl ylAddOn (iand (iand (iand (Lsyl (ylFreeK ,(vars 2)) ,(fst kept)) ,(snd kept)) anr)
							(exp (Lsyl (ylByVia hU) (iand (iand (iand (orld ,(at 2 1)) ,(fst (fst (fst (up 2))))) (sylc xElL (Lsyl xEq1 ,(sym (at 2 1))) (Lsyl (ylFreeK ,(pS V nil-set)) ,(above 2)))) (Lmpd anr ,(snd (up 2))))))))
						(exp (Lsyl (ylByFree ,(pS V nil-set)) (iand ,(above 2) (Lmpd anr ,(snd (up 2)))))))))))))
		# after a step of the open program the linked one, related to it, is before the answer or at it
		(theorem F ylTurnTo ((A B Q1 R1 C1 N X Q R C M Y O S W F E class) (c h m g e u x l y z set) (bound s k t r set) (hU #"ylUnder A B Q1 R1 N X Q R C M Y O S W F E"))
			(str "((yl_eventOf Q1 R1 e /\\ ((pr (pr e u) l e. " Kf " /\\ " HIST ") /\\ (~ x = mz -> ylBy Q R C O S F r x))) /\\ (yl_rel B N M t s /\\ (z = pr t r /\\ (z ec. " Zu " \\/ ylGoing " Tu " " Ku " " Zu " (pr e mz) t r)))) /\\ y = pr s k -> y ec. " Zf " \\/ " (BaAt "s" "k" "t" "r"))
			(named
				(let*
					((ev (λ (d) (fst (fst (fst (up d)))))) (history (λ (d) (fst (snd (fst (fst (up d))))))) (by (λ (d) (snd (snd (fst (fst (up d)))))))
						(rel (λ (d) (fst (snd (fst (up d)))))) (z-is (λ (d) (fst (snd (snd (fst (up d))))))) (y-is (λ (d) (snd (up d)))))
					(el (snd (snd (snd 'anl))) (el-or
						(leaf (el '(Lsyl (bi1i (!! ylAnswersAt f j i n a t1 l1)) anr) (el-ex '(f j i n a t1 l1) (leaf
							(wits `((w ,(pS V V nil-set)))
								(let* ((e (inj V V V V (tr2 (fst (fst (at 3 2))) (z-is 3)))) (row (snd (fst (at 3 2)))) (event `(Lsyl (ylEvR ,at-set ,(pS V at-set)) ,row)))
									`(orld (Lsyl (bi2i (!! ylAnswersAt f j i n a s k)) ,(ex '(f j i n a s k)
										`(iand (iand ,(y-is 3) ,row)
											(iand
												(Lsyl ylBackDown (iand ,(fst h-names) (iand ,(fst (snd (at 3 2)))
													(mpbird (Lsyl congr_yl_rel ,(iands same same same (fst e) same)) ,(rel 3)))))
												(Lsyl (ylFreeS ,(vars 2) ,(vars 3)) (iand ,(history 3) (iand
													(Lsyl ylAddAns (iand (iand (iand (Lsyl (ylFreeK ,(vars 2)) ,(fst (history 3))) ,(snd (history 3))) (iand anr ,event))
														(exp (Lsyl (ylByVia hU) (iand
															(iand (iand (orrd ,(ex '(f) `(iand ,(at 4 3) ,(list 'Lsyl event 'anl)))) ,(ev 4))
																(sylc xElL ,(cong2 (sym (at 4 3)) (list 'Lsyl (snd e) 'anl)) (Lsyl (ylFreeK ,(pS V V nil-set)) ,(snd (snd (at 4 2))))))
															(Lmpd anr ,(by 4)))))))
													(exp (Lsyl (ylByFree ,(pS V V nil-set)) (iand (sylc xElL (Lsyl xEq2 ,(list 'Lsyl (snd e) 'anl)) ,(snd (snd (at 4 2)))) (Lmpd anr ,(by 4)))))))))))))))))))
						(leaf `(orrd (iand (Lsyl (ylAddLow hU) (iand (iand (iand ,(ev 1) ,(kept 'anr)) ,(history 1)) ,(by 1)))
							(iand ,(rel 1) anr)))))))))
		(theorem F ylTurn ((A B Q1 R1 C1 N X Q R C M Y O S W F E class) (c h m g e u x l y z set) (bound s k t r set) (hU #"ylUnder A B Q1 R1 N X Q R C M Y O S W F E"))
			(str "((yl_eventOf Q1 R1 e /\\ ((pr (pr e u) l e. " Kf " /\\ " HIST ") /\\ (~ x = mz -> ylBy Q R C O S F r x))) /\\ (yl_rel B N M t s /\\ (z = pr t r /\\ (z ec. " Zu " \\/ ylGoing " Tu " " Ku " " Zu " (pr e mz) t r)))) /\\ y = pr s k -> y ec. " Zf " \\/ " (JA 'y))
			(named (split '(ylTurnTo hU) '(orld anr) `(orrd ,(ex '(s k t r) `(iand (iand ,(snd (up 1)) ,(fst 'anr)) ,(snd 'anr)))))))

		# what B does after the call d of N, a call in the history above causes
		(def F local ylIn ((w r set) (dummy f set)) wff #"A. f (io_has w f -> io_has r f)")
		(theorem F ylByOf ((A B Q1 R1 N X Q R C M Y O S W F E class) (w r d k v set) (hU #"ylUnder A B Q1 R1 N X Q R C M Y O S W F E"))
			#"((ylOne Q R d w /\ yl_eventOf Q R d) /\ pr w k e. yl_free (yl_cause Q R C) F) /\ ((io_has k v /\ yl_low O S v) /\ ylIn w r) -> ylBy Q R C O S F r v"
			(named (el `(Lsyl ylWhyIn (iand (iand ,(fst 'anl) (Lsyl (ylFreeK xSetS) ,(snd 'anl))) (iand ,(fst (fst 'anr)) ,(let ((low (snd (fst (snd 'anl))))) `(inotda (sylc absurd (Lmpd anr (Lsyl (!! ylEventsAt f0) ,(own2 'hU))) ,low))))))
				(el-ex '(f) (leaf
					`(orrd ,(ex '(f) `(iand (iand (Lmpd ,(fst 'anr) (Lsyl (!! eal f) ,(snd (snd (up 1))))) (Lsyl ylOneHas (iand ,(fst (fst (up 1))) ,(fst 'anr)))) (iand ,(snd 'anr) (Lsyl (ylFreeE xSetS) (iand ,(snd (fst (up 1))) ,(fst (fst (snd (up 1)))))))))))))))
		(theorem F ylInOf ((d w r set)) #"w = pr d mz /\ io_has r d -> ylIn w r"
			(named `(!! iald f @ exp (mpbird (Lsyl ioHasC (Lsyl ylInOne (iand anr ,(fst (up 1))))) ,(snd (up 1))))))
		(theorem F ylInAns ((d w r q f set)) #"w = pr f (pr d mz) /\ (io_has r d /\ q = pr f r) -> ylIn w q"
			(named `(!! iald f1 @ exp ,(split `(Lsyl ylInTwo (iand anr ,(fst (up 1))))
				`(mpbird (Lsyl ioHasC anr) (Lsyl ioHasHere ,(snd (snd (up 2)))))
				`(mpbird (Lsyl ioHasC anr) (Lsyl ioHasMore ,(snd (up 2))))))))
		(define (not-silent event) `(Lsyl ylNotLow (Lmpd ,event (Lsyl (!! ylEventsAt f0) ,(own2 'hU)))))

		(theorem F ylCauseOne ((Q R C class) (e set)) #"yl_eventOf Q R e -> pr (pr e mz) mz e. yl_cause Q R C"
			(named (wits `((n1 ,nil-set)) `(sylc xElL ,(cong2 `(Lsyl xEq2 anr) 'anr) (Lsyl (yl_causeOwn ,V) (iand (sylc xElL ,(sym (cong2 'anr 'anr)) (La1i ylCauseNil)) anl))))))
		(theorem F ylFreeNils ((Q R C F class)) #"pr mz mz e. yl_free (yl_cause Q R C) F" '(ax_mp ylCauseNil ylFreeNil))
		(theorem F ylFreeOne ((Q R C F class) (e set)) #"yl_eventOf Q R e -> pr (pr e mz) mz e. yl_free (yl_cause Q R C) F"
			(named (wits `((n1 ,nil-set)) `(sylc xElL (Lsyl xEq2 anr) (Lsyl (ylFreeI ,(pS V nil-set)) (iand (sylc xElL (Lsyl xEq2 (opsSym anr)) (Lsyl ylCauseOne anl)) (!! iald e1 (exp (Lsyl ioHasNil (iand ,(at 2 1) anr))))))))))
		(define ANSL "(yl_answers (yl_lo A B M) R (yl_free (yl_cause Q R C) F) c2 h1 m1 g1 (pr d mz))")
		# the call c2 of N with the event d, at the entry s of its block in B
		(def F local ylAsk ((A B M N Q R class) (h m g c d s set) (dummy b j set)) wff
			#"E. b E. j (((pr b (pr (yb_types g) c) e. N /\ (yl_fun g /\ yo_enters B b g j)) /\ (pr c (pr (yl_at h m g) d) e. Q /\ yl_ready (yl_lo A B M) R c (pr h m) g)) /\ s = yo_state h m g j)")
		(def F local ylCallB ((A B Q1 R1 C1 N X Q R C M Y O S F E class) (c h m g e t r s set) (dummy h1 m1 g1 c2 w d set)) wff
			(str "E. h1 E. m1 E. g1 E. c2 E. w E. d ((ylAsk A B M N Q R h1 m1 g1 c2 d s /\\ pr t (pr d w) e. " Tu ") /\\ ((ylCall N X h1 m1 g1 w c2 /\\ yl_eventOf Q R d) /\\ (ylGoing " Tu " " Ku " " Zu " (pr e mz) w (pr d r) /\\ ylGoing " Tl " " Kl " " ANSL " (pr d mz) s mz)))"))
		(theorem F ylBaEnterTo ((A B Q1 R1 C1 N X Q R C M Y O S W F E class) (c h m g e u y t r set) (bound s l set) (hU #"ylUnder A B Q1 R1 N X Q R C M Y O S W F E"))
			(str "(yl_eventOf Q1 R1 e /\\ (pr (pr e u) l e. " Kf " /\\ ylGoing " Tu " " Ku " " Zu " (pr e mz) t r)) /\\ (yl_enter B N t s /\\ y = pr s l) -> ylCallB A B Q1 R1 C1 N X Q R C M Y O S F E c h m g e t r s")
			(named (el (fst 'anr) (el-ex '(h1 m1 g1 b c2 j) (leaf
				(let
					((going (λ (d) (snd (snd (fst (up d)))))) (fun (λ (d) (fst (snd (at d 1))))) (row (λ (d) (fst (snd (snd (at d 1)))))) (enters (λ (d) (snd (snd (snd (at d 1))))))
						(call (λ (d) (snd (at d 2)))))
					(uses '(d w c3)
						`(Lsyl (!! ylCallE d w c3) (iand (iand (iand ,h-names ,(fun 1)) ,(row 1)) (iand ,(fst (fst 'anr)) ,(defined (going 1)))))
						(note `(Lsyl (ylEvQ ,at-set) ,(snd (fst (call 2))))
							(wits `((r2 ,(vars 2)) (z1 ,(vars 2)))
								(split
									`(Lsyl ylGoingS (iand (iand ,(going 5) ,(fst (at 5 2))) (iand (orrd (iand ,(not-silent (at 5 3)) ,(at 5 4))) ,(at 5 5))))
									(el '(Lsyl (bi1i (!! ylAnswersAt f j1 i n a t1 l1)) anr) (el-ex '(f j1 i n a t1 l1) (leaf
										`(Lsyl (ylBackWait ,(vars 2)) (iand ,h-plain (iand
											(mpbird (Lsyl congr_yl_back ,(iands same same same same same same (sym (fst (inj V V V V (tr2 (fst (fst 'anr)) (at 7 5))))))) ,(fst (snd 'anr)))
											,(snd (call 7))))))))
									(note
										`(Lsyl (!! ylDoes0 b c3 h1 m1 g1 j d s) (iand ,h-does (iand
											(iand
												(iand (iand ,(fst (fst (call 6))) (iand ,(fun 6) ,(enters 6)))
													(iand
														(Lsyl (ylAmongI ,at-set) (iand ,(snd (fst (call 6))) ,(split `(sylc (ylCallIn ,at-set) ,h-calls ,(snd (fst (call 6)))) 'anr
															`(sylc absurd (Lsyl anr (Lsyl ylNoOr (Lsyl (ylFreeE ,(pS V nil-set)) (iand ,(kept (at 7 6)) (Lsyl ioHasHere ,(at 7 4)))))) anr))))
														(Lsyl ylCallReady (iand (iand ,h-names ,(defined 'anr)) ,(snd (call 6))))))
												(iand (La1i ylFreeNils) (Lsyl ylFreeOne ,(at 6 3))))
											,(snd (fst (at 6 1))))))
										(ex '(h1 m1 g1 c3 w d)
											`(iand
												(iand ,(ex '(b j) `(iand
														(iand (iand ,(fst (fst (call 7))) (iand ,(fun 7) ,(enters 7)))
															(iand ,(snd (fst (call 7))) (Lsyl ylCallReady (iand (iand ,h-names ,(defined (at 7 6))) ,(snd (call 7))))))
														,(snd (fst (at 7 1)))))
													,(fst (at 7 2)))
												(iand (iand (iand ,(fun 7) ,(ex '(b) `(iand ,(fst (fst (call 7))) ,(snd (call 7))))) ,(at 7 3))
													(iand (mpbid (Lsyl ylGoingC (iand ,same (iand ,same ,(at 7 4)))) ,(at 7 6)) anr)))))))))))))))
		(theorem F ylCallTo ((A B Q1 R1 C1 N X Q R C M Y O S F E class) (c h m g e u y t r set) (bound s l set))
			(str "(y = pr s l /\\ pr (pr e u) l e. " Kf ") /\\ ylCallB A B Q1 R1 C1 N X Q R C M Y O S F E c h m g e t r s -> " (JB 'y))
			(named (el 'anr (el-ex '(h1 m1 g1 c2 w d) (leaf
				(ex '(s l h1 m1 g1 c2 w) (put-as 'r2 (vars 2) (ex '(d) (put-as 'k nil-set
					`(iand ,(fst (up 3))
						(iand
							(iand ,(fst (fst (snd (at 3 1)))) (iand (Lsyl ioHasHere ,(at 3 2)) ,(snd (fst (snd (at 3 1))))))
							(iand (mpbird (Lsyl ylGoingC (iand ,same (iand ,same ,(at 3 2)))) ,(fst (snd (snd (at 3 1)))))
								(mpbird (Lsyl ylGoingC (iand ,same (iand ,same anr))) ,(snd (snd (snd (at 3 1)))))))))))))))))
		(theorem F ylBaEnter ((A B Q1 R1 C1 N X Q R C M Y O S W F E class) (c h m g e u y t r set) (bound s l set) (hU #"ylUnder A B Q1 R1 N X Q R C M Y O S W F E"))
			(str "(yl_eventOf Q1 R1 e /\\ (pr (pr e u) l e. " Kf " /\\ ylGoing " Tu " " Ku " " Zu " (pr e mz) t r)) /\\ (yl_enter B N t s /\\ y = pr s l) -> " (JB 'y))
			`(Lsyl (!! ylCallTo s l) (iand (iand ,(snd 'anr) ,(fst (snd 'anl))) (!! ylBaEnterTo s l hU))))

		# the answer of B to the call d: the open program gets it, and is in the client or before its own answer
		(define BACK (str "E. f E. o ((pr w (pr f o) e. " Tu " /\\ (yl_eventOf Q R f /\\ pr (pr f (pr d mz)) k2 e. " Kl ")) /\\ (y ec. " Zf " \\/ " (BaAt "s2" "l2" "o" "(pr f r)") "))"))
		(def F local ylBack ((A B Q1 R1 C1 N X Q R C M Y O S F E class) (c h m g e u w r d k2 y s2 l2 set) (dummy f o set)) wff BACK)
		(define BACKIF (str "(((yl_eventOf Q1 R1 e /\\ pr (pr e u) l e. " Kf ") /\\ ((ylCall N X h1 m1 g1 w c2 /\\ (io_has r d /\\ yl_eventOf Q R d)) /\\ ylGoing " Tu " " Ku " " Zu " (pr e mz) w r)) /\\ ((" (hist "v" "l" "l2") " /\\ " (hist "v" "k" "k2") ") /\\ yl_low O S v)) /\\ ((z1 = pr s2 k2 /\\ z1 ec. " ANSL ") /\\ y = pr s2 l2)"))
		(theorem F ylBackOf ((A B Q1 R1 C1 N X Q R C M Y O S W F E class) (c h m g e u w r d l k v k2 y z1 set) (bound s2 l2 h1 m1 g1 c2 set) (hU #"ylUnder A B Q1 R1 N X Q R C M Y O S W F E"))
			(str BACKIF " -> ylBack A B Q1 R1 C1 N X Q R C M Y O S F E c h m g e u w r d k2 y s2 l2")
			(named
				(let*
					((state-of (λ (n) (fst (fst (up n))))) (ev (λ (n) (fst (fst (state-of n))))) (pair (λ (n) (snd (fst (state-of n))))) (body (λ (n) (snd (state-of n))))
						(call (λ (n) (fst (fst (body n))))) (has (λ (n) (fst (snd (fst (body n)))))) (d-ev (λ (n) (snd (snd (fst (body n)))))) (above (λ (n) (snd (body n))))
						(l-hist (λ (n) (fst (fst (snd (fst (up n))))))) (k-hist (λ (n) (snd (fst (snd (fst (up n))))))) (low (λ (n) (snd (snd (fst (up n))))))
						(row (λ (n) (snd (fst (at n 1))))) (e (λ (n) (list 'Lsyl (inj V V V V (tr2 (fst (fst (at 1 1))) (fst (fst (snd (up 1)))))) (up (- n 1))))))
					(el `(Lsyl (bi1i (!! ylAnswersAt f j i n a t1 l1)) ,(snd (fst (snd 'Lid)))) (el-ex '(f j i n a t1 l1) (leaf
						(el (snd (call 1)) (el-ex '(b) (leaf
							(split (snd 'anr)
								`(Lmpd (Lsyl (yoHasI ,ans-end) ,(row 3)) (sylc ylOwnR ,h-own-n ,(snd 'anr)))
								(wits `((k3 ,wait-set))
									(let ((state (with-body (at 4 3) '(opsSym anr))))
										(uses '(o)
											`(Lsyl (!! ylAnsUp h1 m1 g1 b c2 j i n a o)
												(iand
													(iand (iand ,h-names ,(fst (call 4)))
														(iand (iand anr ,(or-in 'orld row-set (fst (at 4 2))))
															(Lsyl ylWaitReady (iand (iand ,h-names ,(defined (above 4))) (iand ,state anr)))))
													(iand ,(or-in 'orld ans-set (row 4)) ,(fst (snd (at 4 1))))))
											(let ((step (λ (n) `(sylc xElL (Lsyl xEq1 (opsSym ,(list 'Lsyl state (up (- n 4))))) ,(fst (at n 5))))))
												(note `(Lsyl (ylEvR ,at-set ,(pS V at-set)) ,(row 5))
													(wits `((r3 ,(vars 2)) (z2 ,(vars 2)) (w1 ,(pS V V nil-set)))
														(ex '(f o) `(iand (iand ,(step 9) (iand ,(at 9 6) (sylc xElL (Lsyl xEq2 ,(snd (e 9))) ,(snd (snd (at 9 1))))))
															,(split
																`(Lsyl (!! ylTurnTo s2 l2 o r3 hU)
																	(iand (iand (iand ,(ev 9) (iand (iand ,(pair 9) ,(l-hist 9))
																				(exp (Lsyl (ylByOf hU) (iand
																					(iand (iand (orrd ,(ex '(f) `(iand ,(at 10 9) ,(at 10 6)))) ,(d-ev 10))
																						(sylc xElL ,(cong2 (sym (at 10 9)) (snd (e 10))) ,(snd (snd (at 10 1)))))
																					(iand (iand (Lsyl ylHistHas (iand ,(k-hist 10) anr)) ,(low 10))
																						(Lsyl ylInAns (iand ,(at 10 9) (iand ,(has 10) ,(at 10 7))))))))))
																			(iand (mpbird (Lsyl congr_yl_rel ,(iands same same same same (sym (fst (e 9))))) ,(snd (at 9 5)))
																				(iand ,(at 9 8)
																					(Lsyl ylGoingS (iand (iand ,(above 9) ,(step 9))
																						(iand (orrd (iand ,(not-silent (at 9 6)) ,(at 9 7))) ,(at 9 8)))))))
																		,(snd (snd (up 9)))))
																'(orld anr)
																`(orrd (iand ,(fst 'anr) (iand ,(fst (snd 'anr)) (mpbid (Lsyl ylGoingC (iand ,same (iand ,same ,(at 10 7)))) ,(snd (snd 'anr)))))))))))))))))))))))))
		(theorem F ylBackTo ((A B Q1 R1 C1 N X Q R C M Y O S W F E class) (c h m g e u w r d l k v k2 y z1 set) (bound s2 l2 h1 m1 g1 c2 f o set) (hU #"ylUnder A B Q1 R1 N X Q R C M Y O S W F E"))
			(str BACKIF " -> " BACK) '(!! ylBackOf s2 l2 h1 m1 g1 c2 hU))
		# 1 step of B before that answer
		(def F local ylBbGo ((A B M Q1 R1 C1 Q R C Y O S F class) (e u h1 m1 g1 c2 d l k y set) (dummy v s2 l2 k2 z1 set)) wff
			(str "E. v E. s2 E. l2 E. k2 E. z1 (((y = pr s2 l2 /\\ yl_low O S v) /\\ (" (hist "v" "l" "l2") " /\\ " (hist "v" "k" "k2") ")) /\\ (z1 = pr s2 k2 /\\ (z1 ec. " ANSL " \\/ (pr (pr e u) l2 e. " Kf " /\\ ylGoing " Tl " " Kl " " ANSL " (pr d mz) s2 k2))))"))
		(theorem F ylBbSTo ((A B Q1 R1 C1 N X Q R C M Y O S W F E class) (c h m g e u y y2 h1 m1 g1 c2 w r d s l k set) (hU #"ylUnder A B Q1 R1 N X Q R C M Y O S W F E"))
			(str "((yl_eventOf Q1 R1 e /\\ (y = pr s l /\\ pr (pr e u) l e. " Kf ")) /\\ ((io_has r d /\\ yl_eventOf Q R d) /\\ (ylGoing " Tu " " Ku " " Zu " (pr e mz) w r /\\ ylGoing " Tl " " Kl " " ANSL " (pr d mz) s k))) /\\ iterEdge y y2 (run_step " Tl ") -> ylBbGo A B M Q1 R1 C1 Q R C Y O S F e u h1 m1 g1 c2 d l k y2")
			(named
				(let*
					((ev (λ (n) (fst (fst (fst (up n)))))) (pair (λ (n) (snd (fst (fst (up n)))))) (has (λ (n) (fst (fst (snd (fst (up n))))))) (d-ev (λ (n) (snd (fst (snd (fst (up n)))))))
						(above (λ (n) (fst (snd (snd (fst (up n))))))) (below (λ (n) (snd (snd (snd (fst (up n))))))) (step (λ (n) (fst (snd (at n 1))))) (low (λ (n) `(Lsyl ylLowStep ,(step n)))))
					(uses '(v s2 l2) `(Lsyl (!! ylRunE v s2 l2) (iand (iand ,(defined (below 0)) ,(fst (pair 0))) anr))
						(uses '(k2) '(La1i (ax_mp tru (!! ylHistE k2)))
							(wits `((z1 ,(vars 2)))
								(ex '(v s2 l2 k2 z1) `(iand (iand (iand ,(fst (at 3 1)) ,(low 3)) (iand ,(snd (snd (at 3 1))) ,(at 3 2))) (iand anr
									,(split `(Lsyl ylGoingS (iand (iand ,(below 3) ,(step 3)) (iand ,(at 3 2) ,(at 3 3)))) '(orld anr)
										(wits `((w1 ,(pS V nil-set)))
											`(orrd (iand
												(Lsyl (ylAddLow hU) (iand (iand (iand ,(ev 5) ,(kept (above 5))) (iand ,(snd (pair 5)) ,(snd (snd (at 5 1)))))
													(exp (Lsyl (ylByOf hU) (iand
														(iand (iand (orld ,(at 6 5)) ,(d-ev 6)) (sylc xElL (Lsyl xEq1 ,(sym (at 6 5))) ,(kept (at 6 4))))
														(iand (iand (Lsyl ylHistHas (iand ,(at 6 2) anr)) ,(low 6)) (Lsyl ylInOf (iand ,(at 6 5) ,(has 6)))))))))
												,(at 5 4))))))))))))))
		(theorem F ylBbS ((A B Q1 R1 C1 N X Q R C M Y O S W F E class) (c h m g e u y y2 set) (hU #"ylUnder A B Q1 R1 N X Q R C M Y O S W F E"))
			(str "(yl_eventOf Q1 R1 e /\\ " (JB 'y) ") /\\ iterEdge y y2 (run_step " Tl ") -> y2 ec. " Zf " \\/ (" (JA 'y2) " \\/ " (JB 'y2) ")")
			(named (el (snd 'anl) (el-ex '(s l h1 m1 g1 c2 w r d k) (leaf
				(let*
					((ev (λ (n) (fst (fst (up n))))) (pair (λ (n) (fst (at n 1)))) (call (λ (n) (fst (fst (snd (at n 1)))))) (known (λ (n) (snd (fst (snd (at n 1))))))
						(above (λ (n) (fst (snd (snd (at n 1)))))) (new (λ (n) (fst (at n 2)))) (z-is (λ (n) (fst (snd (at n 2))))))
					(uses '(v s2 l2 k2 z1) `(Lsyl (ylBbSTo hU) (iand (iand (iand ,(ev 1) ,(pair 1)) (iand ,(known 1) ,(snd (snd (at 1 1))))) ,(snd (up 1))))
						(split (snd (snd 'anr))
							(uses '(f o)
								`(Lsyl (!! ylBackTo s2 l2 h1 m1 g1 c2 f o hU) (iand
									(iand (iand (iand ,(ev 3) ,(snd (pair 3))) (iand (iand ,(call 3) ,(known 3)) ,(above 3))) (iand ,(snd (new 3)) ,(snd (fst (new 3)))))
									(iand (iand ,(z-is 3) anr) ,(fst (fst (new 3))))))
								`(Lsyl (orim2 orl) ,(split (snd 'anr) '(orld anr)
									`(orrd ,(ex '(s2 l2 o) (put-as 'r3 (vars 2)
										`(iand (iand ,(fst (fst (new 6))) ,(fst (at 6 5))) (iand ,(fst (snd (at 6 5))) (mpbird (Lsyl ylGoingC (iand ,same (iand ,same anr))) ,(snd (snd (at 6 5))))))))))))
							`(orrd (orrd ,(ex '(s2 l2 h1 m1 g1 c2 w r d k2)
								`(iand (iand ,(fst (fst (new 3))) ,(fst 'anr)) (iand (iand ,(call 3) ,(known 3)) (iand ,(above 3) ,(snd 'anr)))))))))))))))

		# 1 step of both between the calls of N
		(def F local ylBaGo ((A B Q1 R1 C1 N X Q R C M Y O S F E class) (c h m g e u l t r y set) (dummy v s2 l2 o r2 set)) wff
			(str "E. v E. s2 E. l2 E. o E. r2 ((y = pr s2 l2 /\\ (pr t (pr v o) e. " Tu " /\\ yl_low O S v)) /\\ ((" (hist "v" "l" "l2") " /\\ " (hist "v" "r" "r2") ") /\\ (y ec. " Zf " \\/ " (BaAt "s2" "l2" "o" "r2") ")))"))
		(theorem F ylBaSTo ((A B Q1 R1 C1 N X Q R C M Y O S W F E class) (c h m g e u y y2 t r set) (bound s l set) (hU #"ylUnder A B Q1 R1 N X Q R C M Y O S W F E"))
			(str "((yl_eventOf Q1 R1 e /\\ " (BaAt "s" "l" "t" "r") ") /\\ y = pr s l) /\\ iterEdge y y2 (run_step " Tl ") -> ylCallB A B Q1 R1 C1 N X Q R C M Y O S F E c h m g e t r s \\/ ylBaGo A B Q1 R1 C1 N X Q R C M Y O S F E c h m g e u l t r y2")
			(named
				(let*
					((state-of (λ (n) (fst (fst (up n))))) (ev (λ (n) (fst (state-of n)))) (pair (λ (n) (fst (snd (state-of n))))) (rel (λ (n) (fst (snd (snd (state-of n)))))) (above (λ (n) (snd (snd (snd (state-of n))))))
						(y-is (λ (n) (snd (fst (up n)))))
						(both (λ (n) `(iand (iand ,h-names ,(rel n)) ,(defined (above n)))))
						(enter (λ (n) `(orld (Lsyl (!! ylBaEnterTo s l hU) (iand (iand ,(ev n) (iand ,(pair n) ,(above n))) (iand anr ,(y-is n))))))))
					(el `(Lsyl yl_relGo ,(both 0)) (el-or
						(leaf (enter 1))
						(leaf (uses '(v s2 l2) `(Lsyl (!! ylRunE v s2 l2) (iand (iand anr ,(y-is 1)) ,(snd (up 1))))
							(el `(Lsyl (!! yl_relTo o) (iand ,(both 2) ,(fst (snd 'anr)))) (el-or
								(leaf (enter 3))
								(el-and (el-ex '(o) (leaf
									(uses '(r2) '(La1i (ax_mp tru (!! ylHistE r2)))
										(wits `((z1 ,(vars 2)))
											`(orrd ,(ex '(v s2 l2 o r2) `(iand (iand ,(fst (at 6 2)) (iand ,(fst (at 6 4)) ,(at 6 3)))
												(iand (iand ,(snd (snd (at 6 2))) ,(at 6 5))
													(Lsyl (!! ylTurnTo s2 l2 o r2 hU)
														(iand
															(iand
																(iand ,(ev 6) (iand (iand ,(pair 6) ,(snd (snd (at 6 2))))
																	(exp (orld (iand (Lsyl ylHistHas (iand ,(at 7 5) anr)) ,(at 7 3))))))
																(iand ,(snd (at 6 4)) (iand ,(at 6 6)
																	(Lsyl ylGoingS (iand (iand ,(above 6) ,(fst (at 6 4))) (iand ,(at 6 5) ,(at 6 6)))))))
															,(fst (at 6 2))))))))))))))))))))))
		(theorem F ylBaS ((A B Q1 R1 C1 N X Q R C M Y O S W F E class) (c h m g e u y y2 set) (hU #"ylUnder A B Q1 R1 N X Q R C M Y O S W F E"))
			(str "(yl_eventOf Q1 R1 e /\\ " (JA 'y) ") /\\ iterEdge y y2 (run_step " Tl ") -> y2 ec. " Zf " \\/ (" (JA 'y2) " \\/ " (JB 'y2) ")")
			(named (el (snd 'anl) (el-ex '(s l t r) (leaf
				(split `(Lsyl (!! ylBaSTo s l hU) (iand (iand (iand ,(fst (fst (up 1))) (iand ,(snd (fst 'anr)) ,(snd 'anr))) ,(fst (fst 'anr))) ,(snd (up 1))))
					`(Lsyl (ylBbS hU) (iand (iand ,(fst (fst (up 2))) (Lsyl (!! ylCallTo s l) (iand (iand ,(fst (fst (at 2 1))) ,(snd (fst (at 2 1)))) anr))) ,(snd (up 2))))
					(uses '(v s2 l2 o r2) 'anr
						`(Lsyl (orim2 orl) ,(split (snd (snd 'anr)) '(orld anr)
							`(orrd ,(ex '(s2 l2 o r2) `(iand (iand ,(fst (fst (at 4 3))) ,(fst 'anr)) ,(snd 'anr)))))))))))))

		# in both places it is defined, and its history is explained
		(def F local ylFine ((T K V Y class) (dummy s l set)) wff #"E. s E. l ((Y = pr s l /\ ~ run_ub T s) /\ pr V l e. K)")
		(theorem F ylBbOk ((A B Q1 R1 C1 N X Q R C M Y O S F E class) (c h m g e u y set)) (str (JB 'y) " -> ylFine " Tl " " Kf " (pr e u) y")
			(named (el-ex '(s l h1 m1 g1 c2 w r d k) (ex '(s l)
				`(iand (iand ,(fst (fst 'Lid)) ,(defined (snd (snd (snd 'Lid))))) ,(snd (fst 'Lid)))))))
		(theorem F ylBaOk ((A B Q1 R1 C1 N X Q R C M Y O S W F E class) (c h m g e u y set) (hU #"ylUnder A B Q1 R1 N X Q R C M Y O S W F E"))
			(str "yl_eventOf Q1 R1 e /\\ " (JA 'y) " -> ylFine " Tl " " Kf " (pr e u) y")
			(named (el 'anr (el-ex '(s l t r) (leaf
				(let ((pair (λ (n) (fst (at n 1)))) (above (λ (n) (snd (snd (at n 1))))))
					(split `(Lsyl yl_relGo (iand (iand ,h-names ,(fst (snd 'anr))) ,(defined (above 1))))
						`(Lsyl ylBbOk (Lsyl (!! ylBaEnter s l hU) (iand (iand ,(fst (up 2)) (iand ,(snd (pair 2)) ,(above 2))) (iand anr ,(fst (pair 2))))))
						(ex '(s l) `(iand (iand ,(fst (pair 2)) anr) ,(snd (pair 2)))))))))))

		(def F local ylBs ((B N M X Q R T K Z P U L E D V W class) (dummy y set)) class
			#"{y | y ec. E \/ (ylBa B N M T K Z D V W y \/ ylBb N X Q R T K Z P U L D V W y)}")
		(define Bs (str "(ylBs B N M X Q R " Tu " " Ku " " Zu " (yl_lo A B M) " Tl " " Kl " " Zf " " Kf " (pr e u) (pr e mz))"))
		(theorem F ylBaC ((B N M T K Z D V W Y J class)) #"Y = J -> (ylBa B N M T K Z D V W Y <-> ylBa B N M T K Z D V W J)" (proof (by congr)))
		(theorem F ylBbC ((N X Q R T K Z P U L D V W Y J class)) #"Y = J -> (ylBb N X Q R T K Z P U L D V W Y <-> ylBb N X Q R T K Z P U L D V W J)" (proof (by congr)))
		(theorem F ylBsAt ((B N M X Q R T K Z P U L E D V W class) (y set))
			#"y ec. ylBs B N M X Q R T K Z P U L E D V W <-> y ec. E \/ (ylBa B N M T K Z D V W y \/ ylBb N X Q R T K Z P U L D V W y)"
			'(!! mBeta z (oreqd xClel (oreqd (Lsyl ylBaC (bi2i mSetEq)) (Lsyl ylBbC (bi2i mSetEq))))))
		(theorem F ylBsS ((A B Q1 R1 C1 N X Q R C M Y O S W F E class) (c h m g e u y y2 set) (hU #"ylUnder A B Q1 R1 N X Q R C M Y O S W F E"))
			(str "(yl_eventOf Q1 R1 e /\\ y ec. " Bs ") /\\ iterEdge y y2 (yl_off (run_step " Tl ") " Zf ") -> y2 ec. " Bs)
			(note '(Lsyl (bi1i ylOffAt) anr)
				`(Lsyl (bi2i ylBsAt) ,(split `(Lsyl (bi1i ylBsAt) ,(snd (fst (up 1)))) `(sylc absurd ,(snd (at 2 1)) anr)
					(split 'anr
						`(Lsyl (ylBaS hU) (iand (iand ,(fst (fst (up 3))) anr) ,(fst (at 3 1))))
						`(Lsyl (ylBbS hU) (iand (iand ,(fst (fst (up 3))) anr) ,(fst (at 3 1)))))))))
		(theorem F ylBsUntil ((A B Q1 R1 C1 N X Q R C M Y O S W F E class) (c h m g e u y set) (hU #"ylUnder A B Q1 R1 N X Q R C M Y O S W F E"))
			(str "yl_eventOf Q1 R1 e /\\ y ec. " Bs " -> yl_until " Tl " " Kf " " Zf " (pr e u) y")
			(named `(Lsyl (bi2i (!! ylUntilAt x1 y1 s l)) @ !! iald x1 @ !! iald y1 @ exp @ exp
				,(split `(Lsyl (bi1i ylBsAt) (Lsyl (!! ioInd v w (ylBsS hU)) (iand (iand ,(fst (up 2)) (mpbird (Lsyl xClel ,(set-eq (at 2 1))) ,(snd (up 2)))) anr)))
					'(orld anr)
					`(orrd ,(split 'anr `(Lsyl (ylBaOk hU) (iand ,(fst (up 4)) anr)) '(Lsyl ylBbOk anr)))))))

		# from the entry of the block
		(theorem F ylGoingSt ((T K Z V L class) (t s set)) #"t = s /\ ylGoing T K Z V s L -> ylGoing T K Z V t L"
			(named `(iand (iand (mpbird (noteqd (Lsyl ylUbC anl)) ,(fst (fst 'anr))) ,(snd (fst 'anr)))
				(!! iald x1 @ !! iald z1 @ exp (Lmpd (mEqTrd anr (Lsyl xEq1 ,(fst 'anl))) (Lsyl (!! eal z1) (Lsyl (!! eal x1) ,(snd (snd 'anl)))))))))
		(theorem F ylBaDef ((A B Q1 R1 C1 N X Q R C M Y O S W F E class) (c h m g e u y s l set) (hU #"ylUnder A B Q1 R1 N X Q R C M Y O S W F E"))
			(str "(yl_eventOf Q1 R1 e /\\ " (JA 'y) ") /\\ y = pr s l -> ~ run_ub " Tl " s")
			(named (el '(Lsyl (ylBaOk hU) anl) (el-ex '(s1 l1) (leaf
				`(mpbid (noteqd (Lsyl ylUbC ,(fst (inj V V V V (tr2 (fst (fst 'anr)) (snd (up 1))))))) ,(snd (fst 'anr))))))))
		(theorem F ylBaRun ((A B Q1 R1 C1 N X Q R C M Y O S W F E class) (c h m g e u y y2 set) (hU #"ylUnder A B Q1 R1 N X Q R C M Y O S W F E"))
			(str "(yl_eventOf Q1 R1 e /\\ " (JA 'y) ") /\\ iterEdge y y2 (run_step " Tl ") -> yl_until " Tl " " Kf " " Zf " (pr e u) y2")
			`(Lsyl (ylBsUntil hU) (iand ,(fst 'anl) (Lsyl (bi2i ylBsAt) (ylBaS hU)))))
		(theorem F ylBaStartTo ((A B P2 N1 Q1 R1 C1 N X Q R C M Y O S V F E class) (u l set) (bound b c h m g j e s set)
				(names #"yl_names A B N X Q R M Y O S") (only #"ylOnly B N") (plain #"yl_plain P2")
				(upper #"yl_noTrap (yl_up A N M) (yl_upStep A N X Q R M Y O S) P2 N1 Q1 R1 (yl_cause Q1 R1 C1) V (yl_or F E)"))
			(str "(((pr b (pr (yb_types g) c) e. N1 /\\ (yl_fun g /\\ yo_enters P2 b g j)) /\\ (pr c (pr (yl_at h m g) e) e. yl_among Q1 V /\\ yl_ready (yl_lo A B M) R1 c (pr h m) g)) /\\ pr u l e. " Kf ") /\\ s = yo_state h m g j -> yl_eventOf Q1 R1 e /\\ " (BaAt "s" "l" "s" "mz"))
			(named
				(let*
					((call (λ (n) (fst (fst (up n))))) (event (λ (n) `(Lsyl (ylEvQ ,at-set) (Lsyl (!! ylAmongK w1 (xSetP ,V (xSetP ,at-set ,V))) ,(fst (snd (call n))))))) (fun (λ (n) (fst (snd (fst (call n)))))) (enters (λ (n) (snd (snd (fst (call n)))))))
					`(iand ,(event 0)
						,(note
							`(Lsyl (!! ylDoes0 b c h m g j e s) (iand (La1i upper) (iand
								(iand
									(iand ,(fst (call 0)) (iand ,(fst (snd (call 0))) (Lsyl ylReadyUp (iand (La1i (iani (ax_mp names anl) only)) ,(snd (snd (call 0)))))))
									(iand (La1i ylFreeNils) (Lsyl ylFreeOne ,(event 0))))
								anr)))
							`(iand (Lsyl (ylOwnsE xSetS) (iand (La1i (ax_mp yl_ownsCause yl_ownsFree)) (iand ,(snd (fst (up 1))) ,(event 1))))
								(iand
									(Lsyl ylRelI (iand (iand ,(snd (up 1)) ,(snd (up 1))) (iand ,(fun 1)
										(Lsyl ylTwinB ,(wits `((s2 ,types-set)) `(sylc (!! ylPlainE b0 s0 k0 j0 c1) (La1i plain) (sylc xElL (Lsyl xEq2 (Lsyl xEq1 (opsSym anr))) ,(enters 2))))))))
									anr)))))))
		(theorem F ylBaStart ((A B P2 N1 Q1 R1 C1 N X Q R C M Y O S V F E class) (u l y set) (bound b c h m g j e s set)
				(names #"yl_names A B N X Q R M Y O S") (only #"ylOnly B N") (plain #"yl_plain P2")
				(upper #"yl_noTrap (yl_up A N M) (yl_upStep A N X Q R M Y O S) P2 N1 Q1 R1 (yl_cause Q1 R1 C1) V (yl_or F E)"))
			(str "((((pr b (pr (yb_types g) c) e. N1 /\\ (yl_fun g /\\ yo_enters P2 b g j)) /\\ (pr c (pr (yl_at h m g) e) e. yl_among Q1 V /\\ yl_ready (yl_lo A B M) R1 c (pr h m) g)) /\\ pr u l e. " Kf ") /\\ s = yo_state h m g j) /\\ y = pr s l -> yl_eventOf Q1 R1 e /\\ " (JA 'y))
			(named `(iand (Lsyl anl (Lsyl (!! ylBaStartTo b c h m g j e s names only plain upper) anl))
				,(ex '(s) (put-as 'l1 V (put-as 't V (put-as 'r nil-set
					(let ((known `(Lsyl anr (Lsyl (!! ylBaStartTo b c h m g j e s names only plain upper) ,(fst (up 3))))))
						`(iand
							(iand (mEqTrd ,(snd (up 3)) (Lsyl xEq2 ,(sym (at 3 1)))) (sylc xElL (Lsyl xEq2 ,(sym (at 3 1))) ,(fst known)))
							(iand (mpbird (Lsyl congr_yl_rel ,(iands same same same (at 3 2) same)) ,(fst (snd known)))
								(mpbird (Lsyl ylGoingC (iand ,same (iand ,same ,(at 3 3)))) (Lsyl ylGoingSt (iand ,(at 3 2) ,(snd (snd known)))))))))))))))
		(theorem F pub yl_noTrapBelow ((A B P2 N1 Q1 R1 C1 N X Q R C M Y O S V W F E class) (bound b s c x e set)
				(names #"yl_names A B N X Q R M Y O S") (only #"A. b (yl_has B b -> E. s E. c pr b (pr s c) e. N)") (plain #"yl_plain P2")
				(own1 #"yl_ownEvents Q1 R1 (yl_or Q O) (yl_or R S)") (own2 #"yl_ownEvents Q R O S")
				(calls #"A. c A. x A. e (pr c (pr x e) e. Q -> e ec. W \/ e ec. E)")
				(upper #"yl_noTrap (yl_up A N M) (yl_upStep A N X Q R M Y O S) P2 N1 Q1 R1 (yl_cause Q1 R1 C1) V (yl_or F E)")
				(lower #"yl_noTrap (yl_lo A B M) (yl_loStep A B M Y O S) B N Q R (yl_cause Q R C) W F"))
			#"yl_noTrap (yl_lo A B M) (yl_loStep A B M Y O S) P2 N1 Q1 R1 (yl_cause Q1 R1 (yl_via C1 Q R C)) V F"
			(let
				((below '(iani (iani names (iani own1 own2)) (iani lower calls))) (at-start (λ (x) `(Lsyl (!! ylBaStart b1 c1 h1 m1 g1 j1 e1 s1 names only plain upper) (iand ,(up 1) ,x)))))
				(named (foldr (λ (x p) `(!! ax_gen ,x ,p))
					`(iand ,(wits `((x1 ,(vars 2))) `(Lsyl (ylBaDef ,below) (iand ,(at-start 'anr) anr)))
						(!! iald x1 @ !! iald y1 @ exp (Lsyl (ylBaRun ,below) (iand ,(at-start (fst 'anr)) ,(snd 'anr)))))
					'(b1 c1 h1 m1 g1 j1 e1 u1 l1 s1)))))

		# The same without a claim about F: F and E are empty, and W has all events
		(def F local ylEvery ((dummy e set)) class #"{e | T.}")
		(theorem F ylFreeC ((K A B class)) #"A = B -> yl_free K A = yl_free K B" (proof (by congr)))
		(theorem F ylEveryIn ((e set)) #"e ec. ylEvery" (named '(ax_mp tru (bi2i (!! mBeta x (La1i Lbiid))))))
		(theorem F ylOrMz () #"yl_or mz mz = mz"
			(named '(ax_mp tru (Lsyl (bi2i (!! df_cleq w)) (!! iald w (La1i (ibii (Lsyl (eori Lid Lid) (bi1i ylOrC)) (Lsyl (bi2i ylOrC) orl))))))))
		(define F (own-congr F '((yl_does 7 #t))))
		(define (free-of k) `(ax_mp (iani mEqId (iani mEqId (iani mEqId (iani mEqId (iani mEqId (iani mEqId ,k)))))) ylc_yl_does))
		(theorem F ylFreeTo ((P T P2 N Q R K class)) #"yl_does P T P2 N Q R K -> yl_noTrap P T P2 N Q R K ylEvery mz" `(Lsyl (bi2i ,(free-of 'ylFreeMz)) yl_doesOnly))
		(theorem F ylFreeTo2 ((P T P2 N Q R K class)) #"yl_does P T P2 N Q R K -> yl_noTrap P T P2 N Q R K ylEvery (yl_or mz mz)"
			`(Lsyl (bi2i ,(free-of '(ax_mp ylOrMz (Lsyl (mEqTrd Lid (La1i ylFreeMz)) ylFreeC)))) yl_doesOnly))
		(theorem F ylAmongAll ((P T P2 N Q R K class)) #"yl_does P T P2 N (yl_among Q ylEvery) R K -> yl_does P T P2 N Q R K"
			(let ((names '(b1 c1 h1 m1 g1 j1 e1 u1 l1 s1)) (q 'anr))
				(named (foldr (λ (x p) `(!! iald ,x ,p))
					`(exp (Lmpd (iand (iand (iand ,(fst (fst (fst q))) (iand (Lsyl (ylAmongI ,at-set) (iand ,(fst (snd (fst (fst q)))) (La1i ylEveryIn))) ,(snd (snd (fst (fst q)))))) ,(snd (fst q))) ,(snd q))
						,(all-of names 'anl)))
					names))))
		(theorem F ylFreeFrom ((P T P2 N Q R K class)) #"yl_noTrap P T P2 N Q R K ylEvery mz -> yl_does P T P2 N Q R K" `(Lsyl ylAmongAll (bi1i ,(free-of 'ylFreeMz))))
		(theorem F pub yl_doesBelow ((A B P2 N1 Q1 R1 C1 N X Q R C M Y O S class) (bound b s c set)
				(names #"yl_names A B N X Q R M Y O S") (only #"A. b (yl_has B b -> E. s E. c pr b (pr s c) e. N)") (plain #"yl_plain P2")
				(own1 #"yl_ownEvents Q1 R1 (yl_or Q O) (yl_or R S)") (own2 #"yl_ownEvents Q R O S")
				(upper #"yl_does (yl_up A N M) (yl_upStep A N X Q R M Y O S) P2 N1 Q1 R1 (yl_cause Q1 R1 C1)")
				(lower #"yl_does (yl_lo A B M) (yl_loStep A B M Y O S) B N Q R (yl_cause Q R C)"))
			#"yl_does (yl_lo A B M) (yl_loStep A B M Y O S) P2 N1 Q1 R1 (yl_cause Q1 R1 (yl_via C1 Q R C))"
			(named '(ax_mp (!! yl_noTrapBelow b s c x1 e1 names only plain own1 own2 (!! ax_gen c (!! ax_gen x1 (!! ax_gen e1 (La1i (ax_mp ylEveryIn orl))))) (ax_mp upper ylFreeTo2) (ax_mp lower ylFreeTo)) ylFreeFrom)))
))
