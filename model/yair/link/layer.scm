# A library P2 whose calls another one, B, answers: how the history of the open program, that of the linked one and that of B grow together
(define-library (model yair link layer)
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
		(define F (unit "model/yair/link/layer"))
		(import-unit F model/yair/link/notrap:F)
		(define (str . xs) (foldr string-append "" xs))
		(define (sym p) `(opsSym ,p))
		# T is at s with the history L, not in Z, and its next steps stay explained until it is
		(def F local ylGoing ((T K Z V class) (s set) (L class) (dummy x z set)) wff
			#"(~ run_ub T s /\ pr V L e. K) /\ A. x A. z (x = pr s L -> iterEdge x z (run_step T) -> yl_until T K Z V z)")
		# the history of the call of e, and maybe of its answer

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

		# Events of an interface, a call or an answer
		(define (event-eq p) `(Lsyl congr_yl_eventOf ,(iands same same p)))
		(theorem F ylEventsAt ((Q1 R1 Q R class) (e set) (bound f set)) #"yl_ownEvents Q1 R1 Q R -> yl_eventOf Q1 R1 e -> ~ yl_low Q R e"
			`(Lsyl (!! get f (bi1d (imeqd ,(event-eq '(bi2i mSetEq))
				(noteqd (oreqd (oreqd (Lsyl Teqeq1 (bi2i mSetEq)) (Lsyl congr_yl_sys (bi2i mSetEq))) ,(event-eq '(bi2i mSetEq))))))) Lid))
		(theorem F ylEvCall ((Q R class) (e set)) #"yl_eventOf Q mz e -> yl_eventOf Q R e" '(Lsyl rwJoin orl))
		(theorem F ylEvAns ((Q R class) (e set)) #"yl_eventOf mz R e -> yl_eventOf Q R e" '(Lsyl rwJoin orr))
		(theorem F ylEvQ0 ((Q X class) (c e set) (hx #"xSet X")) #"pr c (pr X e) e. Q -> yl_eventOf Q mz e" '(ylEvQ hx))
		(theorem F ylEvR0 ((R X Y class) (c e set) (hx #"xSet X") (hy #"xSet Y")) #"pr c (pr X (pr e Y)) e. R -> yl_eventOf mz R e" '(ylEvR hx hy))

		# From the call of e, with the history u above and l below, the open program has done r, and the linked one has the history k. An
		# answer g may come next
		(def F local ylNext ((R1 K1 K3 J E U R K class) (dummy g set)) wff
			#"(pr (pr E mz) R e. K1 -> pr (pr E U) (pr R K) e. J) /\ A. g (yl_eventOf mz R1 g /\ pr (pr g (pr E mz)) R e. K1 -> pr (pr g (pr E U)) K e. K3)")
		(theorem F ylNextE ((R1 K1 K3 J class) (e u r k g set))
			#"ylNext R1 K1 K3 J e u r k /\ (yl_eventOf mz R1 g /\ pr (pr g (pr e mz)) r e. K1) -> pr (pr g (pr e u)) k e. K3"
			(named (wits `((g1 ,V)) (let ((put (λ (p) `(sylc xElL (Lsyl xEq1 (Lsyl xEq1 ,p))))))
				(append (put 'anr) (list `(Lmpd (iand (mpbird ,(event-eq 'anr) ,(fst (snd 'anl))) ,(append (put (sym 'anr)) (list (snd (snd 'anl))))) ,(all-of '(g1) (snd (fst 'anl))))))))))
		(def F local ylTop ((P D class) (dummy q set)) wff #"E. q P = pr D q")
		(theorem F ylTopI ((p d r set)) #"p = pr d r -> ylTop p d" (named (put-as 'q1 V `(mEqTrd anl ,(sym (cong2 same 'anr))))))

		# What a proof has to say of the 3 relations, K1 of the open program, K2 of B and K3 of the linked one. J has <<e, u>, <r, l>> where
		# the open program runs, L has <<e, u>, <<p, l>, k>> where B does, k since the call that p has on top
		(define (at-j r l) (str "pr (pr E U) (pr " r " " l ") e. J"))
		(define (at-l p l k) (str "pr (pr E U) (pr (pr " p " " l ") " k ") e. L"))
		(define (next r l) (str "ylNext R1 K1 K3 J E U " r " " l))
		(define one-more (str "(" (at-l "P" "M" "K") " /\\ (yl_low O S V /\\ (" (hist "V" "M" "M2") " /\\ " (hist "V" "K" "K0") ")))"))
		(def F local ylStarts ((Q1 K1 K3 J E U M class)) wff
			(str "pr U M e. K3 /\\ yl_eventOf Q1 mz E -> (pr mz mz e. K1 /\\ pr (pr E mz) mz e. K1) /\\ " (at-j "mz" "M")))
		(def F local ylBelow ((Q K2 D class)) wff #"yl_eventOf Q mz D -> pr mz mz e. K2 /\ pr (pr D mz) mz e. K2")
		(def F local ylAbove ((R1 O S K1 K3 J E U R M V R2 M2 class)) wff
			(str "(" (at-j "R" "M") " /\\ yl_low O S V) /\\ (" (hist "V" "R" "R2") " /\\ " (hist "V" "M" "M2") ") -> " (next "R2" "M2")))
		(def F local ylAsks ((Q K1 J L E U R M D P class)) wff
			(str "(" (at-j "R" "M") " /\\ yl_eventOf Q mz D) /\\ (P = pr D R /\\ pr (pr E mz) P e. K1) -> " (at-l "P" "M" "mz")))
		(def F local ylRuns ((Q O S K2 L E U M K V M2 K0 P D class)) wff
			(str one-more " /\\ ((ylTop P D /\\ yl_eventOf Q mz D) /\\ pr (pr D mz) K0 e. K2) -> " (at-l "P" "M2" "K0")))
		(def F local ylGives ((R1 Q R O S K1 K2 K3 J L E U M K V M2 K0 P D N P2 class)) wff
			(str one-more " /\\ (((ylTop P D /\\ yl_eventOf Q mz D) /\\ P2 = pr N P) /\\ (yl_eventOf mz R N /\\ pr (pr N (pr D mz)) K0 e. K2)) -> " (next "P2" "M2")))
		(def F local ylHolds ((K3 J L E U R M K class)) wff
			(str "(" (at-j "R" "M") " -> pr (pr E U) M e. K3) /\\ (" (at-l "R" "M" "K") " -> pr (pr E U) M e. K3)"))
		(def F local ylAllows ((Q W K1 E R D C X P class)) wff #"pr C (pr X D) e. Q /\ (P = pr D R /\ pr (pr E mz) P e. K1) -> D e. W")
		(def F local ylTells ((Q1 R1 Q R O S W K1 K2 K3 J L class) (dummy e u r l d v s m k n p q x c set)) wff
			(str "A. e A. u A. l ylStarts Q1 K1 K3 J e u l /\\ (A. d ylBelow Q K2 d /\\ (A. e A. u A. r A. l A. v A. s A. m ylAbove R1 O S K1 K3 J e u r l v s m /\\ "
				"(A. e A. u A. r A. l A. d A. p ylAsks Q K1 J L e u r l d p /\\ (A. e A. u A. l A. k A. v A. m A. n A. p A. d ylRuns Q O S K2 L e u l k v m n p d /\\ "
				"(A. e A. u A. l A. k A. v A. m A. n A. p A. d A. x A. q ylGives R1 Q R O S K1 K2 K3 J L e u l k v m n p d x q /\\ "
				"(A. e A. u A. r A. l A. k ylHolds K3 J L e u r l k /\\ A. e A. r A. d A. c A. x A. p ylAllows Q W K1 e r d c x p))))))"))
		(define F (own-congr F '((ylStarts 7 #t) (ylBelow 3 #t) (ylAbove 13 #t) (ylAsks 10 #t) (ylRuns 14 #t) (ylGives 21 #t) (ylHolds 8 #t) (ylAllows 9 #t))))
		# the I-th of them, by CONG for the sets it takes after its KEPT classes
		(define (tell i cong kept names)
			(let ((n (length names)) (part (λ (p) (if (= i 7) (fold (λ (p s) `(Lsyl anr ,p)) p (iota 0 1 7)) (fst (fold (λ (p s) `(Lsyl anr ,p)) p (iota 0 1 i)))))))
				(named (wits (map (λ (x) (list x V)) names)
					`(mpbid (Lsyl ,cong ,(apply iands (append (map (λ (i) same) (iota 0 1 kept)) (map (λ (i) (at n i)) (iota 1 1 (+ n 1)))))) ,(all-of names (part (up n))))))))
		(theorem F ylStartsE ((Q1 R1 Q R O S W K1 K2 K3 J L class) (e u l set)) #"ylTells Q1 R1 Q R O S W K1 K2 K3 J L -> ylStarts Q1 K1 K3 J e u l" (tell 0 'ylc_ylStarts 4 '(e1 u1 l1)))
		(theorem F ylBelowE ((Q1 R1 Q R O S W K1 K2 K3 J L class) (d set)) #"ylTells Q1 R1 Q R O S W K1 K2 K3 J L -> ylBelow Q K2 d" (tell 1 'ylc_ylBelow 2 '(d1)))
		(theorem F ylAboveE ((Q1 R1 Q R O S W K1 K2 K3 J L class) (e u r l v s m set)) #"ylTells Q1 R1 Q R O S W K1 K2 K3 J L -> ylAbove R1 O S K1 K3 J e u r l v s m"
			(tell 2 'ylc_ylAbove 6 '(e1 u1 r1 l1 v1 s1 m1)))
		(theorem F ylAsksE ((Q1 R1 Q R O S W K1 K2 K3 J L class) (e u r l d p set)) #"ylTells Q1 R1 Q R O S W K1 K2 K3 J L -> ylAsks Q K1 J L e u r l d p" (tell 3 'ylc_ylAsks 4 '(e1 u1 r1 l1 d1 p1)))
		(theorem F ylRunsE ((Q1 R1 Q R O S W K1 K2 K3 J L class) (e u l k v m n p d set)) #"ylTells Q1 R1 Q R O S W K1 K2 K3 J L -> ylRuns Q O S K2 L e u l k v m n p d"
			(tell 4 'ylc_ylRuns 5 '(e1 u1 l1 k1 v1 m1 n1 p1 d1)))
		(theorem F ylGivesE ((Q1 R1 Q R O S W K1 K2 K3 J L class) (e u l k v m n p d x q set)) #"ylTells Q1 R1 Q R O S W K1 K2 K3 J L -> ylGives R1 Q R O S K1 K2 K3 J L e u l k v m n p d x q"
			(tell 5 'ylc_ylGives 10 '(e1 u1 l1 k1 v1 m1 n1 p1 d1 x1 y1)))
		(theorem F ylHoldsE ((Q1 R1 Q R O S W K1 K2 K3 J L class) (e u r l k set)) #"ylTells Q1 R1 Q R O S W K1 K2 K3 J L -> ylHolds K3 J L e u r l k" (tell 6 'ylc_ylHolds 3 '(e1 u1 r1 l1 k1)))
		(theorem F ylAllowsE ((Q1 R1 Q R O S W K1 K2 K3 J L X class) (e r d c p set) (hX #"xSet X")) #"ylTells Q1 R1 Q R O S W K1 K2 K3 J L -> ylAllows Q W K1 e r d c X p"
			(named (wits `((e1 ,V) (r1 ,V) (d1 ,V) (c1 ,V) (x1 hX) (p1 ,V))
				`(mpbid (Lsyl ylc_ylAllows ,(apply iands (append (list same same same) (map (λ (i) (at 6 i)) (iota 1 1 7))))) ,(all-of '(e1 r1 d1 c1 x1 p1) (fold (λ (p s) `(Lsyl anr ,p)) (up 6) (iota 0 1 7)))))))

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


		(def F local ylUnder ((A B Q1 R1 N X Q R M Y O S W K1 K2 K3 J L class)) wff
			#"(yl_names A B N X Q R M Y O S /\ yl_ownEvents Q R O S) /\ (yl_does (yl_lo A B M) (yl_loStep A B M Y O S) B N (yl_among Q W) R K2 /\ ylTells Q1 R1 Q R O S W K1 K2 K3 J L)")
		(define h-names '(La1i (ax_mp hU (Lsyl anl anl))))
		(define h-plain (snd (fst h-names)))
		(define h-own-n (fst (snd (snd h-names))))
		(define h-own '(La1i (ax_mp hU (Lsyl anr anl))))
		(define h-does '(La1i (ax_mp hU (Lsyl anl anr))))
		(define (told rule) `(La1i (ax_mp (ax_mp hU (Lsyl anr anr)) ,rule)))
		(define (not-silent event) `(Lsyl ylNotLow (Lmpd ,event (Lsyl (!! ylEventsAt f0) ,h-own))))

		# The linked program B with A, and the open one A, before the answer of the call of e that c, h, m and g describe
		(define Tu "(yl_upStep A N X Q R M Y O S)")
		(define Tl "(yl_loStep A B M Y O S)")
		(define Zu "(yl_answers (yl_up A N M) R1 K1 c h m g (pr e mz))")
		(define Zf "(yl_answers (yl_lo A B M) R1 K3 c h m g (pr e u))")
		(define ANSL "(yl_answers (yl_lo A B M) R K2 c2 h1 m1 g1 (pr d mz))")
		# where the linked one may be: at a state related to one of the open program, or in B after a call of N
		(def F local ylBa ((B N M T K Z D V W Y class) (dummy s l t r set)) wff
			#"E. s E. l E. t E. r ((Y = pr s l /\ pr V (pr r l) e. D) /\ (yl_rel B N M t s /\ ylGoing T K Z W t r))")
		(def F local ylBb ((N X Q T K Z P R U L D V W Y class) (dummy s l h m g c w r d k set)) wff
			#"E. s E. l E. h E. m E. g E. c E. w E. r E. d E. k ((Y = pr s l /\ pr V (pr (pr r l) k) e. D) /\ ((ylCall N X h m g w c /\ (ylTop r d /\ yl_eventOf Q mz d)) /\ (ylGoing T K Z W w r /\ ylGoing U L (yl_answers P R L c h m g (pr d mz)) (pr d mz) s k)))")
		(define (JA y) (str "ylBa B N M " Tu " K1 " Zu " J (pr e u) (pr e mz) " (symbol->string y)))
		(define (JB y) (str "ylBb N X Q " Tu " K1 " Zu " (yl_lo A B M) R " Tl " K2 L (pr e u) (pr e mz) " (symbol->string y)))
		# the 2 states of `ylBa`, explicit
		(define (BaAt s l t r) (str "(pr (pr e u) (pr " r " " l ") e. J /\\ (yl_rel B N M " t " " s " /\\ ylGoing " Tu " K1 " Zu " (pr e mz) " t " " r "))"))

		# after a step of the open program the linked one, related to it, is before the answer or at it
		(theorem F ylTurnAt ((A B Q1 R1 N X Q R M Y O S W K1 K2 K3 J L class) (c h m g e u y z s k t r set) (hU #"ylUnder A B Q1 R1 N X Q R M Y O S W K1 K2 K3 J L"))
			(str "((ylNext R1 K1 K3 J e u r k /\\ yl_rel B N M t s) /\\ (z = pr t r /\\ y = pr s k)) /\\ z ec. " Zu " -> y ec. " Zf)
			(named (el '(Lsyl (bi1i (!! ylAnswersAt f j i n a t1 l1)) anr) (el-ex '(f j i n a t1 l1) (leaf
				(let ((e (inj V V V V (tr2 (fst (fst (at 1 1))) (fst (snd (fst (up 1))))))) (row (snd (fst (at 1 1)))))
					`(Lsyl (bi2i (!! ylAnswersAt f j i n a s2 l2)) ,(ex '(f j i n a) (put-as 's2 V (put-as 'l2 V
						(let ((of (λ (p) (list 'Lsyl p (up 2)))))
							`(iand (iand (mEqTrd ,(snd (snd (fst (up 3)))) ,(sym (cong2 (at 3 2) (at 3 3)))) ,(of row))
								(iand
									(Lsyl ylBackDown (iand ,(fst h-names) (iand ,(of (fst (snd 'anr)))
										(mpbird (Lsyl congr_yl_rel ,(iands same same same (of (fst e)) (at 3 2))) ,(snd (fst (fst (up 3))))))))
									(sylc xElL (Lsyl xEq2 ,(sym (at 3 3))) (Lsyl ylNextE (iand ,(fst (fst (fst (up 3)))) (iand (Lsyl (ylEvR0 ,at-set ,(pS V at-set)) ,(of row))
										(sylc xElL (Lsyl xEq2 ,(of (snd e))) ,(of (snd (snd 'anr)))))))))))))))))))))
		(theorem F ylTurnTo ((A B Q1 R1 N X Q R M Y O S W K1 K2 K3 J L class) (c h m g e u y z set) (bound s k t r set) (hU #"ylUnder A B Q1 R1 N X Q R M Y O S W K1 K2 K3 J L"))
			(str "(ylNext R1 K1 K3 J e u r k /\\ (yl_rel B N M t s /\\ (z = pr t r /\\ (z ec. " Zu " \\/ ylGoing " Tu " K1 " Zu " (pr e mz) t r)))) /\\ y = pr s k -> y ec. " Zf " \\/ " (BaAt "s" "k" "t" "r"))
			(named (let ((may (λ (d) (fst (fst (up d))))) (rel (λ (d) (fst (snd (fst (up d)))))))
				(split (snd (snd (snd 'anl)))
					`(orld (Lsyl (ylTurnAt hU) (iand (iand (iand ,(may 1) ,(rel 1)) (iand ,(fst (snd (snd (fst (up 1))))) ,(snd (up 1)))) anr)))
					`(orrd (iand (Lmpd ,(kept 'anr) ,(fst (may 1))) (iand ,(rel 1) anr)))))))
		(theorem F ylTurn ((A B Q1 R1 N X Q R M Y O S W K1 K2 K3 J L class) (c h m g e u y z set) (bound s k t r set) (hU #"ylUnder A B Q1 R1 N X Q R M Y O S W K1 K2 K3 J L"))
			(str "(ylNext R1 K1 K3 J e u r k /\\ (yl_rel B N M t s /\\ (z = pr t r /\\ (z ec. " Zu " \\/ ylGoing " Tu " K1 " Zu " (pr e mz) t r)))) /\\ y = pr s k -> y ec. " Zf " \\/ " (JA 'y))
			(named (split '(ylTurnTo hU) '(orld anr) `(orrd ,(ex '(s k t r) `(iand (iand ,(snd (up 1)) ,(fst 'anr)) ,(snd 'anr)))))))

		# the call c2 of N with the event d, at the entry s of its block in B
		(def F local ylAsk ((A B M N Q R class) (h m g c d s set) (dummy b j set)) wff
			#"E. b E. j (((pr b (pr (yb_types g) c) e. N /\ (yl_fun g /\ yo_enters B b g j)) /\ (pr c (pr (yl_at h m g) d) e. Q /\ yl_ready (yl_lo A B M) R c (pr h m) g)) /\ s = yo_state h m g j)")
		(def F local ylCallB ((A B Q1 R1 N X Q R M Y O S W K1 K2 K3 J L class) (c h m g e u l t r s set) (dummy h1 m1 g1 c2 w d set)) wff
			(str "E. h1 E. m1 E. g1 E. c2 E. w E. d (((ylAsk A B M N Q R h1 m1 g1 c2 d s /\\ pr t (pr d w) e. " Tu ") /\\ ((ylCall N X h1 m1 g1 w c2 /\\ yl_eventOf Q mz d) /\\ (ylGoing " Tu " K1 " Zu " (pr e mz) w (pr d r) /\\ ylGoing " Tl " K2 " ANSL " (pr d mz) s mz))) /\\ pr (pr e u) (pr (pr (pr d r) l) mz) e. L)"))
		(theorem F ylBaEnterTo ((A B Q1 R1 N X Q R M Y O S W K1 K2 K3 J L class) (c h m g e u y t r set) (bound s l set) (hU #"ylUnder A B Q1 R1 N X Q R M Y O S W K1 K2 K3 J L"))
			(str "(pr (pr e u) (pr r l) e. J /\\ ylGoing " Tu " K1 " Zu " (pr e mz) t r) /\\ (yl_enter B N t s /\\ y = pr s l) -> ylCallB A B Q1 R1 N X Q R M Y O S W K1 K2 K3 J L c h m g e u l t r s")
			(named (el (fst 'anr) (el-ex '(h1 m1 g1 b c2 j) (leaf
				(let
					((going (λ (d) (snd (fst (up d))))) (fun (λ (d) (fst (snd (at d 1))))) (row (λ (d) (fst (snd (snd (at d 1)))))) (enters (λ (d) (snd (snd (snd (at d 1))))))
						(call (λ (d) (snd (at d 2)))))
					(uses '(d w c3)
						`(Lsyl (!! ylCallE d w c3) (iand (iand (iand ,h-names ,(fun 1)) ,(row 1)) (iand ,(fst (fst 'anr)) ,(defined (going 1)))))
						(note `(Lsyl (ylEvQ0 ,at-set) ,(snd (fst (call 2))))
							(wits `((r2 ,(vars 2)) (z1 ,(vars 2)))
								(split
									`(Lsyl ylGoingS (iand (iand ,(going 5) ,(fst (at 5 2))) (iand (orrd (iand ,(not-silent `(Lsyl ylEvCall ,(at 5 3))) ,(at 5 4))) ,(at 5 5))))
									(el '(Lsyl (bi1i (!! ylAnswersAt f j1 i n a t1 l1)) anr) (el-ex '(f j1 i n a t1 l1) (leaf
										`(Lsyl (ylBackWait ,(vars 2)) (iand ,h-plain (iand
											(mpbird (Lsyl congr_yl_back ,(iands same same same same same same (sym (fst (inj V V V V (tr2 (fst (fst 'anr)) (at 7 5))))))) ,(fst (snd 'anr)))
											,(snd (call 7))))))))
									(note
										`(Lsyl (!! ylDoes0 b c3 h1 m1 g1 j d s) (iand ,h-does (iand
											(iand
												(iand (iand ,(fst (fst (call 6))) (iand ,(fun 6) ,(enters 6)))
													(iand
														(Lsyl (ylAmongI ,at-set) (iand ,(snd (fst (call 6)))
															(Lsyl ylMem (iand ,same (Lmpd (iand ,(snd (fst (call 6))) (iand ,(at 6 4) ,(kept 'anr))) ,(told `(ylAllowsE ,at-set)))))))
														(Lsyl ylCallReady (iand (iand ,h-names ,(defined 'anr)) ,(snd (call 6))))))
												(Lmpd ,(at 6 3) ,(told 'ylBelowE)))
											,(snd (fst (at 6 1))))))
										(ex '(h1 m1 g1 c3 w d)
											`(iand
												(iand
													(iand ,(ex '(b j) `(iand
															(iand (iand ,(fst (fst (call 7))) (iand ,(fun 7) ,(enters 7)))
																(iand ,(snd (fst (call 7))) (Lsyl ylCallReady (iand (iand ,h-names ,(defined (at 7 6))) ,(snd (call 7))))))
															,(snd (fst (at 7 1)))))
														,(fst (at 7 2)))
													(iand (iand (iand ,(fun 7) ,(ex '(b) `(iand ,(fst (fst (call 7))) ,(snd (call 7))))) ,(at 7 3))
														(iand (mpbid (Lsyl ylGoingC (iand ,same (iand ,same ,(at 7 4)))) ,(at 7 6)) anr)))
												(sylc xElL (Lsyl xEq2 (Lsyl xEq1 (Lsyl xEq1 ,(at 7 4))))
													(Lmpd (iand (iand ,(fst (fst (up 7))) ,(at 7 3)) (iand ,(at 7 4) ,(kept (at 7 6)))) ,(told 'ylAsksE))))))))))))))))
		(theorem F ylCallTo ((A B Q1 R1 N X Q R M Y O S W K1 K2 K3 J L class) (c h m g e u y t r set) (bound s l set))
			(str "y = pr s l /\\ ylCallB A B Q1 R1 N X Q R M Y O S W K1 K2 K3 J L c h m g e u l t r s -> " (JB 'y))
			(named (el 'anr (el-ex '(h1 m1 g1 c2 w d) (leaf
				(let ((known (λ (d) (snd (fst (at d 1))))))
					(ex '(s l h1 m1 g1 c2 w) (put-as 'r2 (vars 2) (ex '(d) (put-as 'k nil-set
						`(iand (iand ,(fst (up 3)) (sylc xElL (Lsyl xEq2 ,(sym (cong2 `(Lsyl xEq1 ,(at 3 2)) 'anr))) ,(snd (at 3 1))))
							(iand
								(iand ,(fst (fst (known 3))) (iand (Lsyl ylTopI ,(at 3 2)) ,(snd (fst (known 3)))))
								(iand (mpbird (Lsyl ylGoingC (iand ,same (iand ,same ,(at 3 2)))) ,(fst (snd (known 3))))
									(mpbird (Lsyl ylGoingC (iand ,same (iand ,same anr))) ,(snd (snd (known 3)))))))))))))))))
		(theorem F ylBaEnter ((A B Q1 R1 N X Q R M Y O S W K1 K2 K3 J L class) (c h m g e u y t r set) (bound s l set) (hU #"ylUnder A B Q1 R1 N X Q R M Y O S W K1 K2 K3 J L"))
			(str "(pr (pr e u) (pr r l) e. J /\\ ylGoing " Tu " K1 " Zu " (pr e mz) t r) /\\ (yl_enter B N t s /\\ y = pr s l) -> " (JB 'y))
			`(Lsyl (!! ylCallTo s l) (iand ,(snd 'anr) (!! ylBaEnterTo s l hU))))

		# the answer of B to the call d: the open program gets it, and is in the client or before its own answer
		(define BACK (str "E. f E. o ((pr w (pr f o) e. " Tu " /\\ (yl_eventOf mz R f /\\ pr (pr f (pr d mz)) k2 e. K2)) /\\ (y ec. " Zf " \\/ " (BaAt "s2" "l2" "o" "(pr f r)") "))"))
		(def F local ylBack ((A B Q1 R1 N X Q R M Y O S W K1 K2 K3 J L class) (c h m g e u w r d k2 y s2 l2 set) (dummy f o set)) wff BACK)
		(define BACKIF (str "((pr (pr e u) (pr (pr r l) k) e. L /\\ ((ylCall N X h1 m1 g1 w c2 /\\ (ylTop r d /\\ yl_eventOf Q mz d)) /\\ ylGoing " Tu " K1 " Zu " (pr e mz) w r)) /\\ ((" (hist "v" "l" "l2") " /\\ " (hist "v" "k" "k2") ") /\\ yl_low O S v)) /\\ ((z1 = pr s2 k2 /\\ z1 ec. " ANSL ") /\\ y = pr s2 l2)"))
		(theorem F ylBackOf ((A B Q1 R1 N X Q R M Y O S W K1 K2 K3 J L class) (c h m g e u w r d l k v k2 y z1 set) (bound s2 l2 h1 m1 g1 c2 set) (hU #"ylUnder A B Q1 R1 N X Q R M Y O S W K1 K2 K3 J L"))
			(str BACKIF " -> ylBack A B Q1 R1 N X Q R M Y O S W K1 K2 K3 J L c h m g e u w r d k2 y s2 l2")
			(named
				(let*
					((state-of (λ (n) (fst (fst (up n))))) (pair (λ (n) (fst (state-of n)))) (body (λ (n) (snd (state-of n))))
						(call (λ (n) (fst (fst (body n))))) (top (λ (n) (snd (fst (body n))))) (above (λ (n) (snd (body n))))
						(hists (λ (n) (fst (snd (fst (up n)))))) (low (λ (n) (snd (snd (fst (up n))))))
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
												(note `(Lsyl (ylEvR0 ,at-set ,(pS V at-set)) ,(row 5))
													(wits `((r3 ,(vars 2)) (z2 ,(vars 2)))
														(let ((below `(sylc xElL (Lsyl xEq2 ,(snd (e 8))) ,(snd (snd (at 8 1))))))
															(ex '(f o) `(iand (iand ,(step 8) (iand ,(at 8 6) ,below))
																,(split
																	`(Lsyl (!! ylTurnTo s2 l2 o r3 hU)
																		(iand
																			(iand (Lmpd (iand (iand ,(pair 8) (iand ,(low 8) ,(hists 8))) (iand (iand ,(top 8) ,(at 8 7)) (iand ,(at 8 6) ,below))) ,(told 'ylGivesE))
																				(iand (mpbird (Lsyl congr_yl_rel ,(iands same same same same (sym (fst (e 8))))) ,(snd (at 8 5)))
																					(iand ,(at 8 8)
																						(Lsyl ylGoingS (iand (iand ,(above 8) ,(step 8))
																							(iand (orrd (iand ,(not-silent `(Lsyl ylEvAns ,(at 8 6))) ,(at 8 7))) ,(at 8 8)))))))
																			,(snd (snd (up 8)))))
																	'(orld anr)
																	`(orrd (iand (sylc xElL (Lsyl xEq2 (Lsyl xEq1 ,(at 9 7))) ,(fst 'anr))
																		(iand ,(fst (snd 'anr)) (mpbid (Lsyl ylGoingC (iand ,same (iand ,same ,(at 9 7)))) ,(snd (snd 'anr))))))))))))))))))))))))))
		(theorem F ylBackTo ((A B Q1 R1 N X Q R M Y O S W K1 K2 K3 J L class) (c h m g e u w r d l k v k2 y z1 set) (bound s2 l2 h1 m1 g1 c2 f o set) (hU #"ylUnder A B Q1 R1 N X Q R M Y O S W K1 K2 K3 J L"))
			(str BACKIF " -> " BACK) '(!! ylBackOf s2 l2 h1 m1 g1 c2 hU))
		# 1 step of B before that answer
		(def F local ylBbGo ((A B M Q R Y O S K2 L class) (e u h1 m1 g1 c2 d r l k y set) (dummy v s2 l2 k2 z1 set)) wff
			(str "E. v E. s2 E. l2 E. k2 E. z1 (((y = pr s2 l2 /\\ yl_low O S v) /\\ (" (hist "v" "l" "l2") " /\\ " (hist "v" "k" "k2") ")) /\\ (z1 = pr s2 k2 /\\ (z1 ec. " ANSL " \\/ (pr (pr e u) (pr (pr r l2) k2) e. L /\\ ylGoing " Tl " K2 " ANSL " (pr d mz) s2 k2))))"))
		(theorem F ylBbSTo ((A B Q1 R1 N X Q R M Y O S W K1 K2 K3 J L class) (e u y y2 h1 m1 g1 c2 r d s l k set) (hU #"ylUnder A B Q1 R1 N X Q R M Y O S W K1 K2 K3 J L"))
			(str "((y = pr s l /\\ pr (pr e u) (pr (pr r l) k) e. L) /\\ ((ylTop r d /\\ yl_eventOf Q mz d) /\\ ylGoing " Tl " K2 " ANSL " (pr d mz) s k)) /\\ iterEdge y y2 (run_step " Tl ") -> ylBbGo A B M Q R Y O S K2 L e u h1 m1 g1 c2 d r l k y2")
			(named
				(let*
					((pair (λ (n) (fst (fst (up n))))) (top (λ (n) (fst (snd (fst (up n)))))) (below (λ (n) (snd (snd (fst (up n)))))) (step (λ (n) (fst (snd (at n 1))))) (low (λ (n) `(Lsyl ylLowStep ,(step n)))))
					(uses '(v s2 l2) `(Lsyl (!! ylRunE v s2 l2) (iand (iand ,(defined (below 0)) ,(fst (pair 0))) anr))
						(uses '(k2) '(La1i (ax_mp tru (!! ylHistE k2)))
							(wits `((z1 ,(vars 2)))
								(ex '(v s2 l2 k2 z1) `(iand (iand (iand ,(fst (at 3 1)) ,(low 3)) (iand ,(snd (snd (at 3 1))) ,(at 3 2))) (iand anr
									,(split `(Lsyl ylGoingS (iand (iand ,(below 3) ,(step 3)) (iand ,(at 3 2) ,(at 3 3)))) '(orld anr)
										`(orrd (iand (Lmpd (iand (iand ,(snd (pair 4)) (iand ,(low 4) (iand ,(snd (snd (at 4 1))) ,(at 4 2)))) (iand ,(top 4) ,(kept 'anr))) ,(told 'ylRunsE)) anr))))))))))))
		(theorem F ylBbS ((A B Q1 R1 N X Q R M Y O S W K1 K2 K3 J L class) (c h m g e u y y2 set) (hU #"ylUnder A B Q1 R1 N X Q R M Y O S W K1 K2 K3 J L"))
			(str (JB 'y) " /\\ iterEdge y y2 (run_step " Tl ") -> y2 ec. " Zf " \\/ (" (JA 'y2) " \\/ " (JB 'y2) ")")
			(named (el 'anl (el-ex '(s l h1 m1 g1 c2 w r d k) (leaf
				(let*
					((pair (λ (n) (fst (at n 1)))) (call (λ (n) (fst (fst (snd (at n 1)))))) (known (λ (n) (snd (fst (snd (at n 1))))))
						(above (λ (n) (fst (snd (snd (at n 1)))))) (new (λ (n) (fst (at n 2)))) (z-is (λ (n) (fst (snd (at n 2))))))
					(uses '(v s2 l2 k2 z1) `(Lsyl (ylBbSTo hU) (iand (iand ,(pair 1) (iand ,(known 1) ,(snd (snd (snd (at 1 1)))))) ,(snd (up 1))))
						(split (snd (snd 'anr))
							(uses '(f o)
								`(Lsyl (!! ylBackTo s2 l2 h1 m1 g1 c2 f o hU) (iand
									(iand (iand ,(snd (pair 3)) (iand (iand ,(call 3) ,(known 3)) ,(above 3))) (iand ,(snd (new 3)) ,(snd (fst (new 3)))))
									(iand (iand ,(z-is 3) anr) ,(fst (fst (new 3))))))
								`(Lsyl (orim2 orl) ,(split (snd 'anr) '(orld anr)
									`(orrd ,(ex '(s2 l2 o) (put-as 'r3 (vars 2)
										`(iand (iand ,(fst (fst (new 6))) (sylc xElL (Lsyl xEq2 (Lsyl xEq1 ,(sym 'anr))) ,(fst (at 6 5))))
											(iand ,(fst (snd (at 6 5))) (mpbird (Lsyl ylGoingC (iand ,same (iand ,same anr))) ,(snd (snd (at 6 5))))))))))))
							`(orrd (orrd ,(ex '(s2 l2 h1 m1 g1 c2 w r d k2)
								`(iand (iand ,(fst (fst (new 3))) ,(fst 'anr)) (iand (iand ,(call 3) ,(known 3)) (iand ,(above 3) ,(snd 'anr)))))))))))))))

		# 1 step of both between the calls of N
		(def F local ylBaGo ((A B Q1 R1 N X Q R M Y O S K1 K3 J class) (c h m g e u l t r y set) (dummy v s2 l2 o r2 set)) wff
			(str "E. v E. s2 E. l2 E. o E. r2 ((y = pr s2 l2 /\\ (pr t (pr v o) e. " Tu " /\\ yl_low O S v)) /\\ ((" (hist "v" "l" "l2") " /\\ " (hist "v" "r" "r2") ") /\\ (y ec. " Zf " \\/ " (BaAt "s2" "l2" "o" "r2") ")))"))
		(theorem F ylBaSTo ((A B Q1 R1 N X Q R M Y O S W K1 K2 K3 J L class) (c h m g e u y y2 t r set) (bound s l set) (hU #"ylUnder A B Q1 R1 N X Q R M Y O S W K1 K2 K3 J L"))
			(str "(" (BaAt "s" "l" "t" "r") " /\\ y = pr s l) /\\ iterEdge y y2 (run_step " Tl ") -> ylCallB A B Q1 R1 N X Q R M Y O S W K1 K2 K3 J L c h m g e u l t r s \\/ ylBaGo A B Q1 R1 N X Q R M Y O S K1 K3 J c h m g e u l t r y2")
			(named
				(let*
					((state-of (λ (n) (fst (fst (up n))))) (pair (λ (n) (fst (state-of n)))) (rel (λ (n) (fst (snd (state-of n))))) (above (λ (n) (snd (snd (state-of n)))))
						(y-is (λ (n) (snd (fst (up n)))))
						(both (λ (n) `(iand (iand ,h-names ,(rel n)) ,(defined (above n)))))
						(enter (λ (n) `(orld (Lsyl (!! ylBaEnterTo s l hU) (iand (iand ,(pair n) ,(above n)) (iand anr ,(y-is n))))))))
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
																(Lmpd (iand (iand ,(pair 6) ,(at 6 3)) (iand ,(at 6 5) ,(snd (snd (at 6 2))))) ,(told 'ylAboveE))
																(iand ,(snd (at 6 4)) (iand ,(at 6 6)
																	(Lsyl ylGoingS (iand (iand ,(above 6) ,(fst (at 6 4))) (iand ,(at 6 5) ,(at 6 6)))))))
															,(fst (at 6 2))))))))))))))))))))))
		(theorem F ylBaS ((A B Q1 R1 N X Q R M Y O S W K1 K2 K3 J L class) (c h m g e u y y2 set) (hU #"ylUnder A B Q1 R1 N X Q R M Y O S W K1 K2 K3 J L"))
			(str (JA 'y) " /\\ iterEdge y y2 (run_step " Tl ") -> y2 ec. " Zf " \\/ (" (JA 'y2) " \\/ " (JB 'y2) ")")
			(named (el 'anl (el-ex '(s l t r) (leaf
				(split `(Lsyl (!! ylBaSTo s l hU) (iand (iand (iand ,(snd (fst 'anr)) ,(snd 'anr)) ,(fst (fst 'anr))) ,(snd (up 1))))
					`(Lsyl (ylBbS hU) (iand (Lsyl (!! ylCallTo s l) (iand ,(fst (fst (at 2 1))) anr)) ,(snd (up 2))))
					(uses '(v s2 l2 o r2) 'anr
						`(Lsyl (orim2 orl) ,(split (snd (snd 'anr)) '(orld anr)
							`(orrd ,(ex '(s2 l2 o r2) `(iand (iand ,(fst (fst (at 4 3))) ,(fst 'anr)) ,(snd 'anr)))))))))))))

		# in both places it is defined, and its history is explained
		(def F local ylFine ((T K V Y class) (dummy s l set)) wff #"E. s E. l ((Y = pr s l /\ ~ run_ub T s) /\ pr V l e. K)")
		(theorem F ylBbOk ((A B Q1 R1 N X Q R M Y O S W K1 K2 K3 J L class) (c h m g e u y set) (hU #"ylUnder A B Q1 R1 N X Q R M Y O S W K1 K2 K3 J L"))
			(str (JB 'y) " -> ylFine " Tl " K3 (pr e u) y")
			(named (el-ex '(s l h1 m1 g1 c2 w r d k) (ex '(s l)
				`(iand (iand ,(fst (fst 'Lid)) ,(defined (snd (snd (snd 'Lid))))) (Lmpd ,(snd (fst 'Lid)) ,(snd (told 'ylHoldsE))))))))
		(theorem F ylBaOk ((A B Q1 R1 N X Q R M Y O S W K1 K2 K3 J L class) (c h m g e u y set) (hU #"ylUnder A B Q1 R1 N X Q R M Y O S W K1 K2 K3 J L"))
			(str (JA 'y) " -> ylFine " Tl " K3 (pr e u) y")
			(named (el 'Lid (el-ex '(s l t r) (leaf
				(let ((pair (λ (n) (fst (at n 1)))) (above (λ (n) (snd (snd (at n 1))))))
					(split `(Lsyl yl_relGo (iand (iand ,h-names ,(fst (snd 'anr))) ,(defined (above 1))))
						`(Lsyl (ylBbOk hU) (Lsyl (!! ylBaEnter s l hU) (iand (iand ,(snd (pair 2)) ,(above 2)) (iand anr ,(fst (pair 2))))))
						(ex '(s l) `(iand (iand ,(fst (pair 2)) anr) (Lmpd ,(snd (pair 2)) ,(fst (told 'ylHoldsE))))))))))))
		(def F local ylBs ((B N M X Q T K Z P R U L E D G V W class) (dummy y set)) class
			#"{y | y ec. E \/ (ylBa B N M T K Z D V W y \/ ylBb N X Q T K Z P R U L G V W y)}")
		(define Bs (str "(ylBs B N M X Q " Tu " K1 " Zu " (yl_lo A B M) R " Tl " K2 " Zf " J L (pr e u) (pr e mz))"))
		(theorem F ylBaC ((B N M T K Z D V W Y J class)) #"Y = J -> (ylBa B N M T K Z D V W Y <-> ylBa B N M T K Z D V W J)" (proof (by congr)))
		(theorem F ylBbC ((N X Q T K Z P R U L D V W Y J class)) #"Y = J -> (ylBb N X Q T K Z P R U L D V W Y <-> ylBb N X Q T K Z P R U L D V W J)" (proof (by congr)))
		(theorem F ylBsAt ((B N M X Q T K Z P R U L E D G V W class) (y set))
			#"y ec. ylBs B N M X Q T K Z P R U L E D G V W <-> y ec. E \/ (ylBa B N M T K Z D V W y \/ ylBb N X Q T K Z P R U L G V W y)"
			'(!! mBeta z (oreqd xClel (oreqd (Lsyl ylBaC (bi2i mSetEq)) (Lsyl ylBbC (bi2i mSetEq))))))
		(theorem F ylBsS ((A B Q1 R1 N X Q R M Y O S W K1 K2 K3 J L class) (c h m g e u y y2 set) (hU #"ylUnder A B Q1 R1 N X Q R M Y O S W K1 K2 K3 J L"))
			(str "(T. /\\ y ec. " Bs ") /\\ iterEdge y y2 (yl_off (run_step " Tl ") " Zf ") -> y2 ec. " Bs)
			(note '(Lsyl (bi1i ylOffAt) anr)
				`(Lsyl (bi2i ylBsAt) ,(split `(Lsyl (bi1i ylBsAt) ,(snd (fst (up 1)))) `(sylc absurd ,(snd (at 2 1)) anr)
					(split 'anr
						`(Lsyl (ylBaS hU) (iand anr ,(fst (at 3 1))))
						`(Lsyl (ylBbS hU) (iand anr ,(fst (at 3 1)))))))))
		(theorem F ylBsUntil ((A B Q1 R1 N X Q R M Y O S W K1 K2 K3 J L class) (c h m g e u y set) (hU #"ylUnder A B Q1 R1 N X Q R M Y O S W K1 K2 K3 J L"))
			(str "y ec. " Bs " -> yl_until " Tl " K3 " Zf " (pr e u) y")
			(named `(Lsyl (bi2i (!! ylUntilAt x1 y1 s l)) @ !! iald x1 @ !! iald y1 @ exp @ exp
				,(split `(Lsyl (bi1i ylBsAt) (Lsyl (!! ioInd v w (ylBsS hU)) (iand (iand (La1i tru) (mpbird (Lsyl xClel ,(set-eq (at 2 1))) ,(up 2))) anr)))
					'(orld anr)
					`(orrd ,(split 'anr '(Lsyl (ylBaOk hU) anr) '(Lsyl (ylBbOk hU) anr)))))))

		# from the entry of the block
		(theorem F ylGoingSt ((T K Z V L class) (t s set)) #"t = s /\ ylGoing T K Z V s L -> ylGoing T K Z V t L"
			(named `(iand (iand (mpbird (noteqd (Lsyl ylUbC anl)) ,(fst (fst 'anr))) ,(snd (fst 'anr)))
				(!! iald x1 @ !! iald z1 @ exp (Lmpd (mEqTrd anr (Lsyl xEq1 ,(fst 'anl))) (Lsyl (!! eal z1) (Lsyl (!! eal x1) ,(snd (snd 'anl)))))))))
		(theorem F ylBaDef ((A B Q1 R1 N X Q R M Y O S W K1 K2 K3 J L class) (c h m g e u y s l set) (hU #"ylUnder A B Q1 R1 N X Q R M Y O S W K1 K2 K3 J L"))
			(str (JA 'y) " /\\ y = pr s l -> ~ run_ub " Tl " s")
			(named (el '(Lsyl (ylBaOk hU) anl) (el-ex '(s1 l1) (leaf
				`(mpbid (noteqd (Lsyl ylUbC ,(fst (inj V V V V (tr2 (fst (fst 'anr)) (snd (up 1))))))) ,(snd (fst 'anr))))))))
		(theorem F ylBaRun ((A B Q1 R1 N X Q R M Y O S W K1 K2 K3 J L class) (c h m g e u y y2 set) (hU #"ylUnder A B Q1 R1 N X Q R M Y O S W K1 K2 K3 J L"))
			(str (JA 'y) " /\\ iterEdge y y2 (run_step " Tl ") -> yl_until " Tl " K3 " Zf " (pr e u) y2")
			`(Lsyl (ylBsUntil hU) (Lsyl (bi2i ylBsAt) (ylBaS hU))))
		(theorem F ylBaStartTo ((A B P2 N1 Q1 R1 N X Q R M Y O S W K1 K2 K3 J L class) (u l set) (bound b c h m g j e s set)
				(names #"yl_names A B N X Q R M Y O S") (only #"ylOnly B N") (plain #"yl_plain P2")
				(upper #"yl_does (yl_up A N M) (yl_upStep A N X Q R M Y O S) P2 N1 Q1 R1 K1") (tells #"ylTells Q1 R1 Q R O S W K1 K2 K3 J L"))
			(str "(((pr b (pr (yb_types g) c) e. N1 /\\ (yl_fun g /\\ yo_enters P2 b g j)) /\\ (pr c (pr (yl_at h m g) e) e. Q1 /\\ yl_ready (yl_lo A B M) R1 c (pr h m) g)) /\\ pr u l e. K3) /\\ s = yo_state h m g j -> " (BaAt "s" "l" "s" "mz"))
			(named
				(let*
					((call (λ (n) (fst (fst (up n))))) (fun (λ (n) (fst (snd (fst (call n)))))) (enters (λ (n) (snd (snd (fst (call n)))))))
					(note `(Lmpd (iand ,(snd 'anl) (Lsyl (ylEvQ0 ,at-set) ,(fst (snd (call 0))))) (La1i (ax_mp tells ylStartsE)))
						(note
							`(Lsyl (!! ylDoes0 b c h m g j e s) (iand (La1i upper) (iand
								(iand
									(iand ,(fst (call 1)) (iand ,(fst (snd (call 1))) (Lsyl ylReadyUp (iand (La1i (iani (ax_mp names anl) only)) ,(snd (snd (call 1)))))))
									,(fst 'anr))
								,(snd (up 1)))))
							`(iand ,(snd (at 2 1))
								(iand
									(Lsyl ylRelI (iand (iand ,(snd (up 2)) ,(snd (up 2))) (iand ,(fun 2)
										(Lsyl ylTwinB ,(wits `((s2 ,types-set)) `(sylc (!! ylPlainE b0 s0 k0 j0 c1) (La1i plain) (sylc xElL (Lsyl xEq2 (Lsyl xEq1 (opsSym anr))) ,(enters 3))))))))
									anr)))))))
		(theorem F ylBaStart ((A B P2 N1 Q1 R1 N X Q R M Y O S W K1 K2 K3 J L class) (u l y set) (bound b c h m g j e s set)
				(names #"yl_names A B N X Q R M Y O S") (only #"ylOnly B N") (plain #"yl_plain P2")
				(upper #"yl_does (yl_up A N M) (yl_upStep A N X Q R M Y O S) P2 N1 Q1 R1 K1") (tells #"ylTells Q1 R1 Q R O S W K1 K2 K3 J L"))
			(str "((((pr b (pr (yb_types g) c) e. N1 /\\ (yl_fun g /\\ yo_enters P2 b g j)) /\\ (pr c (pr (yl_at h m g) e) e. Q1 /\\ yl_ready (yl_lo A B M) R1 c (pr h m) g)) /\\ pr u l e. K3) /\\ s = yo_state h m g j) /\\ y = pr s l -> " (JA 'y))
			(named (ex '(s) (put-as 'l1 V (put-as 't V (put-as 'r nil-set
				(let ((known `(Lsyl (!! ylBaStartTo b c h m g j e s names only plain upper tells) ,(fst (up 3)))))
					`(iand
						(iand (mEqTrd ,(snd (up 3)) (Lsyl xEq2 ,(sym (at 3 1)))) (sylc xElL (Lsyl xEq2 ,(sym (cong2 (at 3 3) (at 3 1)))) ,(fst known)))
						(iand (mpbird (Lsyl congr_yl_rel ,(iands same same same (at 3 2) same)) ,(fst (snd known)))
							(mpbird (Lsyl ylGoingC (iand ,same (iand ,same ,(at 3 3)))) (Lsyl ylGoingSt (iand ,(at 3 2) ,(snd (snd known))))))))))))))
		(theorem F ylDoesBy ((A B P2 N1 Q1 R1 N X Q R M Y O S W K1 K2 K3 J L class)
				(names #"yl_names A B N X Q R M Y O S") (only #"ylOnly B N") (plain #"yl_plain P2") (own #"yl_ownEvents Q R O S")
				(upper #"yl_does (yl_up A N M) (yl_upStep A N X Q R M Y O S) P2 N1 Q1 R1 K1")
				(lower #"yl_does (yl_lo A B M) (yl_loStep A B M Y O S) B N (yl_among Q W) R K2") (tells #"ylTells Q1 R1 Q R O S W K1 K2 K3 J L"))
			#"yl_does (yl_lo A B M) (yl_loStep A B M Y O S) P2 N1 Q1 R1 K3"
			(let
				((below '(iani (iani names own) (iani lower tells))) (at-start (λ (x) `(Lsyl (!! ylBaStart b1 c1 h1 m1 g1 j1 e1 s1 names only plain upper tells) (iand ,(up 1) ,x)))))
				(named (foldr (λ (x p) `(!! ax_gen ,x ,p))
					`(iand ,(wits `((x1 ,(vars 2))) `(Lsyl (ylBaDef ,below) (iand ,(at-start 'anr) anr)))
						(!! iald x1 @ !! iald y1 @ exp (Lsyl (ylBaRun ,below) (iand ,(at-start (fst 'anr)) ,(snd 'anr)))))
					'(b1 c1 h1 m1 g1 j1 e1 u1 l1 s1)))))

		# The same for relations without an event of F: the open program's has none of E either, and a call of N that B may answer with one is in E
		(def F local ylEvery ((dummy e set)) class #"{e | T.}")
		(theorem F ylEveryIn ((e set)) #"e ec. ylEvery" (named '(ax_mp tru (bi2i (!! mBeta x (La1i Lbiid))))))
		(theorem F ylEveryHas ((A class) (hA #"xSet A")) #"A e. ylEvery" (named `(ax_mp tru ,(wits '((z1 hA)) '(Lsyl (!! ylMemR z1) (iand anr (La1i ylEveryIn)))))))
		(def F local ylCalls ((Q W E class) (dummy c x e set)) wff #"A. c A. x A. e (pr c (pr x e) e. Q -> e ec. W \/ e ec. E)")
		(theorem F ylCallIn ((Q W E X class) (c e set) (hX #"xSet X")) #"ylCalls Q W E -> pr c (pr X e) e. Q -> e ec. W \/ e ec. E"
			(named `(exp ,(wits '((x1 hX) (c1 xSetS) (e1 xSetS))
				(let ((ec `(Lsyl xClel ,(set-eq (at 3 3)))))
					`(mpbid (oreqd ,ec ,ec) (Lmpd (sylc xElL ,(sym (cong2 (at 3 2) (cong2 (at 3 1) (at 3 3)))) ,(snd (up 3))) ,(all-of '(c1 x1 e1) (fst (up 3))))))))))
		(def F local ylPureJ ((J F class) (dummy w a r l set)) class #"{w | w ec. J /\ E. a E. r E. l (w = pr a (pr r l) /\ ylPure l F)}")
		(def F local ylPureL ((L F class) (dummy w a r l k set)) class #"{w | w ec. L /\ E. a E. r E. l E. k (w = pr a (pr (pr r l) k) /\ ylPure l F)}")
		(theorem F ylPureJAt ((J F class) (w set) (bound a r l set)) #"w ec. ylPureJ J F <-> w ec. J /\ E. a E. r E. l (w = pr a (pr r l) /\ ylPure l F)"
			(named '(!! mBeta y (aneqd xClel (!! exeqd a (!! exeqd r (!! exeqd l (aneq1d (Lsyl Teqeq1 (bi2i mSetEq))))))))))
		(theorem F ylPureLAt ((L F class) (w set) (bound a r l k set)) #"w ec. ylPureL L F <-> w ec. L /\ E. a E. r E. l E. k (w = pr a (pr (pr r l) k) /\ ylPure l F)"
			(named '(!! mBeta y (aneqd xClel (!! exeqd a (!! exeqd r (!! exeqd l (!! exeqd k (aneq1d (Lsyl Teqeq1 (bi2i mSetEq)))))))))))
		(theorem F ylPureC ((l k set) (F class)) #"l = k -> (ylPure l F <-> ylPure k F)" (named '(!! aleqd e (imeq1d (Lsyl ioHasH Lid)))))
		(theorem F ylPureJI ((J F A R class) (l set) (hA #"xSet A") (hR #"xSet R")) #"pr A (pr R l) e. J /\ ylPure l F -> pr A (pr R l) e. ylPureJ J F"
			(named (wits `((w1 ,(pS 'hA 'hR V))) `(Lsyl (!! ylMemR w1) (iand anr (Lsyl (bi2i (!! ylPureJAt a1 r1 l1)) (iand (Lsyl ylMem (iand anr ,(fst 'anl)))
				,(put-as 'a1 'hA (put-as 'r1 'hR (put-as 'l1 V `(iand (mEqTrd ,(at 4 1) ,(sym (cong2 (at 4 2) (cong2 (at 4 3) (at 4 4))))) (mpbird (Lsyl ylPureC ,(at 4 4)) ,(snd (up 4))))))))))))))
		(theorem F ylPureJE ((J F A R class) (l set) (hA #"xSet A") (hR #"xSet R")) #"pr A (pr R l) e. ylPureJ J F -> pr A (pr R l) e. J /\ ylPure l F"
			(named (wits `((w1 ,(pS 'hA 'hR V))) (let ((parts '(Lsyl (bi1i (!! ylPureJAt a1 r1 l1)) (Lsyl ylMem (iand anr anl)))))
				`(iand (Lsyl (!! ylMemR w1) (iand anr ,(fst parts)))
					,(uses '(a1 r1 l1) (snd parts) `(mpbird (Lsyl ylPureC ,(snd (inj 'hR V V V (snd (inj 'hA (pS 'hR V) V (vars 2) (tr2 (at 2 1) (fst 'anr))))))) ,(snd 'anr))))))))
		(theorem F ylPureLI ((L F A R K class) (l set) (hA #"xSet A") (hR #"xSet R") (hK #"xSet K")) #"pr A (pr (pr R l) K) e. L /\ ylPure l F -> pr A (pr (pr R l) K) e. ylPureL L F"
			(named (wits `((w1 ,(pS 'hA (pS 'hR V) 'hK))) `(Lsyl (!! ylMemR w1) (iand anr (Lsyl (bi2i (!! ylPureLAt a1 r1 l1 k1)) (iand (Lsyl ylMem (iand anr ,(fst 'anl)))
				,(put-as 'a1 'hA (put-as 'r1 'hR (put-as 'l1 V (put-as 'k1 'hK
					`(iand (mEqTrd ,(at 5 1) ,(sym (cong2 (at 5 2) (cong2 (cong2 (at 5 3) (at 5 4)) (at 5 5))))) (mpbird (Lsyl ylPureC ,(at 5 4)) ,(snd (up 5)))))))))))))))
		(theorem F ylPureLE ((L F A R K class) (l set) (hA #"xSet A") (hR #"xSet R") (hK #"xSet K")) #"pr A (pr (pr R l) K) e. ylPureL L F -> pr A (pr (pr R l) K) e. L /\ ylPure l F"
			(named (wits `((w1 ,(pS 'hA (pS 'hR V) 'hK))) (let ((parts '(Lsyl (bi1i (!! ylPureLAt a1 r1 l1 k1)) (Lsyl ylMem (iand anr anl)))))
				`(iand (Lsyl (!! ylMemR w1) (iand anr ,(fst parts)))
					,(uses '(a1 r1 l1 k1) (snd parts)
						(let ((e (inj (pS 'hR V) 'hK (vars 2) V (snd (inj 'hA (pS (pS 'hR V) 'hK) V (pS (vars 2) V) (tr2 (at 2 1) (fst 'anr)))))))
							`(mpbird (Lsyl ylPureC ,(snd (inj 'hR V V V (fst e)))) ,(snd 'anr)))))))))
		(theorem F ylPureOr ((l set) (F E class)) #"ylPure l (yl_or F E) -> ylPure l F /\ ylPure l E"
			(named (let ((side (λ (or) `(!! iald e1 (exp (Lsyl (con3 (Lsyl (bi2i ylOrC) ,or)) (Lmpd anr (Lsyl ylPureE anl))))))))
				`(iand ,(side 'orl) ,(side 'orr)))))
		(theorem F ylPureOf ((K F U class) (l set) (hU #"xSet U")) #"pr U l e. yl_free K F -> ylPure l F" (named '(!! iald e1 (exp (Lsyl (ylFreeE hU) Lid)))))
		(theorem F ylPureS ((F class) (v l k set)) (str "ylPure l F /\\ (" (hist "v" "l" "k") " /\\ (~ v = mz -> ~ v ec. F)) -> ylPure k F")
			(named (split (fst 'anr) `(mpbird (Lsyl ylPureC ,(snd 'anr)) ,(fst (up 1)))
				`(!! iald e1 (exp ,(split `(Lsyl ioHasCons (iand anr ,(snd (at 2 1))))
					`(mpbird (noteqd (Lsyl xClel ,(set-eq 'anr))) (Lmpd ,(fst (at 3 1)) ,(snd (snd (up 3)))))
					`(Lmpd anr (Lsyl ylPureE ,(fst (up 3))))))))))
		# k is without F if the history that got v too is
		(theorem F ylPureAs ((F class) (v l k r q set)) (str "(ylPure l F /\\ " (hist "v" "l" "k") ") /\\ (ylPure q F /\\ " (hist "v" "r" "q") ") -> ylPure k F")
			`(Lsyl ylPureS (iand ,(fst 'anl) (iand ,(snd 'anl) (exp (Lmpd (Lsyl ylHistHas (iand ,(snd (snd (up 1))) anr)) (Lsyl ylPureE ,(fst (snd (up 1))))))))))
		(theorem F ylFreeNo ((K F A class) (hA #"xSet A")) #"pr A mz e. K -> pr A mz e. yl_free K F"
			(named (wits `((l1 ,nil-set)) `(sylc xElL (Lsyl xEq2 anr) (Lsyl (ylFreeI hA) (iand (sylc xElL (Lsyl xEq2 (opsSym anr)) anl) (!! iald e1 (exp (Lsyl ioHasNil (iand ,(at 2 1) anr))))))))))
		(theorem F ylNextF ((R1 K1 K3 J F E class) (e u r k set)) #"ylNext R1 K1 K3 J e u r k /\ (ylPure r F -> ylPure k F) -> ylNext R1 (yl_free K1 (yl_or F E)) (yl_free K3 F) (ylPureJ J F) e u r k"
			(named (let ((pure (λ (u-set p) `(Lmpd (Lsyl anl (Lsyl ylPureOr (Lsyl (ylPureOf ,u-set) ,p))) ,(snd (up 1))))))
				`(iand (exp (Lsyl (ylPureJI ,(vars 2) ,V) (iand (Lmpd (Lsyl (ylFreeK ,(pS V nil-set)) anr) ,(fst (fst (up 1)))) ,(pure (pS V nil-set) 'anr))))
					(!! iald g1 (exp (Lsyl (ylFreeI ,(vars 3)) (iand
						(Lsyl ylNextE (iand ,(fst (up 1)) (iand ,(fst 'anr) (Lsyl (ylFreeK ,(pS V V nil-set)) ,(snd 'anr)))))
						,(pure (pS V V nil-set) (snd 'anr))))))))))
		(theorem F ylEvAmong ((Q V class) (e set)) #"yl_eventOf (yl_among Q V) mz e -> yl_eventOf Q mz e"
			(named (el 'Lid (el-ex '(c x) (el-or (leaf (ex '(c x) `(orld (Lsyl (!! ylAmongK w ,(vars 3)) anr)))) (el-ex '(v) (leaf '(Lsyl rwNone anr))))))))
		(define (raw rule) `(La1i (ax_mp tells ,rule)))
		(define V1 (pS V nil-set))
		(define V2 (pS V V nil-set))
		(define (of-j p) `(Lsyl (ylPureJE ,(vars 2) ,V) ,p))
		(define (of-l p) `(Lsyl (ylPureLE ,(vars 2) ,V ,V) ,p))
		(theorem F ylStartsF ((Q1 R1 Q R O S K1 K2 K3 J L V F E class) (e u l set) (tells #"ylTells Q1 R1 Q R O S ylEvery K1 K2 K3 J L"))
			#"ylStarts (yl_among Q1 V) (yl_free K1 (yl_or F E)) (yl_free K3 F) (ylPureJ J F) e u l"
			(note `(Lmpd (iand (Lsyl (ylFreeK ,V) anl) (Lsyl ylEvAmong anr)) ,(raw 'ylStartsE))
				`(iand (iand (Lsyl (ylFreeNo ,nil-set) ,(fst (fst 'anr))) (Lsyl (ylFreeNo ,V1) ,(snd (fst 'anr))))
					(Lsyl (ylPureJI ,(vars 2) ,nil-set) (iand ,(snd 'anr) (Lsyl (ylPureOf ,V) ,(fst (up 1))))))))
		(theorem F ylBelowF ((Q1 R1 Q R O S K1 K2 K3 J L F class) (d set) (tells #"ylTells Q1 R1 Q R O S ylEvery K1 K2 K3 J L")) #"ylBelow Q (yl_free K2 F) d"
			(note `(Lmpd Lid ,(raw 'ylBelowE)) `(iand (Lsyl (ylFreeNo ,nil-set) ,(fst 'anr)) (Lsyl (ylFreeNo ,V1) ,(snd 'anr)))))
		(theorem F ylAboveF ((Q1 R1 Q R O S K1 K2 K3 J L F E class) (e u r l v s m set) (tells #"ylTells Q1 R1 Q R O S ylEvery K1 K2 K3 J L"))
			#"ylAbove R1 O S (yl_free K1 (yl_or F E)) (yl_free K3 F) (ylPureJ J F) e u r l v s m"
			(let ((had (of-j (fst 'anl))))
				`(Lsyl ylNextF (iand (Lmpd (iand (iand ,(fst had) ,(snd 'anl)) anr) ,(raw 'ylAboveE))
					(exp (Lsyl ylPureAs (iand (iand (Lsyl ,(snd had) anl) ,(snd (snd 'anl))) (iand anr ,(fst (snd 'anl))))))))))
		(theorem F ylAsksF ((Q1 R1 Q R O S K1 K2 K3 J L F E class) (e u r l d p set) (tells #"ylTells Q1 R1 Q R O S ylEvery K1 K2 K3 J L"))
			#"ylAsks Q (yl_free K1 (yl_or F E)) (ylPureJ J F) (ylPureL L F) e u r l d p"
			(let ((had (of-j (fst 'anl))))
				`(Lsyl (ylPureLI ,(vars 2) ,V ,nil-set) (iand
					(Lmpd (iand (iand ,(fst had) ,(snd 'anl)) (iand ,(fst 'anr) (Lsyl (ylFreeK ,V1) ,(snd 'anr)))) ,(raw 'ylAsksE)) ,(snd had)))))
		# what is given of B's step, for the original relations, and that the new history below is without F
		(define had-l (of-l (fst 'anl)))
		(define given-l `(iand ,(fst had-l) ,(snd 'anl)))
		(define (pure-l u-set k0) `(Lsyl ylPureAs (iand (iand ,(snd had-l) ,(fst (snd (snd 'anl)))) (iand (Lsyl (ylPureOf ,u-set) ,k0) ,(snd (snd (snd 'anl)))))))
		(theorem F ylRunsF ((Q1 R1 Q R O S K1 K2 K3 J L F class) (e u l k v m n p d set) (tells #"ylTells Q1 R1 Q R O S ylEvery K1 K2 K3 J L"))
			#"ylRuns Q O S (yl_free K2 F) (ylPureL L F) e u l k v m n p d"
			`(Lsyl (ylPureLI ,(vars 2) ,V ,V) (iand
				(Lmpd (iand ,given-l (iand ,(fst 'anr) (Lsyl (ylFreeK ,V1) ,(snd 'anr)))) ,(raw 'ylRunsE)) ,(pure-l V1 (snd 'anr)))))
		(theorem F ylGivesF ((Q1 R1 Q R O S K1 K2 K3 J L F E class) (e u l k v m n p d x q set) (tells #"ylTells Q1 R1 Q R O S ylEvery K1 K2 K3 J L"))
			#"ylGives R1 Q R O S (yl_free K1 (yl_or F E)) (yl_free K2 F) (yl_free K3 F) (ylPureJ J F) (ylPureL L F) e u l k v m n p d x q"
			`(Lsyl ylNextF (iand
				(Lmpd (iand ,given-l (iand ,(fst 'anr) (iand ,(fst (snd 'anr)) (Lsyl (ylFreeK ,V2) ,(snd (snd 'anr)))))) ,(raw 'ylGivesE)) (exp (Lsyl ,(pure-l V2 (snd (snd (quote anr)))) anl)))))
		(theorem F ylHoldsF ((Q1 R1 Q R O S K1 K2 K3 J L F class) (e u r l k set) (tells #"ylTells Q1 R1 Q R O S ylEvery K1 K2 K3 J L"))
			#"ylHolds (yl_free K3 F) (ylPureJ J F) (ylPureL L F) e u r l k"
			(named (let ((free (λ (had side) `(Lsyl (ylFreeI ,(vars 2)) (iand (Lmpd ,(fst had) ,(side (raw 'ylHoldsE))) ,(snd had))))))
				`(iani ,(free (of-j 'Lid) fst) ,(free (of-l 'Lid) snd)))))
		(theorem F ylAllowsF ((Q W K1 F E class) (e r d c x p set) (calls #"ylCalls Q W E")) #"ylAllows Q W (yl_free K1 (yl_or F E)) e r d c x p"
			(named (split `(Lmpd anl (La1i (ax_mp calls (ylCallIn xSetS))))
				(wits `((d1 ,V)) `(Lsyl (!! ylMemR d1) (iand anr (mpbird (Lsyl xClel ,(set-eq 'anr)) ,(at 2 1)))))
				`(sylc absurd (Lmpd (Lsyl ioHasHere ,(fst (snd (up 1)))) (Lsyl ylPureE ,(snd `(Lsyl ylPureOr (Lsyl (ylPureOf ,V1) ,(snd (snd (up 1)))))))) anr))))
		(theorem F ylTellsF ((Q1 R1 Q R O S W K1 K2 K3 J L V F E class) (tells #"ylTells Q1 R1 Q R O S ylEvery K1 K2 K3 J L") (calls #"ylCalls Q W E"))
			#"ylTells (yl_among Q1 V) R1 Q R O S W (yl_free K1 (yl_or F E)) (yl_free K2 F) (yl_free K3 F) (ylPureJ J F) (ylPureL L F)"
			(named (let ((all (λ (names p) (foldr (λ (x p) `(!! ax_gen ,x ,p)) p names))))
				`(iani ,(all '(e u l) '(ylStartsF tells)) (iani ,(all '(d) '(ylBelowF tells)) (iani ,(all '(e u r l v s m) '(ylAboveF tells)) (iani ,(all '(e u r l d p) '(ylAsksF tells))
					(iani ,(all '(e u l k v m n p d) '(ylRunsF tells)) (iani ,(all '(e u l k v m n p d x q) '(ylGivesF tells)) (iani ,(all '(e u r l k) '(ylHoldsF tells))
						,(all '(e r d c x p) '(ylAllowsF calls))))))))))))

		# What the 2 theorems from below need: with F, and without
		(theorem F ylNoTrapBy ((A B P2 N1 Q1 R1 N X Q R M Y O S V W F E K1 K2 K3 J L class)
				(names #"yl_names A B N X Q R M Y O S") (only #"ylOnly B N") (plain #"yl_plain P2") (own #"yl_ownEvents Q R O S") (calls #"ylCalls Q W E")
				(upper #"yl_noTrap (yl_up A N M) (yl_upStep A N X Q R M Y O S) P2 N1 Q1 R1 K1 V (yl_or F E)")
				(lower #"yl_noTrap (yl_lo A B M) (yl_loStep A B M Y O S) B N Q R K2 W F") (tells #"ylTells Q1 R1 Q R O S ylEvery K1 K2 K3 J L"))
			#"yl_noTrap (yl_lo A B M) (yl_loStep A B M Y O S) P2 N1 Q1 R1 K3 V F" '(ylDoesBy names only plain own upper lower (ylTellsF tells calls)))
		(theorem F ylDoesAll ((A B P2 N1 Q1 R1 N X Q R M Y O S K1 K2 K3 J L class)
				(names #"yl_names A B N X Q R M Y O S") (only #"ylOnly B N") (plain #"yl_plain P2") (own #"yl_ownEvents Q R O S")
				(upper #"yl_does (yl_up A N M) (yl_upStep A N X Q R M Y O S) P2 N1 Q1 R1 K1")
				(lower #"yl_does (yl_lo A B M) (yl_loStep A B M Y O S) B N Q R K2") (tells #"ylTells Q1 R1 Q R O S ylEvery K1 K2 K3 J L"))
			#"yl_does (yl_lo A B M) (yl_loStep A B M Y O S) P2 N1 Q1 R1 K3" '(ylDoesBy names only plain own upper (ax_mp lower yl_doesOnly) tells))
))
