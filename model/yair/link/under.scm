(define-library (model yair link under)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(model yair link tac)
		(only (model yair link step) V vars inj iands)
		(only (model yair link rel) map-ex or-in)
		(only (model yair link run) nil-set set-eq)
		(prefix (only (model yair link layer) F) model/yair/link/layer:))
	(export F)
	(begin
		(define F (unit "model/yair/link/under"))
		(import-unit F model/yair/link/layer:F)
		(define (str . xs) (foldr string-append "" xs))
		(define (sym p) `(opsSym ,p))
		(def F yl_via ((C1 Q R C class) (dummy w f e g set)) class
			#"{w | E. f E. e (w = pr f e /\ (pr f e e. C1 /\ ~ yl_eventOf Q R e \/ E. g ((pr f g e. C1 /\ yl_eventOf Q R g) /\ pr g e e. C)))}")
		# the history of the call of e, and maybe of its answer
		(def F local ylOne ((Q1 R1 class) (e w set) (dummy f set)) wff
			#"w = pr e mz \/ E. f (w = pr f (pr e mz) /\ yl_eventOf Q1 R1 f)")
		# the event x of the linked program is one of the open program's history r, or one that a call in r causes
		(def F local ylBy ((Q R C O S class) (r x set) (dummy d set)) wff
			#"(io_has r x /\ yl_low O S x) \/ E. d ((io_has r d /\ yl_eventOf Q R d) /\ pr d x e. C)")
		# the history K is L with the event X, or L after a silent step
		(define (hist x l k) (str "(" x " = mz /\\ " k " = " l " \\/ ~ " x " = mz /\\ " k " = pr " x " " l ")"))
		(define HIST (hist "x" "l" "k"))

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
		# what the history above has, that no contract of the client's interface allows, a call in w causes
		(theorem F ylWhyIn ((Q1 R1 C1 class) (e w r x set))
			#"((ylOne Q1 R1 e w /\ yl_eventOf Q1 R1 e) /\ pr w r e. yl_cause Q1 R1 C1) /\ (io_has r x /\ ~ yl_eventOf Q1 R1 x) -> ylCaused C1 w x"
			(named (split `(Lsyl (!! yl_causeHas f1) (iand ,(snd 'anl) ,(fst 'anr)))
				`(sylc absurd ,(snd (snd (up 1))) (Lsyl ylOneHas (iand ,(fst (fst (up 1))) anr))) 'anr)))
		(theorem F ylLowR ((Q R O S class) (x set)) #"yl_low O S x -> yl_low (yl_or Q O) (yl_or R S) x" '(eori orl (Lsyl orr ylEvRt)))
		(theorem F ylLowL ((Q R O S class) (x set)) #"yl_eventOf Q R x -> yl_low (yl_or Q O) (yl_or R S) x" '(Lsyl orr ylEvL))
		# x is no event of an interface with OWN, by LOW, a proof that it is one below
		(define (none-of own low) `(inotda (sylc absurd (Lmpd anr (Lsyl (!! ylEventsAt f0) ,own)) ,(list 'Lsyl low 'anl))))
		(define own1 '(La1i h1))
		(define own2 '(La1i h2))
		(theorem F ylByVia ((Q1 R1 C1 Q R C O S class) (e w r x set) (h1 #"yl_ownEvents Q1 R1 (yl_or Q O) (yl_or R S)") (h2 #"yl_ownEvents Q R O S"))
			#"((ylOne Q1 R1 e w /\ yl_eventOf Q1 R1 e) /\ pr w r e. yl_cause Q1 R1 C1) /\ ylBy Q R C O S r x -> ylCaused (yl_via C1 Q R C) w x"
			(named (el 'anr (el-or
				(leaf
					(map-ex 'f `(Lsyl ylWhyIn (iand ,(fst (up 1)) (iand ,(fst 'anr) ,(none-of own1 `(Lsyl ylLowR ,(snd 'anr))))))
						`(iand ,(fst 'anr) (Lsyl (!! ylViaI g) (orld (iand ,(snd 'anr) ,(none-of own2 (snd (at 2 1)))))))))
				(el-ex '(g) (leaf
					(map-ex 'f `(Lsyl ylWhyIn (iand ,(fst (up 1))
									(iand ,(fst (fst 'anr)) (inotda (sylc absurd (Lmpd anr (Lsyl (!! ylEventsAt f0) ,own1)) (Lsyl ylLowL ,(snd (fst (at 2 1)))))))))
						`(iand ,(fst 'anr) (Lsyl (!! ylViaI g) (orrd ,(ex '(g) `(iand (iand ,(snd 'anr) ,(snd (fst (at 2 1)))) ,(snd (at 2 1))))))))))))))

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

		# what B does after the call d of N, a call in the history above causes
		(def F local ylIn ((w r set) (dummy f set)) wff #"A. f (io_has w f -> io_has r f)")
		(theorem F ylByOf ((Q R C O S class) (w r d k v set) (h2 #"yl_ownEvents Q R O S"))
			#"((ylOne Q R d w /\ yl_eventOf Q R d) /\ pr w k e. yl_cause Q R C) /\ ((io_has k v /\ yl_low O S v) /\ ylIn w r) -> ylBy Q R C O S r v"
			(named (el `(Lsyl ylWhyIn (iand ,(fst 'Lid) (iand ,(fst (fst 'anr)) ,(let ((low (snd (fst (snd 'anl))))) `(inotda (sylc absurd (Lmpd anr (Lsyl (!! ylEventsAt f0) ,own2)) ,low))))))
				(el-ex '(f) (leaf
					`(orrd ,(ex '(f) `(iand (iand (Lmpd ,(fst 'anr) (Lsyl (!! eal f) ,(snd (snd (up 1))))) (Lsyl ylOneHas (iand ,(fst (fst (up 1))) ,(fst 'anr)))) ,(snd 'anr)))))))))
		(theorem F ylInOf ((d w r set)) #"w = pr d mz /\ io_has r d -> ylIn w r"
			(named `(!! iald f @ exp (mpbird (Lsyl ioHasC (Lsyl ylInOne (iand anr ,(fst (up 1))))) ,(snd (up 1))))))
		(theorem F ylInAns ((d w r q f set)) #"w = pr f (pr d mz) /\ (io_has r d /\ q = pr f r) -> ylIn w q"
			(named `(!! iald f1 @ exp ,(split `(Lsyl ylInTwo (iand anr ,(fst (up 1))))
				`(mpbird (Lsyl ioHasC anr) (Lsyl ioHasHere ,(snd (snd (up 2)))))
				`(mpbird (Lsyl ioHasC anr) (Lsyl ioHasMore ,(snd (up 2))))))))
		(theorem F ylCauseOne ((Q R C class) (e set)) #"yl_eventOf Q R e -> pr (pr e mz) mz e. yl_cause Q R C"
			(named (wits `((n1 ,nil-set)) `(sylc xElL ,(cong2 `(Lsyl xEq2 anr) 'anr) (Lsyl (yl_causeOwn ,V) (iand (sylc xElL ,(sym (cong2 'anr 'anr)) (La1i ylCauseNil)) anl))))))

		# What `layer` asks for, of `yl_cause`: J and L say that the history below is explained, L that the one of the open program is, too
		(def F local ylOfJ ((Q R K class) (dummy w e u r l set)) class
			#"{w | E. e E. u E. r E. l (w = pr (pr e u) (pr r l) /\ (yl_eventOf Q R e /\ pr (pr e u) l e. K))}")
		(def F local ylOfL ((Q R K1 K class) (dummy w e u p l k set)) class
			#"{w | E. e E. u E. p E. l E. k (w = pr (pr e u) (pr (pr p l) k) /\ ((yl_eventOf Q R e /\ pr (pr e u) l e. K) /\ pr (pr e mz) p e. K1))}")
		(theorem F ylOfJAt ((Q R K class) (w set) (bound e u r l set)) #"w ec. ylOfJ Q R K <-> E. e E. u E. r E. l (w = pr (pr e u) (pr r l) /\ (yl_eventOf Q R e /\ pr (pr e u) l e. K))"
			(named '(!! mBeta y (!! exeqd e (!! exeqd u (!! exeqd r (!! exeqd l (aneq1d (Lsyl Teqeq1 (bi2i mSetEq))))))))))
		(theorem F ylOfLAt ((Q R K1 K class) (w set) (bound e u p l k set))
			#"w ec. ylOfL Q R K1 K <-> E. e E. u E. p E. l E. k (w = pr (pr e u) (pr (pr p l) k) /\ ((yl_eventOf Q R e /\ pr (pr e u) l e. K) /\ pr (pr e mz) p e. K1))"
			(named '(!! mBeta y (!! exeqd e (!! exeqd u (!! exeqd p (!! exeqd l (!! exeqd k (aneq1d (Lsyl Teqeq1 (bi2i mSetEq)))))))))))
		(theorem F ylOfJI ((Q R K X class) (e u l set) (hX #"xSet X")) #"yl_eventOf Q R e /\ pr (pr e u) l e. K -> pr (pr e u) (pr X l) e. ylOfJ Q R K"
			(named (wits `((w1 ,(pS (vars 2) 'hX V))) `(Lsyl (!! ylMemR w1) (iand anr (Lsyl (bi2i (!! ylOfJAt e1 u1 r1 l1))
				,(put-as 'e1 V (put-as 'u1 V (put-as 'r1 'hX (put-as 'l1 V (let ((eu (cong2 (at 5 2) (at 5 3))))
					`(iand (mEqTrd ,(at 5 1) ,(sym (cong2 eu (cong2 (at 5 4) (at 5 5))))) (iand (mpbird ,(event-eq (at 5 2)) ,(fst (up 5))) (sylc xElL ,(sym (cong2 eu (at 5 5))) ,(snd (up 5))))))))))))))))
		(theorem F ylOfJE ((Q R K X class) (e u l set) (hX #"xSet X")) #"pr (pr e u) (pr X l) e. ylOfJ Q R K -> yl_eventOf Q R e /\ pr (pr e u) l e. K"
			(named (wits `((w1 ,(pS (vars 2) 'hX V))) (uses '(e1 u1 r1 l1) '(Lsyl (bi1i (!! ylOfJAt e1 u1 r1 l1)) (Lsyl ylMem (iand anr anl)))
				(let* ((p (inj (vars 2) (pS 'hX V) (vars 2) (vars 2) (tr2 (at 2 1) (fst 'anr)))) (eu (inj V V V V (fst p))))
					`(iand (mpbird ,(event-eq (fst eu)) ,(fst (snd 'anr))) (sylc xElL ,(sym (cong2 (fst p) (snd (inj 'hX V V V (snd p))))) ,(snd (snd 'anr)))))))))
		(theorem F ylOfLI ((Q R K1 K X class) (e u p l set) (hX #"xSet X"))
			#"(yl_eventOf Q R e /\ pr (pr e u) l e. K) /\ pr (pr e mz) p e. K1 -> pr (pr e u) (pr (pr p l) X) e. ylOfL Q R K1 K"
			(named (wits `((w1 ,(pS (vars 2) (vars 2) 'hX))) `(Lsyl (!! ylMemR w1) (iand anr (Lsyl (bi2i (!! ylOfLAt e1 u1 p1 l1 k1))
				,(put-as 'e1 V (put-as 'u1 V (put-as 'p1 V (put-as 'l1 V (put-as 'k1 'hX (let ((eu (cong2 (at 6 2) (at 6 3))))
					`(iand (mEqTrd ,(at 6 1) ,(sym (cong2 eu (cong2 (cong2 (at 6 4) (at 6 5)) (at 6 6)))))
						(iand (iand (mpbird ,(event-eq (at 6 2)) ,(fst (fst (up 6)))) (sylc xElL ,(sym (cong2 eu (at 6 5))) ,(snd (fst (up 6)))))
							(sylc xElL ,(sym (cong2 `(Lsyl xEq1 ,(at 6 2)) (at 6 4))) ,(snd (up 6)))))))))))))))))
		(theorem F ylOfLE ((Q R K1 K X class) (e u p l set) (hX #"xSet X"))
			#"pr (pr e u) (pr (pr p l) X) e. ylOfL Q R K1 K -> (yl_eventOf Q R e /\ pr (pr e u) l e. K) /\ pr (pr e mz) p e. K1"
			(named (wits `((w1 ,(pS (vars 2) (vars 2) 'hX))) (uses '(e1 u1 p1 l1 k1) '(Lsyl (bi1i (!! ylOfLAt e1 u1 p1 l1 k1)) (Lsyl ylMem (iand anr anl)))
				(let* ((p (inj (vars 2) (pS (vars 2) 'hX) (vars 2) (pS (vars 2) V) (tr2 (at 2 1) (fst 'anr)))) (eu (inj V V V V (fst p))) (pl (inj V V V V (fst (inj (vars 2) 'hX (vars 2) V (snd p))))))
					`(iand (iand (mpbird ,(event-eq (fst eu)) ,(fst (fst (snd 'anr)))) (sylc xElL ,(sym (cong2 (fst p) (snd pl))) ,(snd (fst (snd 'anr)))))
						(sylc xElL ,(sym (cong2 `(Lsyl xEq1 ,(fst eu)) (fst pl))) ,(snd (snd 'anr)))))))))

		# v is new below, and a call in the open program's history r, or r itself, has it
		(define Kv "(yl_cause Q1 R1 (yl_via C1 Q R C))")
		(define Jv (str "(ylOfJ Q1 R1 " Kv ")"))
		(define Lv (str "(ylOfL Q1 R1 (yl_cause Q1 R1 C1) " Kv ")"))
		(theorem F ylNextBy ((Q1 R1 C1 Q R C O S class) (e u r l v k set) (h1 #"yl_ownEvents Q1 R1 (yl_or Q O) (yl_or R S)") (h2 #"yl_ownEvents Q R O S"))
			(str "((yl_eventOf Q1 R1 e /\\ pr (pr e u) l e. " Kv ") /\\ " (hist "v" "l" "k") ") /\\ (~ v = mz -> ylBy Q R C O S r v) -> ylNext R1 (yl_cause Q1 R1 C1) " Kv " " Jv " e u r k")
			(named (let*
				((ev (λ (d) (fst (fst (fst (up d)))))) (old (λ (d) `(iand ,(snd (fst (fst (up d)))) ,(snd (fst (up d))))))
					(why (λ (one w-is mem) `(exp (Lsyl (ylByVia h1 h2) (iand (iand (iand ,one ,(ev 3)) (sylc xElL (Lsyl xEq1 ,(sym w-is)) ,mem)) (Lmpd anr ,(snd (up 3)))))))))
				`(iand
					(exp (Lsyl (ylOfJI ,V) (iand ,(ev 1) ,(wits `((w1 ,(pS V nil-set)))
						`(Lsyl ylAddOn (iand (iand ,(old 2) anr) ,(why `(orld ,(at 3 2)) (at 3 2) (at 3 1))))))))
					(!! iald g1 (exp ,(wits `((w1 ,(pS V V nil-set)))
						(let ((ans (λ (d) `(Lsyl ylEvAns ,(fst (at d 1))))))
							`(Lsyl ylAddAns (iand (iand ,(old 2) (iand anr ,(ans 2)))
								,(why `(orrd ,(put-as 'f1 V `(iand (mEqTrd ,(at 4 2) (Lsyl xEq1 ,(sym 'anr))) (mpbird ,(event-eq 'anr) ,(ans 4))))) (at 3 2) (snd (at 3 1)))))))))))))
		(theorem F ylTopHas ((p d set)) #"ylTop p d -> io_has p d" (named (uses '(q1) 'Lid '(Lsyl ioHasHere anr))))
		(theorem F ylByCall ((Q R C O S class) (p d k v n set) (h2 #"yl_ownEvents Q R O S"))
			(str "((ylTop p d /\\ yl_eventOf Q mz d) /\\ pr (pr d mz) n e. yl_cause Q R C) /\\ ((" (hist "v" "k" "n") " /\\ yl_low O S v) /\\ ~ v = mz) -> ylBy Q R C O S p v")
			(named (wits `((w1 ,(pS V nil-set))) `(Lsyl (ylByOf h2) (iand
				(iand (iand (orld anr) (Lsyl ylEvCall ,(snd (fst (fst (up 1)))))) (sylc xElL (Lsyl xEq1 ,(sym 'anr)) ,(snd (fst (up 1)))))
				(iand (iand (Lsyl ylHistHas (iand ,(fst (fst (snd (up 1)))) ,(snd (snd (up 1))))) ,(snd (fst (snd (up 1)))))
					(Lsyl ylInOf (iand anr (Lsyl ylTopHas ,(fst (fst (fst (up 1))))))))))))) 
		(theorem F ylByAns ((Q R C O S class) (p d k v n x q set) (h2 #"yl_ownEvents Q R O S"))
			(str "(((ylTop p d /\\ yl_eventOf Q mz d) /\\ q = pr x p) /\\ (yl_eventOf mz R x /\\ pr (pr x (pr d mz)) n e. yl_cause Q R C)) /\\ ((" (hist "v" "k" "n") " /\\ yl_low O S v) /\\ ~ v = mz) -> ylBy Q R C O S q v")
			(named (wits `((w1 ,(pS V V nil-set)))
				(let ((top (fst (fst (fst (up 1))))) (ans (snd (fst (up 1)))))
					`(Lsyl (ylByOf h2) (iand
						(iand (iand (orrd ,(put-as 'f1 V `(iand (mEqTrd ,(at 2 1) (Lsyl xEq1 ,(sym 'anr))) (mpbird ,(event-eq 'anr) (Lsyl ylEvAns (Lsyl ,(fst ans) anl))))))
								(Lsyl ylEvCall ,(snd top))) (sylc xElL (Lsyl xEq1 ,(sym 'anr)) ,(snd ans)))
						(iand (iand (Lsyl ylHistHas (iand ,(fst (fst (snd (up 1)))) ,(snd (snd (up 1))))) ,(snd (fst (snd (up 1)))))
							(Lsyl ylInAns (iand anr (iand (Lsyl ylTopHas ,(fst top)) ,(snd (fst (fst (up 1)))))))))))))) 
		# the parts of 1 step of B
		(define old-l `(Lsyl (ylOfLE ,V) ,(fst 'anl)))
		(define low-l (fst (snd 'anl)))
		(define below-l (fst (snd (snd 'anl))))
		(define since-l (snd (snd (snd 'anl))))
		(define (next-l rule) `(Lsyl (ylNextBy h1 h2) (iand (iand ,(fst old-l) ,below-l) (exp (Lsyl (,rule h2) (iand ,(snd 'anl) (iand (iand (Lsyl ,since-l anl) (Lsyl ,low-l anl)) anr)))))))
		(theorem F ylTellsCause ((Q1 R1 C1 Q R C O S class) (h1 #"yl_ownEvents Q1 R1 (yl_or Q O) (yl_or R S)") (h2 #"yl_ownEvents Q R O S"))
			(str "ylTells Q1 R1 Q R O S ylEvery (yl_cause Q1 R1 C1) (yl_cause Q R C) " Kv " " Jv " " Lv)
			(named (let ((all (λ (names p) (foldr (λ (x p) `(!! ax_gen ,x ,p)) p names))))
				`(iani
					# the call of e
					,(all '(e u l) `(iand (iand (La1i ylCauseNil) (Lsyl ylCauseOne (Lsyl ylEvCall anr)))
						(Lsyl (ylOfJI ,nil-set) (iand (Lsyl ylEvCall anr) (Lsyl (yl_causeOwn ,V) (iand anl (Lsyl ylEvCall anr)))))))
					(iani ,(all '(d) '(iand (La1i ylCauseNil) (Lsyl ylCauseOne ylEvCall)))
					# an event of the open program that both have, and a call of B
					(iani ,(all '(e u r l v s m) `(Lsyl (ylNextBy h1 h2) (iand (iand (Lsyl (ylOfJE ,V) ,(fst 'anl)) ,(snd 'anr))
						(exp (orld (iand (Lsyl ylHistHas (iand ,(fst (snd 'anl)) anr)) ,(snd (fst 'anl))))))))
					(iani ,(all '(e u r l d p) `(Lsyl (ylOfLI ,nil-set) (iand (Lsyl (ylOfJE ,V) ,(fst 'anl)) ,(snd 'anr))))
					# a step of B, and its answer
					(iani ,(all '(e u l k v m n p d) `(Lsyl (ylOfLI ,V) (iand (Lsyl (ylOfJE ,V) (Lmpd ,(snd old-l) ,(fst (next-l 'ylByCall)))) ,(snd old-l))))
					(iani ,(all '(e u l k v m n p d x q) (next-l 'ylByAns))
					(iani ,(all '(e u r l k) `(iani ,(snd `(ylOfJE ,V)) ,(snd (fst `(ylOfLE ,V)))))
						,(all '(e r d c x p) '(La1i (ylEveryHas xSetS)))))))))))))

		(theorem F pub yl_noTrapBelow ((A B P2 N1 Q1 R1 C1 N X Q R C M Y O S V W F E class) (bound b s c x e set)
				(names #"yl_names A B N X Q R M Y O S") (only #"A. b (yl_has B b -> E. s E. c pr b (pr s c) e. N)") (plain #"yl_plain P2")
				(own1 #"yl_ownEvents Q1 R1 (yl_or Q O) (yl_or R S)") (own2 #"yl_ownEvents Q R O S")
				(calls #"A. c A. x A. e (pr c (pr x e) e. Q -> e ec. W \/ e ec. E)")
				(upper #"yl_noTrap (yl_up A N M) (yl_upStep A N X Q R M Y O S) P2 N1 Q1 R1 (yl_cause Q1 R1 C1) V (yl_or F E)")
				(lower #"yl_noTrap (yl_lo A B M) (yl_loStep A B M Y O S) B N Q R (yl_cause Q R C) W F"))
			#"yl_noTrap (yl_lo A B M) (yl_loStep A B M Y O S) P2 N1 Q1 R1 (yl_cause Q1 R1 (yl_via C1 Q R C)) V F"
			(named '(ylNoTrapBy names only plain own2 calls upper lower (ylTellsCause own1 own2))))
		(theorem F pub yl_doesBelow ((A B P2 N1 Q1 R1 C1 N X Q R C M Y O S class) (bound b s c set)
				(names #"yl_names A B N X Q R M Y O S") (only #"A. b (yl_has B b -> E. s E. c pr b (pr s c) e. N)") (plain #"yl_plain P2")
				(own1 #"yl_ownEvents Q1 R1 (yl_or Q O) (yl_or R S)") (own2 #"yl_ownEvents Q R O S")
				(upper #"yl_does (yl_up A N M) (yl_upStep A N X Q R M Y O S) P2 N1 Q1 R1 (yl_cause Q1 R1 C1)")
				(lower #"yl_does (yl_lo A B M) (yl_loStep A B M Y O S) B N Q R (yl_cause Q R C)"))
			#"yl_does (yl_lo A B M) (yl_loStep A B M Y O S) P2 N1 Q1 R1 (yl_cause Q1 R1 (yl_via C1 Q R C))"
			(named '(ylDoesAll names only plain own2 upper lower (ylTellsCause own1 own2))))
))
