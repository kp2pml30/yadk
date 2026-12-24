(define-library (model yair link turns)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(model yair link tac)
		(only (model yair link step) V vars inj iands state-eq clash)
		(only (model yair link rel) types-set at-set ans-end row-set)
		(only (model yair link run) nil-set set-eq)
		(prefix (only (model yair link link) F) model/yair/link/link:))
	(export F)
	(begin
		(define F (unit "model/yair/link/turns"))
		(import-unit F model/yair/link/link:F)
		(define (str . xs) (foldr string-append "" xs))
		(define eq '(bi2i mSetEq))
		(define S2 (vars 2))
		(define (sym p) `(opsSym ,p))
		(def F yl_split ((Q R class) (dummy e set)) wff #"A. e ~ (yl_eventOf Q mz e /\ yl_eventOf mz R e)")
		(def F yl_turns ((T Q R class) (dummy g u f t set)) wff
			#"A. g A. u (pr g u e. T -> (yl_eventOf mz R g <-> E. f E. t (u = pr f t /\ yl_eventOf Q mz f)))")
		# the last event of U is a call; each event of L is an answer just when a call is before it; the bodies of an open program
		(def F local tuPend ((Q U class) (dummy f t set)) wff #"E. f E. t (U = pr f t /\ yl_eventOf Q mz f)")
		(def F local tuTurn ((Q R L class) (dummy g u set)) wff #"A. g A. u (L = pr g u -> (yl_eventOf mz R g <-> tuPend Q u))")
		(def F local tuBody ((k set) (dummy b set)) wff #"yl_body k \/ E. b k = yl_out b")
		(def F local tuGoes ((R class) (dummy h m g k set)) wff #"R = mz \/ E. h E. m E. g E. k ((R = yo_state h m g k /\ yl_fun g) /\ tuBody k)")
		# a state with its history: it waits after a call of N1, or for N, or doesn't wait
		(def F local tuWaits ((N1 N Q K U class) (dummy b c set)) wff
			#"E. b E. c (K = yl_wait (pr b c) /\ (ylRow N1 c /\ tuPend Q U \/ ylRow N c /\ ~ tuPend Q U))")
		(def F local tuAt ((N1 N Q T U class) (dummy h m g k set)) wff
			#"T = mz \/ E. h E. m E. g E. k ((T = yo_state h m g k /\ yl_fun g) /\ (tuBody k /\ ~ tuPend Q U \/ tuWaits N1 N Q k U))")
		(theorem F tuPendC ((Q U V class)) #"U = V -> (tuPend Q U <-> tuPend Q V)" (proof (by congr)))
		(theorem F tuTurnC ((Q R L K class)) #"L = K -> (tuTurn Q R L <-> tuTurn Q R K)" (proof (by congr)))
		(theorem F tuRowC ((N C D class)) #"C = D -> (ylRow N C <-> ylRow N D)" (proof (by congr)))
		(theorem F tuBodyC ((a b set)) #"a = b -> (tuBody a <-> tuBody b)"
			(named '(oreqd (Lsyl ylBodyC (bi1i mSetEq)) (!! exeqd c1 Teqeq1))))

		# Bodies
		(theorem F tuIn ((P N S class) (b q set) (hs #"xSet S")) #"yl_plain P /\ pr b (pr S q) e. yl_open P N -> tuBody q"
			(named (el `(Lsyl (!! ylOpenE s1 c1 (xSetP hs ,V)) anr) (el-or
				(leaf (wits '((s2 hs)) `(orld (sylc ylPlainE ,(fst (up 2)) (sylc xElL (Lsyl xEq2 (Lsyl xEq1 ,(sym 'anr))) ,(at 2 1))))))
				(el-ex '(s1 c1) (leaf `(orrd ,(put-as 'b2 V `(mEqTrd ,(snd (inj 'hs V V (pS (num 13) V) (fst (at 2 1)))) (Lsyl xEq2 ,(sym 'anr)))))))))))
		# a body of the program matches itself, and has no wait
		(def F local tuSame ((dummy x p s set)) class #"{x | E. p E. s (x = pr p (pr s p) /\ tuBody p)}")
		(theorem F tuSameAt ((x set) (bound p s set)) #"x ec. tuSame <-> E. p E. s (x = pr p (pr s p) /\ tuBody p)"
			(named `(!! mBeta x1 (!! exeqd p (!! exeqd s (aneq1d (Lsyl Teqeq1 ,eq)))))))
		(theorem F tuSameI ((p s set)) #"tuBody p -> pr p (pr s p) e. tuSame"
			(named (wits `((x ,(vars 3))) `(Lsyl (!! ylMemR x) (iand anr (Lsyl (bi2i (!! tuSameAt p1 s1))
							,(put-as 'p1 V (put-as 's1 V `(iand (mEqTrd ,(at 3 1) ,(sym (cong2 (at 3 2) (cong2 (at 3 3) (at 3 2))))) (mpbird (Lsyl tuBodyC ,(at 3 2)) ,(up 3)))))))))))
		(theorem F tuSameE ((A class) (p q set) (ha #"xSet A")) #"pr p (pr A q) e. tuSame -> p = q /\ tuBody q"
			(named (wits `((x ,(pS V 'ha V))) (uses '(p1 s1) `(Lsyl (bi1i (!! tuSameAt p1 s1)) (Lsyl ylMem (iand anr anl)))
				(let* ((e (inj V (pS 'ha V) V (vars 2) (tr2 (at 2 1) (fst 'anr)))) (f (inj 'ha V V V (snd e))))
					`(iand (mEqTrd ,(fst e) ,(sym (snd f))) (mpbird (Lsyl tuBodyC ,(snd f)) ,(snd 'anr))))))))
		(theorem F tuMatch ((P N class)) #"yl_plain P -> yl_match (yl_open P N) (yl_open P N) tuSame"
			(named `(Lsyl (bi2i (!! yoMatchAt b s q p)) (!! iald b (!! iald s (!! iald q (exp (exp
				(Lsyl (!! ylPutP p ,V) (iand anr (Lsyl tuSameI (Lsyl (tuIn ,V) (iand anll anr)))))))))))))
		(theorem F tuGoesI ((R class) (h m g k set)) #"(R = yo_state h m g k /\ yl_fun g) /\ tuBody k -> tuGoes R"
			(named `(orrd ,(put-as 'h1 V (put-as 'm1 V (put-as 'g1 V (put-as 'k1 V
				`(iand (iand (mEqTrd ,(fst (fst (up 4))) ,(sym (state-eq (at 4 1) (at 4 2) (at 4 3) (at 4 4)))) (mpbird (Lsyl congr_yl_fun ,(at 4 3)) ,(snd (fst (up 4)))))
					(mpbird (Lsyl tuBodyC ,(at 4 4)) ,(snd (up 4)))))))))))
		(theorem F tuEnds ((k r o set)) #"yl_body k /\ yl_ends k r o tuSame -> tuGoes r"
			(named (el 'anr (el-or
				(el-and (el-or (leaf '(orld anr))
					(el-ex '(h1 m1 g1 p1) (leaf `(Lsyl tuGoesI (iand (iand ,(fst (fst 'anr)) ,(snd 'anr)) (orld (Lsyl ylBodySub (iand ,(fst (fst 'anl)) ,(snd (fst 'anr)))))))))))
				(el-ex '(h1 m1 g1 p1 w1) (leaf
					`(Lsyl tuGoesI (iand (iand ,(fst (fst 'anr)) ,(fst (snd 'anr))) ,(snd `(Lsyl (tuSameE ,types-set) ,(snd (snd 'anr))))))))))))
		(theorem F tuGo ((P N class) (h m g k e r set)) #"(yl_plain P /\ (yl_fun g /\ tuBody k)) /\ pr (yo_state h m g k) (pr e r) e. yo_step (yl_open P N) -> tuGoes r"
			(named (split-ex (snd (snd 'anl))
				(uses '(o) `(Lsyl (!! yl_stepTo b o)
						(iand (iand (iand (Lsyl tuMatch ,(fst (fst 'anl))) ,(fst (snd (fst 'anl)))) (Lsyl (!! ylUses b) (iand ,(fst (snd (fst 'anl))) ,(snd 'anl)))) ,(snd 'anl)))
					`(Lsyl tuEnds (iand ,(snd 'anl) ,(snd 'anr))))
				'(b9) `(Lsyl (ylNoYo ,V) (iand (orld anr) ,(snd (up 1)))))))
		(theorem F tuBack ((P N class) (g k i n a t set)) #"yl_plain P /\ yl_back (yl_open P N) g k i n a t -> tuGoes t"
			(named (el '(Lsyl (bi1i (!! ylBackAt j q)) anr) (el-and (el-ex '(j q) (leaf
				`(Lsyl tuGoesI (iand (iand ,(snd 'anr) ,(at 2 1)) (Lsyl (tuIn ,types-set) (iand ,(fst (up 2)) ,(snd (fst 'anr))))))))))))

		# An event e takes the history l to k, or is silent
		(define (event p) `(Lsyl congr_yl_eventOf ,(iands same same `(Lsyl ,eq ,p))))
		(define NEW "(e = mz /\\ k = l \\/ ~ e = mz /\\ k = pr e l)")
		(theorem F tuTurnI ((Q R class) (l e k set)) #"k = pr e l /\ (yl_eventOf mz R e <-> tuPend Q l) -> tuTurn Q R k"
			(named `(!! iald g1 (!! iald u1 (exp ,(let ((e (inj V V V V (tr2 'anr (fst 'anl)))))
				`(bitrd (Lsyl congr_yl_eventOf ,(iands same same (fst e))) (bitrd ,(snd 'anl) (Lsyl tuPendC ,(sym (snd e)))))))))))
		(theorem F tuPendI ((Q class) (e l k set)) #"k = pr e l /\ yl_eventOf Q mz e -> tuPend Q k" (named (put-as 'f1 V (put-as 't1 V `(iand (mEqTrd ,(fst (up 2)) ,(sym (cong2 (at 2 1) (at 2 2)))) (mpbird (Lsyl congr_yl_eventOf ,(iands same same (at 2 1))) ,(snd (up 2))))))))
		(theorem F tuPendE ((Q class) (e l k set)) #"k = pr e l /\ tuPend Q k -> yl_eventOf Q mz e"
			(named (uses '(f1 t1) 'anr `(mpbird (Lsyl congr_yl_eventOf ,(iands same same (fst (inj V V V V (tr2 (fst 'anl) (fst 'anr)))))) ,(snd 'anr)))))
		(theorem F tuSplitE ((Q R class) (e set) (bound x set)) #"yl_split Q R -> ~ (yl_eventOf Q mz e /\ yl_eventOf mz R e)"
			`(Lsyl (!! get x (bi1d (noteqd (aneqd ,(event 'Lid) ,(event 'Lid))))) Lid))
		(theorem F tuEvL ((Q R class) (e set)) #"yl_eventOf Q mz e -> yl_eventOf Q R e" '(Lsyl rwJoin orl))
		(theorem F tuEvR ((Q R class) (e set)) #"yl_eventOf mz R e -> yl_eventOf Q R e" '(Lsyl rwJoin orr))
		# an event that isn't of the interface, a call, and an answer
		(theorem F tuOther ((Q R class) (l e k set)) (str "((~ yl_eventOf Q R e /\\ ~ tuPend Q l) /\\ tuTurn Q R l) /\\ " NEW " -> ~ tuPend Q k /\\ tuTurn Q R k")
			(named (split 'anr
				`(iand (mpbird (noteqd (Lsyl tuPendC ,(snd 'anr))) ,(snd (fst (fst 'anl)))) (mpbird (Lsyl tuTurnC ,(snd 'anr)) ,(snd (fst 'anl))))
				`(iand (inotda (sylc absurd ,(fst (fst (fst (up 2)))) (Lsyl tuEvL (Lsyl tuPendE (iand ,(snd (at 2 1)) anr)))))
					(Lsyl tuTurnI (iand ,(snd 'anr) (ibid (exp (sylc absurd ,(fst (fst (fst (up 2)))) (Lsyl tuEvR anr))) (exp (sylc absurd ,(snd (fst (fst (up 2)))) anr)))))))))
		(theorem F tuCall ((Q R class) (l e k set))
			(str "(((yl_split Q R /\\ ~ e = mz) /\\ (yl_eventOf Q mz e /\\ ~ tuPend Q l)) /\\ tuTurn Q R l) /\\ " NEW " -> tuPend Q k /\\ tuTurn Q R k")
			(named (split 'anr `(sylc absurd ,(snd (fst (fst (fst 'anl)))) ,(fst 'anr))
				`(iand (Lsyl tuPendI (iand ,(snd 'anr) ,(fst (snd (fst (fst 'anl))))))
					(Lsyl tuTurnI (iand ,(snd 'anr) (ibid (exp (sylc absurd (Lsyl (!! tuSplitE e1) ,(fst (fst (fst (fst (up 2)))))) (iand ,(fst (snd (fst (fst (up 2))))) anr)))
						(exp (sylc absurd ,(snd (snd (fst (fst (up 2))))) anr)))))))))
		(theorem F tuAnswer ((Q R class) (l e k set))
			(str "(((yl_split Q R /\\ ~ e = mz) /\\ (yl_eventOf mz R e /\\ tuPend Q l)) /\\ tuTurn Q R l) /\\ " NEW " -> ~ tuPend Q k /\\ tuTurn Q R k")
			(named (split 'anr `(sylc absurd ,(snd (fst (fst (fst 'anl)))) ,(fst 'anr))
				`(iand (inotda (sylc absurd (Lsyl (!! tuSplitE e1) ,(fst (fst (fst (fst (up 2)))))) (iand (Lsyl tuPendE (iand ,(snd (at 2 1)) anr)) ,(fst (snd (fst (fst (up 2))))))))
					(Lsyl tuTurnI (iand ,(snd 'anr) (ibid (exp ,(snd (snd (fst (fst (up 2)))))) (exp ,(fst (snd (fst (fst (up 2)))))))))))))

		# The steps of a client that is open for N1, from a state at which nothing waits
		(define ALL "P1 P2 N1 X1 Q1 R1 N X Q R")
		(define NAMES (str "((yl_names " ALL " /\\ yl_ownEvents Q1 R1 Q R) /\\ yl_split Q1 R1)"))
		(define STEP "pr (yo_state h m g k) (pr e r) e. yl_step P1 (yl_or N1 N) (yl_or X1 X) (yl_or Q1 Q) (yl_or R1 R)")
		(define NEW2 "(e = mz /\\ v = l \\/ ~ e = mz /\\ v = pr e l)")
		(theorem F tuLowC ((Q R A B class)) #"A = B -> (yl_low Q R A <-> yl_low Q R B)" (proof (by congr)))
		(theorem F tuOwnE ((Q1 R1 Q R class) (e set) (bound x set)) #"yl_ownEvents Q1 R1 Q R -> yl_eventOf Q1 R1 e -> ~ yl_low Q R e"
			`(Lsyl (!! get x (bi1d (imeqd ,(event 'Lid) (noteqd (Lsyl tuLowC ,eq))))) Lid))
		(theorem F tuLow ((Q1 R1 Q R class) (e set)) #"yl_ownEvents Q1 R1 Q R /\ yl_low Q R e -> ~ yl_eventOf Q1 R1 e"
			(named `(inotda (sylc absurd (Lmpd anr (Lsyl (!! tuOwnE x1) ,(fst 'anl))) ,(snd 'anl)))))
		(theorem F tuEvent ((Q1 R1 Q R class) (e set)) #"yl_ownEvents Q1 R1 Q R /\ yl_eventOf Q1 R1 e -> ~ e = mz"
			(named `(Lsyl ylNotLow (Lmpd anr (Lsyl (!! tuOwnE x1) anl)))))
		(theorem F tuAtGoes ((N1 N Q T U class)) #"tuGoes T /\ ~ tuPend Q U -> tuAt N1 N Q T U"
			(named (split-ex 'anl '(orld anr) '(h1 m1 g1 k1) `(orrd ,(ex '(h1 m1 g1 k1) `(iand ,(fst 'anr) (orld (iand ,(snd 'anr) ,(snd (up 1))))))))))
		(theorem F tuAtOut ((N1 N X Q T U class) (h m g b c set))
			#"((c ec. X /\ T = mz \/ ~ c ec. X /\ T = yo_state h m g (yl_wait (pr b c))) /\ yl_fun g) /\ (ylRow N1 c /\ tuPend Q U \/ ylRow N c /\ ~ tuPend Q U) -> tuAt N1 N Q T U"
			(named (split (fst 'anl) `(orld ,(snd 'anr))
				`(orrd ,(put-as 'h1 V (put-as 'm1 V (put-as 'g1 V (put-as 'k1 (pS (num 14) V V)
					`(iand (iand (mEqTrd ,(snd (at 5 1)) ,(sym (state-eq (at 5 2) (at 5 3) (at 5 4) (at 5 5)))) (mpbird (Lsyl congr_yl_fun ,(at 5 4)) ,(snd (fst (up 5)))))
						(orrd ,(put-as 'b1 V (put-as 'c1 V `(iand (mEqTrd ,(at 7 5) (Lsyl xEq2 ,(sym (cong2 (at 7 6) (at 7 7)))))
							(mpbird (oreqd (aneq1d (Lsyl tuRowC ,(at 7 7))) (aneq1d (Lsyl tuRowC ,(at 7 7)))) ,(snd (up 7))))))))))))))))
		(theorem F tuNotOut ((Q wff) (k b c set)) #"tuBody k /\ k = yl_wait (pr b c) -> Q"
			(named (split-ex 'anl `(Lsyl (ylBodyNo ,S2) (iand anr (orrd ,(snd (up 1))))) '(b1) (clash 13 14 'anr (snd (up 1))))))

		(theorem F tuStepBody ((P1 P2 N1 X1 Q1 R1 N X Q R class) (h m g k e r l v set))
			(str "((" NAMES " /\\ ((yl_fun g /\\ tuBody k) /\\ (~ tuPend Q1 l /\\ tuTurn Q1 R1 l))) /\\ " STEP ") /\\ " NEW2 " -> tuAt N1 N Q1 r v /\\ tuTurn Q1 R1 v")
			(let*
				((ctx (λ (d) (fst (fst (up d))))) (nm (λ (d) (fst (fst (fst (ctx d)))))) (own (λ (d) (snd (fst (fst (ctx d)))))) (spl (λ (d) (snd (fst (ctx d)))))
						(fun (λ (d) (fst (fst (snd (ctx d)))))) (body (λ (d) (snd (fst (snd (ctx d)))))) (still (λ (d) (fst (snd (snd (ctx d)))))) (turn (λ (d) (snd (snd (snd (ctx d))))))
						(new (λ (d) (snd (up d))))
						(other (λ (d low) `(Lsyl tuOther (iand (iand (iand (Lsyl tuLow (iand ,(own d) ,low)) ,(still d)) ,(turn d)) ,(new d))))))
				(named (el `(Lsyl ylStepE ,(snd 'anl)) (el-or
					(leaf (note (other 1 '(orld (Lsyl ylYoLow anr)))
						`(iand (Lsyl tuAtGoes (iand (Lsyl tuGo (iand (iand ,(snd (fst (nm 2))) (iand ,(fun 2) ,(body 2))) ,(at 2 1))) ,(fst 'anr))) ,(snd 'anr))))
					(el-ex '(b c) (leaf
						(let ((row (λ (d) (fst (snd (at d 1))))) (ends (λ (d) `(iand ,(snd (snd (at d 1))) ,(fun d)))))
							(split `(Lsyl (bi1i (!! ylOrAt z x ,row-set)) ,(snd (fst 'anr)))
								(note `(Lsyl (ylRowI ,types-set) anr)
									(note `(Lsyl (ylOrNot2 ,(pS at-set V)) (iand ,(snd (fst `(Lsyl ylNotLo (iand ,(nm 3) anr)))) ,(row 3)))
										(note `(Lsyl (ylEvQ ,at-set) anr)
											(note `(Lsyl tuCall (iand (iand (iand (iand ,(spl 5) (Lsyl tuEvent (iand ,(own 5) (Lsyl tuEvL anr)))) (iand anr ,(still 5))) ,(turn 5)) ,(new 5)))
												`(iand (Lsyl tuAtOut (iand ,(ends 6) (orld (iand ,(at 6 3) ,(fst 'anr))))) ,(snd 'anr))))))
								(note `(Lsyl (ylRowI ,types-set) anr)
									(note `(Lsyl (ylOrNot1 ,(pS at-set V)) (iand ,(snd (fst `(Lsyl ylNotUp (iand ,(nm 3) anr)))) ,(row 3)))
										(note (other 4 `(orrd (Lsyl (ylEvQ ,at-set) anr)))
											`(iand (Lsyl tuAtOut (iand ,(ends 5) (orrd (iand ,(at 5 3) ,(fst 'anr))))) ,(snd 'anr)))))))))
					(el-ex '(b c) (leaf `(Lsyl tuNotOut (iand ,(body 1) ,(fst (fst 'anr)))))))))))
		(theorem F tuStepWait ((P1 P2 N1 X1 Q1 R1 N X Q R class) (h m g k e r l v set))
			(str "((" NAMES " /\\ (tuWaits N1 N Q1 k l /\\ tuTurn Q1 R1 l)) /\\ " STEP ") /\\ " NEW2 " -> tuAt N1 N Q1 r v /\\ tuTurn Q1 R1 v")
			(let*
				((ctx (λ (d) (fst (fst (up d))))) (nm (λ (d) (fst (fst (fst (ctx d)))))) (own (λ (d) (snd (fst (fst (ctx d)))))) (spl (λ (d) (snd (fst (ctx d)))))
						(turn (λ (d) (snd (snd (ctx d))))) (new (λ (d) (snd (up d)))))
				(named (uses '(b c) (fst (snd (ctx 0)))
					(el `(Lsyl (ylStepWait ,S2) (iand ,(fst 'anr) ,(snd (fst (up 1))))) (el-ex '(b1 c1) (el-and (el-and (el-ex '(k1 i n a) (leaf
							(note (snd (inj V V V V (snd (inj (num 14) S2 (num 14) S2 (tr2 (fst (at 4 1)) (fst (at 4 2)))))))
								(let ((end (λ (d) `(iand (Lsyl tuAtGoes (iand (Lsyl tuBack (iand ,(snd (fst (nm d))) ,(snd (at d 4)))) ,(fst 'anr))) ,(snd 'anr))))
										(row (λ (d) (fst (at d 4)))))
									(split (snd (at 5 1))
										(note `(mpbid (Lsyl tuRowC ,(at 6 5)) ,(fst 'anr))
											(note `(Lsyl (ylOrNot2 ,ans-end) (iand ,(snd `(Lsyl ylNotLo (iand ,(nm 7) anr))) ,(row 7)))
												(note `(Lsyl (ylEvR ,at-set ,(pS V at-set)) anr)
													(note `(Lsyl tuAnswer (iand (iand (iand (iand ,(spl 9) (Lsyl tuEvent (iand ,(own 9) (Lsyl tuEvR anr)))) (iand anr ,(snd (at 9 6)))) ,(turn 9)) ,(new 9)))
														(end 10)))))
										(note `(mpbid (Lsyl tuRowC ,(at 6 5)) ,(fst 'anr))
											(note `(Lsyl (ylOrNot1 ,ans-end) (iand ,(snd `(Lsyl ylNotUp (iand ,(nm 7) anr))) ,(row 7)))
												(note `(Lsyl tuOther (iand (iand (iand (Lsyl tuLow (iand ,(own 8) (orrd (Lsyl (ylEvR ,at-set ,(pS V at-set)) anr)))) ,(snd (at 8 6))) ,(turn 8)) ,(new 8)))
													(end 9)))))))))))))))))

		# Every state of the client with its history, from the start
		(define IS "(yl_start P1 (yl_or N1 N)) (yl_upStep P1 N1 X1 Q1 R1 N X Q R)")
		(define GIVEN (str "(" NAMES " /\\ yl_safe " IS ")"))
		(def F local tuJ ((P1 N1 X1 Q1 R1 N X Q R class) (dummy y s l set)) class
			#"{y | E. s E. l (y = pr s l /\ (ylUR (yl_start P1 (yl_or N1 N)) (yl_upStep P1 N1 X1 Q1 R1 N X Q R) s l /\ (tuAt N1 N Q1 s l /\ tuTurn Q1 R1 l)))}")
		(define J "tuJ P1 N1 X1 Q1 R1 N X Q R")
		(theorem F tuJAt ((P1 N1 X1 Q1 R1 N X Q R class) (y set) (bound s l set))
			(str "y ec. " J " <-> E. s E. l (y = pr s l /\\ (ylUR " IS " s l /\\ (tuAt N1 N Q1 s l /\\ tuTurn Q1 R1 l)))")
			(named `(!! mBeta x (!! exeqd s (!! exeqd l (aneq1d (Lsyl Teqeq1 ,eq)))))))
		(theorem F tuStep ((P1 P2 N1 X1 Q1 R1 N X Q R class) (s e r l v set))
			(str "((" NAMES " /\\ (tuAt N1 N Q1 s l /\\ tuTurn Q1 R1 l)) /\\ pr s (pr e r) e. yl_upStep P1 N1 X1 Q1 R1 N X Q R) /\\ " NEW2 " -> tuAt N1 N Q1 r v /\\ tuTurn Q1 R1 v")
			(named (split-ex (fst (snd (fst 'anl)))
				`(Lsyl (ylStepMz ,S2) (iand anr ,(snd (fst (up 1)))))
				'(h1 m1 g1 k1)
				(let ((step `(sylc xElL (Lsyl xEq1 ,(fst (fst (at 2 1)))) ,(snd (fst (up 2))))) (given (fst (fst (fst (up 2))))) (turn (snd (snd (fst (fst (up 2)))))) (new (snd (up 2))))
					(split (snd 'anr)
						`(Lsyl tuStepBody (iand (iand (iand ,given (iand (iand ,(snd (fst (at 2 1))) ,(fst 'anr)) (iand ,(snd 'anr) ,turn))) ,step) ,new))
						`(Lsyl tuStepWait (iand (iand (iand ,given (iand anr ,turn)) ,step) ,new)))))))
		(theorem F tuJS ((P1 P2 N1 X1 Q1 R1 N X Q R class) (bound v w set))
			(str "(" GIVEN " /\\ v ec. " J ") /\\ iterEdge v w (run_step (yl_upStep P1 N1 X1 Q1 R1 N X Q R)) -> w ec. " J)
			(named (uses '(s l) `(Lsyl (bi1i (!! tuJAt s l)) ,(snd 'anl))
				(uses '(e r k) `(Lsyl (!! ylRunE e r k) (iand (iand (Lsyl ylURok (iand ,(snd (fst (fst (up 1)))) ,(fst (snd 'anr)))) ,(fst 'anr)) ,(snd (up 1))))
					`(Lsyl (bi2i (!! tuJAt r k)) ,(ex '(r k)
						`(iand ,(fst 'anr) (iand
							(Lsyl ylURS (iand (iand ,(fst (snd (at 2 1))) ,(fst (snd 'anr))) ,(snd (snd 'anr))))
							(Lsyl tuStep (iand (iand (iand ,(fst (fst (fst (up 2)))) ,(snd (snd (at 2 1)))) ,(fst (snd 'anr))) ,(snd (snd 'anr))))))))))))
		(theorem F tuNoPend ((Q U class)) #"U = mz -> ~ tuPend Q U"
			(named `(inotda ,(el 'anr (el-ex '(f1 t1) (leaf `(sylc absurd (La1i (xPairNe ,V)) (mEqTrd ,(sym (fst 'anr)) ,(fst 'anl)))))))))
		(theorem F tuNoTurn ((Q R U class)) #"U = mz -> tuTurn Q R U"
			(named `(!! iald g1 (!! iald u1 (exp (sylc absurd (La1i (xPairNe ,V)) (mEqTrd ,(sym 'anr) anl)))))))
		(theorem F tuStart ((P N class) (s set)) #"yl_plain P /\ s ec. yl_start P N -> tuGoes s"
			(named (uses '(k) '(Lsyl (bi1i (!! ylStartAt k)) anr)
				(wits `((h1 ylStoreSet) (m1 ,nil-set) (b1 ,nil-set))
					`(Lsyl tuGoesI (iand (iand (mEqTrd ,(snd (at 4 1)) ,(sym (state-eq (at 4 2) (at 4 3) (at 4 3) same))) (mpbird (Lsyl congr_yl_fun ,(at 4 3)) (La1i ylFunNone)))
						(Lsyl (tuIn ,nil-set) (iand ,(fst (up 4)) (sylc xElL (Lsyl xEq1 ,(sym 'anr)) ,(fst (at 4 1)))))))))))
		(theorem F tuJ0 ((P1 P2 N1 X1 Q1 R1 N X Q R class) (s y set)) (str "(" GIVEN " /\\ s ec. yl_start P1 (yl_or N1 N)) /\\ y = pr s mz -> y ec. " J)
			(named `(Lsyl (bi2i (!! tuJAt s1 l1)) ,(put-as 's1 V (put-as 'l1 nil-set
				`(iand (mEqTrd ,(snd (up 2)) ,(sym (cong2 (at 2 1) (at 2 2))))
					(iand (mpbird (Lsyl congr_ylUR ,(iands same same (at 2 1) (at 2 2))) (Lsyl ylURI ,(snd (fst (up 2)))))
						(iand (Lsyl tuAtGoes (iand (Lsyl tuStart (iand ,(snd (fst (fst (fst (fst (fst (fst (up 2)))))))) (mpbird (Lsyl xClel (Lsyl (bi1i mSetEq) ,(at 2 1))) ,(snd (fst (up 2)))))) (Lsyl tuNoPend ,(at 2 2))))
							(Lsyl tuNoTurn ,(at 2 2))))))))))
		(theorem F tuAll ((P1 P2 N1 X1 Q1 R1 N X Q R class) (l set))
			(str GIVEN " /\\ l ec. traces " IS " -> tuTurn Q1 R1 l")
			(named (uses '(s t x y n) '(Lsyl (bi1i (!! xTracesAt s t x y n)) anr)
				(uses '(a k) `(Lsyl (bi1i (!! tuJAt a k)) (Lsyl (!! ioInd v w tuJS) (iand (iand ,(fst (up 1)) (Lsyl tuJ0 (iand (iand ,(fst (up 1)) ,(fst (fst 'anr))) ,(fst (snd (fst 'anr)))))) ,(ex '(n) (snd 'anr)))))
					`(mpbid (Lsyl tuTurnC ,(sym (snd (inj V V V V (tr2 (snd (snd (fst (at 2 1)))) (fst 'anr)))))) ,(snd (snd (snd 'anr))))))))
		(theorem F tuTurnE ((Q R class) (l set) (bound g u set)) #"tuTurn Q R l -> l = pr g u -> (yl_eventOf mz R g <-> tuPend Q u)" (named (all-of '(g u) 'Lid)))
		(theorem F pub yl_clientTurns ((P1 P2 N1 X1 Q1 R1 N X Q R class))
			(str NAMES " -> yl_safe " IS " -> yl_turns (yl_traces P1 (yl_or N1 N) (yl_or X1 X) (yl_or Q1 Q) (yl_or R1 R)) Q1 R1")
			(named `(exp (!! iald g1 (!! iald u1 (exp ,(wits `((l1 ,S2)) `(sylc (!! tuTurnE g1 u1) (Lsyl tuAll (iand ,(up 2) (Lsyl ylMem (iand anr ,(at 2 1))))) anr))))))))
))
