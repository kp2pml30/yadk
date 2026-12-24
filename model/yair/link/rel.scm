(define-library (model yair link rel)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(model yair link tac)
		(only (model yair link step) V vars inj iands state-eq clash step-cases jump-case new-case)
		(only (model yair link match) out-set)
		(prefix (only (model yair link match) F) model/yair/link/match:))
	(export F state-set wait-set types-set row-set at-set ans-set ans-end or-in or-cases map-ex n-fits with-body)
	(begin
		(define F (unit "model/yair/link/rel"))
		(import-unit F model/yair/link/match:F)
		(def F yl_eventOf ((Q R E class) (dummy c x v set)) wff #"E. c E. x (pr c (pr x E) e. Q \/ E. v pr c (pr x (pr E v)) e. R)")
		(def F yl_sys ((E class) (dummy f g m v n w set)) wff
			#"E. f E. g E. m E. v E. n linux_amd64_op f g m v n E \/ E. w E = linux_amd64_exitEvent w")
		(def F yl_low ((Q R E class)) wff #"(E = mz \/ yl_sys E) \/ yl_eventOf Q R E")
		(def F yl_own ((N X Q R class) (dummy b s c set)) wff
			#"A. c (((c ec. X \/ yl_has Q c) \/ yl_has R c -> E. b E. s pr b (pr s c) e. N) /\ ~ (c ec. X /\ yl_has R c))")
		(def F yl_apart ((N1 N class) (dummy b d s r c set)) wff
			#"~ E. b E. d E. s E. r E. c (pr b (pr s c) e. N1 /\ pr d (pr r c) e. N)")
		(def F yl_names ((P1 P2 N1 X1 Q1 R1 N X Q R class)) wff
			#"(yl_fits P1 P2 N1 N /\ yl_plain P1) /\ (yl_apart N1 N /\ (yl_own N1 X1 Q1 R1 /\ yl_own N X Q R))")
		(def F yl_upStep ((P1 N1 X1 Q1 R1 N X Q R class)) class #"yl_step P1 (yl_or N1 N) (yl_or X1 X) (yl_or Q1 Q) (yl_or R1 R)")
		(def F yl_loStep ((P1 P2 N X Q R class)) class #"yl_step (yl_or P1 P2) N X Q R")
		(def F yl_rel ((P2 N1 N S T class) (dummy h m g p q b c set)) wff
			#"S = mz /\ T = mz \/ E. h E. m E. g E. p E. q ((S = yo_state h m g p /\ T = yo_state h m g q) /\ (yl_fun g /\ (yl_twinOf P2 N1 N p (yb_types g) q \/ E. b E. c ((p = q /\ q = yl_wait (pr b c)) /\ pr b (pr (yb_types g) c) e. N))))")
		(def F yl_enter ((P2 N1 S T class) (dummy h m g b c q set)) wff
			#"E. h E. m E. g E. b E. c E. q ((S = yo_state h m g (yl_out b) /\ T = yo_state h m g q) /\ (yl_fun g /\ (pr b (pr (yb_types g) c) e. N1 /\ yo_enters P2 b g q)))")
		# what `yl_step` does at a call, and at a wait
		(def F local ylOut ((N X Q H M G K E T class) (dummy b c set)) wff
			#"E. b E. c ((K = yl_out b /\ pr b (pr (yb_types G) c) e. N) /\ (pr c (pr (yl_at H M G) E) e. Q /\ (c ec. X /\ T = mz \/ ~ c ec. X /\ T = yo_state H M G (yl_wait (pr b c)))))")
		(def F local ylAns ((P N R H M G K E T class) (dummy b c k i n a set)) wff
			#"E. b E. c ((K = yl_wait (pr b c) /\ pr b (pr (yb_types G) c) e. N) /\ (yl_ready P R c (pr H M) G /\ E. k E. i E. n E. a (pr c (pr (yl_at H M G) (pr E (pr k (yl_at i n a)))) e. R /\ yl_back P G k i n a T)))")
		(def F local ylRow ((N C class) (dummy b s set)) wff #"E. b E. s pr b (pr s C) e. N")
		(define F (congr-lemmas F '((yl_at 3 #f) (yl_back 7 #t) (yl_ready 5 #t) (ylOut 9 #t) (ylAns 9 #t))))
		# the 3 kinds of a body that both programs have, and 2 states with 1
		(def F local ylForm ((N G class) (k set) (dummy b c set)) wff
			#"(yl_body k \/ E. b E. c (k = yl_out b /\ pr b (pr (yb_types G) c) e. N)) \/ E. b E. c (k = yl_wait (pr b c) /\ pr b (pr (yb_types G) c) e. N)")
		(def F local ylSame ((N S T class) (dummy h m g k set)) wff
			#"E. h E. m E. g E. k ((S = yo_state h m g k /\ T = yo_state h m g k) /\ (yl_fun g /\ ylForm N g k))")
		(define wait-set (pS (num 14) V V))
		(define state-set (vars 4))
		# the equations of 2 states from P, the 2nd has a body by SET
		(define (state-inj p set)
			(let* ((s (inj V (vars 3) V (pS V V set) p)) (m (inj V (vars 2) V (pS V set) (snd s))) (g (inj V V V set (snd m))))
				(list (fst s) (fst m) (fst g) (snd g))))
		(define (sym p) `(opsSym ,p))

		(theorem F ylStepE ((P N X Q R class) (h m g k e t set))
			#"pr (yo_state h m g k) (pr e t) e. yl_step P N X Q R -> (pr (yo_state h m g k) (pr e t) e. yo_step (yl_open P N) \/ ylOut N X Q h m g k e t) \/ ylAns (yl_open P N) N R h m g k e t"
			(named
				(let*
					(# from the equation P of s1 with a state of a body by SET, and from that of t1 with a pair
						(states (λ (d p set) (state-inj `(mEqTrd (opsSym ,(fst (at d 1))) ,p) set)))
						(ends (λ (d p set) (inj V V V set `(mEqTrd (opsSym ,(snd (at d 1))) ,p))))
						(moved (λ (f q body) `(mpbird (Lsyl ,f (iand ,same (iand ,same (iand ,same ,(iands (car q) (cadr q) (caddr q) same same same))))) ,body)))
						(out (λ (z rest)
							(let ((q (states 4 (fst (fst (at 4 3))) out-set)) (t (ends 4 (snd 'anr) z)))
								(moved 'congr_ylOut q
									(ex '(b1 c1) `(iand (iand ,(cadddr q) ,(at 4 2))
											(iand (sylc xElL (Lsyl xEq2 (Lsyl xEq2 (opsSym ,(fst t)))) ,(snd (fst (at 4 3)))) ,(rest `(iand ,(fst 'anr) ,(snd t)))))))))))
					(el `(!! xRelE s1 t1 ,state-set ,(vars 2)) (el-ex '(s1 t1) (el-and (el-or
						(leaf `(orld (orld (sylc xElL ,(cong2 (fst (at 2 1)) (snd (at 2 1))) anr))))
						(el-ex '(h1 m1 g1 b1 c1) (el-and (el-or
							(el-ex '(e1) (leaf `(orld (orrd ,(split (snd 'anr) (out '(xSetN pZeroNat) (λ (p) `(orld ,p))) (out (pS V V V wait-set) (λ (p) `(orrd ,p))))))))
							(el-ex '(f1 k1 i1 n1 a1 r1) (leaf
									(let ((q (states 3 (fst (fst (fst 'anr))) wait-set)) (t (ends 3 (snd (snd 'anr)) V)))
										`(orrd ,(moved 'congr_ylAns q
												(ex '(b1 c1) `(iand (iand ,(cadddr q) ,(at 3 2))
														(iand ,(snd (fst (fst 'anr)))
															,(ex '(k1 i1 n1 a1)
																`(iand (sylc xElL (Lsyl xEq2 (Lsyl xEq2 (Lsyl xEq1 (opsSym ,(fst t))))) ,(snd (fst 'anr)))
																	(mpbird (Lsyl congr_yl_back ,(iands same same same same same same (snd t))) ,(fst (snd 'anr)))))))))))))))))))))))
		# <state, <e, t>> is in the relation of `yl_step` from the body of its definition at s1 and t1
		(define (step-of body)
			`(Lsyl (!! xRelI s1 t1 ,state-set ,(vars 2)) ,(put-as 's1 state-set (put-as 't1 (vars 2) `(iand (iand ,(at 2 1) anr) ,body)))))
		(theorem F ylStepY ((P N X Q R class) (h m g k e t set))
			#"pr (yo_state h m g k) (pr e t) e. yo_step (yl_open P N) -> pr (yo_state h m g k) (pr e t) e. yl_step P N X Q R"
			(named (step-of `(orld (sylc xElL (opsSym ,(cong2 (at 2 1) 'anr)) ,(up 2))))))
		(theorem F ylStepO ((P N X Q R class) (k e t set) (bound h m g set))
			#"ylOut N X Q h m g k e t -> pr (yo_state h m g k) (pr e t) e. yl_step P N X Q R"
			(named (uses '(b1 c1) 'Lid
				(step-of
					`(orrd ,(ex '(h m g b1 c1)
							(let*
								((state (λ (d) `(mEqTrd ,(at d 2) (Lsyl xEq2 (Lsyl xEq2 (Lsyl xEq2 ,(fst (fst (at d 1)))))))))
									(end `(mEqTrd ,(at 5 3) ,(cong2 (sym (at 5 4)) (snd 'anr)))))
								`(iand ,(snd (fst (at 3 1)))
									(orld ,(put-as 'e1 V
											`(iand (iand ,(state 4) (sylc xElL (Lsyl xEq2 (Lsyl xEq2 (opsSym anr))) ,(fst (snd (at 4 1)))))
												,(split (snd (snd (at 4 1))) `(orld (iand ,(fst 'anr) ,end)) `(orrd (iand ,(fst 'anr) ,end))))))))))))))
		(theorem F ylStepA ((P N X Q R class) (k e t set) (bound h m g set))
			#"ylAns (yl_open P N) N R h m g k e t -> pr (yo_state h m g k) (pr e t) e. yl_step P N X Q R"
			(named (el 'Lid (el-ex '(b1 c1) (el-and (el-and (el-ex '(k1 i1 n1 a1) (leaf
				(step-of
					`(orrd ,(ex '(h m g b1 c1)
							`(iand ,(snd (at 5 1))
								(orrd ,(put-as 'f1 V (ex '(k1 i1 n1 a1) (put-as 'r1 V
										`(iand
											(iand (iand (mEqTrd ,(at 7 4) (Lsyl xEq2 (Lsyl xEq2 (Lsyl xEq2 ,(fst (at 7 1)))))) ,(at 7 2))
												(sylc xElL (Lsyl xEq2 (Lsyl xEq2 (Lsyl xEq1 (opsSym ,(at 7 6))))) ,(fst (at 7 3))))
											(iand (mpbird (Lsyl congr_yl_back ,(iands same same same same same same 'anr)) ,(snd (at 7 3)))
												(mEqTrd ,(at 7 5) (opsSym ,(cong2 (at 7 6) 'anr)))))))))))))))))))))

		# What the interfaces say of a contract
		(theorem F ylRowI ((N S class) (b c set) (hs #"xSet S")) #"pr b (pr S c) e. N -> ylRow N c"
			(named (put-as 'b1 V (put-as 's1 'hs `(sylc xElL (opsSym ,(cong2 (at 2 1) `(Lsyl xEq1 ,(at 2 2)))) ,(up 2))))))
		(theorem F ylApartE ((N1 N class) (c set) (Q wff)) #"yl_apart N1 N -> ylRow N1 c -> ylRow N c -> Q"
			(named `(exp @ exp ,(uses '(b1 s1) (snd 'anl) (uses '(d1 r1) (snd (up 1))
							`(sylc absurd ,(fst (fst (up 2))) ,(ex '(b1 d1 s1 r1) (put-as 'c1 V
										`(iand (sylc xElL (Lsyl xEq2 (Lsyl xEq2 (opsSym anr))) ,(at 3 1)) (sylc xElL (Lsyl xEq2 (Lsyl xEq2 (opsSym anr))) ,(at 3 2)))))))))))
		(theorem F ylOwnE ((N X Q R class) (c set) (bound c0 b s set))
			#"yl_own N X Q R -> ((c ec. X \/ yl_has Q c) \/ yl_has R c -> E. b E. s pr b (pr s c) e. N) /\ ~ (c ec. X /\ yl_has R c)"
			(let ((has '(Lsyl congr_yl_has (iand (La1i mEqId) (bi2i mSetEq)))))
				(named `(!! get c0 (bi1d (aneqd
								(imeqd (oreqd (oreqd xClel ,has) ,has) (!! exeqd b @ !! exeqd s @ Lsyl ylElL @ Lsyl xEq2 @ Lsyl xEq2 (bi2i mSetEq)))
								(noteqd (aneqd xClel ,has))))))))
		(theorem F ylOwnRow ((N X Q R class) (c set)) #"yl_own N X Q R -> (c ec. X \/ yl_has Q c) \/ yl_has R c -> ylRow N c"
			(named (fst 'ylOwnE)))
		(theorem F ylOwnR ((N X Q R class) (c set) (W wff)) #"yl_own N X Q R -> c ec. X -> yl_has R c -> W"
			(named `(exp @ exp @ sylc absurd ,(snd '(Lsyl (!! ylOwnE c0 b s) anll)) (iand anlr anr))))
		(theorem F ylOther ((M X Q R class) (c set)) #"~ ylRow M c /\ yl_own M X Q R -> (~ c ec. X /\ ~ yl_has Q c) /\ ~ yl_has R c"
			(let ((not (λ (inj) `(Lmpd anl (con3d (syl5 ,inj (Lsyl ylOwnRow anr)))))))
				`(iand (iand ,(not '(Lsyl orl orl)) ,(not '(Lsyl orl orr))) ,(not 'orr))))
		# the parts of `yl_names` from P
		(define (n-fits p) (fst (fst p)))
		(define (n-plain p) (snd (fst p)))
		(define (n-apart p) (fst (snd p)))
		(theorem F ylNotUp ((P1 P2 N1 X1 Q1 R1 N X Q R class) (c set))
			#"yl_names P1 P2 N1 X1 Q1 R1 N X Q R /\ ylRow N c -> (~ c ec. X1 /\ ~ yl_has Q1 c) /\ ~ yl_has R1 c"
			`(Lsyl ylOther (iand (inotda (Lmpd ,(snd 'anl) (sylc ylApartE ,(n-apart (fst 'anl)) anr))) ,(fst (snd (snd 'anl))))))
		(theorem F ylNotLo ((P1 P2 N1 X1 Q1 R1 N X Q R class) (c set))
			#"yl_names P1 P2 N1 X1 Q1 R1 N X Q R /\ ylRow N1 c -> (~ c ec. X /\ ~ yl_has Q c) /\ ~ yl_has R c"
			`(Lsyl ylOther (iand (inotda (Lmpd anr (sylc ylApartE ,(n-apart (fst 'anl)) ,(snd 'anl)))) ,(snd (snd (snd 'anl))))))
		(define (or-in side set p) `(Lsyl (bi2i (!! ylOrAt z x ,set)) (,side ,p)))
		(define (or-cases set p) `(Lsyl (bi1i (!! ylOrAt z x ,set)) ,p))
		(theorem F ylOrC ((X Y class) (c set)) #"c ec. yl_or X Y <-> c ec. X \/ c ec. Y" '(!! mBeta x (oreqd xClel xClel)))
		# a row for a contract that only 1 side has
		(theorem F ylOrNot1 ((A B K class) (c set) (hk #"xSet K")) #"~ yl_has A c /\ pr c K e. yl_or A B -> pr c K e. B"
			(split (or-cases (pS V 'hk) 'anr) `(sylc absurd ,(fst 'anl) (Lsyl (yoHasI hk) anr)) 'anr))
		(theorem F ylOrNot2 ((A B K class) (c set) (hk #"xSet K")) #"~ yl_has B c /\ pr c K e. yl_or A B -> pr c K e. A"
			(split (or-cases (pS V 'hk) 'anr) 'anr `(sylc absurd ,(fst 'anl) (Lsyl (yoHasI hk) anr))))

		# Answers: what is ready in the open program is ready in the linked one
		(theorem F ylReadyAt ((P R C W G class) (bound f k i n a t set))
			#"yl_ready P R C W G <-> A. f A. k A. i A. n A. a (pr C (pr (pr W G) (pr f (pr k (yl_at i n a)))) e. R -> E. t yl_back P G k i n a t)"
			'(ibii Lid Lid))
		(theorem F ylReadyE ((P R C W G class) (f k i n a set) (bound t set))
			#"yl_ready P R C W G -> pr C (pr (pr W G) (pr f (pr k (yl_at i n a)))) e. R -> E. t yl_back P G k i n a t"
			(let*
				((s '(bi2i mSetEq)) (tail (λ (p) `(Lsyl ylElL (Lsyl xEq2 (Lsyl xEq2 ,p)))))
					(at-eq (λ (a b c) (tail `(Lsyl xEq2 (Lsyl xEq2 (Lsyl congr_yl_at (iand ,a (iand ,b ,c))))))))
					(back (λ (k i n a) `(!! exeqd t (Lsyl congr_yl_back ,(iands same same k i n a same)))))
					(get (λ (x cong rest) `(Lsyl (!! get ,x (bi1d ,cong)) ,rest)))
					(all (λ (xs p) (foldr (λ (x p) `(!! aleqd ,x ,p)) p xs))))
				(get 'a0 `(imeqd ,(at-eq same same s) ,(back same same same s))
					(get 'n0 (all '(a0) `(imeqd ,(at-eq same s same) ,(back same same s same)))
						(get 'i0 (all '(n0 a0) `(imeqd ,(at-eq s same same) ,(back same s same same)))
							(get 'k0 (all '(i0 n0 a0) `(imeqd ,(tail `(Lsyl xEq2 (Lsyl xEq1 ,s))) ,(back s same same same)))
								(get 'f0 (all '(k0 i0 n0 a0) `(imeq1d ,(tail `(Lsyl xEq1 ,s))))
									'(bi1i (!! ylReadyAt f0 k0 i0 n0 a0 t)))))))))
		(theorem F ylBackAt ((P G K H M A T class) (bound j q set))
			#"yl_back P G K H M A T <-> yl_fun A /\ E. j E. q ((yb_at G K (yb_code (yb_types A)) j /\ yo_enters P j A q) /\ T = yo_state H M A q)"
			'(ibii Lid Lid))
		(define has-enters `(yoEntersHas ,V ,V))
		(define types-set `(yoTypesSetC ,V))
		(theorem F ylBackLo ((P1 P2 N1 N class) (g k i n a t set) (bound o set))
			#"yl_fits P1 P2 N1 N /\ yl_back (yl_up P1 N1 N) g k i n a t -> E. o yl_back (yl_lo P1 P2 N) g k i n a o"
			(el '(Lsyl (bi1i (!! ylBackAt j q)) anr) (el-and (el-ex '(j q) (leaf
				(let ((fits (fst (up 2))) (enters (snd (fst 'anr))))
					(uses '(p) `(Lsyl (!! yoMatchE p ,types-set) (iand (Lsyl (!! yl_matchUp x) ,fits) (iand (sylc yl_hasUp ,fits (Lsyl ,has-enters ,enters)) ,enters)))
						(put-as 'o state-set
							`(Lsyl (bi2i (!! ylBackAt j p)) (iand ,(at 4 1) ,(ex '(j p) `(iand (iand ,(fst (fst (at 4 2))) ,(fst (at 4 3))) anr))))))))))))
		(define at-set (pS (vars 2) V))
		(define ans-set (pS V at-set V V at-set))
		(define (ready-of side)
			`(Lsyl (bi2i (!! ylReadyAt f k i n a o)) @ !! iald f @ !! iald k @ !! iald i @ !! iald n @ !! iald a @ exp
				,(uses '(t) `(Lmpd ,(or-in side ans-set 'anr) (Lsyl (!! ylReadyE t) ,(snd 'anl)))
					`(Lsyl (!! ylBackLo o) (iand ,(fst (up 2)) anr)))))
		(theorem F ylReady1 ((P1 P2 N1 N A B class) (c h m g set))
			#"yl_fits P1 P2 N1 N /\ yl_ready (yl_up P1 N1 N) (yl_or A B) c (pr h m) g -> yl_ready (yl_lo P1 P2 N) A c (pr h m) g"
			(ready-of 'orld))
		(theorem F ylReady2 ((P1 P2 N1 N A B class) (c h m g set))
			#"yl_fits P1 P2 N1 N /\ yl_ready (yl_up P1 N1 N) (yl_or A B) c (pr h m) g -> yl_ready (yl_lo P1 P2 N) B c (pr h m) g"
			(ready-of 'orrd))

		# the goal E. X Q from P of E. X A and BODY of Q in the context with A
		(define (map-ex x p body) `(Lmpd ,p (!! eximd ,x (exp ,body))))

		# Introductions of `yl_rel`
		(define F (congr-lemmas F '((yl_wait 1 #f))))
		(theorem F ylRelI ((P2 N1 N S T class) (h m g p q set))
			#"(S = yo_state h m g p /\ T = yo_state h m g q) /\ (yl_fun g /\ yl_twinOf P2 N1 N p (yb_types g) q) -> yl_rel P2 N1 N S T"
			(named `(orrd ,(foldr (λ (x p) (put-as x V p))
						(let ((state (λ (p k) `(mEqTrd ,p (opsSym ,(state-eq (at 5 1) (at 5 2) (at 5 3) k))))))
							`(iand (iand ,(state (fst (fst (up 5))) (at 5 4)) ,(state (snd (fst (up 5))) (at 5 5)))
								(iand (mpbird (Lsyl congr_yl_fun ,(at 5 3)) ,(fst (snd (up 5))))
									(orld (mpbird (Lsyl congr_yl_twinOf ,(iands same same same (at 5 4) `(Lsyl ylc_yb_types ,(at 5 3)) (at 5 5))) ,(snd (snd (up 5))))))))
						'(h1 m1 g1 p1 w1)))))
		(theorem F ylRelW ((P2 N1 N S T class) (h m g b c k set))
			#"(S = yo_state h m g k /\ T = yo_state h m g k) /\ (yl_fun g /\ (k = yl_wait (pr b c) /\ pr b (pr (yb_types g) c) e. N)) -> yl_rel P2 N1 N S T"
			(named `(orrd ,(foldr (λ (x p) (put-as x V p))
						(let ((state (λ (p k) `(mEqTrd ,p (opsSym ,(state-eq (at 5 1) (at 5 2) (at 5 3) k))))) (hyp (snd (snd (up 7)))))
							`(iand (iand ,(state (fst (fst (up 5))) (at 5 4)) ,(state (snd (fst (up 5))) (at 5 5)))
								(iand (mpbird (Lsyl congr_yl_fun ,(at 5 3)) ,(fst (snd (up 5))))
									(orrd ,(put-as 'b1 V (put-as 'c1 V
											`(iand (iand (mEqTrd ,(at 7 4) (opsSym ,(at 7 5)))
													(mEqTrd ,(at 7 5) (mEqTrd ,(fst hyp) (opsSym (Lsyl congr_yl_wait ,(cong2 (at 7 6) (at 7 7)))))))
												(sylc xElL (opsSym ,(cong2 (at 7 6) (cong2 `(Lsyl ylc_yb_types ,(at 7 3)) (at 7 7)))) ,(snd hyp)))))))))
						'(h1 m1 g1 p1 w1)))))
		(theorem F ylAtEq ((g k a j i set))
			#"yl_fun g /\ (yb_at g k (yb_code (yb_types a)) j /\ yb_at g k (yb_code (yb_types a)) i) -> j = i"
			(let ((T `(xSetP ,(num 1) (yoTypesSetC ,V))))
				(named (snd (inj T V T V `(ylFunE ,V (xSetP ,T ,V) (xSetP ,T ,V)))))))
		(theorem F ylBackHas ((P class) (g k i n a j set) (bound t set))
			#"E. t yl_back P g k i n a t -> yl_fun g /\ yb_at g k (yb_code (yb_types a)) j -> yl_has P j"
			(el-ex '(t) (list 'Lsyl (el-and (el-ex '(j1 q1) (leaf
				`(Lmpd (Lsyl ,has-enters ,(snd (fst 'anr))) (Lsyl yoHasC (opsSym (Lsyl ylAtEq (iand ,(fst (up 2)) (iand ,(snd (up 2)) ,(fst (fst 'anr)))))))))))
				'(bi1i (!! ylBackAt j1 q1)))))
		# an answer below is one above, to a related state
		(theorem F ylBackRel ((P1 P2 N1 N class) (g k i n a r set) (bound t o set))
			#"((yl_fits P1 P2 N1 N /\ yl_plain P1) /\ yl_fun g) /\ (E. t yl_back (yl_up P1 N1 N) g k i n a t /\ yl_back (yl_lo P1 P2 N) g k i n a r) -> E. o (yl_back (yl_up P1 N1 N) g k i n a o /\ yl_rel P2 N1 N o r)"
			(el `(Lsyl (bi1i (!! ylBackAt j q)) ,(snd 'anr)) (el-and (el-ex '(j q) (leaf
				(let ((names (fst (fst (up 2)))) (fun (snd (fst (up 2)))) (at-j (fst (fst (at 2 2)))) (enters (snd (fst (at 2 2)))))
					(uses '(p)
						`(Lsyl (!! yoMatchE p ,types-set)
							(iand (Lsyl yl_matchLo ,names) (iand (sylc (!! ylBackHas t) ,(fst (snd (up 2))) (iand ,fun ,at-j)) ,enters)))
						(put-as 'o state-set
							`(iand
								(Lsyl (bi2i (!! ylBackAt j p)) (iand ,(at 4 1) ,(ex '(j p) `(iand (iand ,(fst (fst (at 4 2))) ,(fst (at 4 3))) anr))))
								(Lsyl ylRelI (iand (iand anr ,(snd (at 4 2))) (iand ,(at 4 1) (Lsyl (yl_twinE ,types-set) ,(snd (at 4 3)))))))))))))))
		# the answer E in the open program that one in the linked program shows
		(theorem F ylAnsUp ((P1 P2 N1 X1 Q1 R1 N X Q R class) (e r k set) (bound h m g b c j i n a o set))
			#"((yl_names P1 P2 N1 X1 Q1 R1 N X Q R /\ yl_fun g) /\ ((k = yl_wait (pr b c) /\ pr b (pr (yb_types g) c) e. yl_or N1 N) /\ yl_ready (yl_up P1 N1 N) (yl_or R1 R) c (pr h m) g)) /\ (pr c (pr (yl_at h m g) (pr e (pr j (yl_at i n a)))) e. yl_or R1 R /\ yl_back (yl_lo P1 P2 N) g j i n a r) -> E. o (pr (yo_state h m g k) (pr e o) e. yl_upStep P1 N1 X1 Q1 R1 N X Q R /\ yl_rel P2 N1 N o r)"
			(named (map-ex 'o `(Lsyl (!! ylBackRel t o)
					(iand (iand ,(fst (fst (fst 'anl))) ,(snd (fst 'anl))) (iand (sylc (!! ylReadyE t) ,(snd (snd 'anl)) ,(fst 'anr)) ,(snd 'anr))))
				`(iand
						(Lsyl ylStepA ,(ex '(b c) `(iand ,(fst (snd (fst (up 1)))) (iand ,(snd (snd (fst (up 1)))) ,(ex '(j i n a) `(iand ,(fst (snd (up 1))) ,(fst 'anr)))))))
						,(snd 'anr)))))

		# Events of `yo_step`
		(define F (own-congr F '((linux_amd64_op 6 #t))))
		(theorem F ylSliceBit ((A S K class) (t set) (bound i b j set))
			#"t ec. bytes_slice A S K -> E. i E. b (zOp i b t /\ (word_below K i /\ E. j (pAdd S i = j /\ bytes_at A j b)))"
			'(bi1i relationBit))
		(theorem F ylSliceSet ((K class) (w set) (bound s t i b j set)) #"xSet (bytes_slice w mz K)"
			`(ax_mp (!! ax_gen t ,(el '(!! ylSliceBit i b j) (el-ex '(i b) (el-and (el-and (el-ex '(j) (leaf
					`(Lsyl (bi1i mMember) (sylc bsAtMember ,(at 3 1)
						(mpbid (Lsyl edgeL (Lsyl (bi1i mSetEq) (mEqTrd (opsSym ,(fst 'anr)) (Dadd01 (word_belowNat ,(at 3 2)))))) ,(snd 'anr)))))))))))
				(!! bsSep s t)))
		# A transfer of WASIp1 is one of Linux on the same names and memory, with the reply that the event has
		(theorem F ylFdLinux ((F G M V M2 E class) (bound f v set))
			#"wasip1_op F G M V M2 E -> E = mz \/ E. f E. v linux_amd64_op f G M v M2 E"
			(let*
				(# with D facts in the context: the operands are in the 1st, the op in the 2nd, the event in the last. Then f and v
					(call (λ (d tag op rel)
						`(orrd ,(put-as 'f (pS (num 4) (num tag) V V V) (put-as 'v (pS (pS (num 0) (num 64)) V)
							(ex '(n0 c0 s1) `(iand (iand ,(pth (at (+ d 2) 1) 'anr 'anl) anr)
								(orld ,(ex '(f0 a0 x0 p0) `(iand ,(fst (at (+ d 2) 1)) ,(op `(iand ,(at (+ d 2) (+ d 1)) ,rel))))))))))))
					(no (λ (a b) (leaf `(sylc absurd (La1i ,(ne a b)) ,(fst 'anr)))))
					(read
						(let ((with (λ (set body) (put-as 'd set `(iand ,(fst (at 9 4))
									(iand (mEqTrd ,(snd (at 9 8)) ,(cong2 same (cong2 same (cong2 same (cong2 same '(opsSym anr))))))
										,(body `(iand ,(fst (at 9 8)) anr))))))))
							`(iand ,(snd (at 6 3)) ,(ex '(w1)
								(el (pth (at 6 4) 'anr 'anl 'anr) (el-or
									(el-and (el-or (leaf (with 'ylSliceSet (λ (p) `(orld ,p)))) (leaf (with (num 0) (λ (p) `(orrd ,p))))))
									(no 0 1)))))))
					(write
						`(iand
							(iand ,(snd (at 7 4)) ,(el (pth (at 7 5) 'anl 'anr) (el-or (no 1 0) (leaf `(iand ,(snd 'anr) ,(pth (at 8 5) 'anl 'anl 'anr))))))
							,(at 7 3))))
				(named (el 'Lid (el-ex '(f0 a0 n0 x0 p0 c0 r0) (el-and (el-or
					(el-and (el-and (el-or (leaf `(orld ,(snd (snd 'anr)))) (el-ex '(w1 s1) (leaf (call 4 0 (λ (p) `(orld ,p)) read))))))
					(el-and (el-and2 (el-and (el-or (leaf `(orld ,(snd 'anr))) (el-ex '(s1) (leaf (call 5 1 (λ (p) `(orrd ,p)) write))))))))))))))
		(theorem F ylOpLow ((P F H M G V H2 M2 E class) (hf #"xSet F") (hg #"xSet G") (hm #"xSet M") (hv #"xSet V") (hn #"xSet M2"))
			#"yo_op P F H M G V H2 M2 E -> E = mz \/ yl_sys E"
			(named (el 'Lid (el-or
				(el-or (el-and2 (leaf `(orld ,(snd (snd (at 2 1)))))) (leaf `(orld ,(snd (snd 'anr)))))
				(let ((call (λ (hf hv p) (put-as 'f1 hf (put-as 'g1 'hg (put-as 'm1 'hm (put-as 'v1 hv (put-as 'n1 'hn
								`(mpbird (Lsyl ylc_linux_amd64_op ,(iands (at 5 1) (at 5 2) (at 5 3) (at 5 4) (at 5 5) same)) ,(pth (up 5) p))))))))))
					(el-and2 (el-or (leaf `(orld ,(snd 'anr))) (el-or
						(leaf `(orrd (orld ,(call 'hf 'hv 'anr))))
						(leaf (el '(Lsyl (!! ylFdLinux f2 v2) anr) (el-or (leaf '(orld anr))
							(el-ex '(f2 v2) (leaf `(orrd (orld ,(call V V 'anr))))))))))))))))
		(theorem F ylCaseLow ((P class) (h m g k e r set)) #"yoCase P h m g k e r -> e = mz \/ yl_sys e"
			(named
				(let ((op `(Lsyl (ylOpLow ,V ,V ,V ,V ,V) ,(at 2 1))) (silent `(orld ,(at 2 1))))
					(step-cases 'Lid op op `(orrd (orrd ,(ex '(w1) (fst (snd (snd 'anr)))))) silent (leaf silent) (leaf silent)))))
		(define F (congr-lemmas F '((yl_sys 1 #t) (yl_rel 5 #t))))
		(theorem F ylYoLow ((P class) (h m g k e r set)) #"pr (yo_state h m g k) (pr e r) e. yo_step P -> e = mz \/ yl_sys e"
			(uses '(e1 r1) `(!! yoStepE e1 r1 ,(vars 2))
				(let ((e (fst (inj V V V V (fst 'anr)))))
					`(mpbird (oreqd (Lsyl Teqeq1 ,e) (Lsyl congr_yl_sys ,e)) (Lsyl ylCaseLow ,(snd 'anr))))))

		# 1. A body of the program itself: only `yo_step` has a step from it
		(theorem F ylBodyNoS ((k b set) (bound j c set)) #"yl_body k -> ~ (k = yl_out b \/ k = yl_wait b)"
			(named `(Lmpd (Lsyl ioR0 (La1i mEqId))
					(Lsyl (!! get c (bi1d (imeq2d (noteqd (oreqd (Lsyl Teqeq2 (Lsyl xEq2 (bi2i mSetEq))) (Lsyl Teqeq2 (Lsyl xEq2 (bi2i mSetEq))))))))
						(Lsyl (!! get j (bi1d (!! aleqd c (imeqd ioRC (noteqd (oreqd (Lsyl Teqeq1 (bi2i mSetEq)) (Lsyl Teqeq1 (bi2i mSetEq)))))))) Lid)))))
		(theorem F ylBodyNo ((B class) (k set) (Q wff) (hb #"xSet B")) #"yl_body k /\ (k = yl_out B \/ k = yl_wait B) -> Q"
			(wits '((b hb)) `(sylc absurd (Lsyl (!! ylBodyNoS j c) ,(fst 'anl))
					(mpbid (oreqd (Lsyl Teqeq2 (Lsyl xEq2 (opsSym anr))) (Lsyl Teqeq2 (Lsyl xEq2 (opsSym anr)))) ,(snd 'anl)))))
		(theorem F ylBodySub ((k p set) (bound j c set)) #"yl_body k /\ pr k p e. yl_sub -> yl_body p"
			(named `(!! iald j @ !! iald c @ exp
					(Lmpd (Lsyl ylCons (iand (Lsyl (bi2i xEdge) ,(snd 'anl)) anr))
						(Lsyl (!! eal c) (Lsyl (!! eal j) ,(fst 'anl)))))))
		(theorem F ylStepBody ((P N X Q R class) (h m g k e r set))
			#"yl_body k /\ pr (yo_state h m g k) (pr e r) e. yl_step P N X Q R -> pr (yo_state h m g k) (pr e r) e. yo_step (yl_open P N)"
			(let ((no (λ (set side) (el-ex '(b1 c1) (leaf `(Lsyl (ylBodyNo ,set) (iand ,(fst 'anl) (,side ,(fst (fst 'anr))))))))))
				(named (el '(Lsyl ylStepE anr) (el-or (leaf 'anr) (no V 'orld) (no (vars 2) 'orrd))))))
		(theorem F ylUses ((P class) (h m g k e r set) (bound b set))
			#"yl_fun g /\ pr (yo_state h m g k) (pr e r) e. yo_step P -> A. b (yl_uses k g b -> yl_has P b)"
			`(!! iald b (exp ,(wits `((t ,(vars 2)))
						`(Lsyl yl_stepUses (iand (iand ,(fst (fst 'anl)) ,(snd 'anl)) (sylc xElL (Lsyl xEq2 (opsSym anr)) ,(snd (fst 'anl)))))))))
		(define names-fun-body (λ (p) (list (fst (fst p)) (snd (fst p)) (snd p))))
		(theorem F ylBodyGo ((P1 P2 N1 X1 Q1 R1 N X Q R class) (h m g k e r set) (bound b x o set))
			#"((yl_names P1 P2 N1 X1 Q1 R1 N X Q R /\ yl_fun g) /\ yl_body k) /\ pr (yo_state h m g k) (pr e r) e. yl_upStep P1 N1 X1 Q1 R1 N X Q R -> E. o pr (yo_state h m g k) (pr e o) e. yl_loStep P1 P2 N X Q R"
			(note `(Lsyl ylStepBody (iand ,(snd 'anl) anr))
				(let* ((q (names-fun-body (fst (up 1)))) (fits (n-fits (car q))))
					(map-ex 'o
						`(Lsyl (!! yl_stepTo b o)
							(iand
								(iand (iand (Lsyl (!! yl_matchUp x) ,fits) ,(cadr q))
									(Lmpd (Lsyl (!! ylUses b) (iand ,(cadr q) anr))
										(!! alimd b (exp (exp (sylc yl_hasUp ,(list 'Lsyl fits (up 2)) (Lmpd anr ,(snd 'anl))))))))
								anr))
						`(Lsyl ylStepY ,(fst 'anr))))))
		(theorem F ylEndsRel ((P2 N1 N class) (k r o set)) #"yl_body k /\ yl_ends k r o (yl_twin P2 N1 N) -> yl_rel P2 N1 N o r"
			(named
				(el 'anr (el-or
					(el-and (el-or
							(leaf `(orld (iand (mEqTrd ,(at 2 1) anr) anr)))
							(el-ex '(h1 m1 g1 p1)
								(leaf
									(let ((state (fst (fst 'anr))))
										`(Lsyl ylRelI (iand (iand (mEqTrd ,(at 2 1) ,state) ,state)
												(iand ,(snd 'anr) (Lsyl ylTwinB (Lsyl ylBodySub (iand ,(fst (up 2)) ,(snd (fst 'anr)))))))))))))
					(el-ex '(h1 m1 g1 p1 w1)
						(leaf `(Lsyl ylRelI (iand (iand ,(snd (fst 'anr)) ,(fst (fst 'anr))) (iand ,(fst (snd 'anr)) (Lsyl (yl_twinE ,types-set) ,(snd (snd 'anr))))))))))))
		(theorem F ylBodyTo ((P1 P2 N1 X1 Q1 R1 N X Q R class) (h m g k d q e r set) (bound b x o set))
			#"(((yl_names P1 P2 N1 X1 Q1 R1 N X Q R /\ yl_fun g) /\ yl_body k) /\ pr (yo_state h m g k) (pr d q) e. yl_upStep P1 N1 X1 Q1 R1 N X Q R) /\ pr (yo_state h m g k) (pr e r) e. yl_loStep P1 P2 N X Q R -> yl_low Q R e /\ E. o (pr (yo_state h m g k) (pr e o) e. yl_upStep P1 N1 X1 Q1 R1 N X Q R /\ yl_rel P2 N1 N o r)"
			(note `(Lsyl ylStepBody (iand ,(snd (fst 'anl)) anr))
				(let* ((q (names-fun-body (fst (fst (up 1))))))
					`(iand (orld (Lsyl ylYoLow anr))
						,(map-ex 'o
							`(Lsyl (!! yl_stepTo b o)
								(iand (iand (iand (Lsyl yl_matchLo ,(fst (car q))) ,(cadr q))
										(Lsyl (!! ylUses b) (iand ,(cadr q) (Lsyl ylStepBody (iand ,(caddr q) ,(snd (fst (up 1))))))))
									anr))
							`(iand (Lsyl ylStepY ,(fst 'anr)) (Lsyl ylEndsRel (iand ,(list 'Lsyl (caddr q) 'anl) ,(snd 'anr)))))))))

		# 2. A call of `N`
		(define row-set (pS V types-set V))
		(define ans-end (pS at-set V V at-set))
		(theorem F ylRowN ((P1 P2 N1 N S class) (b c set) (hs #"xSet S"))
			#"(yl_fits P1 P2 N1 N /\ yl_has N b) /\ pr b (pr S c) e. yl_or N1 N -> pr b (pr S c) e. N"
			(split (or-cases (pS V 'hs V) 'anr)
				`(Lmpd ,(snd (fst 'anl)) (sylc ylFits2N ,(fst (fst 'anl))
						,(wits '((s hs)) `(sylc ylFitsH ,(fst (fst (up 2))) (sylc xElL (Lsyl xEq2 (Lsyl xEq1 (opsSym anr))) ,(at 2 1))))))
				'anr))
		(theorem F ylOrCN ((A B class) (c set)) #"~ c ec. A -> (c ec. yl_or A B <-> c ec. B)"
			`(ibid (exp ,(split '(Lsyl (bi1i ylOrC) anr) `(sylc absurd ,(up 2) anr) 'anr)) (La1i (Lsyl (bi2i ylOrC) orr))))
		(define (never not) (let ((e `(Lsyl ylOrCN ,(fst (fst not))))) `(oreqd (aneq1d ,e) (aneq1d (noteqd ,e)))))
		(define (not-up d) `(Lsyl ylNotUp (iand ,(car d) (Lsyl (ylRowI ,types-set) ,(cdr d)))))
		(theorem F ylOutLo ((P1 P2 N1 X1 Q1 R1 N X Q R class) (h m g k b e r set))
			#"((yl_names P1 P2 N1 X1 Q1 R1 N X Q R /\ yl_has N b) /\ k = yl_out b) /\ ylOut (yl_or N1 N) (yl_or X1 X) (yl_or Q1 Q) h m g k e r -> ylOut N X Q h m g k e r"
			(named (el 'anr (el-ex '(b1 c1) (el-and (leaf
				(let* ((names (fst (fst (fst (up 2))))) (b (snd (inj (num 13) V (num 13) V (tr2 (snd (fst (up 2))) (fst (at 2 1)))))))
					(note `(Lsyl (ylRowN ,types-set) (iand (iand ,(n-fits names) (Lmpd ,(snd (fst (fst (up 2)))) (Lsyl yoHasC ,b))) ,(snd (at 2 1))))
						(note (not-up (cons (fst (fst (fst (up 3)))) 'anr))
							(ex '(b1 c1)
								`(iand (iand ,(fst (at 4 1)) ,(at 4 3))
									(iand (Lsyl (ylOrNot1 ,(pS at-set V)) (iand ,(snd (fst 'anr)) ,(fst (at 4 2)))) (mpbid ,(never 'anr) ,(snd (at 4 2)))))))))))))))
		(theorem F ylOutUp ((P1 P2 N1 X1 Q1 R1 N X Q R class) (h m g k e r set))
			#"yl_names P1 P2 N1 X1 Q1 R1 N X Q R /\ ylOut N X Q h m g k e r -> ylOut (yl_or N1 N) (yl_or X1 X) (yl_or Q1 Q) h m g k e r"
			(named (el 'anr (el-ex '(b1 c1) (el-and (leaf
				(note (not-up (cons (fst (up 2)) (snd (at 2 1))))
					(ex '(b1 c1)
						`(iand (iand ,(fst (at 3 1)) ,(or-in 'orrd row-set (snd (at 3 1))))
							(iand ,(or-in 'orrd (pS V at-set V) (fst (at 3 2))) (mpbird ,(never 'anr) ,(snd (at 3 2)))))))))))))
		(theorem F ylOutEv ((N X Q R class) (h m g k e r set)) #"ylOut N X Q h m g k e r -> yl_eventOf Q R e"
			(named (el 'Lid (el-ex '(b1 c1) (el-and (leaf
				(ex '(c1) (put-as 'x2 at-set `(orld (sylc xElL (Lsyl xEq2 (Lsyl xEq1 (opsSym anr))) ,(fst (at 3 2))))))))))))
		(theorem F ylOutRel ((P2 N1 N X Q class) (h m g k e r set)) #"yl_fun g /\ ylOut N X Q h m g k e r -> yl_rel P2 N1 N r r"
			(named (el 'anr (el-ex '(b1 c1) (el-and (leaf
				(split (snd 'anr) `(orld (iand ,(snd 'anr) ,(snd 'anr)))
					(wits `((k2 ,wait-set))
						(let ((state `(mEqTrd ,(snd (at 4 3)) (Lsyl xEq2 (Lsyl xEq2 (Lsyl xEq2 (opsSym anr)))))))
							`(Lsyl ylRelW (iand (iand ,state ,state) (iand ,(fst (up 4)) (iand anr ,(snd (at 4 1)))))))))))))))
		(theorem F ylNoYo ((P B class) (h m g k e r set) (Q wff) (hb #"xSet B"))
			#"(k = yl_out B \/ k = yl_wait B) /\ pr (yo_state h m g k) (pr e r) e. yo_step P -> Q"
			(wits `((b hb) (t ,(vars 2)))
				(let ((e `(Lsyl Teqeq2 (Lsyl xEq2 ,(at 2 1)))))
					`(Lsyl yl_stepNone (iand (mpbird (oreqd ,e ,e) ,(fst (up 2))) (sylc xElL (Lsyl xEq2 (opsSym anr)) ,(snd (up 2))))))))
		(theorem F ylStepOut ((P N X Q R class) (h m g k b e r set))
			#"k = yl_out b /\ pr (yo_state h m g k) (pr e r) e. yl_step P N X Q R -> ylOut N X Q h m g k e r"
			(named (el '(Lsyl ylStepE anr) (el-or
				(leaf `(Lsyl (ylNoYo ,V) (iand (orld ,(fst (up 1))) anr))) (leaf 'anr)
				(el-ex '(b1 c1) (leaf (clash 13 14 (fst (up 1)) (fst (fst 'anr)))))))))
		(theorem F ylStepWait ((P N X Q R B class) (h m g k e r set) (hb #"xSet B"))
			#"k = yl_wait B /\ pr (yo_state h m g k) (pr e r) e. yl_step P N X Q R -> ylAns (yl_open P N) N R h m g k e r"
			(named (el '(Lsyl ylStepE anr) (el-or
				(leaf `(Lsyl (ylNoYo hb) (iand (orrd ,(fst (up 1))) anr)))
				(el-ex '(b1 c1) (leaf (clash 14 13 (fst (up 1)) (fst (fst 'anr)))))
				(leaf 'anr)))))

		# 3. A wait for an answer of `N`
		(define (same-call p q) (inj V V V V (snd (inj (num 14) (vars 2) (num 14) (vars 2) (tr2 p q)))))
		(theorem F ylAnsLo ((P1 P2 N1 X1 Q1 R1 N X Q R class) (b c e r k h m g set) (bound o set))
			#"((yl_names P1 P2 N1 X1 Q1 R1 N X Q R /\ yl_has N b) /\ k = yl_wait (pr b c)) /\ ylAns (yl_up P1 N1 N) (yl_or N1 N) (yl_or R1 R) h m g k e r -> E. o ylAns (yl_lo P1 P2 N) N R h m g k e o"
			(named (el 'anr (el-ex '(b1 c1) (el-and (el-and (el-ex '(j1 i1 n1 a1) (leaf
				(let ((names (λ (d) (fst (fst (fst (up d)))))) (b (fst (same-call (snd (fst (up 3))) (fst (at 3 1))))))
					(note `(Lsyl (ylRowN ,types-set) (iand (iand ,(n-fits (names 3)) (Lmpd ,(snd (fst (fst (up 3)))) (Lsyl yoHasC ,b))) ,(snd (at 3 1))))
						(note (not-up (cons (names 4) 'anr))
							(map-ex 'o `(Lsyl (!! ylBackLo o) (iand ,(n-fits (names 5)) ,(snd (at 5 3))))
								(ex '(b1 c1)
									`(iand (iand ,(fst (at 6 1)) ,(at 6 4))
										(iand (Lsyl ylReady2 (iand ,(n-fits (names 6)) ,(at 6 2)))
											,(ex '(j1 i1 n1 a1) `(iand (Lsyl (ylOrNot1 ,ans-end) (iand ,(snd (at 6 5)) ,(fst (at 6 3)))) anr)))))))))))))))))
		(theorem F ylReadyOf ((P N R class) (b c h m g k e r set))
			#"k = yl_wait (pr b c) /\ ylAns P N R h m g k e r -> yl_ready P R c (pr h m) g"
			(named (el 'anr (el-ex '(b1 c1) (el-and (el-and2 (leaf
				`(mpbird (Lsyl congr_yl_ready ,(iands same same (snd (same-call (fst (up 3)) (fst (at 3 1)))) same same)) anr))))))))
		(theorem F ylAnsTo ((P1 P2 N1 X1 Q1 R1 N X Q R class) (k d q e r set) (bound h m g o set))
			#"((yl_names P1 P2 N1 X1 Q1 R1 N X Q R /\ yl_fun g) /\ ylAns (yl_up P1 N1 N) (yl_or N1 N) (yl_or R1 R) h m g k d q) /\ ylAns (yl_lo P1 P2 N) N R h m g k e r -> yl_eventOf Q R e /\ E. o (pr (yo_state h m g k) (pr e o) e. yl_upStep P1 N1 X1 Q1 R1 N X Q R /\ yl_rel P2 N1 N o r)"
			(named (el 'anr (el-ex '(b1 c1) (el-and (el-and (el-ex '(j1 i1 n1 a1) (leaf
				`(iand
					,(ex '(c1) (put-as 'x2 at-set `(orrd ,(put-as 'v2 (pS V at-set)
									`(sylc xElL (opsSym (Lsyl xEq2 ,(cong2 (at 5 4) `(Lsyl xEq2 ,(at 5 5))))) ,(fst (at 5 3)))))))
					(Lsyl (!! ylAnsUp h m g b1 c1 j1 i1 n1 a1 o)
						(iand
							(iand ,(fst (fst (up 3)))
								(iand (iand ,(fst (at 3 1)) ,(or-in 'orrd row-set (snd (at 3 1)))) (Lsyl ylReadyOf (iand ,(fst (at 3 1)) ,(snd (fst (up 3)))))))
							(iand ,(or-in 'orrd ans-set (fst 'anr)) ,(snd 'anr)))))))))))))

		# All 3, in each direction
		(theorem F ylFormGo ((P1 P2 N1 X1 Q1 R1 N X Q R class) (k e r set) (bound h m g o set))
			#"((yl_names P1 P2 N1 X1 Q1 R1 N X Q R /\ yl_fun g) /\ ylForm N g k) /\ pr (yo_state h m g k) (pr e r) e. yl_upStep P1 N1 X1 Q1 R1 N X Q R -> E. o pr (yo_state h m g k) (pr e o) e. yl_loStep P1 P2 N X Q R"
			(let*
				((all (fst (fst (up 1)))) (step (snd (up 1))) (has `(Lsyl (yoHasI ,(pS types-set V)) ,(snd 'anr)))
					(call `(iand (iand ,(fst all) ,has) ,(fst 'anr))))
				(named (el (snd 'anl) (el-or
					(leaf `(Lsyl (!! ylBodyGo b x o) (iand (iand ,all anr) ,step)))
					(el-ex '(b1 c1) (leaf
						(put-as 'o V `(sylc xElL (Lsyl xEq2 (Lsyl xEq2 (opsSym anr)))
								(Lsyl (!! ylStepO h m g) (Lsyl ylOutLo (iand ,(list 'Lsyl call 'anl) (Lsyl ylStepOut (iand ,(fst (at 2 1)) ,(snd (up 2)))))))))))
					(el-ex '(b1 c1) (leaf
						(map-ex 'o `(Lsyl (!! ylAnsLo o) (iand ,call (Lsyl (ylStepWait ,(vars 2)) (iand ,(fst 'anr) ,step)))) '(Lsyl (!! ylStepA h m g) anr)))))))))
		(theorem F ylFormTo ((P1 P2 N1 X1 Q1 R1 N X Q R class) (k d q e r set) (bound h m g o set))
			#"(((yl_names P1 P2 N1 X1 Q1 R1 N X Q R /\ yl_fun g) /\ ylForm N g k) /\ pr (yo_state h m g k) (pr d q) e. yl_upStep P1 N1 X1 Q1 R1 N X Q R) /\ pr (yo_state h m g k) (pr e r) e. yl_loStep P1 P2 N X Q R -> yl_low Q R e /\ E. o (pr (yo_state h m g k) (pr e o) e. yl_upStep P1 N1 X1 Q1 R1 N X Q R /\ yl_rel P2 N1 N o r)"
			(let* ((all (fst (fst (fst (up 1))))) (above (snd (fst (up 1)))) (below (snd (up 1))))
				(named (el (snd (fst 'anl)) (el-or
					(leaf `(Lsyl (!! ylBodyTo b x o) (iand (iand (iand ,all anr) ,above) ,below)))
					(el-ex '(b1 c1) (leaf
						(note `(Lsyl ylStepOut (iand ,(fst 'anr) ,below))
							`(iand (orrd (Lsyl ylOutEv anr))
								,(put-as 'o V
									`(iand
										(sylc xElL (Lsyl xEq2 (Lsyl xEq2 (opsSym anr))) (Lsyl (!! ylStepO h m g) (Lsyl ylOutUp (iand ,(list 'Lsyl (fst all) (up 2)) ,(at 2 1)))))
										(mpbird (Lsyl congr_yl_rel ,(iands same same same 'anr same)) (Lsyl ylOutRel (iand ,(list 'Lsyl (snd all) (up 2)) ,(at 2 1))))))))))
					(el-ex '(b1 c1) (leaf
						(note `(Lsyl (!! ylAnsTo h m g o)
								(iand (iand ,all (Lsyl (ylStepWait ,(vars 2)) (iand ,(fst 'anr) ,above))) (Lsyl (ylStepWait ,(vars 2)) (iand ,(fst 'anr) ,below))))
							`(iand (orrd ,(fst 'anr)) ,(snd 'anr))))))))))

		# States
		(define (with-body p k) `(mEqTrd ,p (Lsyl xEq2 (Lsyl xEq2 (Lsyl xEq2 ,k)))))
		(theorem F ylRelCases ((P2 N1 N class) (s t set)) #"yl_rel P2 N1 N s t -> (s = mz /\ t = mz \/ yl_enter P2 N1 s t) \/ ylSame N s t"
			(let ((same-states (λ (d eq form) `(orrd ,(ex '(h1 m1 g1 w1) `(iand (iand ,(with-body (fst (at d 1)) eq) ,(snd (at d 1))) (iand ,(at d 2) ,form)))))))
				(named (el 'Lid (el-or (leaf '(orld (orld anr)))
					(el-ex '(h1 m1 g1 p1 w1) (el-and (el-and (el-or
						(el-and (el-or
								(el-ex '(k1) (leaf (same-states 4 (at 4 3) `(orld (orld (mpbid (Lsyl ylBodyC (Lsyl (bi1i mSetEq) ,(fst 'anr))) ,(snd 'anr)))))))
								(el-ex '(b1 c1) (leaf (same-states 4 (at 4 3) `(orld (orrd ,(ex '(b1 c1) 'anr))))))))
						(el-ex '(b1 c1) (leaf
							`(orld (orrd ,(ex '(h1 m1 g1 b1 c1 w1)
										`(iand (iand ,(with-body (fst (at 3 1)) (fst (fst 'anr))) ,(snd (at 3 1))) (iand ,(at 3 2) (iand ,(snd (fst 'anr)) ,(snd 'anr)))))))))
						(el-ex '(b1 c1) (leaf
							(same-states 3 (fst (fst 'anr)) `(orrd ,(ex '(b1 c1) `(iand ,(snd (fst 'anr)) ,(snd 'anr))))))))))))))))
		(theorem F ylStepP ((P N X Q R class) (h m g k p set) (bound e r set))
			#"pr (yo_state h m g k) p e. yl_step P N X Q R -> E. e E. r p = pr e r"
			(let ((end (λ (d p e z zset) (put-as 'e V (put-as 'r zset `(mEqTrd (opsSym ,(snd (at (+ d 2) 1))) (mEqTrd ,(list 'Lsyl p (up 2)) (opsSym ,(cong2 (at (+ d 2) (+ d 1)) 'anr)))))))))
				(named (el `(!! xRelE s1 t1 ,state-set ,V) (el-ex '(s1 t1) (el-and (el-or
					(leaf `(Lsyl (!! eximi e (!! eximi r anl)) (Lsyl (!! yoStepE e r ,V) (sylc xElL ,(cong2 (fst (at 2 1)) (snd (at 2 1))) anr))))
					(el-ex '(h1 m1 g1 b1 c1) (el-and (el-or
						(el-ex '(e1) (leaf (split (snd 'anr) (end 4 (snd 'anr) 'e1 'mz '(xSetN pZeroNat)) (end 4 (snd 'anr) 'e1 'w (pS V V V wait-set)))))
						(el-ex '(f1 k1 i1 n1 a1 r1) (leaf (end 3 (snd (snd 'anr)) 'f1 'r1 V)))))))))))))
		(theorem F ylDef ((P N X Q R class) (s h m g k set) (bound e r set))
			#"~ run_ub (yl_step P N X Q R) s /\ s = yo_state h m g k -> E. e E. r pr (yo_state h m g k) (pr e r) e. yl_step P N X Q R"
			(named `(Lmpd (La1i em) (eord
					,(case-ex '(p1)
						(note `(sylc xElL (Lsyl xEq1 ,(snd (up 1))) anr)
							`(Lmpd (Lsyl (!! ylStepP e r) anr) (!! eximd e (!! eximd r (exp (sylc xElL (Lsyl xEq2 anr) ,(snd 'anl))))))))
					(exp (sylc absurd ,(fst 'anl)
							(iand (inotda (sylc absurd (La1i (xPairNe ,V)) (mEqTrd (opsSym ,(snd (fst 'anl))) anr))) anr)))))))

		(theorem F ylDefI ((R T class) (s t set) (hT #"xSet T")) #"pr s T e. R -> ~ run_ub R s"
			(named `(inotda (sylc absurd ,(snd 'anr) ,(put-as 'p1 'hT `(sylc xElL (Lsyl xEq2 (opsSym anr)) ,(fst 'anl)))))))
		(theorem F ylYoMz ((P T class) (s set) (Q wff) (ht #"xSet T")) #"s = mz /\ pr s T e. yo_step P -> Q"
			(named (el `(Lsyl (!! xRelE s1 t1 ,V ht) anr) (el-ex '(s1 t1) (el-and (el-ex '(h1 m1 g1 k1 e1 r1) (leaf
				`(sylc absurd (La1i (xPairNe ,V)) (mEqTrd (opsSym ,(fst (fst 'anr))) (mEqTrd ,(fst (at 2 1)) ,(fst (up 2))))))))))))
		(theorem F ylStepMz ((P N X Q R T class) (s set) (W wff) (ht #"xSet T")) #"s = mz /\ pr s T e. yl_step P N X Q R -> W"
			(let ((no (λ (p) `(sylc absurd (La1i (xPairNe ,V)) (mEqTrd (opsSym ,p) (mEqTrd ,(fst (at 3 1)) ,(fst (up 3))))))))
				(named (el `(Lsyl (!! xRelE s1 t1 ,V ht) anr) (el-ex '(s1 t1) (el-and (el-or
					(leaf `(Lsyl (ylYoMz ht) (iand ,(fst (up 2)) (sylc xElL ,(cong2 (fst (at 2 1)) (snd (at 2 1))) anr))))
					(el-ex '(h1 m1 g1 b1 c1) (el-and (el-or
						(el-ex '(e1) (leaf (no (fst (fst 'anr)))))
						(el-ex '(f1 k1 i1 n1 a1 r1) (leaf (no (fst (fst (fst 'anr))))))))))))))))
		(theorem F pub yl_relGo ((P1 P2 N1 X1 Q1 R1 N X Q R class) (s t set))
			#"(yl_names P1 P2 N1 X1 Q1 R1 N X Q R /\ yl_rel P2 N1 N s t) /\ ~ run_ub (yl_upStep P1 N1 X1 Q1 R1 N X Q R) s -> yl_enter P2 N1 s t \/ ~ run_ub (yl_loStep P1 P2 N X Q R) t"
			(named (el `(Lsyl ylRelCases ,(snd 'anl)) (el-or (el-or
				(leaf `(orrd (inotda (sylc absurd ,(fst 'anr) ,(snd (snd 'anl)))))) (leaf '(orld anr)))
				(el-ex '(h m g k) (leaf
					`(orrd
						,(uses '(d q) `(Lsyl (!! ylDef d q) (iand ,(snd (up 1)) ,(fst (fst 'anr))))
							(uses '(o)
								`(Lsyl (!! ylFormGo h m g o) (iand (iand (iand ,(fst (fst (up 2))) ,(fst (snd (at 2 1)))) ,(snd (snd (at 2 1)))) anr))
								`(Lsyl (ylDefI ,(vars 2)) (sylc xElL (Lsyl xEq1 (opsSym ,(snd (fst (at 3 1))))) anr)))))))))))
		(theorem F pub yl_relTo ((P1 P2 N1 X1 Q1 R1 N X Q R class) (s t e r set) (bound o set))
			#"((yl_names P1 P2 N1 X1 Q1 R1 N X Q R /\ yl_rel P2 N1 N s t) /\ ~ run_ub (yl_upStep P1 N1 X1 Q1 R1 N X Q R) s) /\ pr t (pr e r) e. yl_loStep P1 P2 N X Q R -> yl_enter P2 N1 s t \/ yl_low Q R e /\ E. o (pr s (pr e o) e. yl_upStep P1 N1 X1 Q1 R1 N X Q R /\ yl_rel P2 N1 N o r)"
			(named (el `(Lsyl ylRelCases ,(snd (fst 'anl))) (el-or (el-or
				(leaf `(Lsyl (ylStepMz ,(vars 2)) (iand ,(snd 'anr) ,(snd 'anl)))) (leaf '(orld anr)))
				(el-ex '(h m g k) (leaf
					`(orrd
						,(uses '(d q) `(Lsyl (!! ylDef d q) (iand ,(snd (fst (up 1))) ,(fst (fst 'anr))))
							`(Lmpd
								(Lsyl (!! ylFormTo h m g o)
									(iand (iand (iand (iand ,(fst (fst (fst (up 2)))) ,(fst (snd (at 2 1)))) ,(snd (snd (at 2 1)))) anr)
										(sylc xElL (Lsyl xEq1 ,(snd (fst (at 2 1)))) ,(snd (up 2)))))
								(anim2d (!! eximd o (anim1d (Lsyl xElL (Lsyl xEq1 (opsSym ,(fst (fst (at 2 1))))))))))))))))))
))
