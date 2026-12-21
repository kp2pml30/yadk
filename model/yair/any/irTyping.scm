# Transpiled once from R2.3.4/yair/irTyping.mm1 at 2e9842bb916d; this is the source
(define-library (model yair any irTyping)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair any irSem) F) model/yair/any/irSem:)
		(prefix (only (model yair any irTsem) F) model/yair/any/irTsem:)
		(only (logic zf logic) foldl))
	(export F irt-pj irt-cmpl irt-cmp irt-up irt-expn irt-eqs irt-app irt-iands irt-iexs irt-eexs irt-elim irt-elimR irt-mkT irt-c7 irt-cCTX irt-cR irt-cTS irt-cTY irt-cAR)
	(begin
		(define F (unit "model/yair/any/irTyping"))
		(import-unit F model/yair/any/irSem:F)
		(import-unit F model/yair/any/irTsem:F)
		# projection `i` out of a left nested conjunction of `n`
		(define (irt-pj n i)
			(if (= n 1) 'Lid (if (= i n) 'anr (if (= n 2) 'anl (list 'Lsyl (irt-pj (- n 1) i) 'anl)))))
		(define (irt-cmpl l) (if (null? (cdr l)) (car l) (list 'Lsyl (car l) (irt-cmpl (cdr l)))))
		(define irt-cmp
			(mm1-fix-variadic (lambda (irt-cmp %args) (let* ((l (list-tail %args 0))) (irt-cmpl l)))))
		# lift a projection under `n` more conjunctions
		(define (irt-up n p) (if (= n 0) p (irt-up (- n 1) (list 'Lsyl p 'anl))))
		(define (irt-expn k p) (if (< k 2) p (irt-expn (- k 1) (list 'exp p))))
		# `n` equations, `Lid` at `k` and reflexivity elsewhere
		(define (irt-eqs n k)
			(if (= n 1) (if (= k 1) 'Lid 'eqidd) (list 'iand (irt-eqs (- n 1) k) (if (= k n) 'Lid 'eqidd))))
		(define irt-app
			(mm1-fix-variadic
				(lambda (irt-app %args)
					(let* ((th (list-ref %args 0)) (ps (list-tail %args 1)))
						(foldl (cdr ps) (list 'Lsyl th (car ps)) (lambda (acc p) (list 'Lmpd p acc)))))))
		(define irt-iands
			(mm1-fix-variadic
				(lambda (irt-iands %args)
					(let* ((l (list-tail %args 0)))
						(foldl (cdr l) (car l) (lambda (acc p) (list 'iand acc p)))))))
		(define (irt-iexs n p) (if (= n 0) p (list 'Lsyl 'iex (irt-iexs (- n 1) p))))
		(define (irt-eexs xs p) (if (null? xs) p (list '!! 'eex (car xs) (irt-eexs (cdr xs) p))))
		# from `X /\ B -> K` to `X -> E. xs B -> K`
		(define (irt-elim xs body) (list 'Lcom12 (irt-eexs xs (list 'Lcom12 (list 'exp body)))))
		# from `(Y /\ S) /\ B -> K` to `Y /\ (S /\ E. xs B) -> K`
		(define (irt-elimR xs body) (list 'sylbir 'anass (list 'imp (irt-elim xs body))))
		# a type state `y2` from the value step's components, given its type step under `G /\ tstate .. y2`
		(define (irt-mkT step)
			(list 'Lmpd '(La1i (!! ir_tstateExists y2)) (list 'eximd (list 'exp (list 'iand 'anr step)))))
		# parts of `CTX /\ R /\ PHI` seen from `(_ /\ h) /\ body`
		(define (irt-c7 i) (irt-cmp (irt-pj 7 i) 'anll))
		(define irt-cCTX '(Lsyl anll anll))
		(define irt-cR (irt-c7 6))
		(define irt-cTS (irt-cmp 'anll (irt-pj 7 7) 'anll))
		(define irt-cTY (irt-cmp 'anlr (irt-pj 7 7) 'anll))
		(define irt-cAR (irt-cmp 'anr (irt-pj 7 7) 'anll))
		(theorem F irt_stateCong ((p b g w q s p2 b2 g2 w2 q2 s2 set))
			#"p =s p2 /\ b =s b2 /\ g =s g2 /\ w =s w2 /\ q =s q2 /\ s =s s2 -> (ir_state p b g w q s <-> ir_state p2 b2 g2 w2 q2 s2)"
			`(!! exeqd x @ !! exeqd y @ !! exeqd z @ aneqd
				(aneqd
					(aneqd (bitrd (Lsyl opCongA ,(irt-pj 6 4)) (Lsyl opCongB ,(irt-pj 6 5)))
						(Lsyl opCongA ,(irt-pj 6 3))) (Lsyl opCongA ,(irt-pj 6 2)))
				(bitrd (Lsyl opCongA ,(irt-pj 6 1)) (Lsyl opCongP ,(irt-pj 6 6)))))
		(theorem F irt_tstateCong ((p b g q s p2 b2 g2 q2 s2 set))
			#"p =s p2 /\ b =s b2 /\ g =s g2 /\ q =s q2 /\ s =s s2 -> (ir_tstate p b g q s <-> ir_tstate p2 b2 g2 q2 s2)"
			`(!! exeqd x @ !! exeqd y @ aneqd
				(aneqd (bitrd (Lsyl opCongA ,(irt-pj 5 3)) (Lsyl opCongB ,(irt-pj 5 4)))
					(Lsyl opCongA ,(irt-pj 5 2)))
				(bitrd (Lsyl opCongA ,(irt-pj 5 1)) (Lsyl opCongP ,(irt-pj 5 5)))))
		(theorem F irt_typedCong ((V P class) (l L l2 L2 set))
			#"l =s l2 /\ L =s L2 -> (ir_typed V P l L <-> ir_typed V P l2 L2)"
			'(!! exeqd c @ !! exeqd d @ !! exeqd s @ !! exeqd n @ !! exeqd y @ !! exeqd z @ aneq1d @
				aneq1d @ aneq1d @ aneq1d @ aneq1d @ bitrd (Lsyl opCongA anl) (Lsyl opCongB anr)))
		(theorem F irt_t1Cong ((p p2 set)) #"p =s p2 -> (yT1 p <-> yT1 p2)"
			'(!! exeqd z @ aneq2d upCongU))
		(theorem F irt_t1NE ((p set)) #"yT1 p -> ~ zEmpty p"
			'(!! eex z @ Lsyl (Lcon2 emptyNo) (Lsyl upLeft anr)))
		(theorem F irt_noArg ((z set) (X wff)) #"zEmpty z -> yT1 z -> X"
			'(Lcom12 @ Lsyl absurd irt_t1NE))
		(theorem F irt_endTyped ((V P class) (w n m set)) #"zEmpty n -> zOp w n m -> ir_typed V P m n"
			'(exp @ mpbird (Lsyl ir_typedEnd anl) @ Lsyl (!! put s2 @ bi2d @ !! exeqd n2 @ aneq2d opCongA)
				@ !! put n2 @ bi2d @ aneqd emptyCong opCongB))
		(theorem F irt_phiCong ((V P class) (p b g q G Q t p2 b2 g2 q2 G2 Q2 t2 set))
			#"p =s p2 /\ b =s b2 /\ g =s g2 /\ q =s q2 /\ G =s G2 /\ Q =s Q2 /\ t =s t2 -> (ir_tstate p b G Q t /\ ir_typed V P g G /\ (yT1 p -> ir_typed V P q Q) <-> ir_tstate p2 b2 G2 Q2 t2 /\ ir_typed V P g2 G2 /\ (yT1 p2 -> ir_typed V P q2 Q2))"
			`(aneqd
				(aneqd
					(Lsyl irt_tstateCong
						,(irt-iands (irt-pj 7 1) (irt-pj 7 2) (irt-pj 7 5) (irt-pj 7 6) (irt-pj 7 7)))
					(Lsyl irt_typedCong (iand ,(irt-pj 7 3) ,(irt-pj 7 5))))
				(imeqd (Lsyl irt_t1Cong ,(irt-pj 7 1))
					(Lsyl irt_typedCong (iand ,(irt-pj 7 4) ,(irt-pj 7 6))))))
		(theorem F irt_putGQ ((bound G Q set) (V P class) (p b g q t G1 Q1 set))
			#"ir_tstate p b G1 Q1 t /\ ir_typed V P g G1 /\ (yT1 p -> ir_typed V P q Q1) -> E. G E. Q (ir_tstate p b G Q t /\ ir_typed V P g G /\ (yT1 p -> ir_typed V P q Q))"
			`(Lsyl (!! put G @ bi2d @ !! exeqd Q @ Lsyl irt_phiCong ,(irt-eqs 7 5))
				(!! put Q @ bi2d @ Lsyl irt_phiCong ,(irt-eqs 7 6))))
		(theorem F irt_ren ((bound G Q G2 Q2 set) (V P class) (p b g q t set))
			#"E. G E. Q (ir_tstate p b G Q t /\ ir_typed V P g G /\ (yT1 p -> ir_typed V P q Q)) -> E. G2 E. Q2 (ir_tstate p b G2 Q2 t /\ ir_typed V P g G2 /\ (yT1 p -> ir_typed V P q Q2))"
			'(!! eex G @ !! eex Q @ !! irt_putGQ G2 Q2))
		(theorem F irt_Bcong ((bound G Q set) (V P class) (s t p b g w q p2 b2 g2 w2 q2 set))
			#"p =s p2 /\ b =s b2 /\ g =s g2 /\ w =s w2 /\ q =s q2 -> ((ir_state p b g w q s -> E. G E. Q (ir_tstate p b G Q t /\ ir_typed V P g G /\ (yT1 p -> ir_typed V P q Q))) <-> (ir_state p2 b2 g2 w2 q2 s -> E. G E. Q (ir_tstate p2 b2 G Q t /\ ir_typed V P g2 G /\ (yT1 p2 -> ir_typed V P q2 Q))))"
			`(imeqd (Lsyl irt_stateCong (iand Lid eqidd))
				(!! exeqd G @ !! exeqd Q @ Lsyl irt_phiCong
					,(irt-iands (irt-pj 5 1) (irt-pj 5 2) (irt-pj 5 3) (irt-pj 5 5) 'eqidd 'eqidd 'eqidd))))
		(theorem F irt_Jget ((bound p b g w q G Q G2 Q2 set) (V P class) (s t p1 b1 g1 w1 q1 set))
			#"A. p A. b A. g A. w A. q (ir_state p b g w q s -> E. G E. Q (ir_tstate p b G Q t /\ ir_typed V P g G /\ (yT1 p -> ir_typed V P q Q))) -> ir_state p1 b1 g1 w1 q1 s -> E. G2 E. Q2 (ir_tstate p1 b1 G2 Q2 t /\ ir_typed V P g1 G2 /\ (yT1 p1 -> ir_typed V P q1 Q2))"
			`(syl6 irt_ren @ Lsyl (!! get q @ bi1d @ Lsyl irt_Bcong ,(irt-eqs 5 5)) @ Lsyl
				(!! get w @ bi1d @ !! aleqd q @ Lsyl irt_Bcong ,(irt-eqs 5 4)) @ Lsyl
				(!! get g @ bi1d @ !! aleqd w @ !! aleqd q @ Lsyl irt_Bcong ,(irt-eqs 5 3)) @ Lsyl
				(!! get b @ bi1d @ !! aleqd g @ !! aleqd w @ !! aleqd q @ Lsyl irt_Bcong ,(irt-eqs 5 2)) @
				!! get p @ bi1d @ !! aleqd b @ !! aleqd g @ !! aleqd w @ !! aleqd q @ Lsyl irt_Bcong
				,(irt-eqs 5 1)))
		(theorem F irt_JcongT ((bound p b g w q G Q set) (V P class) (d t t2 set))
			#"t =s t2 -> (A. p A. b A. g A. w A. q (ir_state p b g w q d -> E. G E. Q (ir_tstate p b G Q t /\ ir_typed V P g G /\ (yT1 p -> ir_typed V P q Q))) <-> A. p A. b A. g A. w A. q (ir_state p b g w q d -> E. G E. Q (ir_tstate p b G Q t2 /\ ir_typed V P g G /\ (yT1 p -> ir_typed V P q Q))))"
			`(!! aleqd p @ !! aleqd b @ !! aleqd g @ !! aleqd w @ !! aleqd q @ imeq2d @ !! exeqd G @ !!
				exeqd Q @ Lsyl irt_phiCong ,(irt-eqs 7 7)))
		(theorem F irt_J ((bound p b g w q G Q set) (V P class) (d t p1 b1 g1 w1 q1 G1 Q1 set))
			#"ir_state p1 b1 g1 w1 q1 d -> ir_tstate p1 b1 G1 Q1 t /\ ir_typed V P g1 G1 /\ (yT1 p1 -> ir_typed V P q1 Q1) -> A. p A. b A. g A. w A. q (ir_state p b g w q d -> E. G E. Q (ir_tstate p b G Q t /\ ir_typed V P g G /\ (yT1 p -> ir_typed V P q Q)))"
			(mm1-proof
				(let* ((inj '(sylc ir_stateInj anr anll)))
					(refine
						`(exp
							(!! iald p
								(!! iald b (!! iald g (!! iald w (!! iald q (exp (Lsyl irt_putGQ (mpbird (Lsyl irt_phiCong ,(irt-iands (irt-cmp (irt-pj 5 1) inj) (irt-cmp (irt-pj 5 2) inj) (irt-cmp (irt-pj 5 3) inj) (irt-cmp (irt-pj 5 5) inj) 'eqidd 'eqidd 'eqidd)) anlr)))))))))))))
		(theorem F irt_Kput ((bound t p b g w q G Q set) (V P class) (t0 y d set))
			#"yReach (ir_tW P) t0 y -> A. p A. b A. g A. w A. q (ir_state p b g w q d -> E. G E. Q (ir_tstate p b G Q y /\ ir_typed V P g G /\ (yT1 p -> ir_typed V P q Q))) -> E. t (yReach (ir_tW P) t0 t /\ A. p A. b A. g A. w A. q (ir_state p b g w q d -> E. G E. Q (ir_tstate p b G Q t /\ ir_typed V P g G /\ (yT1 p -> ir_typed V P q Q))))"
			'(exp @ !! put t @ bi2d @ aneqd reachCongR irt_JcongT))
		(theorem F irt_Kren ((bound t p b g w q G Q u set) (V P class) (t0 d set))
			#"E. t (yReach (ir_tW P) t0 t /\ A. p A. b A. g A. w A. q (ir_state p b g w q d -> E. G E. Q (ir_tstate p b G Q t /\ ir_typed V P g G /\ (yT1 p -> ir_typed V P q Q)))) -> E. u (yReach (ir_tW P) t0 u /\ A. p A. b A. g A. w A. q (ir_state p b g w q d -> E. G E. Q (ir_tstate p b G Q u /\ ir_typed V P g G /\ (yT1 p -> ir_typed V P q Q))))"
			'(!! eex t @ !! put u @ bi2d @ aneqd reachCongR irt_JcongT))
		(theorem F irt_next ((bound t p b g w q G Q set) (V P class) (t0 t1 y d p1 b1 g1 w1 q1 G1 Q1 set))
			#"yReach (ir_tW P) t0 t1 -> ir_tstep P t1 y -> ir_state p1 b1 g1 w1 q1 d -> ir_tstate p1 b1 G1 Q1 y /\ ir_typed V P g1 G1 /\ (yT1 p1 -> ir_typed V P q1 Q1) -> E. t (yReach (ir_tW P) t0 t /\ A. p A. b A. g A. w A. q (ir_state p b g w q d -> E. G E. Q (ir_tstate p b G Q t /\ ir_typed V P g G /\ (yT1 p -> ir_typed V P q Q))))"
			`(exp
				(exp
					(exp
						,(irt-app 'irt_Kput
							(list 'sylc 'ir_reachSnoc (irt-pj 4 1) (list 'Lsyl '(bi2i ir_tWStep) (irt-pj 4 2)))
							(irt-app 'irt_J (irt-pj 4 3) (irt-pj 4 4)))))))
		# Move to a type state built from the components the value step produced
		(theorem F irt_go ((bound y2 t p b g w q G Q set) (V P class) (t0 t1 d p1 b1 G1 Q1 g1 w1 q1 set))
			#"yReach (ir_tW P) t0 t1 -> ir_state p1 b1 g1 w1 q1 d -> ir_typed V P g1 G1 -> (yT1 p1 -> ir_typed V P q1 Q1) -> E. y2 (ir_tstate p1 b1 G1 Q1 y2 /\ ir_tstep P t1 y2) -> E. t (yReach (ir_tW P) t0 t /\ A. p A. b A. g A. w A. q (ir_state p b g w q d -> E. G E. Q (ir_tstate p b G Q t /\ ir_typed V P g G /\ (yT1 p -> ir_typed V P q Q))))"
			(irt-expn 4
				(irt-elim '(y2)
					(irt-app 'irt_next (irt-pj 5 1) (irt-cmp 'anr (irt-pj 5 5)) (irt-pj 5 2)
						(irt-iands (irt-cmp 'anl (irt-pj 5 5)) (irt-pj 5 3) (irt-pj 5 4))))))
		(theorem F irt_can ((bound y set) (P class) (v0 q0 b0 z0 n0 t0 t1 set))
			#"ir_valid P /\ ir_block v0 q0 b0 e. P /\ zEmpty z0 /\ zEmpty n0 /\ ir_tstate z0 b0 q0 n0 t0 -> yReach (ir_tW P) t0 t1 -> E. y ir_tstep P t1 y \/ ir_tdone t1"
			`(exp
				,(irt-app 'ir_validE (irt-pj 6 1) (irt-pj 6 2) (irt-pj 6 3) (irt-pj 6 4) (irt-pj 6 5)
					(irt-pj 6 6))))
		(theorem F irt_must ((bound y set) (P class) (v0 q0 b0 z0 n0 t0 t1 set))
			#"ir_valid P /\ ir_block v0 q0 b0 e. P /\ zEmpty z0 /\ zEmpty n0 /\ ir_tstate z0 b0 q0 n0 t0 -> yReach (ir_tW P) t0 t1 -> ~ ir_tdone t1 -> E. y ir_tstep P t1 y"
			'(syl6 Lcon1 irt_can))
		# Preservation of the typing invariant, one lemma per shape of a value step
		(theorem F irt_cCode
			((bound t p b g w q G Q f a k y c m n set) (V P class)
				(v0 q0 b0 z0 n0 t0 t1 d p1 b1 g1 w1 q1 G1 Q1 set))
			#"ir_valid P /\ ir_block v0 q0 b0 e. P /\ zEmpty z0 /\ zEmpty n0 /\ ir_tstate z0 b0 q0 n0 t0 /\ yReach (ir_tW P) t0 t1 /\ (ir_tstate p1 b1 G1 Q1 t1 /\ ir_typed V P g1 G1 /\ (yT1 p1 -> ir_typed V P q1 Q1)) -> zEmpty p1 -> E. f E. a E. k E. y E. c E. m E. n (yT1 y /\ zEmpty n /\ zOp w1 n m /\ ir_state y c g1 w1 m d /\ (b1 = ir_op f a k /\ c = ir_pair a (ir_kOp f k) \/ b1 = ir_eff f a k /\ c = ir_pair a (ir_kEff f k) \/ b1 = ir_jmp f a /\ c = ir_pair a (ir_kJmp f))) -> E. t (yReach (ir_tW P) t0 t /\ A. p A. b A. g A. w A. q (ir_state p b g w q d -> E. G E. Q (ir_tstate p b G Q t /\ ir_typed V P g G /\ (yT1 p -> ir_typed V P q Q))))"
			(mm1-proof
				(let*
					((bj (lambda (j) (irt-cmp (irt-pj 5 j) 'anr)))
						(sub
							(lambda (ts)
								(list 'exp (irt-app 'irt_go (irt-up 1 irt-cR) (irt-up 1 (bj 4)) (irt-up 1 irt-cTY) (list 'a1d (irt-app 'irt_endTyped (irt-up 1 (bj 2)) (irt-up 1 (bj 3)))) (irt-mkT (list 'mpbird (irt-app ts (irt-up 2 irt-cTS) (irt-up 2 'anlr) (irt-up 1 '(Lsyl anl anr))) (irt-iexs 3 (irt-iands (irt-up 2 (bj 1)) (irt-up 2 (bj 2)) (irt-up 1 '(Lsyl anr anr)) 'anr)))))))))
					(refine
						(list 'exp
							(irt-elim '(f a k y c m n)
								(list 'Lmpd (bj 5) (list 'eord (list 'eord (sub 'ir_tstepOp) (sub 'ir_tstepEff)) (sub 'ir_tstepJmp)))))))))
		(theorem F irt_cArg
			((bound t p b g w q G Q i a k x c m set) (V P class)
				(v0 q0 b0 z0 n0 t0 t1 d p1 b1 g1 w1 q1 G1 Q1 set))
			#"ir_valid P /\ ir_block v0 q0 b0 e. P /\ zEmpty z0 /\ zEmpty n0 /\ ir_tstate z0 b0 q0 n0 t0 /\ yReach (ir_tW P) t0 t1 /\ (ir_tstate p1 b1 G1 Q1 t1 /\ ir_typed V P g1 G1 /\ (yT1 p1 -> ir_typed V P q1 Q1)) -> yT1 p1 -> E. i E. a E. k E. x E. c E. m (b1 = ir_pair (ir_pair i a) k /\ ir_look g1 i x /\ c = ir_pair a k /\ zOp x q1 m /\ ir_state p1 c g1 w1 m d) -> E. t (yReach (ir_tW P) t0 t /\ A. p A. b A. g A. w A. q (ir_state p b g w q d -> E. G E. Q (ir_tstate p b G Q t /\ ir_typed V P g G /\ (yT1 p -> ir_typed V P q Q))))"
			(mm1-proof
				(let* ((bj (lambda (j) (irt-cmp (irt-pj 5 j) 'anr))))
					(let*
						((must (irt-app 'irt_must irt-cCTX irt-cR (irt-app 'ir_tdoneArg irt-cTS 'anlr (bj 1))))
							(typed
								(list 'mpbird (irt-app 'ir_typedCons (irt-up 2 (bj 4)) 'anr) (list 'iand (irt-app 'ir_typedLook (irt-up 2 irt-cTY) 'anlr (irt-up 2 (bj 2))) (list 'Lmpd (irt-up 2 'anlr) (irt-up 2 irt-cAR)))))
							(step
								(list 'mpbird (irt-app 'ir_tstepArg (irt-up 3 irt-cTS) (irt-up 3 'anlr) (irt-up 3 (bj 1))) (irt-iexs 3 (irt-iands '(Lsyl anr anll) (irt-up 3 (bj 3)) '(Lsyl anr anl) 'anr)))))
						(let*
							((et (list 'Lmpd must (list 'Lcom12 (list 'eex (list 'Lcom12 (list 'syl6 (list 'eximi (list 'eex (list 'eex (irt-pj 4 1)))) (list 'bi1d (irt-app 'ir_tstepArg irt-cTS 'anlr (bj 1))))))))))
							(with-dummies (aux1 aux2 aux3)
								(list 'exp (irt-elim '(i a k x c m) (list 'Lmpd et (irt-elim '(T) (list 'mpi '(!! orderedPairExists n2) (irt-elim '(n2) (irt-app 'irt_go (irt-up 2 irt-cR) (irt-up 2 (bj 5)) (irt-up 2 irt-cTY) (list 'a1d typed) (irt-mkT step))))))))))))))
		(theorem F irt_cKOp
			((bound t p b g w q G Q f k x z h n set) (V P class)
				(v0 q0 b0 z0 n0 t0 t1 d p1 b1 g1 w1 q1 G1 set) (bound Q1 set))
			#"ir_valid P /\ ir_block v0 q0 b0 e. P /\ zEmpty z0 /\ zEmpty n0 /\ ir_tstate z0 b0 q0 n0 t0 /\ yReach (ir_tW P) t0 t1 /\ (ir_tstate p1 b1 G1 Q1 t1 /\ ir_typed V P g1 G1 /\ (yT1 p1 -> ir_typed V P q1 Q1)) -> yT1 p1 -> E. f E. k (b1 = ir_pair cz (ir_kOp f k) /\ ir_opG V f q1 /\ E. x (ir_opR V f q1 x /\ ir_gate V P f x /\ E. z E. h E. n (zEmpty z /\ zOp x g1 h /\ zEmpty n /\ ir_state z k h w1 n d))) -> E. t (yReach (ir_tW P) t0 t /\ A. p A. b A. g A. w A. q (ir_state p b g w q d -> E. G E. Q (ir_tstate p b G Q t /\ ir_typed V P g G /\ (yT1 p -> ir_typed V P q Q))))"
			(mm1-proof
				(let*
					((bj (lambda (j) (irt-cmp (irt-pj 4 j) 'anr))) (sh '(Lsyl anl anr)) (gate '(Lsyl anr anr)))
					(let*
						((must
								(irt-app 'irt_must (irt-up 2 irt-cCTX) (irt-up 2 irt-cR) (irt-app 'ir_tdoneKOp (irt-up 2 irt-cTS) (irt-up 2 'anlr) (irt-up 2 sh))))
							(iff (irt-app 'ir_tstepKOp (irt-up 2 irt-cTS) (irt-up 2 'anlr) (irt-up 2 sh))))
						(let*
							((er (list 'Lmpd must (list 'Lcom12 (list 'eex (list 'Lcom12 (list 'syl6 '(eximi anl) (list 'bi1d iff)))))))
								(typed (list 'mpbird (irt-app 'ir_typedCons (irt-up 2 (bj 2)) 'anr) (list 'iand (list 'Lmpd 'anlr (list 'Lsyl '(Lsyl eal eal) (irt-up 3 gate))) (irt-up 4 irt-cTY))))
								(step (list 'mpbird (irt-app 'ir_tstepKOp (irt-up 5 irt-cTS) (irt-up 5 'anlr) (irt-up 5 sh)) (list 'Lsyl 'iex (list 'iand '(Lsyl anr anll) (irt-iexs 3 (irt-iands (irt-up 3 (bj 1)) '(Lsyl anr anl) (irt-up 3 (bj 3)) 'anr)))))))
							(with-dummies (aux1 aux2 aux3 aux4)
								(list 'exp (irt-elim '(f k) (irt-elimR '(x) (irt-elimR '(z h n) (list 'Lmpd er (irt-elim '(r) (list 'mpi '(!! orderedPairExists h2) (irt-elim '(h2) (irt-app 'irt_go (irt-up 4 irt-cR) (irt-up 2 (bj 4)) typed (irt-app 'irt_noArg (irt-up 2 (bj 1))) (irt-mkT step))))))))))))))))
		(theorem F irt_cKEff
			((bound t p b g w q G Q f k u z n set) (V P class) (v0 q0 b0 z0 n0 t0 t1 d p1 b1 g1 q1 G1 Q1 set))
			#"ir_valid P /\ ir_block v0 q0 b0 e. P /\ zEmpty z0 /\ zEmpty n0 /\ ir_tstate z0 b0 q0 n0 t0 /\ yReach (ir_tW P) t0 t1 /\ (ir_tstate p1 b1 G1 Q1 t1 /\ ir_typed V P g1 G1 /\ (yT1 p1 -> ir_typed V P q1 Q1)) -> yT1 p1 -> E. f E. k (b1 = ir_pair cz (ir_kEff f k) /\ ir_effG V P f q1 /\ E. u (ir_effR V f q1 u /\ E. z E. n (zEmpty z /\ zEmpty n /\ ir_state z k g1 u n d))) -> E. t (yReach (ir_tW P) t0 t /\ A. p A. b A. g A. w A. q (ir_state p b g w q d -> E. G E. Q (ir_tstate p b G Q t /\ ir_typed V P g G /\ (yT1 p -> ir_typed V P q Q))))"
			(mm1-proof
				(let* ((sh '(Lsyl anl anr)))
					(let*
						((must
								(irt-app 'irt_must (irt-up 2 irt-cCTX) (irt-up 2 irt-cR) (irt-app 'ir_tdoneKEff (irt-up 2 irt-cTS) (irt-up 2 'anlr) (irt-up 2 sh))))
							(iff (irt-app 'ir_tstepKEff (irt-up 2 irt-cTS) (irt-up 2 'anlr) (irt-up 2 sh))))
						(let*
							((ee (list 'Lmpd must (list 'Lcom12 (list 'eex (list 'Lcom12 (list 'syl6 'anl (list 'bi1d iff))))))))
							(let*
								((step (list 'mpbird (irt-app 'ir_tstepKEff (irt-up 3 irt-cTS) (irt-up 3 'anlr) (irt-up 3 sh)) (list 'iand (irt-up 1 ee) (irt-iexs 2 (irt-iands '(Lsyl anll (Lsyl anr anl)) '(Lsyl anlr (Lsyl anr anl)) 'anr))))))
								(with-dummies (aux1 aux2 aux3) (list 'exp (irt-elim '(f k) (irt-elimR '(u) (irt-elimR '(z n) (irt-app 'irt_go (irt-up 2 irt-cR) '(Lsyl anr anr) (irt-up 2 irt-cTY) (irt-app 'irt_noArg '(Lsyl anll anr)) (irt-mkT step)))))))))))))
		(theorem F irt_cBr
			((bound t p b g w q G Q i a k v set) (V P class) (v0 q0 b0 z0 n0 t0 t1 d p1 b1 g1 w1 q1 G1 Q1 set))
			#"ir_valid P /\ ir_block v0 q0 b0 e. P /\ zEmpty z0 /\ zEmpty n0 /\ ir_tstate z0 b0 q0 n0 t0 /\ yReach (ir_tW P) t0 t1 /\ (ir_tstate p1 b1 G1 Q1 t1 /\ ir_typed V P g1 G1 /\ (yT1 p1 -> ir_typed V P q1 Q1)) -> zEmpty p1 -> E. i E. a E. k E. v (b1 = ir_br i a k /\ ir_look g1 i v /\ (wNum V c1 c1 v /\ ir_state p1 a g1 w1 q1 d \/ wNum V c1 cz v /\ ir_state p1 k g1 w1 q1 d)) -> E. t (yReach (ir_tW P) t0 t /\ A. p A. b A. g A. w A. q (ir_state p b g w q d -> E. G E. Q (ir_tstate p b G Q t /\ ir_typed V P g G /\ (yT1 p -> ir_typed V P q Q))))"
			(mm1-proof
				(let* ((sh '(Lsyl anll anr)))
					(let*
						((must (irt-app 'irt_must irt-cCTX irt-cR (irt-app 'ir_tdoneBr irt-cTS 'anlr sh)))
							(iff (irt-app 'ir_tstepBr irt-cTS 'anlr sh)))
						(let*
							((ew (list 'Lmpd must (list 'Lcom12 (list 'eex (list 'Lcom12 (list 'syl6 'anl (list 'bi1d iff))))))))
							(let*
								((br (lambda (o) (list 'exp (irt-app 'irt_go (irt-up 1 irt-cR) '(Lsyl anr anr) (irt-up 1 irt-cTY) (irt-up 1 irt-cAR) (irt-mkT (list 'mpbird (irt-app 'ir_tstepBr (irt-up 2 irt-cTS) (irt-up 2 'anlr) (irt-up 2 sh)) (list 'iand (irt-up 2 ew) (list 'Lsyl o 'anr)))))))))
								(with-dummies (aux1 aux2 aux3 aux4) (list 'exp (irt-elim '(i a k v) (list 'Lmpd '(Lsyl anr anr) (list 'eord (br 'orl) (br 'orr))))))))))))
		(theorem F irt_pres2
			((bound t p b g w q G Q f a k y c m n i x z h u v set) (V P class)
				(v0 q0 b0 z0 n0 t0 t1 d p1 b1 g1 w1 q1 G1 set) (bound Q1 set))
			#"ir_valid P /\ ir_block v0 q0 b0 e. P /\ zEmpty z0 /\ zEmpty n0 /\ ir_tstate z0 b0 q0 n0 t0 -> yReach (ir_tW P) t0 t1 -> (ir_tstate p1 b1 G1 Q1 t1 /\ ir_typed V P g1 G1 /\ (yT1 p1 -> ir_typed V P q1 Q1)) -> (zEmpty p1 /\ E. f E. a E. k E. y E. c E. m E. n (yT1 y /\ zEmpty n /\ zOp w1 n m /\ ir_state y c g1 w1 m d /\ (b1 = ir_op f a k /\ c = ir_pair a (ir_kOp f k) \/ b1 = ir_eff f a k /\ c = ir_pair a (ir_kEff f k) \/ b1 = ir_jmp f a /\ c = ir_pair a (ir_kJmp f))) \/ yT1 p1 /\ E. i E. a E. k E. x E. c E. m (b1 = ir_pair (ir_pair i a) k /\ ir_look g1 i x /\ c = ir_pair a k /\ zOp x q1 m /\ ir_state p1 c g1 w1 m d) \/ yT1 p1 /\ E. f E. k (b1 = ir_pair cz (ir_kOp f k) /\ ir_opG V f q1 /\ E. x (ir_opR V f q1 x /\ ir_gate V P f x /\ E. z E. h E. n (zEmpty z /\ zOp x g1 h /\ zEmpty n /\ ir_state z k h w1 n d))) \/ yT1 p1 /\ E. f E. k (b1 = ir_pair cz (ir_kEff f k) /\ ir_effG V P f q1 /\ E. u (ir_effR V f q1 u /\ E. z E. n (zEmpty z /\ zEmpty n /\ ir_state z k g1 u n d))) \/ zEmpty p1 /\ E. i E. a E. k E. v (b1 = ir_br i a k /\ ir_look g1 i v /\ (wNum V c1 c1 v /\ ir_state p1 a g1 w1 q1 d \/ wNum V c1 cz v /\ ir_state p1 k g1 w1 q1 d))) -> E. t (yReach (ir_tW P) t0 t /\ A. p A. b A. g A. w A. q (ir_state p b g w q d -> E. G E. Q (ir_tstate p b G Q t /\ ir_typed V P g G /\ (yT1 p -> ir_typed V P q Q))))"
			'(exp
				(exp
					(eord
						(eord (eord (eord (impd irt_cCode) (impd irt_cArg)) (impd irt_cKOp))
							(impd irt_cKEff)) (impd irt_cBr)))))
		(theorem F irt_pres1 ((bound t p b g w q G Q set) (V P class) (v0 q0 b0 z0 n0 t0 t1 s d set))
			#"ir_valid P /\ ir_block v0 q0 b0 e. P /\ zEmpty z0 /\ zEmpty n0 /\ ir_tstate z0 b0 q0 n0 t0 -> yReach (ir_tW P) t0 t1 -> A. p A. b A. g A. w A. q (ir_state p b g w q s -> E. G E. Q (ir_tstate p b G Q t1 /\ ir_typed V P g G /\ (yT1 p -> ir_typed V P q Q))) -> ir_step V P s d -> E. t (yReach (ir_tW P) t0 t /\ A. p A. b A. g A. w A. q (ir_state p b g w q d -> E. G E. Q (ir_tstate p b G Q t /\ ir_typed V P g G /\ (yT1 p -> ir_typed V P q Q))))"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
				(irt-expn 3
					(irt-elim '(p2 b2 g2 w2 q2)
						(list 'Lmpd '(sylc irt_Jget (Lsyl anr anl) (Lsyl anl anr))
							(irt-elim '(G2 Q2)
								(irt-app 'irt_pres2 '(Lsyl anll anll) '(Lsyl anlr anll) 'anr '(Lsyl anr (Lsyl anr anl)))))))))
		(theorem F irt_pres0 ((bound t p b g w q G Q set) (V P class) (v0 q0 b0 z0 n0 t0 s d set))
			#"ir_valid P /\ ir_block v0 q0 b0 e. P /\ zEmpty z0 /\ zEmpty n0 /\ ir_tstate z0 b0 q0 n0 t0 -> E. t (yReach (ir_tW P) t0 t /\ A. p A. b A. g A. w A. q (ir_state p b g w q s -> E. G E. Q (ir_tstate p b G Q t /\ ir_typed V P g G /\ (yT1 p -> ir_typed V P q Q)))) -> ir_step V P s d -> E. t (yReach (ir_tW P) t0 t /\ A. p A. b A. g A. w A. q (ir_state p b g w q d -> E. G E. Q (ir_tstate p b G Q t /\ ir_typed V P g G /\ (yT1 p -> ir_typed V P q Q))))"
			'(syl5 irt_Kren (Lcom12 (!! eex u (Lcom12 (impd irt_pres1))))))
		# The invariant: some type state reachable from the start types the current value state
		(theorem F irt_mem ((bound x t p b g w q G Q set) (V P class) (v0 q0 b0 z0 n0 t0 s set))
			#"s ec. {x | ir_valid P /\ ir_block v0 q0 b0 e. P /\ zEmpty z0 /\ zEmpty n0 /\ ir_tstate z0 b0 q0 n0 t0 /\ E. t (yReach (ir_tW P) t0 t /\ A. p A. b A. g A. w A. q (ir_state p b g w q x -> E. G E. Q (ir_tstate p b G Q t /\ ir_typed V P g G /\ (yT1 p -> ir_typed V P q Q))))} <-> ir_valid P /\ ir_block v0 q0 b0 e. P /\ zEmpty z0 /\ zEmpty n0 /\ ir_tstate z0 b0 q0 n0 t0 /\ E. t (yReach (ir_tW P) t0 t /\ A. p A. b A. g A. w A. q (ir_state p b g w q s -> E. G E. Q (ir_tstate p b G Q t /\ ir_typed V P g G /\ (yT1 p -> ir_typed V P q Q))))"
			`(clabE
				(aneq2d
					(!! exeqd t
						(aneq2d
							(!! aleqd p (!! aleqd b (!! aleqd g (!! aleqd w (!! aleqd q (imeq1d (Lsyl irt_stateCong ,(irt-eqs 6 6)))))))))))))
		(theorem F irt_pres ((bound x t p b g w q G Q set) (V P class) (v0 q0 b0 z0 n0 t0 s d set))
			#"s ec. {x | ir_valid P /\ ir_block v0 q0 b0 e. P /\ zEmpty z0 /\ zEmpty n0 /\ ir_tstate z0 b0 q0 n0 t0 /\ E. t (yReach (ir_tW P) t0 t /\ A. p A. b A. g A. w A. q (ir_state p b g w q x -> E. G E. Q (ir_tstate p b G Q t /\ ir_typed V P g G /\ (yT1 p -> ir_typed V P q Q))))} -> yStep (ir_int V P) s d -> d ec. {x | ir_valid P /\ ir_block v0 q0 b0 e. P /\ zEmpty z0 /\ zEmpty n0 /\ ir_tstate z0 b0 q0 n0 t0 /\ E. t (yReach (ir_tW P) t0 t /\ A. p A. b A. g A. w A. q (ir_state p b g w q x -> E. G E. Q (ir_tstate p b G Q t /\ ir_typed V P g G /\ (yT1 p -> ir_typed V P q Q))))}"
			`(sylbi irt_mem
				(exp
					(sylibr irt_mem
						(iand (Lsyl anl anl)
							,(irt-app 'irt_pres0 '(Lsyl anl anl) '(Lsyl anr anl) '(Lsyl (bi1i ir_intStep) anr)))))))
		# Exits and UB outcomes are not jumps
		(theorem F irt_exitNJ ((V class) (o r d set)) #"yExit V o r -> ~ yJc o d"
			(mm1-proof
				(let*
					((x
							'(Lsyl inot
								(Lsyl (!! get c (bi1d (imeqd yJcCong (noteqd yJcCong)))) (Lsyl anr yXGood)))))
					(refine `(eori (eori (Lsyl ,x anr) (Lsyl ,x anr)) (Lsyl (Lcon2 yJcNotU) anr))))))
		(theorem F irt_n3S () #"ir_isSet ir_n3"
			'(ir_pairIsSet ir_czIsSet (ir_pairIsSet ir_czIsSet (ir_pairIsSet ir_czIsSet ir_czIsSet))))
		(theorem F irt_codeNeWord ((Q set) (W class) (h #"ir_isSet W")) #"~ ir_tCode Q = ir_tWord W"
			'(mt (Lsyl anl (ir_pairInjC (ir_pairIsSet ir_czIsSet ir_czIsSet) ir_setIsSet ir_czIsSet h))
				(ir_pairNeCz ir_czIsSet)))
		(theorem F irt_codeNeMem ((Q w set)) #"~ ir_tCode Q = ir_tMem w"
			'(mt
				(Lsyl
					(Lsyl ir_eqcom
						(Lsyl anr
							(ir_pairInjC ir_czIsSet ir_czIsSet ir_czIsSet (ir_pairIsSet ir_czIsSet ir_czIsSet))))
					(Lsyl anl
						(ir_pairInjC (ir_pairIsSet ir_czIsSet ir_czIsSet) ir_setIsSet
							(ir_pairIsSet ir_czIsSet (ir_pairIsSet ir_czIsSet ir_czIsSet)) ir_setIsSet)))
				(ir_pairNeCz ir_czIsSet)))
		(theorem F irt_codeNeTable ((Q w e set)) #"~ ir_tCode Q = ir_tTable w e"
			'(mt
				(Lsyl
					(Lsyl ir_eqcom
						(Lsyl anr
							(ir_pairInjC ir_czIsSet ir_czIsSet ir_czIsSet
								(ir_pairIsSet ir_czIsSet (ir_pairIsSet ir_czIsSet ir_czIsSet)))))
					(Lsyl anl
						(ir_pairInjC (ir_pairIsSet ir_czIsSet ir_czIsSet) ir_setIsSet irt_n3S
							(ir_pairIsSet ir_setIsSet ir_setIsSet)))) (ir_pairNeCz ir_czIsSet)))
		(theorem F irt_codeInj ((Q s set)) #"ir_tCode s = ir_tCode Q -> s = Q"
			'(Lsyl anr
				(ir_pairInjC (ir_pairIsSet ir_czIsSet ir_czIsSet) ir_setIsSet
					(ir_pairIsSet ir_czIsSet ir_czIsSet) ir_setIsSet)))
		(theorem F irt_n4S () #"ir_isSet ir_n4"
			'(ir_pairIsSet ir_czIsSet irt_n3S))
		(theorem F irt_codeNeAny ((Q set)) #"~ ir_tCode Q = ir_tAny"
			'(mt
				(Lsyl (Lsyl ir_eqcom (Lsyl anr (ir_pairInjC ir_czIsSet ir_czIsSet ir_czIsSet irt_n3S)))
					(Lsyl anl
						(ir_pairInjC (ir_pairIsSet ir_czIsSet ir_czIsSet) ir_setIsSet irt_n4S ir_czIsSet)))
				(ir_pairNeCz ir_czIsSet)))
		(theorem F irt_noAny ((T Q set) (X wff)) #"T = ir_tCode Q -> T = ir_tAny -> X"
			'(exp (sylc absurd (La1i irt_codeNeAny) (sylc ir_eqtr (Lsyl ir_eqcom anl) anr))))
		(theorem F irt_noW ((W class) (T Q set) (X wff) (h #"ir_isSet W"))
			#"T = ir_tCode Q -> T = ir_tWord W -> X"
			'(exp (sylc absurd (La1i (irt_codeNeWord h)) (sylc ir_eqtr (Lsyl ir_eqcom anl) anr))))
		(theorem F irt_eqR ((A B C class)) #"A = B -> (C = A <-> C = B)"
			'(ibid (Lcom12 ir_eqtr) (exp (sylc ir_eqtr anr (Lsyl ir_eqcom anl)))))
		(theorem F irt_elCong ((A B P class)) #"A = B -> (A e. P <-> B e. P)"
			'(!! exeqd aux1 (aneq1d irt_eqR)))
		(theorem F irt_blockEq ((v s b Q set) (P class))
			#"s = Q -> (ir_block v s b e. P <-> ir_block v Q b e. P)"
			'(Lsyl irt_elCong (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq Lid (La1i mEqId)))))
		# A value of a code type is a block with that signature
		(theorem F irt_codeVal ((bound b set) (V P class) (T v Q set))
			#"T = ir_tCode Q -> ir_val V P T v -> E. b ir_block v Q b e. P"
			'(eord
				(eord
					(eord
						(eord
							(eord (eord (syl5 anl (irt_noW ir_czIsSet)) (syl5 anl (irt_noW (ir_pairIsSet ir_czIsSet ir_czIsSet)))) (syl5 anl (irt_noW (ir_pairIsSet ir_czIsSet (ir_pairIsSet ir_czIsSet ir_czIsSet)))))
							(Lcom12 (!! eex s (Lcom12 (exp (sylbir anass (imp (bi1d (!! exeqd b (Lsyl irt_blockEq (Lsyl irt_codeInj (sylc ir_eqtr (Lsyl ir_eqcom anr) anl))))))))))))
						(Lcom12
							(!! eex aux1 (Lcom12 (exp (sylc absurd (La1i irt_codeNeMem) (sylc ir_eqtr (Lsyl ir_eqcom anl) anr)))))))
					(Lcom12
						(eex
							(!! eex aux2 (Lcom12 (exp (sylc absurd (La1i irt_codeNeTable) (sylc ir_eqtr (Lsyl ir_eqcom anl) anr))))))))
				(syl5 anl irt_noAny)))
		# At an ending outcome that is a jump, the target is typed
		(theorem F irt_fin2
			((bound f a k x u i v set) (V P class) (v0 q0 b0 z0 n0 t0 t1 p1 b1 g1 G1 o d set)
				(bound q1 Q1 set))
			#"ir_valid P /\ ir_block v0 q0 b0 e. P /\ zEmpty z0 /\ zEmpty n0 /\ ir_tstate z0 b0 q0 n0 t0 -> yReach (ir_tW P) t0 t1 -> (ir_tstate p1 b1 G1 Q1 t1 /\ ir_typed V P g1 G1 /\ (yT1 p1 -> ir_typed V P q1 Q1)) -> (yT1 p1 /\ E. f E. k (b1 = ir_pair cz (ir_kOp f k) /\ ~ (ir_opG V f q1 /\ E. x (ir_opR V f q1 x /\ ir_gate V P f x)) /\ yU o) \/ yT1 p1 /\ E. f E. k (b1 = ir_pair cz (ir_kEff f k) /\ ~ (ir_effG V P f q1 /\ E. u ir_effR V f q1 u) /\ yU o) \/ zEmpty p1 /\ E. i E. a E. k E. v (b1 = ir_br i a k /\ ir_look g1 i v /\ ~ wNum V c1 c1 v /\ ~ wNum V c1 cz v /\ yU o) \/ yT1 p1 /\ E. i E. v (b1 = ir_pair cz (ir_kJmp i) /\ ir_look g1 i v /\ yJmp o v q1) \/ zEmpty p1 /\ E. i E. v (b1 = ir_exit i /\ ir_look g1 i v /\ yExit V o v)) -> yJc o d -> d ec. ir_ent V P"
			(mm1-proof
				(let*
					((ub
							(lambda (pf)
								(list 'exp (list 'exp (list 'sylc 'absurd '(Lsyl yJcNotU anr) (list 'Lsyl (list 'Lsyl pf 'anr) 'anlr))))))
						(sh '(Lsyl anll anr)))
					(let*
						((iff (irt-app 'ir_tdoneKJmp (irt-up 1 irt-cTS) (irt-up 1 'anlr) (irt-up 1 sh)))
							(notStep
								(list 'nexd (irt-app 'ir_tstepKJmp (irt-up 1 irt-cTS) (irt-up 1 'anlr) (irt-up 1 sh))))
							(val
								(irt-app 'ir_typedLook (irt-up 2 irt-cTY) '(Lsyl anr anr) (irt-up 2 '(Lsyl anlr anr))))
							(opd
								(list 'mpbid (list 'Lsyl 'opCongP (irt-app 'yJcInj '(Lsyl anr anr) (irt-up 2 'anr))) '(Lsyl anl anr)))
							(tyq (list 'Lmpd (irt-up 3 'anlr) (irt-up 3 irt-cAR))))
						(let*
							((et (list 'mpbid iff (list 'Lmpd notStep (irt-app 'irt_can (irt-up 1 irt-cCTX) (irt-up 1 irt-cR)))))
								(blk (irt-app 'irt_codeVal '(Lsyl anl anr) val)))
							(let*
								((ent (list 'sylibr 'ir_entMem (irt-iexs 2 (list 'iand opd (list 'Lsyl 'iex (list 'Lmpd (irt-up 1 blk) (list 'eximd (list 'exp (list 'iand 'anr (list 'Lsyl tyq 'anl)))))))))))
								(with-dummies (aux1 aux2) (list 'exp (list 'exp (list 'eord (list 'eord (list 'eord (list 'eord (ub '(eex (eex anr))) (ub '(eex (eex anr)))) (ub '(eex (eex (eex (eex anr)))))) (list 'impd (list 'exp (irt-elim '(i v) (list 'exp (list 'Lmpd et (irt-elim '(T) (list 'Lmpd (irt-up 2 '(Lsyl anr anr)) (irt-elim '(c2) ent))))))))) '(exp (exp (sylc absurd (Lsyl (Lsyl (eex (eex (Lsyl irt_exitNJ anr))) anr) anlr) anr)))))))))))))
		(theorem F irt_fin1 ((bound p b g w q G Q set) (V P class) (v0 q0 b0 z0 n0 t0 t1 s o d set))
			#"ir_valid P /\ ir_block v0 q0 b0 e. P /\ zEmpty z0 /\ zEmpty n0 /\ ir_tstate z0 b0 q0 n0 t0 -> yReach (ir_tW P) t0 t1 -> A. p A. b A. g A. w A. q (ir_state p b g w q s -> E. G E. Q (ir_tstate p b G Q t1 /\ ir_typed V P g G /\ (yT1 p -> ir_typed V P q Q))) -> ir_term V P s o -> yJc o d -> d ec. ir_ent V P"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
				(irt-expn 3
					(irt-elim '(p2 b2 g2 w2 q2)
						(list 'Lmpd '(sylc irt_Jget (Lsyl anr anl) (Lsyl anl anr))
							(irt-elim '(G2 Q2)
								(irt-app 'irt_fin2 '(Lsyl anll anll) '(Lsyl anlr anll) 'anr '(Lsyl anr (Lsyl anr anl)))))))))
		(theorem F irt_fin ((bound t p b g w q G Q set) (V P class) (v0 q0 b0 z0 n0 t0 s o d set))
			#"ir_valid P /\ ir_block v0 q0 b0 e. P /\ zEmpty z0 /\ zEmpty n0 /\ ir_tstate z0 b0 q0 n0 t0 -> E. t (yReach (ir_tW P) t0 t /\ A. p A. b A. g A. w A. q (ir_state p b g w q s -> E. G E. Q (ir_tstate p b G Q t /\ ir_typed V P g G /\ (yT1 p -> ir_typed V P q Q)))) -> ir_term V P s o -> yJc o d -> d ec. ir_ent V P"
			'(syl5 irt_Kren (Lcom12 (!! eex u (Lcom12 (impd irt_fin1))))))
		(theorem F irt_core ((V P class) (v0 q0 b0 e0 z0 n0 w0 s0 t0 d0 o d set))
			#"ir_valid P -> ir_block v0 q0 b0 e. P -> ir_typed V P e0 q0 -> zEmpty z0 -> zEmpty n0 -> ir_state z0 b0 e0 w0 n0 s0 -> ir_tstate z0 b0 q0 n0 t0 -> yReach (ir_int V P) s0 d0 -> ir_term V P d0 o -> yJc o d -> d ec. ir_ent V P"
			(mm1-proof
				(let*
					((c (irt-iands (irt-pj 10 1) (irt-pj 10 2) (irt-pj 10 4) (irt-pj 10 5) (irt-pj 10 7)))
						(ks
							(irt-app 'irt_Kput '(La1i reachRefl)
								(irt-app 'irt_J (irt-pj 10 6) (irt-iands (irt-pj 10 7) (irt-pj 10 3) (irt-app 'irt_noArg (irt-pj 10 4)))))))
					(let*
						((ck
								(list 'Lsyl '(bi1i irt_mem) (irt-app '(reachInd irt_pres) (list 'sylibr 'irt_mem (list 'iand c ks)) (irt-pj 10 8)))))
						(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22)
							(irt-expn 10
								(irt-app 'irt_fin (list 'Lsyl 'anl ck) (list 'Lsyl 'anr ck) (irt-pj 10 9) (irt-pj 10 10))))))))
		(theorem F irt_main ((bound s set) (V P class) (v q b e o d set))
			#"ir_block v q b e. P /\ ir_typed V P e q -> ir_valid P -> yJc o d -> E. s (ir_start b e s /\ ir_out V P s o) -> d ec. ir_ent V P"
			(irt-expn 3
				(irt-elim '(s)
					(list 'Lmpd '(Lsyl (bi1i ir_startState) (Lsyl anl anr))
						(irt-elim '(z w n)
							(list 'Lmpd '(Lsyl anr (Lsyl anr anl)) (irt-elim '(d0) (list 'mpi '(!! ir_tstateExists t0) (irt-elim '(t0) (irt-app 'irt_core (irt-up 4 'anlr) (irt-up 4 '(Lsyl anl anll)) (irt-up 4 '(Lsyl anr anll)) (irt-up 2 (irt-cmp (irt-pj 4 1) 'anr)) (irt-up 2 (irt-cmp (irt-pj 4 2) 'anr)) (irt-up 2 '(Lsyl anr anr)) 'anr (irt-up 1 '(Lsyl anl anr)) (irt-up 1 '(Lsyl anr anr)) (irt-up 4 'anr)))))))))))
		(theorem F irt_jt ((V P class) (c o d set))
			#"ir_valid P -> yRun (ir_den V P) c o -> yJc o d -> d ec. ir_ent V P"
			`(Lcom12
				(sylbi (!! ir_denRun aux4 aux5 aux1 aux2 aux3)
					(eex
						(eex
							(Lsyl (eex (eex (exp (exp ,(irt-app 'irt_main '(Lsyl anl anll) 'anlr 'anr '(Lsyl anr anll)))))) anr))))))
		# Every jump of a validated program, from any configuration, enters a configuration typed by its target's signature
		(theorem F pub ir_jumpTyped ((V P class) (c o d set) (hv #"ir_valid P"))
			#"yRun (ir_den V P) c o -> yJc o d -> d ec. ir_ent V P"
			'(irt_jt hv))
		(theorem F pub ir_machineJumps ((V P class) (c o d set))
			#"yRun (ir_machine V P) c o -> yJc o d -> d ec. ir_ent V P"
			'(sylbi ir_machineRun (imp irt_jt)))
		(theorem F pub ir_typedJump ((V P class)) #"yTypedJump (ir_machine V P) (ir_ent V P)"
			'(!! ax_gen aux1 (La1i (!! ax_gen aux2 (!! iald aux3 ir_machineJumps)))))
		(theorem F pub ir_rejectNoRun ((V P class) (c o set)) #"~ ir_valid P -> ~ yRun (ir_machine V P) c o"
			'(con3 (Lsyl anl (bi1i ir_machineRun))))))
