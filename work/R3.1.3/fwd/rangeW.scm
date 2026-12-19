# Copied from R3.4b/rangeW.scm for the byte backend; this is the source
(define-library (R3.1.3 fwd rangeW)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 stage R3.1.2 fe runKit) F) R3.1.3/stage/R3.1.2/fe/runKit:)
		(only (R3.1.3 stage R2.3.2b yair sumDen) mp2 mp3 nS nth pS pth)
		(prefix (only (R3.1.1 fe walk) whnf set-proof unknown?) walk:)
		(only (R3.1.3 stage R3.1.2 fe runKit) fer-exps fer-mkpool)
		(only (R3.1.3 stage R2.3.2b yair irSem) sem-numne)
		(only (R3.1.3 stage R2.3.2b yair sumValid) sv-deref))
	(export F rgInj rgNe rgCz rgP rgAppL rgApp rgInj4 rgInj3 rgSG rgSS rgSJ rgAbs rgCodePf rgaH rgaF rgaK rgaSt rgaT1 rgaB rgaG rgaQ rgaWrap rgFerc rgKop rgbH rgbI rgbK1 rgbK2 rgbG rgbC rgbArm rgbAbs rgbPf rgPeel rgSetL rgPairs rgOurs rgPeelN rgHeadAt rgWinLe rgWinK rgWinSide rgAbsPeel rgIalds rgVZ rgVC rgVR rgSRet rgSR rgNeL rgNeR rgLs5 rgWin5 rg-by)
	(begin
		(define F (unit "R3.1.3/fwd/rangeW"))
		(import-unit F R3.1.3/stage/R3.1.2/fe/runKit:F)
		# `s` applies a table `get` or `set` at index `i` (the body of `p4t_index`, kept free of backend imports)
		(def F rg_ix ((s i set) (dummy b g h k p q t v w set)) wff
			#"E. p E. b E. g E. w E. q E. k E. t E. h (ir_state p b g w q s /\ yT1 p /\ ((b = ir_pair cz (ir_kOp (ir_fGet t) k) /\ q = ir_l3 i h w) \/ (b = ir_pair cz (ir_kEff (ir_eSet t) k) /\ E. v q = ir_pair v (ir_l3 i h w))))")
		# A pending zero fill (`p n` first) or copy (`s t n` first) configuration `C` has its window at most `B` and does not
		# continue at the return helper; at the return helper `sp` is at most `B`
		(def F rg_win ((B C class) (dummy k n p s t u v w x y z set)) wff
			#"A. v A. p A. n A. x A. y A. z A. u A. k A. w (C = fe_cfgZ v p n x y z u k w -> ws_le (pAdd p n) B /\ ~ k = fe_aRet) /\ A. v A. s A. t A. n A. x A. y A. z A. u A. k A. w (C = fe_cfgC v s t n x y z u k w -> ws_le (pAdd s n) B /\ ~ k = fe_aRet) /\ A. p A. x A. y A. z A. w (C = fe_cfg fe_aRet p x y z w -> ws_le p B)")
		# Internal state `t` applies only indices below `N`, and a jump from it keeps its window
		(def F rg_ok ((N B class) (t set) (dummy b g i j p q v w set)) wff
			#"A. i (rg_ix t i -> word_below N i) /\ A. p A. b A. g A. w A. q A. j A. v (ir_state p b g w q t -> yT1 p -> b = ir_pair cz (ir_kJmp j) -> ir_look g j v -> rg_win B (ir_pair v q))")
		# Every internal state reachable from `s` is `rg_ok`
		(def F rg_all ((V P N B class) (s set) (dummy t set)) wff
			#"A. t (yReach (ir_int V P) s t -> rg_ok N B t)")
		(theorem F rg_ixCong ((t i t2 set)) #"t =s t2 -> (rg_ix t i <-> rg_ix t2 i)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) '(exeqd @ exeqd @ exeqd @ exeqd @ exeqd @ exeqd @ exeqd @ exeqd @ aneq1d @ aneq1d sem_stCs)))
		(theorem F rg_okCong ((N B class) (t t2 set)) #"t =s t2 -> (rg_ok N B t <-> rg_ok N B t2)"
			'(aneqd (!! aleqd aux1 @ imeqd rg_ixCong biidd)
				(aleqd @ aleqd @ aleqd @ aleqd @ aleqd @ !! aleqd aux2 @ !! aleqd aux3 @ imeqd (! sem_stCs aux4 aux5 aux6 aux7 aux8) biidd)))
		# Walk by one step: `s` itself is fine and so is everything after each successor
		(theorem F rg_by
			((bound d set) (V P N B class) (G wff) (s set) (h0 #"G -> rg_ok N B s")
				(h1 #"G -> ir_step V P s d -> rg_all V P N B d"))
			#"G -> rg_all V P N B s"
			'(!! iald t @ exp @ Lmpd (Lsyl ir_reachCases anr) @ eord
				(exp @ mpbid (Lsyl rg_okCong anr) (Lsyl h0 anll))
				(!! sem_eexd d @ exp @ Lmpd anrr @ Lsyl (!! eal t) @ sylc h1 anll
					(Lsyl (bi1i ir_intStep) anrl))))
		(theorem F rg_winEq ((B C D class)) #"C = D -> (rg_win B C <-> rg_win B D)"
			'(aneqd
				(aneqd
					(!! aleqd aux1 @ !! aleqd aux7 @ !! aleqd aux4 @ !! aleqd aux8 @ !! aleqd aux9 @ !! aleqd aux10 @ !! aleqd aux5 @ !! aleqd aux6 @ !! aleqd aux11 @ imeq1d
						ir_eqeq1)
					(aleqd @ !! aleqd aux2 @ !! aleqd aux3 @ aleqd @ aleqd @ aleqd @ aleqd @ aleqd @ aleqd @ aleqd @
						imeq1d ir_eqeq1)) (aleqd @ aleqd @ aleqd @ aleqd @ aleqd @ imeq1d ir_eqeq1)))
		(theorem F rg_l3w ((i h w w2 set)) #"w2 = w -> ir_l3 i h w2 = ir_l3 i h w"
			'(sylc ir_pairEq (La1i mEqId) @ sylc ir_pairEq (La1i mEqId) @ sylc ir_pairEq Lid (La1i mEqId)))
		# What `rg_ok` asks of the code `b`, arguments `q`, world `w` and environment `g` of a state: applied `get`, `set`
		# and jump
		(def F rg_cG ((N class) (b q w set) (dummy h i k t set)) wff
			#"A. t A. k A. i A. h (b = ir_pair cz (ir_kOp (ir_fGet t) k) -> q = ir_l3 i h w -> word_below N i)")
		(def F rg_cS ((N class) (b q w set) (dummy h i k t u set)) wff
			#"A. t A. k A. i A. h A. u (b = ir_pair cz (ir_kEff (ir_eSet t) k) -> q = ir_pair u (ir_l3 i h w) -> word_below N i)")
		(def F rg_cJ ((B class) (b g q set) (dummy j v set)) wff
			#"A. j A. v (b = ir_pair cz (ir_kJmp j) -> ir_look g j v -> rg_win B (ir_pair v q))")
		(theorem F rg_okI ((N B class) (p b g w q s set))
			#"ir_state p b g w q s -> rg_cG N b q w -> rg_cS N b q w -> rg_cJ B b g q -> rg_ok N B s"
			(begin (define INJ '(sylc ir_stateInj (Lsyl an3l anl) anrl))
				(define beq (list 'Lsyl '(bi2i mSetEq) (list 'Lsyl 'an3lr INJ)))
				(define weq (list 'Lsyl '(bi2i mSetEq) (list 'Lsyl 'eqcom (list 'Lsyl 'anlr INJ))))
				(define qeq (list 'Lsyl '(bi2i mSetEq) (list 'Lsyl 'anr INJ)))
				(define caseG
					(list 'exp
						(list 'Lmpd
							(list 'sylc 'ir_eqtr (list 'Lsyl qeq 'anl) (list 'sylc 'ir_eqtr '(Lsyl anr anr) (list 'Lsyl 'rg_l3w (list 'Lsyl weq 'anl))))
							(list 'Lmpd (list 'sylc 'ir_eqtr (list 'Lsyl beq 'anl) '(Lsyl anl anr)) '(Lsyl (!! eal h) (Lsyl (!! eal i) (Lsyl (!! eal k) (Lsyl (!! eal t) (Lsyl anllr (Lsyl anl anl))))))))))
				(define caseS
					(list 'impd
						(list 'exp
							(list '!! 'sem_eexd 'u (list 'exp (list 'Lmpd (list 'sylc 'ir_eqtr (list 'Lsyl qeq 'anll) (list 'sylc 'ir_eqtr 'anr (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'Lsyl 'rg_l3w (list 'Lsyl weq 'anll))))) (list 'Lmpd (list 'sylc 'ir_eqtr (list 'Lsyl beq 'anll) 'anlr) '(Lsyl (!! eal u) (Lsyl (!! eal h) (Lsyl (!! eal i) (Lsyl (!! eal k) (Lsyl (!! eal t) (Lsyl anlr (Lsyl anl anll))))))))))))))
				(define INJ2 '(sylc ir_stateInj (Lsyl an3l an4l) an3lr))
				(define part2
					(list 'mpbid
						(list 'Lsyl 'rg_winEq
							(list 'sylc 'ir_pairEq '(La1i mEqId) (list 'Lsyl '(bi2i mSetEq) (list 'Lsyl 'anr INJ2))))
						(list 'Lmpd (list 'mpbird (list 'Lsyl 'sem_lookCg (list 'Lsyl 'anllr INJ2)) 'anr)
							(list 'Lmpd (list 'sylc 'ir_eqtr (list 'Lsyl '(bi2i mSetEq) (list 'Lsyl 'an3lr INJ2)) 'anlr) '(Lsyl (!! eal v) (Lsyl (!! eal j) (Lsyl anr an4l)))))))
				`(exp
					(exp
						(exp
							(iand (!! iald i (!! sem_eexd p2 (!! sem_eexd b2 (!! sem_eexd g2 (!! sem_eexd w2 (!! sem_eexd q2 (!! sem_eexd k (!! sem_eexd t (!! sem_eexd h (impd (exp (eord ,caseG ,caseS)))))))))))) (!! iald p2 (!! iald b2 (!! iald g2 (!! iald w2 (!! iald q2 (!! iald j (!! iald v (exp (exp (exp (exp ,part2)))))))))))))))))
		# Codes that are not an applied `get`, `set` or jump
		(def F rg_gi ((N F Q class) (w set) (dummy h i t set)) wff
			#"A. t A. i A. h (F = ir_fGet t -> Q = ir_l3 i h w -> word_below N i)")
		(def F rg_si ((N F Q class) (w set) (dummy h i t v set)) wff
			#"A. t A. i A. h A. v (F = ir_eSet t -> Q = ir_pair v (ir_l3 i h w) -> word_below N i)")
		(theorem F rg_giEq ((N F F2 Q Q2 class) (w set))
			#"F = F2 -> Q = Q2 -> (rg_gi N F Q w <-> rg_gi N F2 Q2 w)"
			'(exp @ !! aleqd aux1 @ !! aleqd aux2 @ !! aleqd aux3 @ imeqd (Lsyl ir_eqeq1 anl) @ imeq1d (Lsyl ir_eqeq1 anr)))
		(theorem F rg_siEq ((N F F2 Q Q2 class) (w set))
			#"F = F2 -> Q = Q2 -> (rg_si N F Q w <-> rg_si N F2 Q2 w)"
			'(exp @ !! aleqd aux1 @ !! aleqd aux2 @ !! aleqd aux3 @ !! aleqd aux4 @ imeqd (Lsyl ir_eqeq1 anl) @ imeq1d (Lsyl ir_eqeq1 anr)))
		(define (rgInj sa sb sc sd e)
			(list 'Lmpd e (list 'Lmpd sd (list 'Lmpd sc (list 'Lmpd sb (list 'Lsyl 'ir_pairInjC sa))))))
		(define (rgNe th sa sb sc sd ne)
			(list 'Lmpd ne (list 'Lmpd sd (list 'Lmpd sc (list 'Lmpd sb (list 'Lsyl th sa))))))
		(define rgCz '(La1i ir_czIsSet))
		(define (rgP a b) (list 'sylc 'ir_pairIsSet a b))
		# `th` applied in deduction form to the antecedent proofs `a . rest`, in order
		(define (rgAppL acc l) (if (mm1-null? l) acc (rgAppL (list 'Lmpd (car l) acc) (cdr l))))
		(define rgApp
			(mm1-fix-variadic
				(lambda (rgApp %args)
					(let* ((th (list-ref %args 0)) (a (list-ref %args 1)) (rest (list-tail %args 2)))
						(rgAppL (list 'Lsyl th a) rest)))))
		(define rgInj4 rgApp)
		(define rgInj3 rgApp)
		(theorem F rg_okNz ((N B H K class) (p b g w q s set))
			#"ir_isSet H -> ir_isSet K -> ~ H = cz -> ir_state p b g w q s -> b = ir_pair H K -> rg_ok N B s"
			(begin
				(define (neg X)
					(list 'mtd (rgNe 'ir_pairNe1 'an4l 'an3lr rgCz (list 'La1i X) 'anllr)
						'(exp (sylc ir_eqtr3 (Lsyl anr anl) anr))))
				(define sG (pS 'ir_czIsSet (pS (pS (nS 7) 'ir_setIsSet) 'ir_setIsSet)))
				(define sS (pS (nS 1) (pS (pS (nS 1) 'ir_setIsSet) 'ir_setIsSet)))
				(define sJ (pS (nS 2) 'ir_setIsSet))
				(list 'exp
					(list 'exp
						(list 'exp
							(list 'exp (list 'Lmpd (list '!! 'iald 'j (list '!! 'iald 'v (list 'Lsyl 'absurd (neg sJ)))) (list 'Lmpd (list '!! 'iald 't (list '!! 'iald 'k (list '!! 'iald 'i (list '!! 'iald 'h (list '!! 'iald 'u (list 'Lsyl 'absurd (neg sS))))))) (list 'Lmpd (list '!! 'iald 't (list '!! 'iald 'k (list '!! 'iald 'i (list '!! 'iald 'h (list 'Lsyl 'absurd (neg sG)))))) '(Lsyl rg_okI anlr))))))))))
		# Applied continuations: injective and pairwise distinct
		(theorem F rg_kopInj ((F K T J class))
			#"ir_isSet F -> ir_isSet K -> ir_isSet T -> ir_isSet J -> ir_pair cz (ir_kOp F K) = ir_pair cz (ir_kOp T J) -> F = T"
			(begin
				(define s1
					(list 'Lsyl 'anr
						(rgInj rgCz (rgP rgCz (rgP 'an4l 'an3lr)) rgCz (rgP rgCz (rgP 'anllr 'anlr)) 'anr)))
				(define s2 (list 'Lsyl 'anr (rgInj rgCz (rgP 'an4l 'an3lr) rgCz (rgP 'anllr 'anlr) s1)))
				(list 'exp
					(list 'exp (list 'exp (list 'exp (list 'Lsyl 'anl (rgInj 'an4l 'an3lr 'anllr 'anlr s2))))))))
		(theorem F rg_keffInj ((F K T J class))
			#"ir_isSet F -> ir_isSet K -> ir_isSet T -> ir_isSet J -> ir_pair cz (ir_kEff F K) = ir_pair cz (ir_kEff T J) -> F = T"
			(begin (define n1 (list 'La1i (nS 1)))
				(define s1
					(list 'Lsyl 'anr
						(rgInj rgCz (rgP n1 (rgP 'an4l 'an3lr)) rgCz (rgP n1 (rgP 'anllr 'anlr)) 'anr)))
				(define s2 (list 'Lsyl 'anr (rgInj n1 (rgP 'an4l 'an3lr) n1 (rgP 'anllr 'anlr) s1)))
				(list 'exp
					(list 'exp (list 'exp (list 'exp (list 'Lsyl 'anl (rgInj 'an4l 'an3lr 'anllr 'anlr s2))))))))
		(theorem F rg_kjmpInj ((I J class))
			#"ir_isSet I -> ir_isSet J -> ir_pair cz (ir_kJmp I) = ir_pair cz (ir_kJmp J) -> I = J"
			(begin (define n2 (list 'La1i (nS 2)))
				(define s1 (list 'Lsyl 'anr (rgInj rgCz (rgP n2 'anll) rgCz (rgP n2 'anlr) 'anr)))
				(list 'exp (list 'exp (list 'Lsyl 'anr (rgInj n2 'anll n2 'anlr s1))))))
		(theorem F rg_neOE ((F K E J class))
			#"ir_isSet F -> ir_isSet K -> ir_isSet E -> ir_isSet J -> ~ ir_pair cz (ir_kOp F K) = ir_pair cz (ir_kEff E J)"
			(begin (define n1 (list 'La1i (nS 1)))
				(define inner (rgNe 'ir_pairNe1 rgCz (rgP 'an3l 'anllr) n1 (rgP 'anlr 'anr) '(La1i sem_n01)))
				(list 'exp
					(list 'exp
						(list 'exp
							(rgNe 'ir_pairNe2 rgCz (rgP rgCz (rgP 'an3l 'anllr)) rgCz
								(rgP n1 (rgP 'anlr 'anr)) inner))))))
		(theorem F rg_neOJ ((F K J class))
			#"ir_isSet F -> ir_isSet K -> ir_isSet J -> ~ ir_pair cz (ir_kOp F K) = ir_pair cz (ir_kJmp J)"
			(begin (define n2 (list 'La1i (nS 2)))
				(define inner (rgNe 'ir_pairNe1 rgCz (rgP 'anll 'anlr) n2 'anr '(La1i sem_n02)))
				(list 'exp
					(list 'exp (rgNe 'ir_pairNe2 rgCz (rgP rgCz (rgP 'anll 'anlr)) rgCz (rgP n2 'anr) inner)))))
		(theorem F rg_neEJ ((F K J class))
			#"ir_isSet F -> ir_isSet K -> ir_isSet J -> ~ ir_pair cz (ir_kEff F K) = ir_pair cz (ir_kJmp J)"
			(begin (define n1 (list 'La1i (nS 1))) (define n2 (list 'La1i (nS 2)))
				(define inner (rgNe 'ir_pairNe1 n1 (rgP 'anll 'anlr) n2 'anr '(La1i sem_n12)))
				(list 'exp
					(list 'exp (rgNe 'ir_pairNe2 rgCz (rgP n1 (rgP 'anll 'anlr)) rgCz (rgP n2 'anr) inner)))))
		# `get` at `(table, index)` reads index `I`; `set` at `(table, index, value)` writes index `I`; jump at `I` keeps windows
		(def F rg_wj ((B I class) (g q set) (dummy j v set)) wff
			#"A. j A. v (j = I -> ir_look g j v -> rg_win B (ir_pair v q))")
		(define rgSG (pS 'ir_czIsSet (pS (pS (nS 7) 'ir_setIsSet) 'ir_setIsSet)))
		(define rgSS (pS (nS 1) (pS (pS (nS 1) 'ir_setIsSet) 'ir_setIsSet)))
		(define rgSJ (pS (nS 2) 'ir_setIsSet))
		# Context `((((sF /\ sK) /\ st) /\ beq) /\ cond)`: `b` is not of the shape proved distinct by `ne` (a proof of
		# `~ code = shape` from the four set-ness proofs)
		(define (rgAbs ne a b c d)
			(list 'Lsyl 'absurd
				(list 'mtd (rgNe ne a b c d '(La1i Lid)) '(exp (sylc ir_eqtr3 (Lsyl anlr anl) anr)))))
		(theorem F rg_okKop ((N B F K class) (p b g w q s set))
			#"ir_isSet F -> ir_isSet K -> ir_state p b g w q s -> b = ir_pair cz (ir_kOp F K) -> rg_gi N F q w -> rg_ok N B s"
			(mm1-proof
				(let ((eq '(sylc ir_eqtr3 (Lsyl anlr anl) anr)))
					(tac-bind
						(mm1-call rgInj4 'rg_kopInj '(Lsyl an4l anl) '(Lsyl an3lr anl)
							(list 'La1i (pS (nS 7) 'ir_setIsSet)) '(La1i ir_setIsSet) eq)
						(lambda (feq)
							(let ((cG (list 'exp (list 'Lmpd feq '(Lsyl (!! eal h) (Lsyl (!! eal i) (Lsyl (!! eal t) (Lsyl anr anl)))))))) (tac-bind (tac-bind (tac-bind (mm1-call rgInj4 'rg_neOE 'an4l 'an3lr (list 'La1i (pS (nS 1) 'ir_setIsSet)) '(La1i ir_setIsSet)) (lambda (%v1) (tac-return (list 'mtd %v1 '(exp (sylc ir_eqtr3 (Lsyl anlr anl) anr)))))) (lambda (%v2) (tac-return (list 'Lsyl 'absurd %v2)))) (lambda (cS) (tac-bind (tac-bind (tac-bind (mm1-call rgInj3 'rg_neOJ 'an4l 'an3lr '(La1i ir_setIsSet)) (lambda (%v3) (tac-return (list 'mtd %v3 '(exp (sylc ir_eqtr3 (Lsyl anlr anl) anr)))))) (lambda (%v4) (tac-return (list 'Lsyl 'absurd %v4)))) (lambda (cJ) (tac-return (list 'exp (list 'exp (list 'exp (list 'exp (list 'Lmpd (list '!! 'iald 'j (list '!! 'iald 'v cJ)) (list 'Lmpd (list '!! 'iald 't (list '!! 'iald 'k (list '!! 'iald 'i (list '!! 'iald 'h (list '!! 'iald 'u cS))))) (list 'Lmpd (list '!! 'iald 't (list '!! 'iald 'k (list '!! 'iald 'i (list '!! 'iald 'h cG)))) '(Lsyl rg_okI anllr)))))))))))))))))))
		(theorem F rg_okKeff ((N B F K class) (p b g w q s set))
			#"ir_isSet F -> ir_isSet K -> ir_state p b g w q s -> b = ir_pair cz (ir_kEff F K) -> rg_si N F q w -> rg_ok N B s"
			(mm1-proof
				(let ((eq '(sylc ir_eqtr3 (Lsyl anlr anl) anr)))
					(tac-bind
						(mm1-call rgInj4 'rg_keffInj '(Lsyl an4l anl) '(Lsyl an3lr anl)
							(list 'La1i (pS (nS 1) 'ir_setIsSet)) '(La1i ir_setIsSet) eq)
						(lambda (feq)
							(let ((cS (list 'exp (list 'Lmpd feq '(Lsyl (!! eal u) (Lsyl (!! eal h) (Lsyl (!! eal i) (Lsyl (!! eal t) (Lsyl anr anl))))))))) (tac-bind (tac-bind (tac-bind (mm1-call rgInj4 'rg_neOE (list 'La1i (pS (nS 7) 'ir_setIsSet)) '(La1i ir_setIsSet) 'an4l 'an3lr) (lambda (%v6) (tac-return (list 'mtd %v6 '(exp (sylc ir_eqtr3 anr (Lsyl anlr anl))))))) (lambda (%v7) (tac-return (list 'Lsyl 'absurd %v7)))) (lambda (cG) (tac-bind (tac-bind (tac-bind (mm1-call rgInj3 'rg_neEJ 'an4l 'an3lr '(La1i ir_setIsSet)) (lambda (%v8) (tac-return (list 'mtd %v8 '(exp (sylc ir_eqtr3 (Lsyl anlr anl) anr)))))) (lambda (%v9) (tac-return (list 'Lsyl 'absurd %v9)))) (lambda (cJ) (tac-return (list 'exp (list 'exp (list 'exp (list 'exp (list 'Lmpd (list '!! 'iald 'j (list '!! 'iald 'v cJ)) (list 'Lmpd (list '!! 'iald 't (list '!! 'iald 'k (list '!! 'iald 'i (list '!! 'iald 'h (list '!! 'iald 'u cS))))) (list 'Lmpd (list '!! 'iald 't (list '!! 'iald 'k (list '!! 'iald 'i (list '!! 'iald 'h cG)))) '(Lsyl rg_okI anllr)))))))))))))))))))
		(theorem F rg_okKjmp ((N B I class) (p b g w q s set))
			#"ir_isSet I -> ir_state p b g w q s -> b = ir_pair cz (ir_kJmp I) -> rg_wj B I g q -> rg_ok N B s"
			(mm1-proof
				(let ((eq '(sylc ir_eqtr3 (Lsyl anlr anl) anr)))
					(let
						((jeq (list 'Lsyl 'ir_eqcom (list 'Lmpd eq (list 'Lmpd '(La1i ir_setIsSet) '(Lsyl rg_kjmpInj (Lsyl an3l anl)))))))
						(let
							((cJ (list 'exp (list 'Lmpd jeq '(Lsyl (!! eal v) (Lsyl (!! eal j) (Lsyl anr anl)))))))
							(tac-bind (tac-bind (tac-bind (mm1-call rgInj3 'rg_neOJ (list 'La1i (pS (nS 7) 'ir_setIsSet)) '(La1i ir_setIsSet) 'an3l) (lambda (%v11) (tac-return (list 'mtd %v11 '(exp (sylc ir_eqtr3 anr (Lsyl anlr anl))))))) (lambda (%v12) (tac-return (list 'Lsyl 'absurd %v12)))) (lambda (cG) (tac-bind (tac-bind (tac-bind (mm1-call rgInj3 'rg_neEJ (list 'La1i (pS (nS 1) 'ir_setIsSet)) '(La1i ir_setIsSet) 'an3l) (lambda (%v13) (tac-return (list 'mtd %v13 '(exp (sylc ir_eqtr3 anr (Lsyl anlr anl))))))) (lambda (%v14) (tac-return (list 'Lsyl 'absurd %v14)))) (lambda (cS) (tac-return (list 'exp (list 'exp (list 'exp (list 'Lmpd (list '!! 'iald 'j (list '!! 'iald 'v cJ)) (list 'Lmpd (list '!! 'iald 't (list '!! 'iald 'k (list '!! 'iald 'i (list '!! 'iald 'h (list '!! 'iald 'u cS))))) (list 'Lmpd (list '!! 'iald 't (list '!! 'iald 'k (list '!! 'iald 'i (list '!! 'iald 'h cG)))) '(Lsyl rg_okI anllr)))))))))))))))))
		# Code phase states are not in the argument phase, so they are `rg_ok`
		(theorem F rg_phZ ((p b g w q s p2 b2 g2 w2 q2 set))
			#"ir_state p b g w q s -> zEmpty p -> ir_state p2 b2 g2 w2 q2 s -> ~ yT1 p2"
			'(exp @ exp @ Lsyl (Lcon2 sem_t1Ne) @ mpbid
				(Lsyl emptyCong @ Lsyl an4l @ sylc ir_stateInj anll anr) anlr))
		(theorem F rg_okZ ((N B class) (p b g w q s set)) #"ir_state p b g w q s -> zEmpty p -> rg_ok N B s"
			(with-dummies (aux1)
				'(exp @ iand
					(!! iald i @ !! sem_eexd p2 @ !! sem_eexd b2 @ !! sem_eexd g2 @ !! sem_eexd w2 @ !!
						sem_eexd q2 @ !! sem_eexd k @ !! sem_eexd t @ !! sem_eexd h @ exp @ sylc absurd
						(Lmpd (Lsyl anll anr) @ Lmpd anlr @ Lsyl rg_phZ anll) (Lsyl anlr anr))
					(!! iald p2 @ !! iald b2 @ !! iald g2 @ !! iald w2 @ !! iald q2 @ !! iald j @ !! iald v @
						exp @ exp @ sylc absurd (Lmpd anlr @ Lmpd anllr @ Lsyl rg_phZ an3l) anr))))
		# Code phase to argument phase. `opEq`/`kEq` rebuild the code and its continuation from sets, `stepT` is the
		# step characterization
		(define (rgCodePf opEq kEq stepT) (define XH '(Lsyl anl anll)) (define Xf '(Lsyl anr anll))
			(define Xa 'anlr) (define Xk 'anr) (define HG (pth 'anl 'anll XH)) (define Hp (pth 'anr 'anll XH))
			(define Hb (pth 'anlr XH)) (define Hs (pth 'anr XH))
			(define bop (list 'sylc 'den_eqR Hb (mp3 opEq Xf Xa Xk)))
			(define ceq
				(list 'sylc 'ir_eqtr '(Lsyl anlr anr) (mp3 kEq (pth Xf 'anll) (pth Xa 'anll) (pth Xk 'anll))))
			(define body
				(list 'Lmpd '(Lsyl anr anr)
					(list 'Lmpd ceq
						(list 'Lmpd '(Lsyl an4l anr)
							(list 'Lsyl 'h
								(list 'iand (list 'iand (pth HG 'anll) '(Lsyl an3lr anr)) '(Lsyl anllr anr)))))))
			`(exp
				(exp
					(exp
						(den_use hF
							(exp
								(den_use hA (exp (den_use hK (exp (rg_by ,(mp2 'rg_okZ Hs Hp) (exp (Lmpd (mpbid (Lsyl ,(mp3 stepT Hs Hp bop) anl) anr) (!! sem_eexd y (!! sem_eexd c (!! sem_eexd m (!! sem_eexd n (exp ,body))))))))))))))))))
		(theorem F rg_rCode
			((bound y c m n d set) (V P N B F A K class) (G wff) (p b g w q s set) (hF #"ir_isSet F")
				(hA #"ir_isSet A") (hK #"ir_isSet K")
				(h
					#"G /\ zEmpty n /\ zOp w n m -> yT1 y -> c = ir_pair A (ir_kOp F K) -> ir_state y c g w m d -> rg_all V P N B d"))
			#"G -> zEmpty p -> b = ir_op F A K -> ir_state p b g w q s -> rg_all V P N B s"
			(with-dummies (aux1 aux2 aux3) (rgCodePf 'den_opEq 'den_kOpEq 'ir_stepOp)))
		(theorem F rg_rEff
			((bound y c m n d set) (V P N B F A K class) (G wff) (p b g w q s set) (hF #"ir_isSet F")
				(hA #"ir_isSet A") (hK #"ir_isSet K")
				(h
					#"G /\ zEmpty n /\ zOp w n m -> yT1 y -> c = ir_pair A (ir_kEff F K) -> ir_state y c g w m d -> rg_all V P N B d"))
			#"G -> zEmpty p -> b = ir_eff F A K -> ir_state p b g w q s -> rg_all V P N B s"
			(with-dummies (aux1 aux2 aux3) (rgCodePf 'fer_effEq 'fer_kEffEq 'ir_stepEff)))
		(theorem F rg_rJmp
			((bound y c m n d set) (V P N B I A class) (G wff) (p b g w q s set) (hI #"ir_isSet I")
				(hA #"ir_isSet A")
				(h
					#"G /\ zEmpty n /\ zOp w n m -> yT1 y -> c = ir_pair A (ir_kJmp I) -> ir_state y c g w m d -> rg_all V P N B d"))
			#"G -> zEmpty p -> b = ir_jmp I A -> ir_state p b g w q s -> rg_all V P N B s"
			(with-dummies (aux1 aux2)
				(begin (define XH '(Lsyl anl anl)) (define Xi '(Lsyl anr anl)) (define Xa 'anr)
					(define HG (pth 'anl 'anll XH)) (define Hp (pth 'anr 'anll XH)) (define Hb (pth 'anlr XH))
					(define Hs (pth 'anr XH)) (define bop (list 'sylc 'den_eqR Hb (mp2 'den_jmpEq Xi Xa)))
					(define ceq
						(list 'sylc 'ir_eqtr '(Lsyl anlr anr) (mp2 'den_kJmpEq (pth Xi 'anll) (pth Xa 'anll))))
					(define body
						(rgApp 'h (list 'iand (list 'iand (pth HG 'anll) '(Lsyl an3lr anr)) '(Lsyl anllr anr))
							'(Lsyl an4l anr) ceq '(Lsyl anr anr)))
					`(exp
						(exp
							(exp
								(den_use hI (exp (den_use hA (exp (rg_by ,(mp2 'rg_okZ Hs Hp) (exp (Lmpd (mpbid (Lsyl ,(mp3 'ir_stepJmp Hs Hp bop) anl) anr) (!! sem_eexd y (!! sem_eexd c (!! sem_eexd m (!! sem_eexd n (exp ,body))))))))))))))))))
		# An argument: looked up as `v`, pushed onto the argument list
		(theorem F rg_rArg
			((bound x c m d i set) (V P N B I A K class) (G wff) (p b g w q s v set) (hI #"ir_isSet I")
				(hA #"ir_isSet A") (hK #"ir_isSet K") (hl #"G -> i = I -> (ir_look g i x <-> x =s v)")
				(h #"G /\ zOp v q m -> yT1 p -> c = ir_pair A K -> ir_state p c g w m d -> rg_all V P N B d"))
			#"G -> yT1 p -> b = ir_pair (ir_pair I A) K -> ir_state p b g w q s -> rg_all V P N B s"
			(with-dummies (aux1 aux2)
				(begin (define XH '(Lsyl anl anll)) (define Xi '(Lsyl anr anll)) (define Xa 'anlr)
					(define Xk 'anr) (define HG (pth 'anl 'anll XH)) (define Hp (pth 'anr 'anll XH))
					(define Hb (pth 'anlr XH)) (define Hs (pth 'anr XH))
					(define bop (list 'sylc 'den_eqR Hb (mp3 'den_argEq Xi Xa Xk)))
					(define ok
						(rgApp 'rg_okNz '(La1i (ir_pairIsSet hI hA)) '(La1i hK) '(La1i (ir_pairNeCz hI)) Hs Hb))
					(define xv (list 'mpbid (list 'sylc 'hl (pth HG 'anll) (pth Xi 'anll)) '(Lsyl an3l anr)))
					(define ceq
						(list 'sylc 'ir_eqtr '(Lsyl anllr anr)
							(list 'sylc 'ir_pairEq (pth Xa 'anll) (pth Xk 'anll))))
					(define body
						(rgApp 'h
							(list 'iand (pth HG 'anll) (list 'mpbid (list 'Lsyl 'opCongA xv) '(Lsyl anlr anr)))
							(pth Hp 'anll) ceq '(Lsyl anr anr)))
					`(exp
						(exp
							(exp
								(den_use hI (exp (den_use hA (exp (den_use hK (exp (rg_by ,ok (exp (Lmpd (mpbid (Lsyl ,(mp3 'ir_stepArg Hs Hp bop) anl) anr) (!! sem_eexd x (!! sem_eexd c (!! sem_eexd m (exp ,body)))))))))))))))))))
		# An operation applied: its result `x` (with property `R`) is pushed onto the environment
		(theorem F rg_rKop
			((bound x z h n d f bb set) (V P N B F K class) (G wff) (R (wff x)) (p b g w q s set)
				(hF #"ir_isSet F") (hK #"ir_isSet K") (hi #"G -> rg_gi N F q w")
				(hr #"G -> f = F -> ir_opR V f q x -> ir_gate V P f x -> R")
				(hn
					#"(G /\ R) /\ zOp x g h -> zEmpty z -> bb = K -> ir_state z bb h w n d -> rg_all V P N B d"))
			#"G -> yT1 p -> b = ir_pair cz (ir_kOp F K) -> ir_state p b g w q s -> rg_all V P N B s"
			(begin (define XH '(Lsyl anl anl)) (define Xf '(Lsyl anr anl)) (define Xk 'anr)
				(define HG (pth 'anl 'anll XH)) (define Hp (pth 'anr 'anll XH)) (define Hb (pth 'anlr XH))
				(define Hs (pth 'anr XH)) (define bop (list 'sylc 'den_eqR Hb (mp2 'den_kopEq Xf Xk)))
				(define ok (rgApp 'rg_okKop '(La1i hF) '(La1i hK) Hs Hb (list 'Lsyl 'hi HG)))
				(define PX '(Lsyl anl anll))
				(define body
					(rgApp 'hn
						(list 'iand
							(list 'iand (pth HG PX) (rgApp 'hr (pth HG PX) (pth Xf PX) '(Lsyl anl (Lsyl anr anl)) '(Lsyl anr (Lsyl anr anl))))
							'(Lsyl anllr anr)) '(Lsyl an3l anr) (pth Xk PX) '(Lsyl anr anr)))
				`(exp
					(exp
						(exp
							(den_use hF (exp (den_use hK (exp (rg_by ,ok (exp (Lmpd (Lsyl anr (mpbid (Lsyl ,(mp3 'ir_stepKOp Hs Hp bop) anl) anr)) (!! sem_eexd x (impd (exp (!! sem_eexd z (!! sem_eexd h (!! sem_eexd n (exp ,body)))))))))))))))))))
		# An effect applied: any updated world `u`
		(theorem F rg_rKeff
			((bound u z n d bb set) (V P N B F K class) (G wff) (p b g w q s set) (hF #"ir_isSet F")
				(hK #"ir_isSet K") (hs #"G -> rg_si N F q w")
				(hn #"G -> zEmpty z -> bb = K -> ir_state z bb g u n d -> rg_all V P N B d"))
			#"G -> yT1 p -> b = ir_pair cz (ir_kEff F K) -> ir_state p b g w q s -> rg_all V P N B s"
			(with-dummies (aux1)
				(begin (define XH '(Lsyl anl anl)) (define Xf '(Lsyl anr anl)) (define Xk 'anr)
					(define HG (pth 'anl 'anll XH)) (define Hp (pth 'anr 'anll XH)) (define Hb (pth 'anlr XH))
					(define Hs (pth 'anr XH)) (define bop (list 'sylc 'den_eqR Hb (mp2 'fer_kEffEq2 Xf Xk)))
					(define ok (rgApp 'rg_okKeff '(La1i hF) '(La1i hK) Hs Hb (list 'Lsyl 'hs HG)))
					(define PX '(Lsyl anl anll))
					(define body (rgApp 'hn (pth HG PX) '(Lsyl anll anr) (pth Xk PX) '(Lsyl anr anr)))
					`(exp
						(exp
							(exp
								(den_use hF (exp (den_use hK (exp (rg_by ,ok (exp (Lmpd (Lsyl anr (mpbid (Lsyl ,(mp3 'ir_stepKEff Hs Hp bop) anl) anr)) (!! sem_eexd u (impd (exp (!! sem_eexd z (!! sem_eexd n (exp ,body)))))))))))))))))))
		# A jump applied: no successor inside the block
		(theorem F rg_rKjmp
			((V P N B I class) (G wff) (p b g w q s set) (hI #"ir_isSet I") (hw #"G -> rg_wj B I g q"))
			#"G -> yT1 p -> b = ir_pair cz (ir_kJmp I) -> ir_state p b g w q s -> rg_all V P N B s"
			(with-dummies (aux1 aux2)
				(begin (define bop '(sylc den_eqR (Lsyl anlr anl) (Lsyl den_kJmpEq2 anr)))
					`(exp
						(exp
							(exp
								(rg_by ,(rgApp 'rg_okKjmp '(La1i hI) 'anr 'anlr '(Lsyl hw an3l)) (den_use hI (exp (Lsyl absurd ,(rgApp 'ir_stepKJmp '(Lsyl anr anl) '(Lsyl anllr anl) bop)))))))))))
		(theorem F rg_rExit ((V P N B I class) (G wff) (p b g w q s set) (hI #"ir_isSet I"))
			#"G -> zEmpty p -> b = ir_exit I -> ir_state p b g w q s -> rg_all V P N B s"
			(with-dummies (aux1 aux2)
				(begin (define bop '(sylc den_eqR (Lsyl anlr anl) (Lsyl den_exitEq anr)))
					`(exp
						(exp
							(exp
								(rg_by ,(rgApp 'rg_okZ 'anr 'anllr) (den_use hI (exp (Lsyl absurd ,(rgApp 'ir_stepExit '(Lsyl anr anl) '(Lsyl anllr anl) bop)))))))))))
		# A branch on the bit `v` looked up at `i`: each arm with its bit
		(theorem F rg_rBr
			((bound v i k1 k2 d set) (V P N B I K1 K2 class) (G wff) (p b g w q s set) (hI #"ir_isSet I")
				(hK1 #"ir_isSet K1") (hK2 #"ir_isSet K2")
				(h1
					#"G -> i = I -> ir_look g i v -> wNum V c1 c1 v -> zEmpty p -> k1 = K1 -> ir_state p k1 g w q d -> rg_all V P N B d")
				(h2
					#"G -> i = I -> ir_look g i v -> wNum V c1 cz v -> zEmpty p -> k2 = K2 -> ir_state p k2 g w q d -> rg_all V P N B d"))
			#"G -> zEmpty p -> b = ir_br I K1 K2 -> ir_state p b g w q s -> rg_all V P N B s"
			(begin (define XH '(Lsyl anl anll)) (define Xi '(Lsyl anr anll)) (define X1 'anlr)
				(define X2 'anr) (define HG (pth 'anl 'anll XH)) (define Hp (pth 'anr 'anll XH))
				(define Hb (pth 'anlr XH)) (define Hs (pth 'anr XH))
				(define bop (list 'sylc 'den_eqR Hb (mp3 'den_brEq Xi X1 X2)))
				(define PX '(Lsyl anll anl))
				(define (arm hh Xk)
					(list 'exp
						(rgApp hh (pth HG PX) (pth Xi PX) '(Lsyl anl (Lsyl anr anl)) '(Lsyl anl anr)
							(pth Hp PX) (pth Xk PX) '(Lsyl anr anr))))
				`(exp
					(exp
						(exp
							(den_use hI (exp (den_use hK1 (exp (den_use hK2 (exp (rg_by ,(mp2 'rg_okZ Hs Hp) (exp (Lmpd (mpbid (Lsyl ,(mp3 'ir_stepBr Hs Hp bop) anl) anr) (!! sem_eexd v (exp (Lmpd (Lsyl anr anr) (eord ,(arm 'h1 X1) ,(arm 'h2 X2)))))))))))))))))))
		# The walker steps on state literals (`fer_c` code phase, `fer_a` argument phase), as the `fer_w*` run steps
		(theorem F rgw_op
			((bound t set) (V P N B F A K G class) (H wff) (w s set) (hF #"H -> ir_isSet F")
				(hA #"H -> ir_isSet A") (hK #"H -> ir_isSet K")
				(h #"H -> fer_a (ir_pair A (ir_kOp F K)) G (ir_l1 w) w t -> rg_all V P N B t"))
			#"H -> fer_c (ir_op F A K) G w s -> rg_all V P N B s"
			'(exp @ !! ir_use f (Lsyl hF anl) @ !! ir_use a (Lsyl hA (Lsyl anl anl)) @ !! ir_use k
				(Lsyl hK (Lsyl anl (Lsyl anl anl))) @ Lmpd (Lsyl anr an3l) @ Lcom12 @ !! eex p @ !! eex b
				@ !! eex g @ !! eex q @ Lcom12 @ exp @ Lmpd (Lsyl an3l anr) @ Lmpd
				(sylc den_eqR (Lsyl anlr anr)
					(Lmpd (Lsyl anr anl) @ Lmpd (Lsyl anlr anl) @ Lsyl den_opEq (Lsyl anllr anl))) @ Lmpd
				(Lsyl anllr anr) @ !! rg_rCode aux2 aux3 aux4 aux1 _ ir_setIsSet ir_setIsSet ir_setIsSet @ exp @ exp @ exp @ Lmpd
				(Lsyl iex @ Lsyl iex @ Lsyl iex @ Lsyl iex @ iand
					(iand
						(iand (iand anr anllr)
							(sylc ir_eqtr anlr @ Lsyl (Lmpd (Lsyl anr anl) @ Lmpd (Lsyl anlr anl) @ Lsyl den_kOpEq (Lsyl anllr anl)) (Lsyl anll an3l)))
						(Lsyl (Lsyl anr anr) (Lsyl anll an3l)))
					(sylc den_l1 (Lsyl anlr an3l) (Lsyl anr an3l))) @ Lsyl h
				(Lsyl (Lsyl anl an4l) (Lsyl anll an3l))))
		(theorem F rgw_eff
			((bound t set) (V P N B F A K G class) (H wff) (w s set) (hF #"H -> ir_isSet F")
				(hA #"H -> ir_isSet A") (hK #"H -> ir_isSet K")
				(h #"H -> fer_a (ir_pair A (ir_kEff F K)) G (ir_l1 w) w t -> rg_all V P N B t"))
			#"H -> fer_c (ir_eff F A K) G w s -> rg_all V P N B s"
			'(exp @ !! ir_use f (Lsyl hF anl) @ !! ir_use a (Lsyl hA (Lsyl anl anl)) @ !! ir_use k
				(Lsyl hK (Lsyl anl (Lsyl anl anl))) @ Lmpd (Lsyl anr an3l) @ Lcom12 @ !! eex p @ !! eex b
				@ !! eex g @ !! eex q @ Lcom12 @ exp @ Lmpd (Lsyl an3l anr) @ Lmpd
				(sylc den_eqR (Lsyl anlr anr)
					(Lmpd (Lsyl anr anl) @ Lmpd (Lsyl anlr anl) @ Lsyl fer_effEq (Lsyl anllr anl))) @ Lmpd
				(Lsyl anllr anr) @ !! rg_rEff aux2 aux3 aux4 aux1 _ ir_setIsSet ir_setIsSet ir_setIsSet @ exp @ exp @ exp @ Lmpd
				(Lsyl iex @ Lsyl iex @ Lsyl iex @ Lsyl iex @ iand
					(iand
						(iand (iand anr anllr)
							(sylc ir_eqtr anlr @ Lsyl (Lmpd (Lsyl anr anl) @ Lmpd (Lsyl anlr anl) @ Lsyl fer_kEffEq (Lsyl anllr anl)) (Lsyl anll an3l)))
						(Lsyl (Lsyl anr anr) (Lsyl anll an3l)))
					(sylc den_l1 (Lsyl anlr an3l) (Lsyl anr an3l))) @ Lsyl h
				(Lsyl (Lsyl anl an4l) (Lsyl anll an3l))))
		(theorem F rgw_jmp
			((bound t set) (V P N B I A G class) (H wff) (w s set) (hI #"H -> ir_isSet I")
				(hA #"H -> ir_isSet A")
				(h #"H -> fer_a (ir_pair A (ir_kJmp I)) G (ir_l1 w) w t -> rg_all V P N B t"))
			#"H -> fer_c (ir_jmp I A) G w s -> rg_all V P N B s"
			'(exp @ !! ir_use i (Lsyl hI anl) @ !! ir_use a (Lsyl hA (Lsyl anl anl)) @ Lmpd
				(Lsyl anr anll) @ Lcom12 @ !! eex p @ !! eex b @ !! eex g @ !! eex q @ Lcom12 @ exp @ Lmpd
				(Lsyl an3l anr) @ Lmpd
				(sylc den_eqR (Lsyl anlr anr) (Lmpd (Lsyl anr anl) @ Lsyl den_jmpEq (Lsyl anlr anl))) @
				Lmpd (Lsyl anllr anr) @ !! rg_rJmp aux2 aux3 aux4 aux1 _ ir_setIsSet ir_setIsSet @ exp @ exp @ exp @ Lmpd
				(Lsyl iex @ Lsyl iex @ Lsyl iex @ Lsyl iex @ iand
					(iand
						(iand (iand anr anllr)
							(sylc ir_eqtr anlr @ Lsyl (Lmpd (Lsyl anr anl) @ Lsyl den_kJmpEq (Lsyl anlr anl)) (Lsyl anll an3l)))
						(Lsyl (Lsyl anr anr) (Lsyl anll an3l)))
					(sylc den_l1 (Lsyl anlr an3l) (Lsyl anr an3l))) @ Lsyl h
				(Lsyl (Lsyl anl an3l) (Lsyl anll an3l))))
		(theorem F rgw_arg
			((bound t set) (V P N B I A K G Q X class) (H wff) (w s set) (hI #"H -> ir_isSet I")
				(hA #"H -> ir_isSet A") (hK #"H -> ir_isSet K") (hX #"H -> ir_isSet X")
				(hl #"H -> sv_lk G I X")
				(h #"H -> fer_a (ir_pair A K) G (ir_pair X Q) w t -> rg_all V P N B t"))
			#"H -> fer_a (ir_pair (ir_pair I A) K) G Q w s -> rg_all V P N B s"
			'(exp @ !! ir_use i (Lsyl hI anl) @ !! ir_use a (Lsyl hA (Lsyl anl anl)) @ !! ir_use k
				(Lsyl hK (Lsyl anl (Lsyl anl anl))) @ !! ir_use v (Lsyl hX (Lsyl anl an3l)) @ Lmpd
				(Lsyl anr an4l) @ Lcom12 @ !! eex p @ !! eex b @ !! eex g @ !! eex q @ Lcom12 @ exp @ Lmpd
				(Lsyl an4l anr) @ Lmpd
				(sylc den_eqR (Lsyl anllr anr)
					(Lmpd (Lsyl anlr anl) @ Lmpd (Lsyl anllr anl) @ Lsyl den_argEq (Lsyl an3lr anl))) @
				Lmpd (Lsyl an3lr anr) @ !! rg_rArg aux2 aux3 aux4 _ aux1 ir_setIsSet ir_setIsSet ir_setIsSet
				(exp @ Lmpd (sylc ir_eqtr anr (Lsyl an3lr (Lsyl anl anl))) @ Lmpd
					(Lsyl anr (Lsyl anl anl)) @ Lmpd (Lsyl anlr (Lsyl anr anl)) @ Lsyl fer_lkUse
					(Lsyl hl (Lsyl anl (Lsyl an4l anll)))) @ exp @ exp @ exp @ Lmpd
				(Lsyl iex @ Lsyl iex @ Lsyl iex @ Lsyl iex @ iand
					(iand
						(iand (iand anr anllr)
							(sylc ir_eqtr anlr @ Lsyl (sylc ir_pairEq anllr anlr) (Lsyl anl (Lsyl anl an3l))))
						(Lsyl (Lsyl anlr anr) (Lsyl anl an3l)))
					(sylc ir_eqtr (Lsyl (bi1i ir_pairOp) (Lsyl anr an3l))
						(sylc ir_pairEq (Lsyl (Lsyl anr anl) (Lsyl anl an3l))
							(Lsyl (Lsyl anr anr) (Lsyl anl an3l))))) @ Lsyl h
				(Lsyl anl @ Lsyl an5l @ Lsyl anl an3l)))
		# An argument phase state `fer_a` unpacked behind `f = F` and `k = K`: projections of `((((H /\ fa) /\ f) /\ k) /\ body)`
		(define rgaH '(Lsyl an3l anl))
		(define rgaF '(Lsyl anlr anl))
		(define rgaK '(Lsyl anr anl))
		(define rgaSt '(Lsyl an4l anr))
		(define rgaT1 '(Lsyl an3lr anr))
		(define rgaB '(Lsyl anllr anr))
		(define rgaG '(Lsyl anlr anr))
		(define rgaQ '(Lsyl anr anr))
		(define (rgaWrap body)
			(list 'exp
				(list '!! 'ir_use 'f '(Lsyl hF anl)
					(list '!! 'ir_use 'k '(Lsyl hK (Lsyl anl anl))
						(list 'Lmpd '(Lsyl anr anll)
							(list 'Lcom12
								(list '!! 'eex 'p (list '!! 'eex 'b (list '!! 'eex 'g (list '!! 'eex 'q (list 'Lcom12 (list 'exp body))))))))))))
		# `fer_c K G' u t` from `((((C /\ ..) /\ zEmpty z) /\ bb = k) /\ ir_state z bb g' u n t)`, `C` at `cx`, `ge` the
		# proof of `g' = G'`
		(define (rgFerc cx ge)
			(list 'Lsyl 'iex
				(list 'Lsyl 'iex
					(list 'Lsyl 'iex
						(list 'Lsyl 'iex
							(list 'iand
								(list 'iand (list 'iand 'anr 'anllr) (list 'sylc 'ir_eqtr 'anlr (pth rgaK cx)))
								ge))))))
		# The `kOp` walker steps: `hr` proves the result property, `xg` the equality of the new environment head
		(define (rgKop hr xg)
			(mm1-lazy
				(let
					((ge
							(list 'sylc 'ir_eqtr '(Lsyl (bi1i ir_pairOp) (Lsyl anr an3l))
								(list 'sylc 'ir_pairEq xg (pth rgaG 'an5l)))))
					(let
						((hn
								(list 'exp (list 'exp (list 'exp (list 'Lmpd (rgFerc 'an5l ge) (list 'Lsyl 'h (pth rgaH 'an5l))))))))
						(let
							((hi (list 'mpbid (rgApp 'rg_giEq (list 'Lsyl 'ir_eqcom rgaF) (list 'Lsyl 'ir_eqcom rgaQ)) (list 'Lsyl 'hi rgaH))))
							(let
								((bop (list 'sylc 'den_eqR rgaB (list 'Lmpd rgaK (list 'Lsyl 'den_kopEq rgaF)))))
								(refine (rgaWrap (list 'Lmpd rgaSt (list 'Lmpd bop (list 'Lmpd rgaT1 (list '!! 'rg_rKop 'x 'z 'hh 'n 't 'f2 'bb 'ir_setIsSet 'ir_setIsSet hi hr hn))))))))))))
		(theorem F rgw_kopX
			((bound t set) (V P N B F K G Q X class) (H wff) (w s set) (hF #"H -> ir_isSet F")
				(hK #"H -> ir_isSet K") (hs #"H -> fer_op V P F Q X") (hi #"H -> rg_gi N F Q w")
				(h #"H -> fer_c K (ir_pair X G) w t -> rg_all V P N B t"))
			#"H -> fer_a (ir_pair cz (ir_kOp F K)) G Q w s -> rg_all V P N B s"
			(mm1-proof
				(let
					((fop (list 'Lsyl '(!! eal q) (list 'Lsyl '(!! eal f2) (list 'Lsyl 'hs (pth rgaH 'an3l))))))
					(let ((f2F (list 'sylc 'ir_eqtr 'anllr (pth rgaF 'an3l))))
						(let
							((iff (list 'Lsyl '(!! eal x) (list 'Lsyl 'anr (list 'Lmpd (pth rgaQ 'an3l) (list 'Lmpd f2F fop))))))
							(rgKop (list 'exp (list 'exp (list 'exp (list 'mpbid iff '(iand anlr anr)))))
								'(Lsyl anr an4l)))))))
		(theorem F rgw_kopA
			((bound x t set) (V P N B F K G Q class) (H wff) (w s set) (hF #"H -> ir_isSet F")
				(hK #"H -> ir_isSet K") (hi #"H -> rg_gi N F Q w")
				(h #"H -> fer_c K (ir_pair x G) w t -> rg_all V P N B t"))
			#"H -> fer_a (ir_pair cz (ir_kOp F K)) G Q w s -> rg_all V P N B s"
			(mm1-proof (rgKop '(exp (exp (exp (La1i tru)))) '(La1i mEqId))))
		(theorem F rgw_set
			((bound u t set) (V P N B F K G Q class) (H wff) (w s set) (hF #"H -> ir_isSet F")
				(hK #"H -> ir_isSet K") (hs #"H -> rg_si N F Q w")
				(h #"H -> fer_c K G u t -> rg_all V P N B t"))
			#"H -> fer_a (ir_pair cz (ir_kEff F K)) G Q w s -> rg_all V P N B s"
			(mm1-proof
				(let
					((hn
							(list 'exp
								(list 'exp (list 'exp (list 'Lmpd (rgFerc 'an3l (pth rgaG 'an3l)) (list 'Lsyl 'h (pth rgaH 'an3l))))))))
					(let
						((hs2
								(list 'mpbid (rgApp 'rg_siEq (list 'Lsyl 'ir_eqcom rgaF) (list 'Lsyl 'ir_eqcom rgaQ)) (list 'Lsyl 'hs rgaH))))
						(let
							((bop (list 'sylc 'den_eqR rgaB (list 'Lmpd rgaK (list 'Lsyl 'fer_kEffEq2 rgaF)))))
							(refine
								(rgaWrap (list 'Lmpd rgaSt (list 'Lmpd bop (list 'Lmpd rgaT1 (list '!! 'rg_rKeff 'u 'z 'n 't 'bb 'ir_setIsSet 'ir_setIsSet hs2 hn)))))))))))
		(theorem F rgw_kjmp
			((V P N B I G Q X class) (H wff) (w s set) (hI #"H -> ir_isSet I") (hl #"H -> sv_lk G I X")
				(hw #"H -> rg_win B (ir_pair X Q)"))
			#"H -> fer_a (ir_pair cz (ir_kJmp I)) G Q w s -> rg_all V P N B s"
			(mm1-proof
				(let ((cH '(Lsyl anll anl)))
					(let ((cI '(Lsyl anr anl)))
						(let
							((sv (list 'Lsyl '(!! eal v) (list 'Lsyl '(!! eal j) (list 'Lsyl '(!! eal g) (list 'Lsyl 'hl (pth cH 'anll)))))))
							(let
								((vx (list 'mpbid (list 'Lmpd (list 'sylc 'ir_eqtr 'anlr (pth cI 'anll)) (list 'Lmpd (pth rgaG 'anll) sv)) 'anr)))
								(let ((hw2 (list '!! 'iald 'j (list '!! 'iald 'v (list 'exp (list 'exp (list 'mpbird (list 'Lsyl 'rg_winEq (list 'sylc 'ir_pairEq vx (pth rgaQ 'anll))) (list 'Lsyl 'hw (pth cH 'anll))))))))) (refine (list 'exp (list '!! 'ir_use 'i '(Lsyl hI anl) (list 'Lmpd '(Lsyl anr anl) (list 'Lcom12 (list '!! 'eex 'p (list '!! 'eex 'b (list '!! 'eex 'g (list '!! 'eex 'q (list 'Lcom12 (list 'exp (list 'Lmpd rgaSt (list 'Lmpd (list 'sylc 'den_eqR rgaB (list 'Lsyl 'den_kJmpEq2 cI)) (list 'Lmpd rgaT1 (list 'rg_rKjmp 'ir_setIsSet hw2))))))))))))))))))))))
		(theorem F rgw_exit ((V P N B I G class) (H wff) (w s set) (hI #"H -> ir_isSet I"))
			#"H -> fer_c (ir_exit I) G w s -> rg_all V P N B s"
			'(exp @ !! ir_use i (Lsyl hI anl) @ Lmpd (Lsyl anr anl) @ Lcom12 @ !! eex p @ !! eex b @ !!
				eex g @ !! eex q @ Lcom12 @ exp @ Lmpd (Lsyl an3l anr) @ Lmpd
				(sylc den_eqR (Lsyl anlr anr) (Lsyl den_exitEq (Lsyl anr anl))) @ Lmpd (Lsyl anllr anr) @
				rg_rExit ir_setIsSet))
		# A branch state `fer_c` unpacked behind `i = I`, `k1 = K1`, `k2 = K2`; `(arm hh kx)` builds an arm from the
		# walk `hh` of its code (`kx` projects `k = K`), `(armX ...)` an arm whose bit contradicts the looked-up value
		(define rgbH '(Lsyl an4l anl))
		(define rgbI '(Lsyl anllr anl))
		(define rgbK1 '(Lsyl anlr anl))
		(define rgbK2 '(Lsyl anr anl))
		(define rgbG '(Lsyl anr anr))
		(define rgbC '(Lsyl anl an5l))
		(define (rgbArm hh kx)
			(list 'exp
				(list 'exp
					(list 'exp
						(list 'exp
							(list 'exp
								(list 'exp (list 'Lmpd (list 'Lsyl 'iex (list 'Lsyl 'iex (list 'Lsyl 'iex (list 'Lsyl 'iex (list 'iand (list 'iand (list 'iand 'anr 'anllr) (list 'sylc 'ir_eqtr 'anlr (pth kx rgbC))) (pth rgbG rgbC)))))) (list 'Lsyl hh (pth rgbH rgbC))))))))))
		(define (rgbAbs hv)
			(define sv
				(list 'Lsyl '(!! eal v)
					(list 'Lsyl '(!! eal ii) (list 'Lsyl '(!! eal g) (list 'Lsyl 'hl (pth rgbH rgbC))))))
			(define vx
				(list 'mpbid
					(list 'Lmpd (list 'sylc 'ir_eqtr '(Lsyl anr an5l) (pth rgbI rgbC))
						(list 'Lmpd (pth rgbG rgbC) sv)) '(Lsyl anr an4l)))
			(define bt (list 'Lsyl '(!! eal v) (list 'Lsyl hv (pth rgbH rgbC))))
			(list 'exp
				(list 'exp
					(list 'exp
						(list 'exp
							(list 'exp
								(list 'exp (list 'sylc 'absurd (list 'Lsyl 'anr (list 'Lmpd vx bt)) '(Lsyl anr an3l)))))))))
		(define (rgbPf a1 a2)
			(mm1-lazy
				(refine
					(list 'exp
						(list '!! 'ir_use 'i '(Lsyl hI anl)
							(list '!! 'ir_use 'k1 '(Lsyl hK1 (Lsyl anl anl))
								(list '!! 'ir_use 'k2 '(Lsyl hK2 (Lsyl anl (Lsyl anl anl))) (list 'Lmpd '(Lsyl anr an3l) (list 'Lcom12 (list '!! 'eex 'p (list '!! 'eex 'b (list '!! 'eex 'g (list '!! 'eex 'q (list 'Lcom12 (list 'exp (list 'Lmpd '(Lsyl an3l anr) (list 'Lmpd (list 'sylc 'den_eqR '(Lsyl anlr anr) (list 'Lmpd rgbK2 (list 'Lmpd rgbK1 (list 'Lsyl 'den_brEq rgbI)))) (list 'Lmpd '(Lsyl anllr anr) (list '!! 'rg_rBr 'v 'ii 'kk1 'kk2 't 'ir_setIsSet 'ir_setIsSet 'ir_setIsSet a1 a2)))))))))))))))))))
		# A branch on an unknown bit walks both arms; on a known bit only its arm
		(theorem F rgw_br
			((bound t set) (V P N B I K1 K2 G class) (H wff) (w s set) (hI #"H -> ir_isSet I")
				(hK1 #"H -> ir_isSet K1") (hK2 #"H -> ir_isSet K2")
				(h1 #"H -> fer_c K1 G w t -> rg_all V P N B t")
				(h2 #"H -> fer_c K2 G w t -> rg_all V P N B t"))
			#"H -> fer_c (ir_br I K1 K2) G w s -> rg_all V P N B s"
			(mm1-proof (rgbPf (rgbArm 'h1 rgbK1) (rgbArm 'h2 rgbK2))))
		(theorem F rgw_brT
			((bound t set) (V P N B I K1 K2 G X class) (H wff) (w s set) (hI #"H -> ir_isSet I")
				(hK1 #"H -> ir_isSet K1") (hK2 #"H -> ir_isSet K2") (hl #"H -> sv_lk G I X")
				(hv #"H -> fer_bt V X") (h1 #"H -> fer_c K1 G w t -> rg_all V P N B t"))
			#"H -> fer_c (ir_br I K1 K2) G w s -> rg_all V P N B s"
			(mm1-proof (rgbPf (rgbArm 'h1 rgbK1) (rgbAbs 'hv))))
		(theorem F rgw_brF
			((bound t set) (V P N B I K1 K2 G X class) (H wff) (w s set) (hI #"H -> ir_isSet I")
				(hK1 #"H -> ir_isSet K1") (hK2 #"H -> ir_isSet K2") (hl #"H -> sv_lk G I X")
				(hv #"H -> fer_bf V X") (h2 #"H -> fer_c K2 G w t -> rg_all V P N B t"))
			#"H -> fer_c (ir_br I K1 K2) G w s -> rg_all V P N B s"
			(mm1-proof (rgbPf (rgbAbs 'hv) (rgbArm 'h2 rgbK2))))
		# Index side conditions: an operation that is not a `get`; a `get` or `set` whose index `I` is below `N`
		(theorem F rg_giNo
			((N T Y Q class) (w set) (H wff) (hT #"H -> ir_isSet T") (hY #"H -> ir_isSet Y")
				(ne #"~ T = ir_n7"))
			#"H -> rg_gi N (ir_pair T Y) Q w"
			(list '!! 'iald 't
				(list '!! 'iald 'i
					(list '!! 'iald 'h
						(list 'exp
							(list 'sylc 'absurd '(La1i ne) (list 'Lsyl 'anl (rgInj '(Lsyl hT anl) '(Lsyl hY anl) (list 'La1i (nS 7)) '(La1i ir_setIsSet) 'anr))))))))
		(theorem F rg_giGet
			((N E I Hh class) (w set) (H wff) (hI #"H -> ir_isSet I") (hH #"H -> ir_isSet Hh")
				(hb #"H -> pNat I /\ paLT I N"))
			#"H -> rg_gi N (ir_fGet E) (ir_l3 I Hh w) w"
			(begin (define l1 '(La1i (ir_pairIsSet ir_setIsSet ir_czIsSet)))
				(define ii
					(list 'Lsyl 'anl
						(rgInj '(Lsyl hI anll) (rgP '(Lsyl hH anll) l1) '(La1i ir_setIsSet)
							(rgP '(La1i ir_setIsSet) l1) 'anr)))
				(list '!! 'iald 't
					(list '!! 'iald 'i
						(list '!! 'iald 'h
							(list 'exp (list 'exp (list 'mpbird (list 'Lsyl 'fer_belowEq (list 'Lsyl 'ir_eqcom ii)) '(Lsyl hb anll)))))))))
		(theorem F rg_siNo
			((N T Y Q class) (w set) (H wff) (hT #"H -> ir_isSet T") (hY #"H -> ir_isSet Y")
				(ne #"~ T = ir_n1"))
			#"H -> rg_si N (ir_pair T Y) Q w"
			(list '!! 'iald 't
				(list '!! 'iald 'i
					(list '!! 'iald 'h
						(list '!! 'iald 'v
							(list 'exp
								(list 'sylc 'absurd '(La1i ne) (list 'Lsyl 'anl (rgInj '(Lsyl hT anl) '(Lsyl hY anl) (list 'La1i (nS 1)) '(La1i ir_setIsSet) 'anr)))))))))
		(theorem F rg_siSet
			((N E Vv I Hh class) (w set) (H wff) (hV #"H -> ir_isSet Vv") (hI #"H -> ir_isSet I")
				(hH #"H -> ir_isSet Hh") (hb #"H -> pNat I /\ paLT I N"))
			#"H -> rg_si N (ir_eSet E) (ir_pair Vv (ir_l3 I Hh w)) w"
			(begin (define l1 '(La1i (ir_pairIsSet ir_setIsSet ir_czIsSet)))
				(define S '(La1i ir_setIsSet)) (define l3 (rgP '(Lsyl hI anll) (rgP '(Lsyl hH anll) l1)))
				(define l3s (rgP S (rgP S l1)))
				(define t1 (list 'Lsyl 'anr (rgInj '(Lsyl hV anll) l3 S l3s 'anr)))
				(define ii
					(list 'Lsyl 'anl (rgInj '(Lsyl hI anll) (rgP '(Lsyl hH anll) l1) S (rgP S l1) t1)))
				(list '!! 'iald 't
					(list '!! 'iald 'i
						(list '!! 'iald 'h
							(list '!! 'iald 'v (list 'exp (list 'exp (list 'mpbird (list 'Lsyl 'fer_belowEq (list 'Lsyl 'ir_eqcom ii)) '(Lsyl hb anll))))))))))
		# Peel `k` cells off both sides of the list equation `e`; `ls`/`rs` prove set-ness of the heads and tails, left
		# (`(head tail)` pairs, outermost first) and right
		(define (rgPeel e ls rs)
			(if (mm1-null? ls) e
				(rgPeel
					(list 'Lsyl 'anr
						(rgInj (car (car ls)) (car (cdr (car ls))) (car (car rs)) (car (cdr (car rs))) e))
					(cdr ls) (cdr rs))))
		# Set-ness pairs of the cells of a list of set variables `n` long ending in `cz`, as closed proofs
		(define (rgSetL n)
			(if (= n 0) '(ir_czIsSet)
				(cons (list 'ir_pairIsSet 'ir_setIsSet (car (rgSetL (- n 1)))) (rgSetL (- n 1)))))
		(define (rgPairs l)
			(if (mm1-null? (cdr l)) '()
				(cons (list '(La1i ir_setIsSet) (list 'La1i (car (cdr l)))) (rgPairs (cdr l)))))
		(theorem F rg_leCong ((A A2 B class)) #"A = A2 -> (ws_le A B <-> ws_le A2 B)"
			'word_ltCongL)
		# Set-ness `(head tail)` pairs of the cells of a list literal from its head set-ness proofs `hs`, ending in a world
		# set variable and `cz`
		(define (rgOurs hs)
			(if (mm1-null? hs) (list (list '(La1i ir_setIsSet) '(La1i ir_czIsSet)))
				(begin (define rest (rgOurs (cdr hs)))
					(cons (list (car hs) (rgP (car (car rest)) (nth 1 (car rest)))) rest))))
		(define (rgPeelN e ls rs d)
			(if (= d 0) e
				(rgPeelN
					(list 'Lsyl 'anr (rgInj (car (car ls)) (nth 1 (car ls)) (car (car rs)) (nth 1 (car rs)) e))
					(cdr ls) (cdr rs) (- d 1))))
		# The head equality of cell `d` of the list equation `e`
		(define (rgHeadAt e ls rs d) (define l (nth d ls)) (define r (nth d rs))
			(list 'Lsyl 'anl (rgInj (car l) (nth 1 l) (car r) (nth 1 r) (rgPeelN e ls rs d))))
		(define (rgWinLe ls rs da db)
			(list 'mpbird
				(list 'Lsyl 'rg_leCong
					(list 'mEqTrd (list 'Lsyl 'Taddeq1 (list 'Lsyl 'ir_eqcom (rgHeadAt 'anr ls rs da)))
						(list 'Lsyl 'Taddeq2 (list 'Lsyl 'ir_eqcom (rgHeadAt 'anr ls rs db)))))
				'(Lsyl hle anl)))
		(define (rgWinK ls rs dk)
			(list 'mtd '(Lsyl hk anl)
				(list 'exp (list 'sylc 'ir_eqtr (list 'Lsyl (rgHeadAt 'anr ls rs dk) 'anl) 'anr))))
		# The window clause: `ws_le (pAdd a b) B` for the variables at cells `da`, `db` from `hle`, and the continuation at
		# cell `dk` is not the return helper by `hk`
		(define (rgWinSide ls rs da db dk) (list 'exp (list 'iand (rgWinLe ls rs da db) (rgWinK ls rs dk))))
		# A list equation contradicted after `d` cells by `ne`
		(define (rgAbsPeel ls rs d ne) (list 'exp (list 'sylc 'absurd ne (rgPeelN 'anr ls rs d))))
		(define (rgIalds vs body) (if (mm1-null? vs) body (list '!! 'iald (car vs) (rgIalds (cdr vs) body))))
		(define rgVZ '(v p n x y z u k w2))
		(define rgVC '(v s t n x y z u k w2))
		(define rgVR '(p x y z w2))
		(define rgSRet (list 'La1i (pS 'ir_czIsSet (nS 3))))
		(define rgSR (cons (list rgSRet (list 'La1i (car (rgSetL 5)))) (rgPairs (rgSetL 5))))
		(define rgNeL '(La1i (mt ir_eqcom (ir_pairNeCz ir_setIsSet))))
		(define rgNeR '(La1i (ir_pairNeCz ir_setIsSet)))
		# A jump to a pending zero fill with window `P1 N1` (7 arguments), or copy from `S1` of `N1` cells (8 arguments)
		(theorem F rg_winZ
			((B X P1 N1 A3 A4 A5 A6 A7 class) (w set) (H wff) (hX #"H -> ir_isSet X") (hP #"H -> ir_isSet P1")
				(hN #"H -> ir_isSet N1") (h3 #"H -> ir_isSet A3") (h4 #"H -> ir_isSet A4")
				(h5 #"H -> ir_isSet A5") (h6 #"H -> ir_isSet A6") (h7 #"H -> ir_isSet A7")
				(hle #"H -> ws_le (pAdd P1 N1) B") (hk #"H -> ~ A7 = fe_aRet"))
			#"H -> rg_win B (ir_pair X (ir_pair P1 (ir_pair N1 (ir_pair A3 (ir_pair A4 (ir_pair A5 (ir_pair A6 (ir_pair A7 (ir_l1 w)))))))))"
			(begin (define ls (rgOurs (map (lambda (x) (list 'Lsyl x 'anl)) '(hX hP hN h3 h4 h5 h6 h7))))
				(list 'iand
					(list 'iand (rgIalds rgVZ (rgWinSide ls (rgPairs (rgSetL 9)) 1 2 7))
						(rgIalds rgVC (rgAbsPeel ls (rgPairs (rgSetL 10)) 9 rgNeL)))
					(rgIalds rgVR (rgAbsPeel ls rgSR 6 '(Lsyl ir_pairNeCz (Lsyl h6 anl)))))))
		(theorem F rg_winCp
			((B X S1 T1 N1 A4 A5 A6 A7 A8 class) (w set) (H wff) (hX #"H -> ir_isSet X")
				(hS #"H -> ir_isSet S1") (hT #"H -> ir_isSet T1") (hN #"H -> ir_isSet N1")
				(h4 #"H -> ir_isSet A4") (h5 #"H -> ir_isSet A5") (h6 #"H -> ir_isSet A6")
				(h7 #"H -> ir_isSet A7") (h8 #"H -> ir_isSet A8") (hle #"H -> ws_le (pAdd S1 N1) B")
				(hk #"H -> ~ A8 = fe_aRet"))
			#"H -> rg_win B (ir_pair X (ir_pair S1 (ir_pair T1 (ir_pair N1 (ir_pair A4 (ir_pair A5 (ir_pair A6 (ir_pair A7 (ir_pair A8 (ir_l1 w))))))))))"
			(begin
				(define ls (rgOurs (map (lambda (x) (list 'Lsyl x 'anl)) '(hX hS hT hN h4 h5 h6 h7 h8))))
				(list 'iand
					(list 'iand (rgIalds rgVZ (rgAbsPeel ls (rgPairs (rgSetL 9)) 9 rgNeR))
						(rgIalds rgVC (rgWinSide ls (rgPairs (rgSetL 10)) 1 3 8)))
					(rgIalds rgVR (rgAbsPeel ls rgSR 6 '(Lsyl ir_pairNeCz (Lsyl h6 anl)))))))
		# Set-ness pairs of a 4-argument jump literal with target set-ness `hx`
		(define (rgLs5 hx)
			(begin (define l5 '(La1i (ir_pairIsSet ir_setIsSet ir_czIsSet)))
				(define l4 (rgP '(Lsyl hA4 anl) l5)) (define l3 (rgP '(Lsyl hA3 anl) l4))
				(define l2 (rgP '(Lsyl hA2 anl) l3)) (define l1 (rgP '(Lsyl hA1 anl) l2))
				(list (list hx l1) (list '(Lsyl hA1 anl) l2) (list '(Lsyl hA2 anl) l3)
					(list '(Lsyl hA3 anl) l4) (list '(Lsyl hA4 anl) l5)
					(list '(La1i ir_setIsSet) '(La1i ir_czIsSet)))))
		(define (rgWin5 ls ret)
			(list 'iand
				(list 'iand (rgIalds rgVZ (rgAbsPeel ls (rgPairs (rgSetL 9)) 6 rgNeL))
					(rgIalds rgVC (rgAbsPeel ls (rgPairs (rgSetL 10)) 6 rgNeL))) (rgIalds rgVR ret)))
		# A jump with 4 arguments enters no pending zero fill or copy; it is not the return helper, or enters it with `sp`
		# at most `B`
		(theorem F rg_win5
			((B X A1 A2 A3 A4 class) (w set) (H wff) (hX #"H -> ir_isSet X") (hA1 #"H -> ir_isSet A1")
				(hA2 #"H -> ir_isSet A2") (hA3 #"H -> ir_isSet A3") (hA4 #"H -> ir_isSet A4")
				(hne #"H -> ~ X = fe_aRet"))
			#"H -> rg_win B (ir_pair X (ir_pair A1 (ir_pair A2 (ir_pair A3 (ir_pair A4 (ir_l1 w))))))"
			(begin (define ls (rgLs5 '(Lsyl hX anl)))
				(rgWin5 ls (list 'exp (list 'sylc 'absurd '(Lsyl hne anl) (rgHeadAt 'anr ls rgSR 0))))))
		(theorem F rg_win5R
			((B A1 A2 A3 A4 class) (w set) (H wff) (hA1 #"H -> ir_isSet A1") (hA2 #"H -> ir_isSet A2")
				(hA3 #"H -> ir_isSet A3") (hA4 #"H -> ir_isSet A4") (hle #"H -> ws_le A1 B"))
			#"H -> rg_win B (ir_pair fe_aRet (ir_pair A1 (ir_pair A2 (ir_pair A3 (ir_pair A4 (ir_l1 w))))))"
			(begin (define ls (rgLs5 rgSRet))
				(rgWin5 ls
					(list 'exp
						(list 'mpbird
							(list 'Lsyl 'rg_leCong (list 'Lsyl 'ir_eqcom (rgHeadAt 'anr ls rgSR 1)))
							'(Lsyl hle anl))))))
		# The host entry configuration keeps the windows
		(theorem F rg_winEntry ((B class) (sp w set)) #"rg_win B (fe_cfg fe_aEntry sp mz mz mz w)"
			'(ax_mp tru @ rg_win5 (La1i @ ir_pairIsSet ir_czIsSet ir_czIsSet) (La1i ir_setIsSet)
				(La1i ir_czIsSet) (La1i ir_czIsSet) (La1i ir_czIsSet)
				(La1i @ ir_pairNe2 ir_czIsSet ir_czIsSet ir_czIsSet ir_n3IsSet sem_n03)))
		# The walker. `(rg-by n tab ul)` proves `A0 -> .. -> A(n-1) -> fer_c T E w s -> rg_all V P N B s` for a template
		# `T`. `tab` is the `fer-by` table of class variables. `ul` gives, in walk order (both arms of an unknown branch,
		# first arm first): per applied operation `'a` (any result, not a `get`), `('x pf)` (exact result, `pf` a `fer_op`
		# proof), `('g pb)` (a `get`, any result) or `('gx pf pb)` (exact `get`), with `pb` proving the index natural and below
		# `N`; per applied `set` `('s pb)`, any other effect `'e`; per branch `'U` (both arms), `('T pf)`/`('F pf)`
		# (`fer_bt`/`fer_bf` of the bit); per jump with 4 arguments `('J pf)` (the target is not the return helper) or
		# `('JR pf)` (it is; `pf` bounds `sp`), any other jump `('j pf)` (a `rg_win` proof). Proofs refer to the
		# antecedents `(fer-h k n)`
		# States and worlds alternate between 2 names each (stA stB, wdA wdB): the next one is the name the current
		# goal does not use. The walk threads the rest of `ul` and the count `nx` of the `rx` dummies made so far
		(define (rg-other x a b) (if (mm1-equal? x a) b a))
		(define rg-tags
			'((cz 0) (ir_n1 1) (ir_n2 2) (ir_n3 3) (ir_n4 4) (ir_n5 5) (ir_n6 6) (ir_n8 8) (ir_n9 9)
				(ir_n10 10) (ir_n11 11) (ir_n12 12) (ir_n13 13) (ir_n14 14)))
		(define (rg-ne7 T)
			(let ((k (cadr (assq (car T) rg-tags))))
				(if (< k 7) (sem-numne k 7) (list 'mt 'ir_eqcom (sem-numne 7 k)))))
		(define (rg-giAuto F%)
			(tac-bind (walk:whnf F%)
				(lambda (f)
					(if (and (pair? f) (eq? (car f) 'ir_pair)) (tac-return (list 'rg_giNo '_ '_ (rg-ne7 (cadr f))))
						(mm1-error "rg-walk: no table index")))))
		(define (rg-step ty tab ul nx)
			(define (st s) (mm1-dummy (rg-other s 'stA 'stB) 'set))
			(define (wd w) (mm1-dummy (rg-other w 'wdA 'wdB) 'set))
			(define (go p ul nx) (tac-bind (mm1-refine p) (lambda (_) (tac-return (cons ul nx)))))
			(define (pop f) (if (null? ul) (mm1-error "rg-walk: user list exhausted") (f (car ul) (cdr ul))))
			(define (rx) (mm1-dummy (string->symbol (string-append "rx" (mm1-string (+ nx 1)))) 'set))
			(define (bad) (tac-bind (mm1-pp ty) (lambda (t) (mm1-error (string-append "rg-walk: unexpected goal " t)))))
			(define (kop F% s)
				(pop (lambda (u ul)
					(cond
						((eq? u 'a)
							(let ((x (rx))) (tac-bind (rg-giAuto F%) (lambda (gi) (go (list '!! 'rgw_kopA x (st s) '_ '_ gi '_) ul (+ nx 1))))))
						((eq? (car u) 'x)
							(tac-bind (rg-giAuto F%) (lambda (gi) (go (list '!! 'rgw_kopX (st s) '_ '_ (cadr u) gi '_) ul nx))))
						((eq? (car u) 'g)
							(go (list '!! 'rgw_kopA (rx) (st s) '_ '_ (list 'rg_giGet '_ '_ (cadr u)) '_) ul (+ nx 1)))
						((eq? (car u) 'gx)
							(go (list '!! 'rgw_kopX (st s) '_ '_ (cadr u) (list 'rg_giGet '_ '_ (caddr u)) '_) ul nx))
						(else (bad))))))
			(if (not (and (pair? ty) (eq? (car ty) 'wi))) (bad)
				(let ((g (caddr ty)))
					(case (car g)
						((ir_isSet) (if (walk:unknown? (cadr g) tab) (tac-return 'later)
							(tac-bind (walk:set-proof (cadr g) 0 tab) (lambda (p) (go p ul nx)))))
						((sv_lk) (if (walk:unknown? (cadr g) tab) (tac-return 'later)
							(tac-bind (walk:whnf (caddr g))
								(lambda (i) (go (if (equal? i '(cz)) '(fer_lk0d _ _) '(fer_lkSd _ _ _ _)) ul nx)))))
						((wi)
							(let ((l (cadr g)))
								(case (car l)
									((fer_c)
										(let ((s (list-ref l 4)))
										(tac-bind (walk:whnf (cadr l))
											(lambda (b)
												(case (car b)
													((ir_exit) (go '(rgw_exit _) ul nx))
													((ir_op) (go (list '!! 'rgw_op (st s) '_ '_ '_ '_) ul nx))
													((ir_eff) (go (list '!! 'rgw_eff (st s) '_ '_ '_ '_) ul nx))
													((ir_jmp) (go (list '!! 'rgw_jmp (st s) '_ '_ '_) ul nx))
													((ir_br)
														(pop (lambda (u ul)
															(cond
																((eq? u 'U) (go (list '!! 'rgw_br (st s) '_ '_ '_ '_ '_) ul nx))
																((eq? (car u) 'T) (go (list '!! 'rgw_brT (st s) '_ '_ '_ '_ (cadr u) '_) ul nx))
																((eq? (car u) 'F) (go (list '!! 'rgw_brF (st s) '_ '_ '_ '_ (cadr u) '_) ul nx))
																(else (bad))))))
													(else (bad)))))))
									((fer_a)
										(let ((w (list-ref l 4)) (s (list-ref l 5)))
											(tac-bind (walk:whnf (cadr l))
												(lambda (b)
													(if (not (eq? (car b) 'ir_pair)) (bad)
														(tac-bind (walk:whnf (cadr b))
															(lambda (x)
																(if (not (equal? x '(cz))) (go (list '!! 'rgw_arg (st s) '_ '_ '_ '_ '_ '_) ul nx)
																	(tac-bind (walk:whnf (caddr b))
																		(lambda (k)
																			(case (car k)
																				((ir_kOp) (kop (cadr k) s))
																				((ir_kEff)
																					(pop (lambda (u ul)
																						(cond
																							((eq? u 'e)
																								(go (list '!! 'rgw_set (wd w) (st s) '_ '_ (list 'rg_siNo '_ '_ (sem-numne 0 1)) '_) ul nx))
																							((eq? (car u) 's)
																								(go (list '!! 'rgw_set (wd w) (st s) '_ '_ (list 'rg_siSet '_ '_ '_ (cadr u)) '_) ul nx))
																							(else (bad))))))
																				((ir_kJmp)
																					(pop (lambda (u ul)
																						(case (car u)
																							((J) (go (list 'rgw_kjmp '_ '_ (list 'rg_win5 '_ '_ '_ '_ '_ (cadr u))) ul nx))
																							((JR) (go (list 'rgw_kjmp '_ '_ (list 'rg_win5R '_ '_ '_ '_ (cadr u))) ul nx))
																							((j) (go (list 'rgw_kjmp '_ '_ (cadr u)) ul nx))
																							(else (bad))))))
																				(else (bad)))))))))))))
									(else (bad)))))
						(else (bad))))))
		(define (rg-set-goals gs) (mm1-apply-variadic%m (mm1-efn mm1-set-goals) gs))
		(define (rg-loop tab ul nx n)
			(tac-bind (mm1-get-goals)
				(lambda (gs)
					(if (null? gs) (tac-return ul)
						(tac-bind (mm1-get! (car gs))
							(lambda (gv)
								(if (not (mm1-goal? gv)) (tac-bind (rg-set-goals (cdr gs)) (lambda (_) (rg-loop tab ul nx n)))
									(tac-bind (mm1-goal-type (car gs))
										(lambda (ty)
											(tac-bind (sv-deref ty)
												(lambda (ty)
													(tac-bind (rg-step ty tab ul nx)
														(lambda (r)
															(cond
																((pair? r) (rg-loop tab (car r) (cdr r) 0))
																((> n 100) (mm1-error "rg-walk: stuck"))
																(else
																	(tac-bind (rg-set-goals (append (cdr gs) (list (car gs))))
																		(lambda (_) (rg-loop tab ul nx (+ n 1)))))))))))))))))))
		# Set metavariables take the pool's dummies, others `auzK`
		(define (rg-finish vs k pool)
			(if (null? vs) (tac-return mm1-undef)
				(let* ((v (car vs)) (s (mm1-mvar-sort v))
						(name (if (mm1-equal? s 'set) (list-ref pool (modulo k 20))
							(mm1-dummy (string->symbol (string-append "auz" (mm1-string k))) s))))
					(tac-bind (mm1-set! v name) (lambda (_) (rg-finish (cdr vs) (+ k 1) pool))))))
		(define (rg-by n tab ul)
			(tac-bind (mm1-refine (fer-exps n '_))
				(lambda (_)
					(tac-bind (rg-loop tab ul 0 0)
						(lambda (rest)
							(if (pair? rest) (mm1-error "rg-walk: user list not used up")
								(tac-bind (mm1-get-mvars) (lambda (vs) (rg-finish vs 1 (fer-mkpool 20))))))))))))
