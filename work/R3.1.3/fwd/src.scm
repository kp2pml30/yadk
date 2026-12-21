# Copied from R3.4b/bktSrc.scm for the byte backend; this is the source
(define-library (R3.1.3 fwd src)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core word-norm) wn-add wn-atom wn-eq wn-zero)
		(prefix (only (R3.1.3 fwd walk) F) walk:)
		(prefix (only (R3.1.3 stagebe R3.2.3 bk table) bkLc-tab) table:)
		(prefix (only (R3.1.3 stagebe R3.2.3 x xiLib) xic-tab) xiLib:)
		(only (logic zf logic) foldl)
		(only (model amd64 mem sem) bkM-add bkM-lt bkM-nat)
		(only (R3.1.3 stagebe R3.2.3 bk bkLcong) bkLc-cong)
		(only (R3.1.3 stagebe R3.2.3 bk dcell) sApp sCat sEexs sElim sExps sH sIexs sUp)
		(only (R3.1.3 stagebe R3.2.3 bk exec) bkx-at bkx-code)
		(only (R3.1.3 stagebe R3.2.3 bk flow) sElimC sNumNe sOr)
		(only (R3.1.3 stagebe R3.2.3 x xiLib) xic-lemma)
		(only (R3.1.3 stagebe R3.2.3 x xsLib) xs-clt xs-cnat xs-dbody xs-sub)
		(only (R3.1.3 fwd a64fwdShift) n1f-dex)
		(only (R3.1.3 fwd walk) p4t-eq)
		(only (R3.1.3 bk flow) old-tag))
	(export F p4t-p p4t-and p4t-ls p4t-at p4t-base p4t-ex p4t-el p4t-elx p4t-pp p4t-g8 p4t-lv p4t-bin p4t-addE p4t-seg p4t-step p4t-subE p4t-immw p4t-stepI p4t-immp p4t-immVP p4t-subRE p4t-qn p4t-ol p4t-segEq p4t-stepE p4t-segBr p4t-stepB)
	(begin
		(define F (unit "R3.1.3/fwd/src"))
		# xiLib's own table, which the proofs below extend
		(define xic-tab xiLib:xic-tab)
		(import-unit F walk:F)
		(define p4t-p
			(mm1-fix-variadic
				(lambda (p4t-p %args)
					(let* ((x (list-ref %args 0)) (xs (list-tail %args 1)))
						(foldl xs x (lambda (acc d) (list 'Lsyl d acc)))))))
		(define p4t-and
			(mm1-fix-variadic
				(lambda (p4t-and %args)
					(let* ((x (list-ref %args 0)) (xs (list-tail %args 1)))
						(foldl xs x (lambda (acc d) (list 'iand acc d)))))))
		(define (p4t-ls n) (if (= n 0) '() (cons 'anl (p4t-ls (- n 1)))))
		(define p4t-at
			(mm1-fix-variadic
				(lambda (p4t-at %args)
					(let* ((n (list-ref %args 0)) (xs (list-tail %args 1)))
						(mm1-apply-variadic p4t-p (sCat (p4t-ls n) (cons 'anr xs)))))))
		(define p4t-base
			(mm1-fix-variadic
				(lambda (p4t-base %args)
					(let* ((n (list-ref %args 0)) (xs (list-tail %args 1)))
						(if (= n 0) (mm1-apply-variadic p4t-p xs)
							(mm1-apply-variadic p4t-p (sCat (p4t-ls n) xs)))))))
		(define (p4t-ex fact v body) (list 'Lmpd fact (list '!! 'eximd v (list 'exp body))))
		(define (p4t-el fact v body) (list 'Lmpd fact (sElim (list v) body)))
		(define (p4t-elx xs h) (list 'Lcom12 (sEexs xs (list 'Lcom12 h))))
		(define p4t-pp
			(mm1-fix-variadic
				(lambda (p4t-pp %args)
					(let* ((base (list-ref %args 0)) (xs (list-tail %args 1)))
						(mm1-apply-variadic p4t-p (sCat base xs))))))
		# Internal YAIR steps by the shape of the code, in constructor form; one step is a walk
		(theorem F p4t_rStep ((V P class) (s d set)) #"ir_step V P s d -> yReach (ir_int V P) s d"
			'(Lsyl (Lmpd (La1i reachRefl) reachCons) (bi2i ir_intStep)))
		(theorem F p4t_sEnter ((V P A class) (p b g w q s f k set) (bound y c m d set) (hA #"ir_isSet A"))
			#"ir_state p b g w q s -> zEmpty p -> b = ir_op f A k -> E. y E. c E. m E. d (((yT1 y /\ c = ir_pair A (ir_kOp f k)) /\ (m = ir_l1 w /\ ir_state y c g w m d)) /\ ir_step V P s d)"
			(mm1-proof
				(let*
					((H (lambda (i) (p4t-base 6 (mm1-nth i '(anr (Lsyl anr anl) (Lsyl anl anl))))))
						(ea (p4t-at 5)))
					(let ((t1 (p4t-at 4)))
						(let ((ceq (p4t-at 3)))
							(let ((zn (p4t-at 2)))
								(let ((op (p4t-at 1))) (let ((bop (list 'sylc 'bkS_deqR (H 0) (sApp 'bkS_dopEq '(La1i mEqId) ea '(La1i mEqId))))) (let ((step (list 'mpbird (sApp 'ir_stepOp (H 2) (H 1) bop) (sIexs '(y c m n) (p4t-and t1 zn op ceq 'anr))))) (let ((ceqA (list 'sylc 'ir_eqtr ceq (list 'sylc 'ir_pairEq ea '(La1i mEqId))))) (let ((Y (p4t-and (list 'iand (list 'iand t1 ceqA) (list 'iand (list 'sylc 'bkS_dl1 zn op) 'anr)) step))) (with-dummies (aux1) (sExps 3 (list 'bkS_duse 'hA (list 'exp (p4t-ex '(La1i bkS_dt1Ex) 'y (p4t-ex '(La1i (ir_pairIsSet ir_setIsSet (ir_pairIsSet ir_czIsSet (ir_pairIsSet ir_setIsSet ir_setIsSet)))) 'c (p4t-el '(La1i emptySet) 'n (p4t-ex '(La1i orderedPairExists) 'm (p4t-ex '(La1i ir_stateExists) 'd Y))))))))))))))))))))
		(theorem F p4t_sEnterE ((V P A class) (p b g w q s f k set) (bound y c m d set) (hA #"ir_isSet A"))
			#"ir_state p b g w q s -> zEmpty p -> b = ir_eff f A k -> E. y E. c E. m E. d (((yT1 y /\ c = ir_pair A (ir_kEff f k)) /\ (m = ir_l1 w /\ ir_state y c g w m d)) /\ ir_step V P s d)"
			(mm1-proof
				(let*
					((H (lambda (i) (p4t-base 6 (mm1-nth i '(anr (Lsyl anr anl) (Lsyl anl anl))))))
						(ea (p4t-at 5)))
					(let ((t1 (p4t-at 4)))
						(let ((ceq (p4t-at 3)))
							(let ((zn (p4t-at 2)))
								(let ((op (p4t-at 1))) (let ((beq (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq ea '(La1i mEqId)))))) (let ((bop (list 'sylc 'bkS_deqR (H 0) beq))) (let ((step (list 'mpbird (sApp 'ir_stepEff (H 2) (H 1) bop) (sIexs '(y c m n) (p4t-and t1 zn op ceq 'anr))))) (let ((ceqA (list 'sylc 'ir_eqtr ceq (list 'sylc 'ir_pairEq ea '(La1i mEqId))))) (let ((Y (p4t-and (list 'iand (list 'iand t1 ceqA) (list 'iand (list 'sylc 'bkS_dl1 zn op) 'anr)) step))) (with-dummies (aux1) (sExps 3 (list 'bkS_duse 'hA (list 'exp (p4t-ex '(La1i bkS_dt1Ex) 'y (p4t-ex '(La1i (ir_pairIsSet ir_setIsSet (ir_pairIsSet ir_n1IsSet (ir_pairIsSet ir_setIsSet ir_setIsSet)))) 'c (p4t-el '(La1i emptySet) 'n (p4t-ex '(La1i orderedPairExists) 'm (p4t-ex '(La1i ir_stateExists) 'd Y)))))))))))))))))))))
		(theorem F p4t_sArg
			((V P A K class) (p b g w q s i x set) (bound c m d set) (hA #"ir_isSet A") (hK #"ir_isSet K"))
			#"ir_state p b g w q s -> yT1 p -> b = ir_pair (ir_pair i A) K -> ir_look g i x -> E. c E. m E. d (((c = ir_pair A K /\ zOp x q m) /\ ir_state p c g w m d) /\ ir_step V P s d)"
			(mm1-proof
				(let*
					((H (lambda (i) (p4t-base 7 (mm1-nth i '(anr (Lsyl anr anl) (Lsyl anl anl))))))
						(ea (p4t-at 5)) (ek (p4t-at 4)))
					(let ((H4 (p4t-at 6)))
						(let ((ceq (p4t-at 3)))
							(let ((op (p4t-at 2)))
								(let ((st (p4t-at 1))) (let ((eqx 'anr)) (let ((look (list 'mpbird (sApp 'bkS_slkEq H4 '(La1i mEqId)) eqx))) (let ((op1 (list 'mpbird (list 'Lsyl 'opCongA eqx) op))) (let ((bop (list 'sylc 'bkS_deqR (H 0) (sApp 'bkS_dargEq '(La1i mEqId) ea ek)))) (let ((step (list 'mpbird (sApp 'ir_stepArg (H 2) (H 1) bop) (sIexs '(x1 c m) (p4t-and look ceq op1 st))))) (let ((ceqA (list 'sylc 'ir_eqtr ceq (list 'sylc 'ir_pairEq ea ek)))) (let ((Y (list 'iand (p4t-and ceqA op st) step))) (with-dummies (aux1 aux2) (sExps 4 (list 'bkS_duse 'hA (list 'exp (list 'bkS_duse 'hK (list 'exp (p4t-ex '(La1i (ir_pairIsSet ir_setIsSet ir_setIsSet)) 'c (p4t-ex '(La1i orderedPairExists) 'm (p4t-ex '(La1i ir_stateExists) 'd (p4t-el '(La1i ax_6) 'x1 Y))))))))))))))))))))))))
		# The result `x` and the new world `u` are bound: the existential premise comes last
		(theorem F p4t_sKOp ((V P class) (p b g w q s f k set) (bound x z h n d set))
			#"ir_state p b g w q s -> yT1 p -> b = ir_pair cz (ir_kOp f k) -> ir_opG V f q -> E. x (ir_opR V f q x /\ ir_gate V P f x) -> E. x E. z E. n E. h E. d (((ir_opR V f q x /\ ir_gate V P f x) /\ (((zEmpty z /\ zOp x g h) /\ zEmpty n) /\ ir_state z k h w n d)) /\ ir_step V P s d)"
			(mm1-proof
				(let* ((H (lambda (i) (p4t-base 6 (mm1-nth i '(anr (Lsyl anr anl) (Lsyl anl anl)))))))
					(let ((st 'anr))
						(let ((op (p4t-at 1)))
							(let ((zn (p4t-at 2)))
								(let ((zz (p4t-at 3))) (let ((A (p4t-at 4))) (let ((step (list 'mpbird (sApp 'ir_stepKOp (H 2) (H 1) (H 0)) (list 'iand (p4t-at 5) (sIexs '(x) (list 'iand A (sIexs '(z h n) (p4t-and zz op zn st)))))))) (let ((Y (list 'iand (list 'iand A (p4t-and zz op zn st)) step))) (refine (sExps 4 (list '!! 'eximd 'x (list 'exp (p4t-ex '(La1i emptySet) 'z (p4t-ex '(La1i emptySet) 'n (p4t-ex '(La1i orderedPairExists) 'h (p4t-ex '(La1i ir_stateExists) 'd Y))))))))))))))))))
		(theorem F p4t_sKEff ((V P class) (p b g w q s f k set) (bound u z n d set))
			#"ir_state p b g w q s -> yT1 p -> b = ir_pair cz (ir_kEff f k) -> ir_effG V P f q -> E. u ir_effR V f q u -> E. u E. z E. n E. d ((ir_effR V f q u /\ ((zEmpty z /\ zEmpty n) /\ ir_state z k g u n d)) /\ ir_step V P s d)"
			(mm1-proof
				(let* ((H (lambda (i) (p4t-base 5 (mm1-nth i '(anr (Lsyl anr anl) (Lsyl anl anl)))))))
					(let ((st 'anr))
						(let ((zn (p4t-at 1)))
							(let ((zz (p4t-at 2)))
								(let ((R (p4t-at 3))) (let ((step (list 'mpbird (sApp 'ir_stepKEff (H 2) (H 1) (H 0)) (list 'iand (p4t-at 4) (sIexs '(u) (list 'iand R (sIexs '(z n) (p4t-and zz zn st)))))))) (let ((Y (list 'iand (list 'iand R (p4t-and zz zn st)) step))) (refine (sExps 4 (list '!! 'eximd 'u (list 'exp (p4t-ex '(La1i emptySet) 'z (p4t-ex '(La1i emptySet) 'n (p4t-ex '(La1i ir_stateExists) 'd Y))))))))))))))))
		(theorem F p4t_allOut ((V P class) (s s2 s3 set) (bound o set))
			#"s3 =s s2 -> A. o (ir_out V P s o <-> ir_out V P s3 o) -> A. o (ir_out V P s o <-> ir_out V P s2 o)"
			'(alimd @ exp @ bitrd anr @ Lsyl p4t_outCongS anl))
		# An operation node with no arguments: the source successor, with its outcomes and its walk
		(theorem F p4t_rOp0
			((bound f m x g2 s2 o set) (V P F class) (G wff) (l k t g w s z n set) (hF #"ir_isSet F")
				(hs
					#"G -> f = F -> m = ir_l1 w -> ir_opG V f m /\ (ir_opR V f m x /\ ir_gate V P f x <-> x =s l)"))
			#"zEmpty z -> zEmpty n -> G -> t = ir_op F cz k -> ir_state z t g w n s -> E. g2 E. s2 (((zOp l g g2 /\ ir_state z k g2 w n s2) /\ A. o (ir_out V P s o <-> ir_out V P s2 o)) /\ yReach (ir_int V P) s s2)"
			(mm1-proof
				(let* ((G0 (lambda (pre . xs) (mm1-apply-variadic p4t-pp (sCat pre '(anl anl)) xs))))
					(letrec ((C1 (lambda (pre . xs) (mm1-apply-variadic p4t-pp pre xs))))
						(letrec
							((HS (lambda (pre) (sApp 'hs (G0 pre 'anl 'anl 'anr) (C1 pre 'anl 'anr) (C1 pre 'anr 'anl 'anr 'anl)))))
							(let
								((tf (list 'sylc 'bkS_deqR (p4t-p 'anl 'anl 'anr) (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq 'anr '(La1i mEqId))))))
								(let ((EX (list 'Lmpd '(La1i ax_6) (list '!! 'eximd 'x (list 'exp (list 'mpbird (list 'Lsyl 'anr (list 'Lsyl (HS '()) 'anl)) 'anr)))))) (let ((KOP (sApp 'p4t_sKOp (C1 '() 'anr 'anl 'anr 'anr) (C1 '() 'anr 'anl 'anl 'anl) (C1 '() 'anr 'anl 'anl 'anr) (list 'Lsyl 'anl (HS '())) EX))) (let ((p3 '(anl anl))) (let ((X2 (lambda xs (mm1-apply-variadic p4t-pp '(anl anr) xs)))) (let ((S (lambda xs (mm1-apply-spread X2 'anl 'anr xs)))) (let ((xl (list 'mpbid (list 'Lsyl 'anr (HS p3)) (X2 'anl 'anl)))) (let ((opl (list 'mpbid (list 'Lsyl 'opCongA xl) (S 'anl 'anl 'anr)))) (let ((zeq (list 'sylc 'bkS_demptyEq (S 'anl 'anl 'anl) (G0 p3 'anl 'anl 'anl 'anl)))) (let ((neq (list 'sylc 'bkS_demptyEq (S 'anl 'anr) (G0 p3 'anl 'anl 'anl 'anr)))) (let ((stZ (list 'mpbid (list 'Lsyl 'sem_stCq neq) (list 'mpbid (list 'Lsyl 'sem_stCp zeq) (S 'anr))))) (let ((g3g2 (list 'sylc 'opUnique (p4t-p 'anr 'anl 'anl) opl))) (let ((s3s2 (list 'sylc 'bkS_sstFun (list 'mpbid (list 'Lsyl 'sem_stCg g3g2) (p4t-p 'anr 'anl 'anr)) stZ))) (let ((reach (list 'sylc 'ir_reachTrans (list 'Lsyl 'p4t_rStep (C1 p3 'anr 'anr)) (list 'Lsyl 'p4t_rStep (X2 'anr))))) (let ((FIN (p4t-and (list 'iand opl stZ) (sApp 'p4t_allOut s3s2 '(Lsyl anr anr)) reach))) (let ((O (sApp '(bkS_snode0 hF hs) (G0 '(anl) 'anl 'anl 'anl 'anl) (G0 '(anl) 'anl 'anl 'anl 'anr) (G0 '(anl) 'anl 'anl 'anr) (G0 '(anl) 'anl 'anr) (G0 '(anl) 'anr)))) (refine (sExps 5 (list '!! 'bkS_duse 'f 'hF (list 'exp (list 'Lmpd (sApp '(p4t_sEnter ir_czIsSet) '(Lsyl anr anl) '(Lsyl anl (Lsyl anl (Lsyl anl (Lsyl anl anl)))) tf) (sElim '(y c m d) (list 'Lmpd KOP (p4t-elx '(x z1 n1) (list '!! 'eximd 'g2 (list '!! 'eximd 's2 (list 'exp (list 'Lmpd O (sElim '(g3 s3) FIN))))))))))))))))))))))))))))))))))
		(theorem F p4t_l3 ((w a b m0 m1 m2 set))
			#"m0 = ir_l1 w -> zOp a m0 m1 -> zOp b m1 m2 -> m2 = ir_l3 b a w"
			'(exp @ exp @ sylc ir_eqtr (Lsyl (bi1i ir_pairOp) anr) @ sylc ir_pairEq (La1i mEqId) @ sylc
				ir_eqtr (Lsyl (bi1i ir_pairOp) anlr) (sylc ir_pairEq (La1i mEqId) anll)))
		(define p4t-g8
			(mm1-fix-variadic
				(lambda (p4t-g8 %args)
					(let* ((D (list-ref %args 0)) (h (list-ref %args 1)) (xs (list-tail %args 2)))
						(mm1-apply-variadic p4t-p
							(sCat (p4t-ls D) (sCat (if (= h 1) (p4t-ls 7) (sCat (p4t-ls (- 8 h)) '(anr))) xs)))))))
		(define p4t-lv
			(mm1-fix-variadic
				(lambda (p4t-lv %args)
					(let* ((D (list-ref %args 0)) (j (list-ref %args 1)) (xs (list-tail %args 2)))
						(mm1-apply-variadic p4t-p (sCat (p4t-ls (- D j)) (cons 'anr xs)))))))
		# A binary operation node: the source successor with its outcomes and walk, and the walk to the state where the
		# operation applies to its collected arguments
		(theorem F p4t_rOp2
			((bound f m x c g2 s2 o p cr q sr set) (V P F class) (Ga Gb wff) (Q (wff c))
				(xi yi a b k t g w s z n set) (hF #"ir_isSet F") (hc #"Ga /\ Gb -> E. c Q")
				(hs
					#"(Ga /\ Gb) /\ Q -> f = F -> m = ir_l3 b a w -> ir_opG V f m /\ (ir_opR V f m x /\ ir_gate V P f x <-> x =s c)"))
			#"zEmpty z -> zEmpty n -> ir_look g xi a -> ir_look g yi b -> Ga -> Gb -> t = ir_op F (ir_l2 xi yi) k -> ir_state z t g w n s -> E. c E. g2 E. s2 (((Q /\ zOp c g g2) /\ (ir_state z k g2 w n s2 /\ A. o (ir_out V P s o <-> ir_out V P s2 o))) /\ (yReach (ir_int V P) s s2 /\ E. p E. cr E. q E. sr ((((yT1 p /\ cr = ir_pair cz (ir_kOp F k)) /\ q = ir_l3 b a w) /\ ir_state p cr g w q sr) /\ yReach (ir_int V P) s sr)))"
			(mm1-proof
				(let* ((KS '(ir_pairIsSet ir_czIsSet (ir_pairIsSet ir_setIsSet ir_setIsSet))))
					(letrec ((g (lambda (D h . xs) (mm1-apply-variadic p4t-g8 D h xs))))
						(letrec ((lv (lambda (D j . xs) (mm1-apply-variadic p4t-lv D j xs))))
							(let
								((tf (list 'sylc 'bkS_deqR (g 1 7) (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq (lv 1 1) '(La1i mEqId))))))
								(let ((ENTER (sApp '(p4t_sEnter (ir_pairIsSet ir_setIsSet (ir_pairIsSet ir_setIsSet ir_czIsSet))) (g 1 8) (g 1 1) tf))) (let ((ARG1 (sApp (list 'p4t_sArg '(ir_pairIsSet ir_setIsSet ir_czIsSet) KS) (lv 2 2 'anl 'anr 'anr) (lv 2 2 'anl 'anl 'anl) (lv 2 2 'anl 'anl 'anr) (g 2 3)))) (let ((ARG2 (sApp (list 'p4t_sArg 'ir_czIsSet KS) (lv 3 3 'anl 'anr) (lv 3 2 'anl 'anl 'anl) (lv 3 3 'anl 'anl 'anl) (g 3 4)))) (letrec ((meq (lambda (D) (sApp 'p4t_l3 (lv D 2 'anl 'anr 'anl) (lv D 3 'anl 'anl 'anr) (lv D 4 'anl 'anl 'anr))))) (letrec ((HS (lambda (D q) (sApp 'hs (list 'iand (list 'iand (g D 5) (g D 6)) q) (lv D 1) (meq D))))) (let ((EX (list 'Lmpd '(La1i ax_6) (list '!! 'eximd 'x (list 'exp (list 'mpbird (list 'Lsyl 'anr (list 'Lsyl (HS 5 (lv 5 5 'anl 'anl)) 'anl)) 'anr)))))) (let ((KOP (sApp 'p4t_sKOp (lv 5 4 'anl 'anr) (lv 5 2 'anl 'anl 'anl) (lv 5 4 'anl 'anl 'anl) (list 'Lsyl 'anl (HS 5 (lv 5 5 'anl 'anl))) EX))) (let ((O (mm1-apply-variadic sApp '(bkS_snode2 hF hc hs) (map (lambda (h) (g 4 h)) '(1 2 3 4 5 6 7 8))))) (letrec ((X5 (lambda xs (mm1-apply-spread lv 6 6 xs)))) (letrec ((S5 (lambda xs (mm1-apply-spread X5 'anl 'anr xs)))) (letrec ((Y (lambda xs (mm1-apply-spread lv 6 5 xs)))) (let ((xc (list 'mpbid (list 'Lsyl 'anr (HS 6 (Y 'anl 'anl))) (X5 'anl 'anl)))) (let ((opc (list 'mpbid (list 'Lsyl 'opCongA xc) (S5 'anl 'anl 'anr)))) (let ((g3g2 (list 'sylc 'opUnique (Y 'anl 'anr) opc))) (let ((zeq (list 'sylc 'bkS_demptyEq (S5 'anl 'anl 'anl) (g 6 1)))) (let ((neq (list 'sylc 'bkS_demptyEq (S5 'anl 'anr) (g 6 2)))) (let ((stZ (list 'mpbid (list 'Lsyl 'sem_stCq neq) (list 'mpbid (list 'Lsyl 'sem_stCp zeq) (S5 'anr))))) (let ((s3s2 (list 'sylc 'bkS_sstFun (list 'mpbid (list 'Lsyl 'sem_stCg g3g2) (Y 'anr 'anl)) stZ))) (letrec ((R (lambda (p) (list 'Lsyl 'p4t_rStep p)))) (let ((rd2 (list 'sylc 'ir_reachTrans (list 'sylc 'ir_reachTrans (R (lv 6 2 'anr)) (R (lv 6 3 'anr))) (R (lv 6 4 'anr))))) (let ((rs2 (list 'sylc 'ir_reachTrans rd2 (R (X5 'anr))))) (let ((creq (list 'sylc 'ir_eqtr (lv 4 4 'anl 'anl 'anl) (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq (lv 4 1) '(La1i mEqId))))))) (let ((rd4 (list 'sylc 'ir_reachTrans (list 'sylc 'ir_reachTrans (R (lv 4 2 'anr)) (R (lv 4 3 'anr))) (R (lv 4 4 'anr))))) (let ((READY (list 'Lmpd ENTER (list '!! 'eximd 'p (sElim '(ce me de) (list 'Lmpd ARG1 (sElim '(ca ma da) (list 'Lmpd ARG2 (list '!! 'eximd 'cr (list '!! 'eximd 'q (list '!! 'eximd 'sr (list 'exp (list 'iand (p4t-and (list 'iand (lv 4 2 'anl 'anl 'anl) creq) (meq 4) (lv 4 4 'anl 'anr)) rd4))))))))))))) (let ((FIN (list 'iand (list 'iand (list 'iand (Y 'anl 'anl) opc) (list 'iand stZ (sApp 'p4t_allOut s3s2 (Y 'anr 'anr)))) (list 'iand rs2 (list 'Lsyl READY (mm1-apply-variadic p4t-p (p4t-ls 5))))))) (refine (sExps 8 (list '!! 'bkS_duse 'f 'hF (list 'exp (list 'Lmpd ENTER (sElim '(y0 ce me de) (list 'Lmpd ARG1 (sElim '(ca ma da) (list 'Lmpd ARG2 (sElim '(cb m sb) (list 'Lmpd O (list '!! 'eximd 'c (sElim '(g3 s3) (list 'Lmpd KOP (p4t-elx '(x z1 n1) (list '!! 'eximd 'g2 (list '!! 'eximd 's2 (list 'exp FIN)))))))))))))))))))))))))))))))))))))))))))))))))
		# A store of a word into the image: `a64f_store64` in implication form, through the weak deduction theorem
		(theorem F p4t_cSeq1 ((B Xc Yc class)) #"Xc = Yc -> (bytes_seq B Xc <-> bytes_seq B Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (bkLc-cong table:bkLc-tab 'bytes_seq 1))))
		(theorem F p4t_cWr3 ((M A X Xc Yc class)) #"Xc = Yc -> (a64_wr M A X Xc <-> a64_wr M A X Yc)"
			'(aneqd
				(aneqd (aneqd (Lsyl bkK_k_x_seq_0 Lid) (Lsyl Teqeq1 (Lsyl bkK_k_x_len_0 Lid)))
					(bkM_rdD Lid (La1i mEqId) (La1i mEqId)))
				(!! aleqd i @ imeq2d @ imeq2d @ Lsyl Teqeq1 @ Lsyl bkK_k_x_at_0 Lid)))
		(theorem F p4t_cSW0 ((A W K Xc Yc class)) #"Xc = Yc -> seq_write Xc A W K = seq_write Yc A W K"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (bkLc-cong table:bkLc-tab 'seq_write 0))))
		(theorem F p4t_cSW1 ((S W K Xc Yc class)) #"Xc = Yc -> seq_write S Xc W K = seq_write S Yc W K"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (bkLc-cong table:bkLc-tab 'seq_write 1))))
		(theorem F p4t_cSW2 ((S A K Xc Yc class)) #"Xc = Yc -> seq_write S A Xc K = seq_write S A Yc K"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (bkLc-cong table:bkLc-tab 'seq_write 2))))
		(theorem F p4t_cLe ((Xc Yc class)) #"Xc = Yc -> wr_le64 Xc = wr_le64 Yc"
			(mm1-proof (bkLc-cong table:bkLc-tab 'wr_le64 0)))
		(theorem F p4t_store64 ((M N A V T class))
			#"bytes_seq M N -> x_word V -> pNat A -> pNat T -> pAdd (pAdd A u8) T = N -> a64_wr M (x_addr A) V (seq_write M A (wr_le64 V) u8)"
			(mm1-proof
				(let*
					((H
							(lambda (i)
								(mm1-nth i '(_ (Lsyl anl (Lsyl anl (Lsyl anl anl))) (Lsyl anr (Lsyl anl (Lsyl anl anl))) (Lsyl anr (Lsyl anl anl)) (Lsyl anr anl) anr))))
						(XW0 (list 'iani 'pZeroNat (bkM-lt 0 18446744073709551616))))
					(letrec
						((ded
								(lambda (congT fact fact0) (mm1-lazy (tac-bind (tac-bind (mm1-call congT 'wr_iteT) (lambda (%v5) (tac-return (list 'mpbird %v5 fact)))) (lambda (%v7) (tac-bind (tac-bind (mm1-call congT 'wr_iteF) (lambda (%v6) (tac-return (list 'mpbird %v6 (list 'La1i fact0))))) (lambda (%v8) (tac-return (list 'cases %v7 %v8))))))))))
						(tac-bind
							(ded
								(lambda (e) (list 'bitrd (list 'Lsyl 'bkM_seqCongM e) (list 'Lsyl 'p4t_cSeq1 e)))
								(H 1)
								(list 'ax_mp (bkM-lt 0 18446744073709551616) '(ax_mp pZeroNat wr_le64Seq)))
							(lambda (h1)
								(tac-bind (ded (lambda (e) (list 'Lsyl 'bkK_wordC e)) (H 2) XW0) (lambda (h2) (tac-bind (ded (lambda (e) (list 'Lsyl 'bNatCong e)) (H 3) 'pZeroNat) (lambda (h3) (tac-bind (ded (lambda (e) (list 'Lsyl 'bNatCong e)) (H 4) 'pZeroNat) (lambda (h4) (tac-bind (ded (lambda (e) (list 'Teqeqd (list 'sylc 'pAddEq (list 'sylc 'pAddEq e '(La1i mEqId)) e) e)) (H 5) (list 'Teqtr (list 'pAddEq (bkM-add 0 8) 'mEqId) '(ax_mp tu8 pAdd0))) (lambda (h5) (let ((core (list 'a64f_store64 h1 h2 h3 h4 h5))) (let ((m2 (list 'mEqTrd '(Lsyl p4t_cSW0 wr_iteT) (list 'mEqTrd '(Lsyl p4t_cSW1 wr_iteT) '(Lsyl p4t_cSW2 (Lsyl p4t_cLe wr_iteT)))))) (refine (sExps 5 (list 'mpbid (list 'bitrd '(bkM_wrD wr_iteT (Lsyl Taddeq2 wr_iteT) wr_iteT) (list 'Lsyl 'p4t_cWr3 m2)) (list 'La1i core))))))))))))))))))))
		# p4t-addE, p4t-subE, p4t-subRE: tactics, run where used
		# The image's heap data starts at heap 0 and ends the file
		(theorem F p4t_hEnd ((L D class)) #"p4c_ok L D -> pAdd (p4_hstart (p4c_total L) D mz) (p4_blobLen D) = p4_fileEnd (p4c_total L) D"
			(let ((h (wn-atom 'header '(La1i p4_hdrNat)))
					(o (wn-atom 'old '(Lsyl bytes_nat (Lsyl p4_oldSeq (Lsyl anl p4cI_layout)))))
					(p (wn-zero 'prefix '(La1i bkS_sumZero))) (b (wn-atom 'blob '(La1i bkS_sumNat))))
				(wn-eq (wn-add (wn-add h (wn-add o p)) b)
					(wn-add h (wn-add o b)) bkM-nat)))
		# Storing a word into data cell `C` of a memory holding the image: the cell ends before heap 0, within the image
		(theorem F p4t_storeW ((L D class) (m set) (C V class))
			#"p4c_ok L D -> p4c_mem L D m -> pNat C -> paLT C (bk_ncells (p4_old D)) -> x_word V -> a64_wr m (p4c_ca L C) V (seq_write m (p4cM_off L C) (wr_le64 V) u8)"
			(let* ((h (lambda (i) `(Lsyl ,(sH 5 i) (Lsyl anl anl)))) (mem (h 2)) (seq `(Lsyl anll ,mem))
					(len `(Lsyl p4_imageLen (Lsyl p4cI_layout ,(sH 5 1))))
					(nX `(Lsyl seq_nat (Lsyl (bi1i seq_bytes) (Lsyl anll ,(sH 5 2)))))
					(nI `(mpbird (Lsyl bNatCong ,len) (Lsyl (Lsyl p4_fileNat (Lsyl anl p4cI_layout)) ,(sH 5 1))))
					(le `(Lmpd (sylc word_compare ,nX ,nI) (eord (exp anr) (exp (sylc absurd (anwl (Lsyl anlr ,(sH 5 2))) anr)))))
					(no `(Lsyl p4cM_offNat ,(h 3))) (n8 `(sylc pAddNat ,no (La1i tu8)))
					(n1 '(Lsyl indNatCv (Lsyl anl (Lsyl anr anl)))) (n2 '(Lsyl indNatCv anrl)) (nB '(La1i bkS_sumNat))
					(n1B `(sylc pAddNat ,n1 ,nB))
					(img `(mEqTrd (opsSym (Daddass ,n8 ,n1 ,nB))
						(mEqTrd (Lsyl Taddeq1 (Lsyl anr (Lsyl anr anl))) (mEqTrd (Lsyl p4t_hEnd ,(h 1)) (opsSym (Lsyl ,len (Lsyl anl anl)))))))
					(eq `(mEqTrd (opsSym (Daddass ,n8 ,n1B ,n2)) (mEqTrd (Lsyl Taddeq1 ,img) anrr)))
					(st (sApp 'p4t_store64 seq (h 5) no `(sylc pAddNat ,n1B ,n2) eq)))
				(with-dummies (aux1 aux2 aux3 aux4)
					(sExps 5
						`(opsUse (sylc (! p4cM_offFit L D C mz) ,(sH 5 3) ,(sH 5 4))
							(opsUse (Lsyl ,le anl) (mpbid (bkM_wrD (La1i mEqId) (opsSym (Lsyl p4cM_caOff ,(h 3))) (La1i mEqId)) ,st)))))))
		# Advancing past an operation with an explicit next environment `g2` (R3.2.3's `p4cS_fadvV` hides it)
		(theorem F p4t_advX ((L D class) (c0 J M T g w s m f a k m2 g2 set) (bound x y0 s2 set))
			#"p4c_ok L D -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> p4c_here L D c0 J M T g w s m -> bk_node L J M T = ir_op f a k -> paLT (bk_en L J M T) bk_fs -> bkS_fstepX L (bk_node L J M T) g w s k x -> zOp x g g2 -> E. y0 (p4c_resTy (bk_node L J M T) y0 /\ (p4c_val L D y0 x /\ a64_wr m (p4c_ca L (bk_en L J M T)) (p4c_enc L D y0 x) m2)) -> E. s2 p4c_here L D c0 J (bk_fwM M T) (bk_fwT T) g2 w s2 m2"
			(mm1-proof
				(let* ((h (lambda (k) (list 'Lsyl (sH 8 k) 'anl))) (Y 'anr))
					(refine
						(sExps 8
							(sElim '(y0)
								(sApp 'p4cS_fadvW (h 1) (h 2) (h 3) (h 4) (h 5) (list 'Lsyl 'anl Y) (list 'Lsyl 'anl (list 'Lsyl 'anr Y)) (list 'Lsyl 'anr (list 'Lsyl 'anr Y)) (h 8) (sApp 'bkS_fstepXY (h 7) (h 8)) (h 6))))))))
		# A word type with head tag `t` is not a heap type
		(define (p4t-noMem t s)
			`(!! iald w9
				(exp
					(sylc absurd (Lsyl (bkS_fhd ,(if (= t 0) 'ir_czIsSet (if (= t 1) 'ir_catS1 'ir_catS3)) ir_catS2 ,s ir_setIsSet ,(sNumNe t 2)) (Lsyl anr anl))
						anr))))
		(define (p4t-bin op)
			(let* ((S13 (lambda (k) (list 'Lsyl (sH 14 k) 'anl))))
				(let*
					((n5
							(list 'mEqTrd (S13 5)
								'(sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (opsSym anr) (La1i mEqId)))))))
					(let*
						((g13 (lambda (k) (list 'Lsyl (S13 k) (list 'Lsyl (sH 5 1) 'anl))))
							(hb (lambda (k) (list 'Lsyl (S13 k) 'anl)))
							(wS (if (>= op 2) 'ir_czIsSet 'ir_catS2)))
						(let*
							((teq (list 'mEqTrd (sH 5 4) (list 'mEqTrd (list 'Lsyl (S13 5) (sH 5 1)) (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq (list 'Lsyl (S13 11) (sH 5 1)) '(La1i mEqId))))))
								(ceq (list 'sylc (if (= op 0) '(ax_mp word_mod64Nat bkS_saddFun) (if (= op 1) 'bkS_ssubFun 'bkS_feqFun)) '(Lsyl anll anr) (g13 12)))
								(fhd3 (list 'bkS_fhd 'ir_czIsSet 'ir_catS3 wS 'ir_catPS (sNumNe 0 3)))
								(wc (if (= op 0) (list 'Lsyl 'anr (list 'Lsyl 'anl (hb 12))) (if (= op 1) (list 'Lsyl 'anr (list 'Lsyl 'anl (list 'Lsyl 'anl (hb 12)))) (list 'Lmpd (hb 12) '(eord (exp (Lsyl bkS_sc1Below (Lsyl anr anr))) (exp (Lsyl bkS_sczBelow (Lsyl anr anr)))))))))
							(let*
								((step (list '!! 'iald 'z (list '!! 'iald 'n (list '!! 'iald 't (sExps 5 (list 'Lmpd (sApp (if (= op 0) 'bkS_srcAdd (if (= op 1) 'bkS_srcSub (if (= op 2) 'bkS_srcEq 'bkU_srcLt))) (sH 5 2) (sH 5 3) (list 'Lsyl (S13 7) (sH 5 1)) (list 'Lsyl (S13 8) (sH 5 1)) (list 'Lsyl (S13 9) (sH 5 1)) (list 'Lsyl (S13 10) (sH 5 1)) teq (sH 5 5)) (list 'Lcom12 (list '!! 'eex 'c9 (list 'Lcom12 (list '!! 'eximd 'g9 (list '!! 'eximd 's9 (list 'exp (list 'iand (list 'iand (list 'mpbid (list 'Lsyl 'opCongA (list 'Lsyl '(bi1i mSetEq) ceq)) '(Lsyl anlr anr)) '(Lsyl anrl anr)) '(Lsyl anrr anr)))))))))))))) (yb (list 'iand (sApp 'p4cS_fresI (list 'Lsyl n5 'anl) (if (>= op 2) (sOr 7 3 (list 'iand (list (if (= op 2) 'orld 'orrd) (list 'Lsyl (S13 11) 'anl)) 'anr)) (sOr 7 4 (list 'iand (list (if (= op 0) 'orld 'orrd) (list 'Lsyl (S13 11) 'anl)) 'anr)))) (list 'iand (list 'iand (list 'iand (list '!! 'put 'y8 (list 'exp (list '!! 'put 'x8 (list 'exp (list 'iand '(iand (Lsyl (bi2i mSetEq) anrl) (Lsyl (bi2i mSetEq) anl)) (list 'mpbird (list 'Lsyl (if (>= op 2) 'bkS_valW1 'bkS_valW64) '(mEqTrd (Lsyl (bi2i mSetEq) anrl) (Lsyl anr (Lsyl anr anr)))) (list 'mpbid '(Lsyl bkS_sbelowCong (Lsyl eqcom anl)) (list 'Lsyl wc '(Lsyl anr anr))))))))) (list '!! 'iald 'w9 (list '!! 'iald 'e9 (list 'exp (list 'sylc 'absurd (list 'Lsyl fhd3 '(Lsyl anr anl)) 'anr))))) (p4t-noMem 0 wS)) (list 'mpbird (list 'Lsyl 'bkS_fwrCongX (list 'mEqTrd '(Lsyl p4cS_fencCong anr) (list 'La1i (list 'p4cS_encWord wS)))) (hb 13))))))
								(sExps 14 (list 'Lmpd '(La1i ir_catL2S) (sElim '(a9) (sApp 'p4t_advX (S13 1) (S13 2) (S13 3) (S13 4) n5 (S13 6) step (S13 14) (list 'Lmpd (list 'La1i (list 'ir_pairIsSet 'ir_czIsSet wS)) (list '!! 'eximd 'y0 (list 'exp yb)))))))))))))
		(theorem F p4t_binA ((L D class) (c0 J M T g w s m f x y k va vb m2 g2 set) (bound c s2 set))
			#"p4c_ok L D -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> p4c_here L D c0 J M T g w s m -> bk_node L J M T = ir_op f (ir_l2 x y) k -> paLT (bk_en L J M T) bk_fs -> ir_look g x va -> ir_look g y vb -> word_below word_mod64 va -> word_below word_mod64 vb -> f = ir_fAdd64 -> word_addAt word_mod64 va vb c -> a64_wr m (p4c_ca L (bk_en L J M T)) c m2 -> zOp c g g2 -> E. s2 p4c_here L D c0 J (bk_fwM M T) (bk_fwT T) g2 w s2 m2"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (p4t-bin 0)))
		(theorem F p4t_binS ((L D class) (c0 J M T g w s m f x y k va vb m2 g2 set) (bound c s2 set))
			#"p4c_ok L D -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> p4c_here L D c0 J M T g w s m -> bk_node L J M T = ir_op f (ir_l2 x y) k -> paLT (bk_en L J M T) bk_fs -> ir_look g x va -> ir_look g y vb -> word_below word_mod64 va -> word_below word_mod64 vb -> f = ir_fSub64 -> word_subAt word_mod64 va vb c -> a64_wr m (p4c_ca L (bk_en L J M T)) c m2 -> zOp c g g2 -> E. s2 p4c_here L D c0 J (bk_fwM M T) (bk_fwT T) g2 w s2 m2"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (p4t-bin 1)))
		(theorem F p4t_binE ((L D class) (c0 J M T g w s m f x y k va vb m2 g2 set) (bound c s2 set))
			#"p4c_ok L D -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> p4c_here L D c0 J M T g w s m -> bk_node L J M T = ir_op f (ir_l2 x y) k -> paLT (bk_en L J M T) bk_fs -> ir_look g x va -> ir_look g y vb -> word_below word_mod64 va -> word_below word_mod64 vb -> f = ir_fEq64 -> (va = vb /\ c = c1 \/ ~ va = vb /\ c = cz) -> a64_wr m (p4c_ca L (bk_en L J M T)) c m2 -> zOp c g g2 -> E. s2 p4c_here L D c0 J (bk_fwM M T) (bk_fwT T) g2 w s2 m2"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (p4t-bin 2)))
		(theorem F p4t_binLt ((L D class) (c0 J M T g w s m f x y k va vb m2 g2 set) (bound c s2 set))
			#"p4c_ok L D -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> p4c_here L D c0 J M T g w s m -> bk_node L J M T = ir_op f (ir_l2 x y) k -> paLT (bk_en L J M T) bk_fs -> ir_look g x va -> ir_look g y vb -> word_below word_mod64 va -> word_below word_mod64 vb -> f = ir_fLtU64 -> (paLT va vb /\ c = c1 \/ ~ paLT va vb /\ c = cz) -> a64_wr m (p4c_ca L (bk_en L J M T)) c m2 -> zOp c g g2 -> E. s2 p4c_here L D c0 J (bk_fwM M T) (bk_fwT T) g2 w s2 m2"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (p4t-bin 3)))
		# `ADD RAX, RCX` (`n1f_add` at the registers of the `add` template) in implication form
		(theorem F p4t_addArith ((R class))
			#"a64_arith R (n1f_bank R x_rax (a64_wrap (pAdd (x_reg R x_rax) (x_reg R x_rcx)))) (a64_gpr (bk_hi x_rax) (bk_lo x_rax)) (a64_wrap (pAdd (x_reg R (a64_gpr (bk_hi x_rax) (bk_lo x_rax))) (x_reg R (a64_gpr (bk_hi x_rcx) (bk_lo x_rcx)))))"
			(mm1-proof
				(let*
					((g (list 'bkMe_hiLo (bkM-nat 1) (bkM-lt 1 16)))
						(h (list 'bkMe_hiLo (bkM-nat 0) (bkM-lt 0 16))))
					(let ((GG (list 'La1i (list 'ax_mp g 'anr))))
						(let ((HH (list 'La1i (list 'ax_mp h 'anr))))
							(with-dummies (aux1)
								(list 'mpbir (list 'ax_mp 'tru (list 'bkM_arithD 'sem_ceqidd 'sem_ceqidd HH (list 'Lsyl 'bkM_wrapCong (list 'Taddeqd (list 'Lsyl 'x_atCong HH) (list 'Lsyl 'x_atCong GG))))) (list 'n1f_arith (bkM-nat 0) (bkM-lt 0 16) 'pTheNat))))))))
		(define p4t-addE
				(tac-bind (xs-dbody 'a64_add)
					(lambda (e0)
						(tac-return
							(let* ((e1 (xs-sub (mm1-nth 2 e0) (mm1-nth 1 e0) '(bk_hi x_rcx))))
								(xs-sub (mm1-nth 2 e1) (mm1-nth 1 e1) '(bk_lo x_rcx)))))))
		(theorem F p4t_addCD ((M P R class) (bound d set))
			#"bk_slot M P (bk_eAdd x_rcx x_rax) -> E. d (((a64_bit (bk_hi x_rcx) /\ a64_low (bk_lo x_rcx)) /\ (a64_bit (bk_hi x_rax) /\ a64_low d)) /\ ((a64_at M P mz (a64_rex (bk_hi x_rcx) (bk_hi x_rax)) /\ a64_at M P u1 u1) /\ (a64_at M P u2 (a64_modrm (bk_lo x_rcx) d) /\ (pAdd P (Tb1 u1) = pAdd P (Tb1 u1) /\ a64_arith R (n1f_bank R x_rax (a64_wrap (pAdd (x_reg R x_rax) (x_reg R x_rcx)))) (a64_gpr (bk_hi x_rax) d) (a64_wrap (pAdd (x_reg R (a64_gpr (bk_hi x_rax) d)) (x_reg R (a64_gpr (bk_hi x_rcx) (bk_lo x_rcx)))))))))"
			(mm1-proof
				(let*
					((g (list 'bkMe_hiLo (bkM-nat 1) (bkM-lt 1 16)))
						(h (list 'bkMe_hiLo (bkM-nat 0) (bkM-lt 0 16))))
					(letrec ((oct (lambda (k r) (bkx-at 'Lid k (list 'La1i r)))))
						(let
							((body (list 'iand (list 'iand (list 'La1i (list 'ax_mp g 'anl)) (list 'La1i (list 'ax_mp h 'anl))) (list 'iand (list 'iand (oct 0 '(bkMe_e3At0 (bkMe_rexNat bkMe_hiNat bkMe_hiNat))) (oct 1 (list 'bkMe_e3At1 (bkM-nat 1)))) (list 'iand (oct 2 '(bkMe_e3At2 (bkMe_modrmNat bkMe_loNat bkMe_loNat))) (list 'iand '(La1i mEqId) '(La1i p4t_addArith)))))))
							(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30 aux31 aux32 aux33 aux34)
								(tac-bind (tac-bind (tac-bind p4t-addE (lambda (%v33) (tac-return (mm1-nth 2 %v33)))) (lambda (%v35) (tac-bind (tac-bind p4t-addE (lambda (%v34) (tac-return (mm1-nth 1 %v34)))) (lambda (%v36) (tac-return (xs-sub %v35 %v36 '(bk_hi x_rax))))))) (lambda (%v37) (n1f-dex xic-tab %v37 '((bk_lo x_rax)) '((La1i (xi_natSet bkMe_loNat))) body)))))))))
		(theorem F p4t_addCD2 ((M P R class) (bound c d set))
			#"bk_slot M P (bk_eAdd x_rcx x_rax) -> E. c E. d (((a64_bit (bk_hi x_rcx) /\ a64_low (bk_lo x_rcx)) /\ (a64_bit c /\ a64_low d)) /\ ((a64_at M P mz (a64_rex (bk_hi x_rcx) c) /\ a64_at M P u1 u1) /\ (a64_at M P u2 (a64_modrm (bk_lo x_rcx) d) /\ (pAdd P (Tb1 u1) = pAdd P (Tb1 u1) /\ a64_arith R (n1f_bank R x_rax (a64_wrap (pAdd (x_reg R x_rax) (x_reg R x_rcx)))) (a64_gpr c d) (a64_wrap (pAdd (x_reg R (a64_gpr c d)) (x_reg R (a64_gpr (bk_hi x_rcx) (bk_lo x_rcx)))))))))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30 aux31 aux32 aux33 aux34 aux35 aux36 aux37 aux38 aux39)
					(tac-bind p4t-addE
						(lambda (%v39)
							(n1f-dex xic-tab %v39 '((bk_hi x_rax)) '((La1i (xi_natSet bkMe_hiNat))) 'p4t_addCD))))))
		(theorem F p4t_addD ((M P R class))
			#"bk_slot M P (bk_eAdd x_rcx x_rax) -> a64_ins M P R (pAdd P (Tb1 u1)) (n1f_bank R x_rax (a64_wrap (pAdd (x_reg R x_rax) (x_reg R x_rcx)))) M"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30 aux31 aux32 aux33 aux34 aux35 aux36 aux37 aux38 aux39 aux40 aux41 aux42 aux43 aux44 aux45 aux46 aux47 aux48 aux49 aux50)
					(tac-bind
						(tac-bind
							(tac-bind
								(tac-bind (tac-bind (tac-bind (xs-dbody 'a64_add) (lambda (%v41) (n1f-dex xic-tab %v41 '((bk_hi x_rcx) (bk_lo x_rcx)) '((La1i (xi_natSet bkMe_hiNat)) (La1i (xi_natSet bkMe_loNat))) 'p4t_addCD2))) (lambda (%v42) (tac-return (list 'orld %v42)))) (lambda (%v43) (tac-return (list 'orld %v43))))
								(lambda (%v44) (tac-return (list 'orrd %v44))))
							(lambda (%v45) (tac-return (list 'iand '(La1i mEqId) %v45))))
						(lambda (%v46) (tac-return (list 'orld %v46)))))))
		(theorem F p4t_sizeAS ((L J M T class) (f x y k set))
			#"bk_node L J M T = ir_op f (ir_l2 x y) k -> (f = ir_fAdd64 \/ f = ir_fSub64) -> p4c_size L J M T = u4"
			(list 'exp
				(list 'Lmpd '(La1i ir_catL2S)
					(sElim '(a9)
						(sApp 'p4c_sizeAS
							'(mEqTrd (Lsyl anl anl) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (opsSym anr) (La1i mEqId)))))
							'(Lsyl anr anl))))))
		(define (p4t-seg op)
			(mm1-lazy
				(let* ((n (if (= op 0) 12 14)))
					(let ((H0 (lambda (i) (sH n i))))
						(let ((H (lambda (i) (list 'Lsyl (sH n i) 'anl))))
							(let ((src (list 'Lsyl 'anl (H 1))))
								(letrec ((fAS (lambda (h) (mm1-lazy (tac-bind (mm1-call h 6) (lambda (%v178) (tac-return (list (if (= op 0) 'orld 'orrd) %v178)))))))) (letrec ((fASE (lambda (h) (mm1-lazy (tac-bind (fAS h) (lambda (%v180) (tac-return (list 'orld %v180)))))))) (tac-bind (tac-bind (fAS H) (lambda (%v181) (tac-return (sApp 'p4t_sizeAS (H 5) %v181)))) (lambda (SIZE) (letrec ((sizeLt (lambda (q) (mm1-lazy (tac-bind (tac-bind (xs-clt q 4) (lambda (%v184) (tac-return (list 'La1i %v184)))) (lambda (%v185) (tac-return (list 'mpbird (list 'Lsyl 'ordLtCongR SIZE) %v185)))))))) (letrec ((natQ (lambda (q) (mm1-lazy (tac-bind (xs-cnat q) (lambda (%v187) (tac-return (list 'La1i %v187)))))))) (letrec ((ins (lambda (q d) (sApp 'p4cP3_insB (H 5) d)))) (let ((q1 '(ms mz))) (let ((q2 '(ms (ms mz)))) (let ((q3 '(ms (ms (ms mz))))) (letrec ((QE (lambda (q m) (mm1-lazy (tac-bind (tac-bind (p4t-eq q m) (lambda (%v190) (tac-return (list 'La1i %v190)))) (lambda (%v191) (tac-return (list 'iand %v191 '(La1i mEqId))))))))) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (fASE H) (lambda (%v192) (tac-return (list 'iand %v192 (list 'orld '(iand (La1i mEqId) (La1i mEqId))))))) (lambda (%v193) (tac-return (list 'orld %v193)))) (lambda (%v194) (tac-return (list 'orld %v194)))) (lambda (%v195) (tac-return (list 'orld %v195)))) (lambda (%v196) (tac-return (list 'orld %v196)))) (lambda (%v197) (tac-return (ins 'mz %v197)))) (lambda (INS0) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (fASE H) (lambda (%v199) (tac-bind (tac-bind (QE q1 'u1) (lambda (%v198) (tac-return (list 'orrd %v198)))) (lambda (%v200) (tac-return (list 'iand %v199 %v200)))))) (lambda (%v201) (tac-return (list 'orld %v201)))) (lambda (%v202) (tac-return (list 'orld %v202)))) (lambda (%v203) (tac-return (list 'orld %v203)))) (lambda (%v204) (tac-return (list 'orld %v204)))) (lambda (%v205) (tac-return (ins q1 %v205)))) (lambda (INS1) (tac-bind (tac-bind (if (= op 0) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (QE q2 'u2) (lambda (%v206) (tac-return (list 'iand (H 6) %v206)))) (lambda (%v207) (tac-return (list 'orrd %v207)))) (lambda (%v208) (tac-return (list 'orld %v208)))) (lambda (%v209) (tac-return (list 'orld %v209)))) (lambda (%v210) (tac-return (list 'orld %v210)))) (tac-bind (tac-bind (tac-bind (tac-bind (QE q2 'u2) (lambda (%v211) (tac-return (list 'iand (H 6) %v211)))) (lambda (%v212) (tac-return (list 'orrd %v212)))) (lambda (%v213) (tac-return (list 'orld %v213)))) (lambda (%v214) (tac-return (list 'orld %v214))))) (lambda (%v215) (tac-return (ins q2 %v215)))) (lambda (INS2) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (fAS H) (lambda (%v216) (tac-bind (QE q3 '(Tb1 u1)) (lambda (%v217) (tac-return (list 'iand %v216 %v217)))))) (lambda (%v218) (tac-return (list 'orrd %v218)))) (lambda (%v219) (tac-return (list 'orld %v219)))) (lambda (%v220) (tac-return (ins q3 %v220)))) (lambda (INS3) (letrec ((slot (lambda (q I) (mm1-lazy (tac-bind (natQ q) (lambda (%v223) (tac-bind (sizeLt q) (lambda (%v224) (tac-return (sApp 'p4t_slotQ (H 1) (H 7) (H 2) (H 3) (H 4) %v223 %v224 I)))))))))) (letrec ((nK (lambda (q) (mm1-lazy (tac-bind (natQ q) (lambda (%v227) (tac-bind (sizeLt q) (lambda (%v228) (tac-return (sApp 'p4t_idxNatQ src (H 2) (H 3) (H 4) %v227 %v228)))))))))) (letrec ((nP (lambda (q) (mm1-lazy (tac-bind (nK q) (lambda (%v230) (tac-return (list 'Lsyl 'bk_addrNat %v230)))))))) (letrec ((next (lambda (q) (mm1-lazy (tac-bind (tac-bind (natQ q) (lambda (%v234) (tac-bind (nK q) (lambda (%v235) (tac-return (sApp 'p4t_nextSlot src (H 2) (H 3) (H 4) %v234 %v235)))))) (lambda (%v236) (tac-return (list 'opsSym %v236)))))))) (letrec ((moveTo (lambda (q s) (mm1-lazy (tac-bind (tac-bind (next q) (lambda (%v239) (tac-return (list 'Lsyl 'p4t_seenCongP %v239)))) (lambda (%v240) (tac-return (list 'mpbird %v240 s)))))))) (letrec ((binA (lambda (h) (mm1-lazy (tac-bind (tac-bind (mm1-call h 1) (lambda (%v249) (tac-return (list 'Lsyl 'anl %v249)))) (lambda (%v251) (tac-bind (mm1-call h 2) (lambda (%v252) (tac-bind (mm1-call h 3) (lambda (%v253) (tac-bind (mm1-call h 4) (lambda (%v254) (tac-bind (mm1-call h 5) (lambda (%v255) (tac-bind (tac-bind (fASE h) (lambda (%v250) (tac-return (list 'orld %v250)))) (lambda (%v256) (tac-return (sApp 'p4cP3_binA %v251 %v252 %v253 %v254 %v255 %v256)))))))))))))))))) (tac-bind (tac-bind (tac-bind (binA H) (lambda (%v257) (tac-return (list 'Lsyl 'anl %v257)))) (lambda (%v258) (tac-return (sApp 'bkK_asym '(La1i bkS_enNat) %v258)))) (lambda (enLe) (letrec ((xa (lambda (g) (sApp 'p4cK_xaLt (H 1) g enLe)))) (tac-bind (tac-bind (tac-bind (binA H) (lambda (%v259) (tac-return (list 'Lsyl 'anrl %v259)))) (lambda (%v260) (tac-return (xa %v260)))) (lambda (XA) (tac-bind (tac-bind (tac-bind (binA H) (lambda (%v261) (tac-return (list 'Lsyl 'anrr %v261)))) (lambda (%v262) (tac-return (xa %v262)))) (lambda (YA) (let ((nva (list 'Lsyl 'anl (H 11)))) (let ((nvb (list 'Lsyl 'anl (H 12)))) (let ((nV (if (= op 0) '(La1i pTheNat) (list 'Lsyl 'anl (H 13))))) (let ((sM '(La1i ir_setIsSet))) (let ((R1s (sApp 'a64f_bankSet '(La1i ir_setIsSet) '(La1i (bkLc_natSet pZeroNat)) (list 'Lsyl 'bkLc_natSet nva)))) (let ((R2s (sApp 'a64f_bankSet R1s (list 'La1i (list 'bkLc_natSet (bkM-nat 1))) (list 'Lsyl 'bkLc_natSet nvb)))) (let ((R3s (sApp 'a64f_bankSet (sApp 'a64f_bankSet R2s '(La1i (xi_natSet tu10)) '(La1i (xi_natSet pZeroNat))) '(La1i (xi_natSet pZeroNat)) (list 'Lsyl 'xi_natSet nV)))) (letrec ((adv (lambda (ins q len S W s) (mm1-lazy (tac-bind (tac-bind (tac-bind (nP q) (lambda (%v266) (tac-return (list 'sylc 'pAddNat %v266 len)))) (lambda (%v267) (tac-return (list 'Lsyl 'bkLc_natSet %v267)))) (lambda (%v268) (tac-return (sApp 'p4t_adv ins %v268 S W s)))))))) (letrec ((pads (lambda (sl q J N S W s nops) (mm1-lazy (tac-bind (nP q) (lambda (%v279) (tac-bind (tac-bind (xs-cnat J) (lambda (%v276) (tac-return (list 'La1i %v276)))) (lambda (%v280) (tac-bind (tac-bind (xs-cnat N) (lambda (%v277) (tac-return (list 'La1i %v277)))) (lambda (%v281) (tac-bind (tac-bind (p4t-eq (list 'pAdd J N) 'bk_ten) (lambda (%v278) (tac-return (list 'La1i %v278)))) (lambda (%v282) (tac-return (sApp 'p4t_pads sl %v279 S W %v280 %v281 %v282 nops s)))))))))))))) (let ((low0 (list 'La1i (list 'iani 'pZeroNat (bkM-lt 0 8))))) (let ((low1 (list 'La1i (list 'iani (bkM-nat 1) (bkM-lt 1 8))))) (tac-bind (slot 'mz INS0) (lambda (sl0) (tac-bind (slot q1 INS1) (lambda (sl1) (tac-bind (slot q2 INS2) (lambda (sl2) (tac-bind (slot q3 INS3) (lambda (sl3) (let ((ld0 (sApp 'p4t_loadD sl0 low0 (list 'Lsyl 'anl XA) (list 'Lsyl 'anr XA) nva (H 9)))) (tac-bind (tac-bind (tac-bind (adv ld0 'mz '(La1i tu8) R1s sM (H 8)) (lambda (%v283) (pads sl0 'mz 'u8 'u2 R1s sM %v283 '(La1i (!! ax_gen a bk_padAbs))))) (lambda (%v284) (moveTo 'mz %v284))) (lambda (s1) (let ((ld1 (sApp 'p4t_loadD sl1 low1 (list 'Lsyl 'anl YA) (list 'Lsyl 'anr YA) nvb (H 10)))) (tac-bind (tac-bind (tac-bind (adv ld1 q1 '(La1i tu8) R2s sM s1) (lambda (%v285) (pads sl1 q1 'u8 'u2 R2s sM %v285 '(La1i (!! ax_gen a bk_padAbs))))) (lambda (%v286) (moveTo q1 %v286))) (lambda (s2) (let ((NE (list 'La1i (list 'mt (list 'mpbird '(Lsyl ordLtCongR Lid) (list 'La1i (bkM-lt 0 1))) '(ordIrrefl pZeroNat))))) (let ((r2rax (list 'mEqTrd (sApp 'bkK_movO '(La1i pZeroNat) (sApp 'x_putMove (list 'La1i (bkM-nat 1)) nvb) NE) (sApp 'bankValue '(La1i pZeroNat) nva)))) (let ((r2rcx (sApp 'bankValue (list 'La1i (bkM-nat 1)) nvb))) (letrec ((SUM (lambda () (list 'mEqTrd (list 'Lsyl 'bkM_wrapCong (list 'Taddeqd r2rcx '(La1i mEqId))) (list 'mEqTrd (H 14) (list 'mEqTrd (list 'opsSym (sApp 'bkM_wrapId nva (list 'Lsyl 'anr (H 11)))) (list 'opsSym (list 'Lsyl 'bkM_wrapCong r2rax)))))))) (let ((ad (if (= op 0) (list 'Lsyl 'p4t_addD sl2) (sApp 'p4t_subD sl2 (H 13) (SUM))))) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (xs-cnat '(Tb1 u1)) (lambda (%v287) (tac-return (list 'La1i %v287)))) (lambda (%v288) (adv ad q2 %v288 R3s sM s2))) (lambda (%v289) (pads sl2 q2 '(Tb1 u1) '(Tb1 (Tb1 u1)) R3s sM %v289 '(La1i (!! ax_gen a bk_padE3))))) (lambda (%v290) (moveTo q2 %v290))) (lambda (s3) (let ((V3eq (if (= op 0) (list 'mEqTrd (sApp 'bankValue '(La1i pZeroNat) '(La1i pTheNat)) (list 'Lsyl 'bkM_wrapCong (list 'Taddeqd r2rax r2rcx))) (sApp 'bankValue '(La1i pZeroNat) nV)))) (letrec ((ENC (lambda (h) (mm1-lazy (tac-bind (tac-bind (binA h) (lambda (%v293) (tac-return (list 'Lsyl 'anl %v293)))) (lambda (%v294) (tac-return (sApp 'wrW_ltAddR '(La1i bkS_enNat) '(La1i (ax_mp pTheNat (ax_mp pTheNat pMulNat))) %v294)))))))) (tac-bind (tac-bind (ENC H) (lambda (%v295) (tac-return (sApp 'p4cK_caLt (H 1) '(La1i bkS_enNat) %v295)))) (lambda (CA) (tac-bind (tac-bind (ENC H0) (lambda (%v296) (tac-return (sApp 'p4t_storeW (H0 1) (H0 7) '(La1i bkS_enNat) %v296 (if (= op 0) (list 'Lsyl 'bkP3_wrapW (list 'sylc 'pAddNat (list 'Lsyl 'anl (H0 11)) (list 'Lsyl 'anl (H0 12)))) (H0 13)))))) (lambda (WR0) (let ((WR (list 'Lsyl WR0 'anl))) (let ((WR3 (list 'mpbid (list 'bkM_wrD '(La1i mEqId) '(La1i mEqId) (list 'opsSym V3eq)) WR))) (let ((Ws (list 'Lsyl 'bytes_materialize (list 'Lsyl 'anl (list 'Lsyl 'anl (list 'Lsyl 'anl WR0)))))) (let ((WRw (list 'mpbird '(Lsyl p4t_cWr3 anr) WR))) (let ((mem2 (sApp 'p4c_wrMem (H 7) WRw (list 'Lsyl 'anl CA) '(La1i (ax_mp bkS_enNat p4cP2_caNlt))))) (tac-bind (tac-bind (natQ q3) (lambda (%v297) (tac-bind (sizeLt q3) (lambda (%v298) (tac-return (sApp 'p4t_slotQ (H 1) mem2 (H 2) (H 3) (H 4) %v297 %v298 INS3)))))) (lambda (sl3w) (let ((st (sApp 'p4t_storeD sl3 low0 (list 'Lsyl 'anl CA) (list 'Lsyl 'anr CA) WR3))) (tac-bind (tac-bind (adv st q3 '(La1i tu8) R3s '(Lsyl (!! iex w2) anr) s3) (lambda (%v299) (tac-return (list 'mpbird (sApp 'p4t_seenCongSM '(La1i mEqId) 'anr) %v299)))) (lambda (stw) (tac-bind (tac-bind (pads sl3w q3 'u8 'u2 R3s sM stw '(La1i (!! ax_gen a bk_padAbs))) (lambda (%v300) (moveTo q3 %v300))) (lambda (s4) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (p4t-eq 'u4 (list 'ms q3)) (lambda (%v301) (tac-return (list 'La1i %v301)))) (lambda (%v302) (tac-return (list 'Lsyl 'p4cLc_k_idx_4 %v302)))) (lambda (%v303) (tac-return (list 'Lsyl 'bkL_addrCong %v303)))) (lambda (%v304) (tac-return (list 'Lsyl 'p4t_seenCongP %v304)))) (lambda (%v305) (tac-return (list 'mpbird %v305 s4)))) (lambda (s4u) (tac-return (sExps n (list 'Lmpd Ws (sElim '(w2) (list 'iand WR (list 'mpbid (sApp 'p4t_seenCongSM '(La1i mEqId) 'anr) s4u))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
		# Template `add`: the native segment of its 4 slots, from the node's slot to the next node's slot
		(theorem F p4t_segAdd
			((L D Y class) (p r set) (bound tr set) (j M T b m va vb set) (bound f x y k set))
			#"p4c_ok L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> bk_node L j M T = ir_op f (ir_l2 x y) k -> f = ir_fAdd64 -> p4c_mem L D m -> p4f_seen Y p r tr (bk_addr (p4c_idx L j M T mz)) b m -> a64_rd m (p4c_xa L (bk_en L j M T) x) va -> a64_rd m (p4c_xa L (bk_en L j M T) y) vb -> x_word va -> x_word vb -> a64_wr m (p4c_ca L (bk_en L j M T)) (a64_wrap (pAdd va vb)) (seq_write m (p4cM_off L (bk_en L j M T)) (wr_le64 (a64_wrap (pAdd va vb))) u8) /\ p4f_seen Y p r tr (bk_addr (p4c_idx L j M T u4)) (n1f_bank (x_put (x_put b x_rax va) x_rcx vb) x_rax (a64_wrap (pAdd (x_reg (x_put (x_put b x_rax va) x_rcx vb) x_rax) (x_reg (x_put (x_put b x_rax va) x_rcx vb) x_rcx)))) (seq_write m (p4cM_off L (bk_en L j M T)) (wr_le64 (a64_wrap (pAdd va vb))) u8)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30 aux31 aux32 aux33 aux34 aux35 aux36 aux37) (p4t-seg 0))))
		# Next-node plumbing for operation nodes, and walks extend readiness
		(theorem F p4t_isOpL2 ((T class) (f x y k set)) #"T = ir_op f (ir_l2 x y) k -> bk_isOp T"
			(list 'Lmpd '(La1i ir_catL2S)
				(sElim '(a9)
					'(Lsyl bkS_isOpI
						(mEqTrd anl
							(sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (opsSym anr) (La1i mEqId)))))))))
		(theorem F p4t_fnextOp ((L J class) (M T f x y k set))
			#"word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> bk_node L J M T = ir_op f (ir_l2 x y) k -> bk_node L J (bk_fwM M T) (bk_fwT T) = k"
			(mm1-proof
				(let* ((h (lambda (k) (sUp 1 (sH 3 k)))) (u (lambda (p) (sUp 1 p))))
					(let ((nM (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (h 1)))))
						(let ((nT (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (h 2)))))
							(let
								((nd9 (list 'mEqTrd (h 3) '(sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (opsSym anr) (La1i mEqId)))))))
								(let ((Z (list 'mEqTrd '(Lsyl bkS_nCongM (Lsyl wr_iteT anr)) (list 'mEqTrd '(Lsyl bkS_nCongT (Lsyl wr_iteT anr)) (sApp 'bkS_nodeNextS (u nM) (list 'orld (list 'mEqTrd '(Lsyl bkS_nCongT (Lsyl Teqcom anr)) (u nd9)))))))) (let ((NZ (list 'mEqTrd '(Lsyl bkS_nCongM (Lsyl wr_iteF anr)) (list 'mEqTrd '(Lsyl bkS_nCongT (Lsyl wr_iteF anr)) (sApp 'bkS_nodeNextT (u nM) (u nT) (list 'orld (u nd9))))))) (refine (sExps 3 (list 'Lmpd '(La1i ir_catL2S) (sElim '(a9) (list 'casesd (list 'exp Z) (list 'exp NZ))))))))))))))
		(theorem F p4t_readyStep ((P class) (c s s2 set))
			#"p4t_ready P c s -> yReach (ir_int word_V P) s s2 -> p4t_ready P c s2"
			'(Lcom12 @ !! eximd v @ !! eximd e @ !! eximd sig @ !! eximd b @ !! eximd s0 @ exp @ iand
				(Lsyl anl anr) @ iand (Lsyl anl (Lsyl anr anr)) @ sylc ir_reachTrans (Lsyl anr (Lsyl anr anr))
				anl))
		(define (p4t-step op)
			(define h
				(lambda (D i)
					(if (= D 0) (sH 13 i) (list 'Lsyl (sH 13 i) (mm1-apply-variadic p4t-p (p4t-ls D))))))
			(define lv (lambda (D j . xs) (mm1-apply-variadic p4t-lv D j xs)))
			(define (src D) (list 'Lsyl 'anl (h D 1)))
			(define (binA D)
				(sApp 'p4cP3_binA (src D) (h D 2) (h D 3) (h D 4) (h D 8)
					(list 'orld (list 'orld (list (if (= op 0) 'orld 'orrd) (h D 9))))))
			(define (wbA D) (list 'Lsyl 'p4cS_fvalW64 (lv D 1 'anr 'anl)))
			(define (wbB D) (list 'Lsyl 'p4cS_fvalW64 (lv D 2 'anr 'anl)))
			(define (rdV D i)
				(list 'mpbid '(bkM_rdD sem_ceqidd sem_ceqidd (La1i p4cS_encW64)) (lv D i 'anr 'anr)))
			(define (nv wb) (list 'Lsyl 'anl (list 'Lsyl 'bkP3_w64W wb)))
			(define (HS D . xs) (mm1-apply-spread lv D 3 xs))
			(define teqF
				(list 'mEqTrd (HS 3 'anr 'anl)
					(list 'mEqTrd (h 3 8)
						(list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq (h 3 9) '(La1i mEqId))))))
			(define ROP
				(sApp
					(if (= op 0) '(p4t_rOp2 (ir_pairIsSet ir_n3IsSet ir_czIsSet) bkS_shcAdd bkS_shsAdd)
						'(p4t_rOp2 (ir_pairIsSet ir_n4IsSet ir_czIsSet) bkS_shcSub bkS_shsSub))
					(HS 3 'anl 'anl) (HS 3 'anl 'anr) (lv 3 1 'anl) (lv 3 2 'anl) (wbA 3) (wbB 3) teqF
					(HS 3 'anr 'anr))) (define (RB D . xs) (mm1-apply-spread lv D 4 xs))
			(define (cW D) (list 'Lsyl 'bkP3_w64W (RB D 'anl 'anl 'anl 'anl 'anl 'anr)))
			(define (SEG D)
				(if (= op 0)
					(sApp 'p4t_segAdd (h D 1) (h D 2) (h D 3) (h D 4) (h D 8) (h D 9) (h D 6) (h D 5)
						(rdV D 1) (rdV D 2) (list 'Lsyl 'bkP3_w64W (wbA D)) (list 'Lsyl 'bkP3_w64W (wbB D)))
					(sApp 'p4t_segSub (h D 1) (h D 2) (h D 3) (h D 4) (h D 8) (h D 9) (h D 6) (h D 5)
						(rdV D 1) (rdV D 2) (list 'Lsyl 'bkP3_w64W (wbA D)) (list 'Lsyl 'bkP3_w64W (wbB D))
						(cW D) (sApp 'bkM_wrapEq (list 'iand (nv (wbA D)) (RB D 'anl 'anl 'anl 'anr))))))
			(define (ENC D)
				(sApp 'wrW_ltAddR '(La1i bkS_enNat) '(La1i (ax_mp pTheNat (ax_mp pTheNat pMulNat)))
					(list 'Lsyl 'anl (binA D))))
			(define (CA D) (sApp 'p4cK_caLt (h D 1) '(La1i bkS_enNat) (ENC D)))
			(define (WRc D)
				(list 'mpbird (list 'Lsyl 'p4t_cWr3 (lv D 5))
					(if (= op 0)
						(list 'mpbid
							(list 'bkM_wrD '(La1i mEqId) '(La1i mEqId)
								(sApp 'bkS_fRadd '(La1i mEqId) (RB D 'anl 'anl 'anl)))
							(list 'Lsyl 'anl (SEG D))) (list 'Lsyl 'anl (SEG D)))))
			(define (mem2 D)
				(sApp 'p4c_wrMem (h D 6) (WRc D) (list 'Lsyl 'anl (CA D)) '(La1i (ax_mp bkS_enNat p4cP2_caNlt))))
			(define NEXT
				(sApp (if (= op 0) 'p4t_binA 'p4t_binS) (h 5 1) (h 5 3) (h 5 4) (h 5 7) (h 5 8)
					(list 'Lsyl 'anl (binA 5)) (lv 5 1 'anl) (lv 5 2 'anl) (wbA 5) (wbB 5) (h 5 9)
					(RB 5 'anl 'anl 'anl) (WRc 5) (RB 5 'anl 'anl 'anr)))
			(define (H3 . xs) (mm1-apply-spread lv 7 7 xs))
			(define t3k (list 'mEqTrd (H3 'anr 'anl) (sApp 'p4t_fnextOp (h 7 3) (h 7 4) (h 7 8))))
			(define st3
				(list 'mpbid (list 'Lsyl 'sem_stCq (sApp 'bkS_demptyEq (H3 'anl 'anr) (HS 7 'anl 'anr)))
					(list 'mpbid (list 'Lsyl 'sem_stCb (list 'Lsyl '(bi1i mSetEq) t3k))
						(list 'mpbid
							(list 'Lsyl 'sem_stCp (sApp 'bkS_demptyEq (H3 'anl 'anl) (HS 7 'anl 'anl)))
							(H3 'anr 'anr))))) (define s3s2 (sApp 'bkS_sstFun st3 (RB 7 'anl 'anr 'anl)))
			(define here2 (list 'Lsyl (list 'mpbid (list 'Lsyl 'p4cSc_hereCs s3s2) (lv 7 6)) 'anl))
			(define NX
				(sApp 'p4c_idxNext (src 8) (h 8 2) (h 8 3) (h 8 4)
					(list 'orld (list 'Lsyl 'p4t_isOpL2 (h 8 8)))))
			(define eqK
				(list 'mEqTrd
					(list 'Lsyl 'p4cLc_k_idx_4
						(list 'opsSym (sApp 'p4t_sizeAS (h 8 8) (list (if (= op 0) 'orld 'orrd) (h 8 9)))))
					(list 'Lsyl 'anl NX)))
			(define seenN
				(list 'mpbird (sApp 'p4t_seenCongSM (lv 8 8) (lv 8 5))
					(list 'mpbid (list 'Lsyl 'p4t_seenCongP (list 'Lsyl 'bkL_addrCong eqK))
						(list 'Lsyl 'anr (SEG 8)))))
			(define NODE
				(sApp 'p4t_mkNode (h 8 1) (h 8 2) (list 'Lsyl 'anl (list 'Lsyl 'anr NX))
					(list 'Lsyl 'anr (list 'Lsyl 'anr NX)) seenN (mem2 8) here2
					(sApp 'p4t_readyStep (h 8 11) (RB 8 'anr 'anl))))
			(define OUT2 (list 'mpbid (list 'Lsyl '(!! eal o) (RB 8 'anl 'anr 'anr)) (h 8 10)))
			(define IH (list 'mpbid (list 'Lsyl 'p4t_qCong eqK) (h 8 13)))
			(define GOAL
				(list 'Lmpd OUT2
					(list 'Lmpd NODE
						(list 'Lmpd (h 8 12)
							(list 'Lsyl '(!! eal o) (list 'Lsyl '(!! eal s2) (list 'Lsyl '(!! eal c) IH)))))))
			(define R3S
				(let* ((nva (nv (wbA 7))) (nvb (nv (wbB 7))))
					(sApp 'a64f_bankSet
						(sApp 'a64f_bankSet
							(sApp 'a64f_bankSet
								(sApp 'a64f_bankSet '(La1i ir_setIsSet) '(La1i (bkLc_natSet pZeroNat)) (list 'Lsyl 'bkLc_natSet nva))
								(list 'La1i (list 'bkLc_natSet (bkM-nat 1))) (list 'Lsyl 'bkLc_natSet nvb))
							'(La1i (xi_natSet tu10)) '(La1i (xi_natSet pZeroNat)))
						'(La1i (xi_natSet pZeroNat))
						(if (= op 0) '(La1i (xi_natSet pTheNat))
							(list 'Lsyl 'xi_natSet (list 'Lsyl 'anl (cW 7)))))))
			(sExps 13
				(list 'Lmpd (sApp 'p4c_hereArg (h 0 7) (list 'Lsyl 'anrl (binA 0)))
					(sElim '(va)
						(list 'Lmpd (sApp 'p4c_hereArg (h 1 7) (list 'Lsyl 'anrr (binA 1)))
							(sElim '(vb)
								(list 'Lmpd (list 'Lsyl 'p4t_hereState (h 2 7)) (sElim '(z n t) (list 'Lmpd ROP (sElim '(c9 g2 s2) (list 'Lmpd (list 'Lsyl 'bytes_materialize (list 'Lsyl 'anl (list 'Lsyl 'anl (list 'Lsyl 'anl (list 'Lsyl 'anl (SEG 4)))))) (sElim '(m2) (list 'Lmpd NEXT (sElim '(s3) (list 'Lmpd (list 'Lsyl 'p4t_hereState (lv 6 6)) (sElim '(z3 n3 t3) (list '!! 'opsUse 'b3 R3S GOAL)))))))))))))))))
		# Template `add`: the node step. The source follows `p4t_rOp2` (successor, outcomes, walk), the native run
		# `p4t_segAdd`; the next node is entered with the explicit environment and the identified source state
		(theorem F p4t_stepAdd
			((L D class) (c0 set) (Y class) (p r set) (bound tr set) (j M T set)
				(bound g w s b m f x y k c o set))
			#"p4c_ok L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> p4f_seen Y p r tr (bk_addr (p4c_idx L j M T mz)) b m -> p4c_mem L D m -> p4c_here L D c0 j M T g w s m -> bk_node L j M T = ir_op f (ir_l2 x y) k -> f = ir_fAdd64 -> ir_out word_V (bk_prog L) s o -> p4t_ready (bk_prog L) c s -> yReach (bk_mach L) c0 c -> p4t_q L D c0 Y p r tr (p4c_idx L j M T u4) -> p4t_goal L D c0 Y p r tr o"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14) (p4t-step 0)))
		# `SUB RAX, RCX` with result `V` (`n1f_subValue` at the registers of the `sub` template) in implication form
		(theorem F p4t_arJ ((R S J K V class)) #"J = K -> (a64_arith R S J V <-> a64_arith R S K V)"
			'(bkM_arithD sem_ceqidd sem_ceqidd Lid sem_ceqidd))
		(theorem F p4t_arV ((R S J V W class)) #"V = W -> (a64_arith R S J V <-> a64_arith R S J W)"
			'(bkM_arithD sem_ceqidd sem_ceqidd sem_ceqidd Lid))
		(theorem F p4t_atV ((M P K B C class)) #"B = C -> (a64_at M P K B <-> a64_at M P K C)"
			'(aneq2d (Lsyl Teqeq2 Lid)))
		(define xic-tab (xic-lemma xic-tab 'a64_arith mm1-undef 'a64f_arS 'p4t_arJ 'p4t_arV))
		(define xic-tab (xic-lemma xic-tab 'a64_at mm1-undef mm1-undef mm1-undef 'p4t_atV))
		(define xic-tab (xic-lemma xic-tab 'x_word 'hWordCong))
		(define xic-tab (xic-lemma xic-tab 'a64_wrap 'bkM_wrapCong))
		(define p4t-subE
				(tac-bind (xs-dbody 'a64_sub)
					(lambda (e0)
						(tac-return
							(let* ((e1 (xs-sub (mm1-nth 2 e0) (mm1-nth 1 e0) '(bk_hi x_rcx))))
								(xs-sub (mm1-nth 2 e1) (mm1-nth 1 e1) '(bk_lo x_rcx)))))))
		(theorem F p4t_subCD ((M P R V class) (bound d set))
			#"bk_slot M P (bk_eSub x_rcx x_rax) -> x_word V -> a64_wrap (pAdd (x_reg R x_rcx) V) = a64_wrap (x_reg R x_rax) -> E. d (((a64_bit (bk_hi x_rcx) /\ a64_low (bk_lo x_rcx)) /\ (a64_bit (bk_hi x_rax) /\ a64_low d)) /\ ((a64_at M P mz (a64_rex (bk_hi x_rcx) (bk_hi x_rax)) /\ a64_at M P u1 (Tb1 (Tb0 (Tb0 (Tb1 u2))))) /\ (a64_at M P u2 (a64_modrm (bk_lo x_rcx) d) /\ (pAdd P (Tb1 u1) = pAdd P (Tb1 u1) /\ (a64_arith R (n1f_bank R x_rax V) (a64_gpr (bk_hi x_rax) d) (x_reg (n1f_bank R x_rax V) (a64_gpr (bk_hi x_rax) d)) /\ (x_word (x_reg (n1f_bank R x_rax V) (a64_gpr (bk_hi x_rax) d)) /\ a64_wrap (pAdd (x_reg R (a64_gpr (bk_hi x_rcx) (bk_lo x_rcx))) (x_reg (n1f_bank R x_rax V) (a64_gpr (bk_hi x_rax) d))) = a64_wrap (x_reg R (a64_gpr (bk_hi x_rax) d))))))))"
			(mm1-proof
				(let*
					((g (list 'bkMe_hiLo (bkM-nat 1) (bkM-lt 1 16)))
						(h (list 'bkMe_hiLo (bkM-nat 0) (bkM-lt 0 16))))
					(let ((GG (list 'La1i (list 'ax_mp g 'anr))))
						(let ((HH (list 'La1i (list 'ax_mp h 'anr))))
							(let ((sl '(Lsyl anl anl)))
								(let ((wv '(Lsyl anr anl))) (let ((nV '(Lsyl anl (Lsyl anr anl)))) (let ((out (list 'mEqTrd (list 'Lsyl 'x_atCong HH) (list 'Lsyl '(ax_mp pZeroNat bankValue) nV)))) (let ((arith (list 'mpbird (list 'bkM_arithD 'sem_ceqidd 'sem_ceqidd HH out) (list 'Lsyl (list 'n1f_arithV 'pZeroNat (bkM-lt 0 16)) nV)))) (let ((word (list 'mpbird (list 'Lsyl 'hWordCong out) wv))) (let ((eq (list 'mEqTrd (list 'Lsyl 'bkM_wrapCong (list 'Taddeqd (list 'Lsyl 'x_atCong GG) out)) (list 'mEqTrd 'anr (list 'opsSym (list 'Lsyl 'bkM_wrapCong (list 'Lsyl 'x_atCong HH))))))) (letrec ((oct (lambda (k r) (bkx-at sl k (list 'La1i r))))) (let ((body (list 'iand (list 'iand (list 'La1i (list 'ax_mp g 'anl)) (list 'La1i (list 'ax_mp h 'anl))) (list 'iand (list 'iand (oct 0 '(bkMe_e3At0 (bkMe_rexNat bkMe_hiNat bkMe_hiNat))) (oct 1 (list 'bkMe_e3At1 (bkM-nat 41)))) (list 'iand (oct 2 '(bkMe_e3At2 (bkMe_modrmNat bkMe_loNat bkMe_loNat))) (list 'iand '(La1i mEqId) (list 'iand arith (list 'iand word eq)))))))) (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30 aux31 aux32 aux33 aux34 aux35 aux36 aux37 aux38 aux39) (tac-bind (tac-bind (tac-bind (tac-bind p4t-subE (lambda (%v307) (tac-return (mm1-nth 2 %v307)))) (lambda (%v309) (tac-bind (tac-bind p4t-subE (lambda (%v308) (tac-return (mm1-nth 1 %v308)))) (lambda (%v310) (tac-return (xs-sub %v309 %v310 '(bk_hi x_rax))))))) (lambda (%v311) (n1f-dex xic-tab %v311 '((bk_lo x_rax)) '((La1i (xi_natSet bkMe_loNat))) body))) (lambda (%v312) (tac-return (sExps 3 %v312)))))))))))))))))))
		(theorem F p4t_subCD2 ((M P R V class) (bound c d set))
			#"bk_slot M P (bk_eSub x_rcx x_rax) -> x_word V -> a64_wrap (pAdd (x_reg R x_rcx) V) = a64_wrap (x_reg R x_rax) -> E. c E. d (((a64_bit (bk_hi x_rcx) /\ a64_low (bk_lo x_rcx)) /\ (a64_bit c /\ a64_low d)) /\ ((a64_at M P mz (a64_rex (bk_hi x_rcx) c) /\ a64_at M P u1 (Tb1 (Tb0 (Tb0 (Tb1 u2))))) /\ (a64_at M P u2 (a64_modrm (bk_lo x_rcx) d) /\ (pAdd P (Tb1 u1) = pAdd P (Tb1 u1) /\ (a64_arith R (n1f_bank R x_rax V) (a64_gpr c d) (x_reg (n1f_bank R x_rax V) (a64_gpr c d)) /\ (x_word (x_reg (n1f_bank R x_rax V) (a64_gpr c d)) /\ a64_wrap (pAdd (x_reg R (a64_gpr (bk_hi x_rcx) (bk_lo x_rcx))) (x_reg (n1f_bank R x_rax V) (a64_gpr c d))) = a64_wrap (x_reg R (a64_gpr c d))))))))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30 aux31 aux32 aux33 aux34 aux35 aux36 aux37 aux38 aux39 aux40 aux41 aux42 aux43 aux44 aux45 aux46 aux47 aux48 aux49 aux50 aux51 aux52)
					(tac-bind
						(tac-bind p4t-subE
							(lambda (%v314)
								(n1f-dex xic-tab %v314 '((bk_hi x_rax)) '((La1i (xi_natSet bkMe_hiNat))) (sApp 'p4t_subCD (sH 3 1) (sH 3 2) (sH 3 3)))))
						(lambda (%v315) (tac-return (sExps 3 %v315)))))))
		(theorem F p4t_subD ((M P R V class))
			#"bk_slot M P (bk_eSub x_rcx x_rax) -> x_word V -> a64_wrap (pAdd (x_reg R x_rcx) V) = a64_wrap (x_reg R x_rax) -> a64_ins M P R (pAdd P (Tb1 u1)) (n1f_bank R x_rax V) M"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30 aux31 aux32 aux33 aux34 aux35 aux36 aux37 aux38 aux39 aux40 aux41 aux42 aux43 aux44 aux45 aux46 aux47)
					(tac-bind
						(tac-bind
							(tac-bind
								(tac-bind (tac-bind (tac-bind (tac-bind (xs-dbody 'a64_sub) (lambda (%v317) (n1f-dex xic-tab %v317 '((bk_hi x_rcx) (bk_lo x_rcx)) '((La1i (xi_natSet bkMe_hiNat)) (La1i (xi_natSet bkMe_loNat))) (sApp 'p4t_subCD2 (sH 3 1) (sH 3 2) (sH 3 3))))) (lambda (%v318) (tac-return (list 'orrd %v318)))) (lambda (%v319) (tac-return (list 'orld %v319)))) (lambda (%v320) (tac-return (list 'orrd %v320))))
								(lambda (%v321) (tac-return (list 'iand '(La1i mEqId) %v321))))
							(lambda (%v322) (tac-return (list 'orld %v322))))
						(lambda (%v323) (tac-return (sExps 3 %v323)))))))
		# Template `sub` with result `V`, `vb + V = va` modulo `2^64`: the native segment
		(theorem F p4t_segSub
			((L D Y class) (p r set) (bound tr set) (j M T b m va vb V set) (bound f x y k set))
			#"p4c_ok L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> bk_node L j M T = ir_op f (ir_l2 x y) k -> f = ir_fSub64 -> p4c_mem L D m -> p4f_seen Y p r tr (bk_addr (p4c_idx L j M T mz)) b m -> a64_rd m (p4c_xa L (bk_en L j M T) x) va -> a64_rd m (p4c_xa L (bk_en L j M T) y) vb -> x_word va -> x_word vb -> x_word V -> a64_wrap (pAdd vb V) = va -> a64_wr m (p4c_ca L (bk_en L j M T)) V (seq_write m (p4cM_off L (bk_en L j M T)) (wr_le64 V) u8) /\ p4f_seen Y p r tr (bk_addr (p4c_idx L j M T u4)) (n1f_bank (x_put (x_put b x_rax va) x_rcx vb) x_rax V) (seq_write m (p4cM_off L (bk_en L j M T)) (wr_le64 V) u8)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30 aux31 aux32 aux33 aux34 aux35 aux36) (p4t-seg 1))))
		# Template `sub`: the node step
		(theorem F p4t_stepSub
			((L D class) (c0 set) (Y class) (p r set) (bound tr set) (j M T set)
				(bound g w s b m f x y k c o set))
			#"p4c_ok L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> p4f_seen Y p r tr (bk_addr (p4c_idx L j M T mz)) b m -> p4c_mem L D m -> p4c_here L D c0 j M T g w s m -> bk_node L j M T = ir_op f (ir_l2 x y) k -> f = ir_fSub64 -> ir_out word_V (bk_prog L) s o -> p4t_ready (bk_prog L) c s -> yReach (bk_mach L) c0 c -> p4t_q L D c0 Y p r tr (p4c_idx L j M T u4) -> p4t_goal L D c0 Y p r tr o"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13) (p4t-step 1)))
		# The argument walk of a binary operation alone: it reaches the state where the operation applies to its collected
		# arguments, whatever the operation does there
		(theorem F p4t_rArgs2
			((bound p cr q sr set) (V P F class) (xi yi a b k t g w n s z set) (hF #"ir_isSet F"))
			#"zEmpty z -> ir_look g xi a -> ir_look g yi b -> t = ir_op F (ir_l2 xi yi) k -> ir_state z t g w n s -> E. p E. cr E. q E. sr ((((yT1 p /\ cr = ir_pair cz (ir_kOp F k)) /\ q = ir_l3 b a w) /\ ir_state p cr g w q sr) /\ yReach (ir_int V P) s sr)"
			(mm1-proof
				(let*
					((KS '(ir_pairIsSet ir_czIsSet (ir_pairIsSet ir_setIsSet ir_setIsSet)))
						(g
							(lambda (D h . xs)
								(mm1-apply-variadic p4t-p (sCat (p4t-ls D) (sCat (if (= h 1) (p4t-ls 4) (sCat (p4t-ls (- 5 h)) '(anr))) xs)))))
						(lv (lambda (D j . xs) (mm1-apply-variadic p4t-lv D j xs))))
					(let
						((tf
								(list 'sylc 'bkS_deqR (g 1 4) (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq (lv 1 1) '(La1i mEqId))))))
						(let
							((ENTER (sApp '(p4t_sEnter (ir_pairIsSet ir_setIsSet (ir_pairIsSet ir_setIsSet ir_czIsSet))) (g 1 5) (g 1 1) tf)))
							(let
								((ARG1 (sApp (list 'p4t_sArg '(ir_pairIsSet ir_setIsSet ir_czIsSet) KS) (lv 2 2 'anl 'anr 'anr) (lv 2 2 'anl 'anl 'anl) (lv 2 2 'anl 'anl 'anr) (g 2 2))))
								(let ((ARG2 (sApp (list 'p4t_sArg 'ir_czIsSet KS) (lv 3 3 'anl 'anr) (lv 3 2 'anl 'anl 'anl) (lv 3 3 'anl 'anl 'anl) (g 3 3)))) (let ((meq (sApp 'p4t_l3 (lv 4 2 'anl 'anr 'anl) (lv 4 3 'anl 'anl 'anr) (lv 4 4 'anl 'anl 'anr)))) (let ((creq (list 'sylc 'ir_eqtr (lv 4 4 'anl 'anl 'anl) (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq (lv 4 1) '(La1i mEqId))))))) (letrec ((R (lambda (p) (list 'Lsyl 'p4t_rStep p)))) (let ((rd4 (list 'sylc 'ir_reachTrans (list 'sylc 'ir_reachTrans (R (lv 4 2 'anr)) (R (lv 4 3 'anr))) (R (lv 4 4 'anr))))) (refine (sExps 5 (list '!! 'bkS_duse 'f 'hF (list 'exp (list 'Lmpd ENTER (list '!! 'eximd 'p (sElim '(ce me de) (list 'Lmpd ARG1 (sElim '(ca ma da) (list 'Lmpd ARG2 (list '!! 'eximd 'cr (list '!! 'eximd 'q (list '!! 'eximd 'sr (list 'exp (list 'iand (p4t-and (list 'iand (lv 4 2 'anl 'anl 'anl) creq) meq (lv 4 4 'anl 'anr)) rd4))))))))))))))))))))))))))
		# `p4t_range` applies to a table `get` with the index its source actually collects (the second argument)
		(theorem F p4t_getIdx ((L D class) (c0 set) (bound c s z t g w n x y a b e k set))
			#"p4t_range L D c0 -> yReach (bk_mach L) c0 c -> p4t_ready (bk_prog L) c s -> zEmpty z -> ir_look g x a -> ir_look g y b -> t = ir_op (ir_fGet e) (ir_l2 x y) k -> ir_state z t g w n s -> word_below (bk_ncell (p4_old D)) b"
			(mm1-proof
				(let*
					((H (lambda (i) (list 'Lsyl (sH 8 i) 'anl)))
						(R (lambda xs (mm1-apply-variadic p4t-p 'anr xs))))
					(let
						((ARGS
								(sApp '(p4t_rArgs2 (ir_pairIsSet ir_n7IsSet ir_setIsSet)) (sH 8 4) (sH 8 5) (sH 8 6) (sH 8 7) (sH 8 8))))
						(let ((ready (sApp 'p4t_readyStep (H 3) (R 'anr))))
							(let
								((idx (sIexs '(p cr g w q k e a) (list 'iand (list 'iand (R 'anl 'anr) (R 'anl 'anl 'anl 'anl)) (list 'orld (list 'iand (R 'anl 'anl 'anl 'anr) (R 'anl 'anl 'anr)))))))
								(with-dummies (aux1) (sExps 8 (list 'Lmpd ARGS (sElim '(p cr q sr) (list 'Lmpd idx (list 'Lmpd ready (list 'Lmpd (H 2) (list 'Lsyl '(!! eal b) (list 'Lsyl '(!! eal sr) (list 'Lsyl '(!! eal c) (H 1)))))))))))))))))
		(define (p4t-immw w)
			(let*
				((h (lambda (k) (list 'Lsyl (sH 10 k) 'anl))) (tagS (if (= w 1) 'ir_czIsSet 'ir_catS1))
					(wS (if (= w 1) 'ir_czIsSet 'ir_catS2)))
				(let*
					((le (list 'sylc (list 'bkS_fhdEq tagS 'ir_setIsSet 'ir_setIsSet) (h 9) '(Lsyl anll anr)))
						(aeq '(Lsyl anlr anr)))
					(let*
						((wbl
								(list 'mpbid (list 'Lsyl 'bkS_sbelowCong (list 'Lsyl '(bi1i mSetEq) (list 'opsSym le))) '(Lsyl anr anr)))
							(b (lambda (p) (list 'Lsyl p 'anl))) (c5 (lambda (p) (list 'Lsyl p (sH 5 1))))
							(fhd3 (list 'bkS_fhd 'ir_czIsSet 'ir_catS3 wS 'ir_catPS (sNumNe 0 3))))
						(let*
							((opeq (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq (c5 (h 9)) (list 'sylc 'ir_pairEq (c5 aeq) '(La1i mEqId))))))
							(let*
								((step (list '!! 'iald 'z (list '!! 'iald 'n (list '!! 'iald 't (sExps 5 (sApp (if (= w 1) 'bkS_srcConst1 'bkS_srcConst64) (sH 5 2) (sH 5 3) (c5 wbl) (list 'mEqTrd (sH 5 4) (list 'mEqTrd (c5 (h 5)) opeq)) (sH 5 5))))))) (yb (list 'iand (sApp 'p4cS_fresI (b (h 5)) (sOr 7 (+ w 0) (list 'iand (list 'Lsyl '(!! iex l) (b (h 9))) 'anr))) (list 'iand (list 'iand (list 'iand (list '!! 'put 'y8 (list 'exp (list '!! 'put 'x8 (list 'exp (list 'iand '(iand (Lsyl (bi2i mSetEq) anrl) (Lsyl (bi2i mSetEq) anl)) (list 'mpbird (list 'Lsyl (if (= w 1) 'bkS_valW1 'bkS_valW64) '(mEqTrd (Lsyl (bi2i mSetEq) anrl) (Lsyl anr (Lsyl anr anr)))) (list 'mpbid '(Lsyl bkS_sbelowCong (Lsyl eqcom anl)) (list 'Lsyl (b wbl) '(Lsyl anr anr))))))))) (list '!! 'iald 'w9 (list '!! 'iald 'e9 (list 'exp (list 'sylc 'absurd (list 'Lsyl fhd3 '(Lsyl anr anl)) 'anr))))) (p4t-noMem 0 wS)) (list 'mpbird (list 'Lsyl 'bkS_fwrCongX (list 'mEqTrd '(Lsyl p4cS_fencCong anr) (list 'La1i (list 'p4cS_encWord wS)))) (b (h 8)))))))
								(sExps 10 (list 'Lmpd (sApp (if (= w 1) 'p4cS_fokS1 'p4cS_fokS64) (sH 10 9) (sH 10 7)) (sElim '(l1) (sApp 'p4t_advX (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) step (h 10) (list 'Lmpd (list 'La1i (list 'ir_pairIsSet 'ir_czIsSet wS)) (list '!! 'eximd 'y0 (list 'exp yb)))))))))))))
		(theorem F p4t_immC1 ((L D class) (c0 J M T g w s m f a k m2 g2 set) (bound l s2 set))
			#"p4c_ok L D -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> p4c_here L D c0 J M T g w s m -> bk_node L J M T = ir_op f a k -> paLT (bk_en L J M T) bk_fs -> p4cS_fokC L D J M T f a -> a64_wr m (p4c_ca L (bk_en L J M T)) l m2 -> f = ir_fConst1 l -> zOp l g g2 -> E. s2 p4c_here L D c0 J (bk_fwM M T) (bk_fwT T) g2 w s2 m2"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (p4t-immw 1)))
		(theorem F p4t_immC64 ((L D class) (c0 J M T g w s m f a k m2 g2 set) (bound l s2 set))
			#"p4c_ok L D -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> p4c_here L D c0 J M T g w s m -> bk_node L J M T = ir_op f a k -> paLT (bk_en L J M T) bk_fs -> p4cS_fokC L D J M T f a -> a64_wr m (p4c_ca L (bk_en L J M T)) l m2 -> f = ir_fConst64 l -> zOp l g g2 -> E. s2 p4c_here L D c0 J (bk_fwM M T) (bk_fwT T) g2 w s2 m2"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (p4t-immw 2)))
		# Templates `const1`, `const64`, `addr` and table handle: `mov rax, V`, then the store of `rax`
		(theorem F p4t_segImm
			((L D Y class) (p r set) (bound tr set) (j M T b m set) (V class) (bound f a k set))
			#"p4c_ok L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> bk_node L j M T = ir_op f a k -> p4c_immV L D f V /\ a = cz -> p4c_mem L D m -> p4f_seen Y p r tr (bk_addr (p4c_idx L j M T mz)) b m -> x_word V -> a64_wr m (p4c_ca L (bk_en L j M T)) V (seq_write m (p4cM_off L (bk_en L j M T)) (wr_le64 V) u8) /\ p4f_seen Y p r tr (bk_addr (p4c_idx L j M T u2)) (x_put b x_rax V) (seq_write m (p4cM_off L (bk_en L j M T)) (wr_le64 V) u8)"
			(mm1-proof
				(let* ((H0 (lambda (i) (sH 9 i))) (H (lambda (i) (list 'Lsyl (sH 9 i) 'anl))))
					(let ((src (list 'Lsyl 'anl (H 1))))
						(let ((SIZE (sApp 'p4c_sizeImm (H 5) (H 6))))
							(letrec
								((sizeLt (lambda (q) (mm1-lazy (tac-bind (tac-bind (xs-clt q 2) (lambda (%v328) (tac-return (list 'La1i %v328)))) (lambda (%v329) (tac-return (list 'mpbird (list 'Lsyl 'ordLtCongR SIZE) %v329))))))))
								(letrec ((natQ (lambda (q) (mm1-lazy (tac-bind (xs-cnat q) (lambda (%v331) (tac-return (list 'La1i %v331)))))))) (let ((q1 '(ms mz))) (let ((INS0 (sApp 'p4cP3_insI0 (H 5) (list 'Lsyl 'anl (H 6)) '(La1i mEqId)))) (tac-bind (tac-bind (tac-bind (p4t-eq q1 'u1) (lambda (%v332) (tac-return (list 'La1i %v332)))) (lambda (%v333) (tac-return (sApp 'p4cP3_insI1 (H 5) (list 'Lsyl 'anl (H 6)) %v333)))) (lambda (INS1) (letrec ((slot (lambda (q I mem) (mm1-lazy (tac-bind (natQ q) (lambda (%v336) (tac-bind (sizeLt q) (lambda (%v337) (tac-return (sApp 'p4t_slotQ (H 1) mem (H 2) (H 3) (H 4) %v336 %v337 I)))))))))) (letrec ((nK (lambda (q) (mm1-lazy (tac-bind (natQ q) (lambda (%v340) (tac-bind (sizeLt q) (lambda (%v341) (tac-return (sApp 'p4t_idxNatQ src (H 2) (H 3) (H 4) %v340 %v341)))))))))) (letrec ((nP (lambda (q) (mm1-lazy (tac-bind (nK q) (lambda (%v343) (tac-return (list 'Lsyl 'bk_addrNat %v343)))))))) (letrec ((moveTo (lambda (q s) (mm1-lazy (tac-bind (tac-bind (tac-bind (tac-bind (natQ q) (lambda (%v349) (tac-bind (nK q) (lambda (%v350) (tac-return (sApp 'p4t_nextSlot src (H 2) (H 3) (H 4) %v349 %v350)))))) (lambda (%v351) (tac-return (list 'opsSym %v351)))) (lambda (%v352) (tac-return (list 'Lsyl 'p4t_seenCongP %v352)))) (lambda (%v353) (tac-return (list 'mpbird %v353 s)))))))) (letrec ((adv (lambda (ins q len S W s) (mm1-lazy (tac-bind (tac-bind (tac-bind (nP q) (lambda (%v357) (tac-return (list 'sylc 'pAddNat %v357 len)))) (lambda (%v358) (tac-return (list 'Lsyl 'bkLc_natSet %v358)))) (lambda (%v359) (tac-return (sApp 'p4t_adv ins %v359 S W s)))))))) (letrec ((enFs (lambda (h) (mm1-lazy (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call h 1) (lambda (%v369) (tac-return (list 'Lsyl 'anl %v369)))) (lambda (%v370) (tac-bind (mm1-call h 2) (lambda (%v371) (tac-bind (mm1-call h 3) (lambda (%v372) (tac-bind (mm1-call h 4) (lambda (%v373) (tac-bind (mm1-call h 5) (lambda (%v374) (tac-return (sApp 'p4cS_fopC %v370 %v371 %v372 %v373 %v374)))))))))))) (lambda (%v375) (tac-return %v375))) (lambda (%v377) (tac-return (list 'Lsyl 'anl %v377)))))))) (letrec ((ENC (lambda (h) (mm1-lazy (tac-bind (enFs h) (lambda (%v379) (tac-return (sApp 'wrW_ltAddR '(La1i bkS_enNat) '(La1i (ax_mp pTheNat (ax_mp pTheNat pMulNat))) %v379)))))))) (tac-bind (tac-bind (ENC H) (lambda (%v380) (tac-return (sApp 'p4cK_caLt (H 1) '(La1i bkS_enNat) %v380)))) (lambda (CA) (let ((nV (list 'Lsyl 'anl (H 9)))) (let ((sM '(La1i ir_setIsSet))) (let ((R1s (sApp 'a64f_bankSet '(La1i ir_setIsSet) '(La1i (bkLc_natSet pZeroNat)) (list 'Lsyl 'bkLc_natSet nV)))) (tac-bind (tac-bind (slot 'mz INS0 (H 7)) (lambda (%v381) (tac-return (sApp 'p4t_moveD %v381 '(La1i pZeroNat) (list 'La1i (bkM-lt 0 16)) nV)))) (lambda (mv) (tac-bind (tac-bind (tac-bind (tac-bind (xs-cnat 'bk_ten) (lambda (%v382) (tac-return (list 'La1i %v382)))) (lambda (%v383) (adv mv 'mz %v383 R1s sM (H 8)))) (lambda (%v384) (moveTo 'mz %v384))) (lambda (s1) (tac-bind (tac-bind (ENC H0) (lambda (%v385) (tac-return (sApp 'p4t_storeW (H0 1) (H0 7) '(La1i bkS_enNat) %v385 (H0 9))))) (lambda (WR0) (let ((WR (list 'Lsyl WR0 'anl))) (let ((WR3 (list 'mpbid (list 'bkM_wrD '(La1i mEqId) '(La1i mEqId) (list 'opsSym (sApp 'bankValue '(La1i pZeroNat) nV))) WR))) (let ((Ws (list 'Lsyl 'bytes_materialize (list 'Lsyl 'anl (list 'Lsyl 'anl (list 'Lsyl 'anl WR0)))))) (let ((mem2 (sApp 'p4c_wrMem (H 7) (list 'mpbird '(Lsyl p4t_cWr3 anr) WR) (list 'Lsyl 'anl CA) '(La1i (ax_mp bkS_enNat p4cP2_caNlt))))) (let ((low0 (list 'La1i (list 'iani 'pZeroNat (bkM-lt 0 8))))) (tac-bind (tac-bind (slot q1 INS1 (H 7)) (lambda (%v386) (tac-return (sApp 'p4t_storeD %v386 low0 (list 'Lsyl 'anl CA) (list 'Lsyl 'anr CA) WR3)))) (lambda (st) (tac-bind (tac-bind (adv st q1 '(La1i tu8) R1s '(Lsyl (!! iex w2) anr) s1) (lambda (%v387) (tac-return (list 'mpbird (sApp 'p4t_seenCongSM '(La1i mEqId) 'anr) %v387)))) (lambda (stw) (tac-bind (tac-bind (tac-bind (slot q1 INS1 mem2) (lambda (%v389) (tac-bind (nP q1) (lambda (%v390) (tac-bind (tac-bind (p4t-eq '(pAdd u8 u2) 'bk_ten) (lambda (%v388) (tac-return (list 'La1i %v388)))) (lambda (%v391) (tac-return (sApp 'p4t_pads %v389 %v390 R1s sM '(La1i tu8) '(La1i tu2) %v391 '(La1i (!! ax_gen a bk_padAbs)) stw)))))))) (lambda (%v392) (moveTo q1 %v392))) (lambda (s2) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (p4t-eq 'u2 (list 'ms q1)) (lambda (%v393) (tac-return (list 'La1i %v393)))) (lambda (%v394) (tac-return (list 'Lsyl 'p4cLc_k_idx_4 %v394)))) (lambda (%v395) (tac-return (list 'Lsyl 'bkL_addrCong %v395)))) (lambda (%v396) (tac-return (list 'Lsyl 'p4t_seenCongP %v396)))) (lambda (%v397) (tac-return (list 'mpbird %v397 s2)))) (lambda (s2u) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30 aux31 aux32 aux33 aux34 aux35 aux36) (sExps 9 (list 'Lmpd Ws (sElim '(w2) (list 'iand WR (list 'mpbid (sApp 'p4t_seenCongSM '(La1i mEqId) 'anr) s2u))))))))))))))))))))))))))))))))))))))))))))))))
		(theorem F p4t_fnextOpS ((L J class) (M T f a k set))
			#"word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> bk_node L J M T = ir_op f a k -> bk_node L J (bk_fwM M T) (bk_fwT T) = k"
			(mm1-proof
				(let* ((h (lambda (k) (sH 3 k))))
					(let ((nM (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (h 1)))))
						(let ((nT (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (h 2)))))
							(letrec ((u (lambda (p) (list 'Lsyl p 'anl))))
								(let ((Z (list 'mEqTrd '(Lsyl bkS_nCongM (Lsyl wr_iteT anr)) (list 'mEqTrd '(Lsyl bkS_nCongT (Lsyl wr_iteT anr)) (sApp 'bkS_nodeNextS (u nM) (list 'orld (list 'mEqTrd '(Lsyl bkS_nCongT (Lsyl Teqcom anr)) (u (h 3))))))))) (let ((NZ (list 'mEqTrd '(Lsyl bkS_nCongM (Lsyl wr_iteF anr)) (list 'mEqTrd '(Lsyl bkS_nCongT (Lsyl wr_iteF anr)) (sApp 'bkS_nodeNextT (u nM) (u nT) (list 'orld (u (h 3)))))))) (refine (sExps 3 (list 'casesd (list 'exp Z) (list 'exp NZ))))))))))))
		(define (p4t-stepI w) (define nH (if (= w 6) 14 15))
			(define (hi i) (if (= w 6) (if (>= i 11) (- i 1) i) i))
			(define h
				(lambda (D i)
					(if (= D 0) (sH nH (hi i))
						(list 'Lsyl (sH nH (hi i)) (mm1-apply-variadic p4t-p (p4t-ls D))))))
			(define lv (lambda (D j . xs) (mm1-apply-variadic p4t-lv D j xs)))
			(define (HS D . xs) (mm1-apply-spread lv D 1 xs))
			(define (RB D . xs) (mm1-apply-spread lv D 2 xs)) (define (src D) (list 'Lsyl 'anl (h D 1)))
			(define tag (if (= w 1) 'ir_fConst1 (if (= w 2) 'ir_fConst64 (if (= w 5) 'ir_fAddr 'ir_fTable))))
			(define (FE D) (sApp 'p4cS_fokO (src D) (h D 2) (h D 3) (h D 4) (h D 8) (list 'Lsyl (old-tag tag) (h D 9))))
			(define (ENC D)
				(sApp 'wrW_ltAddR '(La1i bkS_enNat) '(La1i (ax_mp pTheNat (ax_mp pTheNat pMulNat)))
					(list 'Lsyl 'anl (FE D))))
			(define (CA D) (sApp 'p4cK_caLt (h D 1) '(La1i bkS_enNat) (ENC D)))
			(define (immV D)
				(if (= w 5) (list 'Lsyl '(! p4t_immVA L D f v q) (h D 9))
					(if (= w 6) (list 'Lsyl '(! p4t_immVT L D f h e) (h D 9))
						(list 'Lsyl '(! p4cS_fimmC L D f l) (list (if (= w 1) 'orld 'orrd) (h D 9))))))
			(define (xw D)
				(if (>= w 5) (sApp 'p4cP3_immW (h D 1) (list 'Lsyl 'orl (list 'Lsyl 'anr (FE D))) (immV D))
					(list 'Lsyl (if (= w 1) 'bkP3_w1W 'bkP3_w64W) (h D 11))))
			# `a = cz` from the source check of the constant
			(define (immVZ D)
				(list 'iand (immV D)
					(list 'Lmpd
						(sApp (mm1-nth (if (>= w 5) (- w 3) (- w 1)) '(p4cS_fokS1 p4cS_fokS64 p4cS_fokSAddr p4cS_fokSTab))
							(h D 9) (list 'Lsyl 'anr (FE D)))
						(sElim (if (>= w 5) '(v9 s9) '(l9)) '(Lsyl anlr anr)))))
			(define teqF
				(list 'mEqTrd (HS 1 'anr 'anl)
					(list 'mEqTrd (h 1 8)
						(list 'sylc 'ir_pairEq '(La1i mEqId)
							(list 'sylc 'ir_pairEq (h 1 9) (list 'sylc 'ir_pairEq (h 1 10) '(La1i mEqId)))))))
			(define ROP
				(sApp
					(mm1-nth (if (>= w 5) (- w 3) (- w 1))
						'((p4t_rOp0 (ir_pairIsSet ir_czIsSet ir_setIsSet) bkS_shs1)
							(p4t_rOp0 (ir_pairIsSet ir_n1IsSet ir_setIsSet) bkS_shs64)
							(p4t_rOp0 (ir_pairIsSet ir_n8IsSet (ir_pairIsSet ir_setIsSet ir_setIsSet))
								bkS_shsA)
							(p4t_rOp0 (ir_pairIsSet ir_n10IsSet (ir_pairIsSet ir_setIsSet ir_setIsSet))
								bkS_bhsT))) (HS 1 'anl 'anl) (HS 1 'anl 'anr) (if (= w 6) (h 1 10) (h 1 11))
					teqF (HS 1 'anr 'anr)))
			(define (SEG D)
				(sApp 'p4t_segImm (h D 1) (h D 2) (h D 3) (h D 4) (h D 8) (immVZ D) (h D 6) (h D 5) (xw D)))
			(define (WRc D) (list 'mpbird (list 'Lsyl 'p4t_cWr3 (lv D 3)) (list 'Lsyl 'anl (SEG D))))
			(define (mem2 D)
				(sApp 'p4c_wrMem (h D 6) (WRc D) (list 'Lsyl 'anl (CA D)) '(La1i (ax_mp bkS_enNat p4cP2_caNlt))))
			(define NEXT
				(sApp (mm1-nth (if (>= w 5) (- w 3) (- w 1)) '(p4t_immC1 p4t_immC64 p4t_immA p4t_immT))
					(h 3 1) (h 3 3) (h 3 4) (h 3 7) (h 3 8) (list 'Lsyl 'anl (FE 3)) (list 'Lsyl 'anr (FE 3))
					(WRc 3) (h 3 9) (RB 3 'anl 'anl 'anl))) (define (H3 . xs) (mm1-apply-spread lv 5 5 xs))
			(define t3k (list 'mEqTrd (H3 'anr 'anl) (sApp 'p4t_fnextOpS (h 5 3) (h 5 4) (h 5 8))))
			(define st3
				(list 'mpbid (list 'Lsyl 'sem_stCq (sApp 'bkS_demptyEq (H3 'anl 'anr) (HS 5 'anl 'anr)))
					(list 'mpbid (list 'Lsyl 'sem_stCb (list 'Lsyl '(bi1i mSetEq) t3k))
						(list 'mpbid
							(list 'Lsyl 'sem_stCp (sApp 'bkS_demptyEq (H3 'anl 'anl) (HS 5 'anl 'anl)))
							(H3 'anr 'anr))))) (define s3s2 (sApp 'bkS_sstFun st3 (RB 5 'anl 'anl 'anr)))
			(define here2 (list 'Lsyl (list 'mpbid (list 'Lsyl 'p4cSc_hereCs s3s2) (lv 5 4)) 'anl))
			(define NX
				(sApp 'p4c_idxNext (src 6) (h 6 2) (h 6 3) (h 6 4) (list 'orld (list 'Lsyl 'bkS_isOpI (h 6 8)))))
			(define eqK
				(list 'mEqTrd (list 'Lsyl 'p4cLc_k_idx_4 (list 'opsSym (sApp 'p4c_sizeImm (h 6 8) (immVZ 6))))
					(list 'Lsyl 'anl NX)))
			(define seenN
				(list 'mpbird (sApp 'p4t_seenCongSM (lv 6 6) (lv 6 3))
					(list 'mpbid (list 'Lsyl 'p4t_seenCongP (list 'Lsyl 'bkL_addrCong eqK))
						(list 'Lsyl 'anr (SEG 6)))))
			(define NODE
				(sApp 'p4t_mkNode (h 6 1) (h 6 2) (list 'Lsyl 'anl (list 'Lsyl 'anr NX))
					(list 'Lsyl 'anr (list 'Lsyl 'anr NX)) seenN (mem2 6) here2
					(sApp 'p4t_readyStep (h 6 13) (RB 6 'anr))))
			(define OUT2 (list 'mpbid (list 'Lsyl '(!! eal o) (RB 6 'anl 'anr)) (h 6 12)))
			(define IH (list 'mpbid (list 'Lsyl 'p4t_qCong eqK) (h 6 15)))
			(define GOAL
				(list 'Lmpd OUT2
					(list 'Lmpd NODE
						(list 'Lmpd (h 6 14)
							(list 'Lsyl '(!! eal o) (list 'Lsyl '(!! eal s2) (list 'Lsyl '(!! eal c) IH)))))))
			(define B1S
				(sApp 'a64f_bankSet '(La1i ir_setIsSet) '(La1i (bkLc_natSet pZeroNat))
					(list 'Lsyl 'bkLc_natSet (list 'Lsyl 'anl (xw 5)))))
			(sExps nH
				(list 'Lmpd (list 'Lsyl 'p4t_hereState (h 0 7))
					(sElim '(z n t)
						(list 'Lmpd ROP
							(sElim '(g2 s2)
								(list 'Lmpd (list 'Lsyl 'bytes_materialize (list 'Lsyl 'anl (list 'Lsyl 'anl (list 'Lsyl 'anl (list 'Lsyl 'anl (SEG 2)))))) (sElim '(m2) (list 'Lmpd NEXT (sElim '(s3) (list 'Lmpd (list 'Lsyl 'p4t_hereState (lv 4 4)) (sElim '(z3 n3 t3) (list '!! 'opsUse 'b3 B1S GOAL)))))))))))))
		# Templates `const1` and `const64`: the node step
		(theorem F p4t_stepC1
			((L D class) (c0 set) (Y class) (p r set) (bound tr set) (j M T set)
				(bound g w s b m f a k l c o set))
			#"p4c_ok L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> p4f_seen Y p r tr (bk_addr (p4c_idx L j M T mz)) b m -> p4c_mem L D m -> p4c_here L D c0 j M T g w s m -> bk_node L j M T = ir_op f a k -> f = ir_fConst1 l -> a = cz -> word_below word_mod1 l -> ir_out word_V (bk_prog L) s o -> p4t_ready (bk_prog L) c s -> yReach (bk_mach L) c0 c -> p4t_q L D c0 Y p r tr (p4c_idx L j M T u2) -> p4t_goal L D c0 Y p r tr o"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) (p4t-stepI 1)))
		(theorem F p4t_stepC64
			((L D class) (c0 set) (Y class) (p r set) (bound tr set) (j M T set)
				(bound g w s b m f a k l c o set))
			#"p4c_ok L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> p4f_seen Y p r tr (bk_addr (p4c_idx L j M T mz)) b m -> p4c_mem L D m -> p4c_here L D c0 j M T g w s m -> bk_node L j M T = ir_op f a k -> f = ir_fConst64 l -> a = cz -> word_below word_mod64 l -> ir_out word_V (bk_prog L) s o -> p4t_ready (bk_prog L) c s -> yReach (bk_mach L) c0 c -> p4t_q L D c0 Y p r tr (p4c_idx L j M T u2) -> p4t_goal L D c0 Y p r tr o"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) (p4t-stepI 2)))
		(define (p4t-immp kind)
			(let*
				((h (lambda (k) (list 'Lsyl (sH 10 k) 'anll))) (hf '(Lsyl anl anlr)) (aeq '(Lsyl anr anlr))
					(R 'anr) (b (lambda (p) (list 'Lsyl p 'anl))) (c5 (lambda (p) (list 'Lsyl p (sH 5 1))))
					(tag (if (= kind 5) 'ir_catS8 'ir_catS10)))
				(let*
					((inj
							(list 'Lsyl 'ir_pairInj
								(list 'sylc (list 'bkS_fhdEq tag 'ir_catPS 'ir_catPS) (h 9) hf))))
					(let*
						((e1 (list 'opsSym (list 'Lsyl '(bi2i mSetEq) (list 'Lsyl 'anl inj))))
							(e2 (list 'opsSym (list 'Lsyl '(bi2i mSetEq) (list 'Lsyl 'anr inj))))
							(opeq
								(list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq (c5 (h 9)) (list 'sylc 'ir_pairEq (c5 aeq) '(La1i mEqId))))))
						(let* ((parts (list 'Lsyl 'bkS_fblockParts (list 'Lsyl 'anr R))))
							(let*
								((blkv (list 'Lsyl '(!! iex b) (list 'mpbid (list 'Lsyl 'irt_elCong (list 'sylc 'ir_pairEq e1 (list 'sylc 'ir_pairEq e2 '(La1i mEqId)))) (list 'mpbid (list 'Lsyl 'irt_elCong (list 'sylc 'ir_pairEq (list 'Lsyl 'anl parts) (list 'sylc 'ir_pairEq (list 'Lsyl 'anrl parts) (list 'Lsyl 'anrr parts)))) (sApp 'p4cS_fblockIn (list 'Lsyl 'anl (h 1)) (list 'Lsyl 'anl R)))))))
								(let* ((step (list '!! 'iald 'z (list '!! 'iald 'n (list '!! 'iald 't (sExps 5 (if (= kind 5) (sApp 'bkS_srcAddr (sH 5 2) (sH 5 3) (c5 blkv) (list 'mEqTrd (sH 5 4) (list 'mEqTrd (c5 (h 5)) opeq)) (sH 5 5)) (sApp 'bkS_srcTable (sH 5 2) (sH 5 3) (list 'mEqTrd (sH 5 4) (list 'mEqTrd (c5 (h 5)) opeq)) (sH 5 5)))))))) (isY (if (= kind 5) '(ir_pairIsSet ir_catS1 ir_setIsSet) '(ir_pairIsSet ir_catS3 (ir_pairIsSet ir_catS2 ir_setIsSet)))) (y8 '(mEqTrd (Lsyl (bi2i mSetEq) anrl) (Lsyl anr (Lsyl anr anr)))) (fhd13 (list 'bkS_fhd 'ir_catS1 'ir_catS3 'ir_setIsSet 'ir_catPS (sNumNe 1 3))) (fhd31 (list 'bkS_fhd 'ir_catS3 'ir_catS1 '(ir_pairIsSet ir_catS2 ir_setIsSet) 'ir_setIsSet (sNumNe 3 1)))) (let* ((res (sApp 'p4cS_fresI (b (h 5)) (sOr 7 kind (list 'Lsyl (if (= kind 5) '(!! iex v) '(!! iex h)) (list 'Lsyl (if (= kind 5) '(!! iex q) '(!! iex e)) (list 'iand (b (h 9)) 'anr)))))) (ival (if (= kind 5) (list 'mpbird (list 'Lsyl '(ax_mp ir_setIsSet ir_valCode) y8) (list 'mpbird '(Lsyl bkS_sblkCong anl) (list 'Lsyl (b blkv) '(Lsyl anr anr)))) (list 'Lsyl '(ax_mp ir_setIsSet (ax_mp ir_catS2 ir_valTable)) y8))) (decl (if (= kind 5) (list '!! 'iald 'w9 (list '!! 'iald 'e9 (list 'exp (list 'sylc 'absurd (list 'Lsyl fhd13 '(Lsyl anr anl)) 'anr)))) (let* ((ee (list 'Lsyl 'anr (list 'Lsyl '(ax_mp ir_setIsSet (ax_mp ir_setIsSet (ax_mp ir_setIsSet (ax_mp ir_catS2 ir_pairInjC)))) (list 'sylc '(bkS_fhdEq ir_catS3 (ir_pairIsSet ir_catS2 ir_setIsSet) ir_catPS) '(Lsyl anr anl) 'anr)))) (bb (lambda (p) (list 'Lsyl p '(Lsyl anl anl))))) (list '!! 'iald 'w9 (list '!! 'iald 'e9 (list 'exp (list 'Lsyl '(!! iex r) (list 'iand (bb '(Lsyl anl anr)) (list 'iand (list 'mEqTrd (bb '(Lsyl anrl anr)) (bb e1)) (list 'mEqTrd (bb '(Lsyl anrr anr)) (list 'mEqTrd (bb e2) ee))))))))))) (enc (if (= kind 5) '(Lsyl wr_iteT (Lsyl (!! iex q) anr)) (list 'mEqTrd (list 'Lsyl 'wr_iteF (list '!! 'nexd 's9 (list 'Lsyl fhd31 'anr))) (list 'Lsyl 'wr_iteT (list 'Lmpd '(La1i ir_catS2) (list '!! 'eximd 'a8 (list 'exp (list 'Lsyl '(!! iex e) (list 'mEqTrd '(Lsyl anr anl) (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq '(Lsyl ir_eqcom anr) '(La1i mEqId))))))))))))) (let* ((yb (list 'iand res (list 'iand (list 'iand (list 'iand (list '!! 'put 'y8 (list 'exp (list '!! 'put 'x8 (list 'exp (list 'iand '(iand (Lsyl (bi2i mSetEq) anrl) (Lsyl (bi2i mSetEq) anl)) ival))))) decl) (if (= kind 5) (p4t-noMem 1 'ir_setIsSet) (p4t-noMem 3 '(ir_pairIsSet ir_catS2 ir_setIsSet)))) (list 'mpbird (list 'Lsyl 'bkS_fwrCongX enc) (b (h 8))))))) (sExps 10 (list 'Lmpd (sApp (if (= kind 5) 'p4cS_fokSAddr 'p4cS_fokSTab) (sH 10 9) (sH 10 7)) (sElimC (if (= kind 5) '(v1 s1) '(h1 e1)) (if (= kind 5) '(j b) '(r)) (sApp 'p4t_advX (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) step (h 10) (list 'Lmpd (list 'La1i isY) (list '!! 'eximd 'y0 (list 'exp yb))))))))))))))))
		(theorem F p4t_immA ((L D class) (c0 J M T g w s m f a k m2 g2 set) (bound v q s2 set))
			#"p4c_ok L D -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> p4c_here L D c0 J M T g w s m -> bk_node L J M T = ir_op f a k -> paLT (bk_en L J M T) bk_fs -> p4cS_fokC L D J M T f a -> a64_wr m (p4c_ca L (bk_en L J M T)) (p4c_cv L v) m2 -> f = ir_fAddr v q -> zOp v g g2 -> E. s2 p4c_here L D c0 J (bk_fwM M T) (bk_fwT T) g2 w s2 m2"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) (p4t-immp 5)))
		(theorem F p4t_immT ((L D class) (c0 J M T g w s m f a k m2 g2 set) (bound h e s2 set))
			#"p4c_ok L D -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> p4c_here L D c0 J M T g w s m -> bk_node L J M T = ir_op f a k -> paLT (bk_en L J M T) bk_fs -> p4cS_fokC L D J M T f a -> a64_wr m (p4c_ca L (bk_en L J M T)) (p4c_ta L D (bk_tix (p4_old D) h)) m2 -> f = ir_fTable h e -> zOp h g g2 -> E. s2 p4c_here L D c0 J (bk_fwM M T) (bk_fwT T) g2 w s2 m2"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (p4t-immp 6)))
		(theorem F p4t_cvC ((L Xc Yc class)) #"Xc = Yc -> p4c_cv L Xc = p4c_cv L Yc"
			'p4cLc_k_cv_1)
		(theorem F p4t_tixC ((D Xc Yc class)) #"Xc = Yc -> bk_tix D Xc = bk_tix D Yc"
			(mm1-proof (mm1-with-dummies (aux1) (bkLc-cong table:bkLc-tab 'bk_tix 1))))
		(theorem F p4t_taC ((L D Xc Yc class)) #"Xc = Yc -> p4c_ta L D Xc = p4c_ta L D Yc"
			'p4cLc_k_ta_2)
		(define (p4t-immVP sel cong)
			(mm1-lazy
				(let*
					((X '(opsSym (Lsyl (bi2i mSetEq) (Lsyl anl anr)))) (Y '(opsSym (Lsyl (bi2i mSetEq) anl))))
					(mm1-with-dummies (aux1 aux2 aux3)
						(tac-bind
							(tac-bind
								(tac-bind (tac-bind (tac-bind (tac-bind (mm1-call cong X) (lambda (%v398) (tac-return (list 'iand (list 'mEqTrd '(Lsyl anr anr) (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq X Y))) %v398)))) (lambda (%v399) (tac-return (list 'exp %v399)))) (lambda (%v400) (tac-return (list '!! 'put 'y8 %v400)))) (lambda (%v401) (tac-return (list 'exp %v401))))
								(lambda (%v402) (tac-return (list '!! 'put 'x8 %v402))))
							(lambda (%v403) (tac-return (list 'Lsyl sel %v403))))))))
		(theorem F p4t_immVA ((L D class) (f v q set)) #"f = ir_fAddr v q -> p4c_immV L D f (p4c_cv L v)"
			(mm1-proof (p4t-immVP '(Lsyl orl (Lsyl orl orr)) (lambda (X) (list 'Lsyl 'p4t_cvC X)))))
		(theorem F p4t_immVT ((L D class) (f h e set))
			#"f = ir_fTable h e -> p4c_immV L D f (p4c_ta L D (bk_tix (p4_old D) h))"
			(mm1-proof (p4t-immVP '(Lsyl orl orr) (lambda (X) (list 'Lsyl 'p4t_taC (list 'Lsyl 'p4t_tixC X))))))
		# Templates `addr` (a block in the program) and table handle: the node step
		(theorem F p4t_stepAddr
			((L D class) (c0 set) (Y class) (p r set) (bound tr set) (j M T set)
				(bound g w s b m f a k v q vb c o set))
			#"p4c_ok L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> p4f_seen Y p r tr (bk_addr (p4c_idx L j M T mz)) b m -> p4c_mem L D m -> p4c_here L D c0 j M T g w s m -> bk_node L j M T = ir_op f a k -> f = ir_fAddr v q -> a = cz -> E. vb ir_block v q vb e. bk_prog L -> ir_out word_V (bk_prog L) s o -> p4t_ready (bk_prog L) c s -> yReach (bk_mach L) c0 c -> p4t_q L D c0 Y p r tr (p4c_idx L j M T u2) -> p4t_goal L D c0 Y p r tr o"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21) (p4t-stepI 5)))
		(theorem F p4t_stepTab
			((L D class) (c0 set) (Y class) (p r set) (bound tr set) (j M T set)
				(bound g w s b m f a k h e c o set))
			#"p4c_ok L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> p4f_seen Y p r tr (bk_addr (p4c_idx L j M T mz)) b m -> p4c_mem L D m -> p4c_here L D c0 j M T g w s m -> bk_node L j M T = ir_op f a k -> f = ir_fTable h e -> a = cz -> ir_out word_V (bk_prog L) s o -> p4t_ready (bk_prog L) c s -> yReach (bk_mach L) c0 c -> p4t_q L D c0 Y p r tr (p4c_idx L j M T u2) -> p4t_goal L D c0 Y p r tr o"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15) (p4t-stepI 6)))
		# `JRCXZ` fallen through and taken, in implication form
		(theorem F p4t_fallD ((M P R B class))
			#"bk_slot M P (bk_eJrcxz B) -> ~ x_reg R x_rcx = mz -> a64_ins M P R (pAdd P u2) R M"
			(mm1-proof
				(let*
					((F1
							(list 'Lsyl 'anl
								(list 'Lmpd (list 'La1i (bkM-lt 1 10)) (list 'Lmpd (list 'La1i (bkM-nat 1)) '(Lsyl bkM_slotAt anl))))))
					(refine
						(list 'exp
							(list 'Lsyl 'n1f_branchI
								(list 'iand (list 'iand (bkx-at 'anl 0 (list 'La1i (list 'bkMe_e2At0 (bkM-nat 227)))) F1) '(iand (La1i mEqId) (orrd (iand anr (La1i mEqId)))))))))))
		(theorem F p4t_takeD ((M P R B class))
			#"bk_slot M P (bk_eJrcxz B) -> pNat P -> pNat B -> paLT B u80 -> paLT (pAdd (pAdd P u2) B) word_mod64 -> x_reg R x_rcx = mz -> a64_ins M P R (pAdd (pAdd P u2) B) R M"
			(mm1-proof
				(let* ((SL (sH 6 1)) (H (lambda (i) (sH 6 i))))
					(let
						((F1
								(list 'Lsyl 'anl (list 'Lmpd (list 'La1i (bkM-lt 1 10)) (list 'Lmpd (list 'La1i (bkM-nat 1)) (list 'Lsyl 'bkM_slotAt SL))))))
						(let ((CB (list 'mEqTrd (bkx-code SL 1) (list 'Lsyl 'bkMe_e2At1 (H 3)))))
							(let
								((REL (list 'mpbird (list 'bkM_rel8D '(La1i mEqId) CB) (list 'mpbird (sApp 'bkM_rel8Fwd (H 2) (H 3) (H 4) (H 5)) '(La1i mEqId)))))
								(refine (sExps 6 (list 'Lsyl 'n1f_branchI (list 'iand (list 'iand (bkx-at SL 0 (list 'La1i (list 'bkMe_e2At0 (bkM-nat 227)))) F1) (list 'iand '(La1i mEqId) (list 'orld (list 'iand (H 6) REL)))))))))))))
		# `SUB RCX, RAX` with result `V` (the `eq` template) in implication form
		(define p4t-subRE
				(tac-bind (xs-dbody 'a64_sub)
					(lambda (e0)
						(tac-return
							(let* ((e1 (xs-sub (mm1-nth 2 e0) (mm1-nth 1 e0) '(bk_hi x_rax))))
								(xs-sub (mm1-nth 2 e1) (mm1-nth 1 e1) '(bk_lo x_rax)))))))
		(theorem F p4t_subRCD ((M P R V class) (bound d set))
			#"bk_slot M P (bk_eSub x_rax x_rcx) -> x_word V -> a64_wrap (pAdd (x_reg R x_rax) V) = a64_wrap (x_reg R x_rcx) -> E. d (((a64_bit (bk_hi x_rax) /\ a64_low (bk_lo x_rax)) /\ (a64_bit (bk_hi x_rcx) /\ a64_low d)) /\ ((a64_at M P mz (a64_rex (bk_hi x_rax) (bk_hi x_rcx)) /\ a64_at M P u1 (Tb1 (Tb0 (Tb0 (Tb1 u2))))) /\ (a64_at M P u2 (a64_modrm (bk_lo x_rax) d) /\ (pAdd P (Tb1 u1) = pAdd P (Tb1 u1) /\ (a64_arith R (n1f_bank R x_rcx V) (a64_gpr (bk_hi x_rcx) d) (x_reg (n1f_bank R x_rcx V) (a64_gpr (bk_hi x_rcx) d)) /\ (x_word (x_reg (n1f_bank R x_rcx V) (a64_gpr (bk_hi x_rcx) d)) /\ a64_wrap (pAdd (x_reg R (a64_gpr (bk_hi x_rax) (bk_lo x_rax))) (x_reg (n1f_bank R x_rcx V) (a64_gpr (bk_hi x_rcx) d))) = a64_wrap (x_reg R (a64_gpr (bk_hi x_rcx) d))))))))"
			(mm1-proof
				(let*
					((g (list 'bkMe_hiLo (bkM-nat 0) (bkM-lt 0 16)))
						(h (list 'bkMe_hiLo (bkM-nat 1) (bkM-lt 1 16))))
					(let ((GG (list 'La1i (list 'ax_mp g 'anr))))
						(let ((HH (list 'La1i (list 'ax_mp h 'anr))))
							(let ((sl '(Lsyl anl anl)))
								(let ((wv '(Lsyl anr anl))) (let ((nV '(Lsyl anl (Lsyl anr anl)))) (let ((out (list 'mEqTrd (list 'Lsyl 'x_atCong HH) (list 'Lsyl (list 'ax_mp (bkM-nat 1) 'bankValue) nV)))) (let ((arith (list 'mpbird (list 'bkM_arithD 'sem_ceqidd 'sem_ceqidd HH out) (list 'Lsyl (list 'n1f_arithV (bkM-nat 1) (bkM-lt 1 16)) nV)))) (let ((word (list 'mpbird (list 'Lsyl 'hWordCong out) wv))) (let ((eq (list 'mEqTrd (list 'Lsyl 'bkM_wrapCong (list 'Taddeqd (list 'Lsyl 'x_atCong GG) out)) (list 'mEqTrd 'anr (list 'opsSym (list 'Lsyl 'bkM_wrapCong (list 'Lsyl 'x_atCong HH))))))) (letrec ((oct (lambda (k r) (bkx-at sl k (list 'La1i r))))) (let ((body (list 'iand (list 'iand (list 'La1i (list 'ax_mp g 'anl)) (list 'La1i (list 'ax_mp h 'anl))) (list 'iand (list 'iand (oct 0 '(bkMe_e3At0 (bkMe_rexNat bkMe_hiNat bkMe_hiNat))) (oct 1 (list 'bkMe_e3At1 (bkM-nat 41)))) (list 'iand (oct 2 '(bkMe_e3At2 (bkMe_modrmNat bkMe_loNat bkMe_loNat))) (list 'iand '(La1i mEqId) (list 'iand arith (list 'iand word eq)))))))) (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30 aux31 aux32 aux33 aux34 aux35 aux36 aux37 aux38 aux39) (tac-bind (tac-bind (tac-bind (tac-bind p4t-subRE (lambda (%v405) (tac-return (mm1-nth 2 %v405)))) (lambda (%v407) (tac-bind (tac-bind p4t-subRE (lambda (%v406) (tac-return (mm1-nth 1 %v406)))) (lambda (%v408) (tac-return (xs-sub %v407 %v408 '(bk_hi x_rcx))))))) (lambda (%v409) (n1f-dex xic-tab %v409 '((bk_lo x_rcx)) '((La1i (xi_natSet bkMe_loNat))) body))) (lambda (%v410) (tac-return (sExps 3 %v410)))))))))))))))))))
		(theorem F p4t_subRCD2 ((M P R V class) (bound c d set))
			#"bk_slot M P (bk_eSub x_rax x_rcx) -> x_word V -> a64_wrap (pAdd (x_reg R x_rax) V) = a64_wrap (x_reg R x_rcx) -> E. c E. d (((a64_bit (bk_hi x_rax) /\ a64_low (bk_lo x_rax)) /\ (a64_bit c /\ a64_low d)) /\ ((a64_at M P mz (a64_rex (bk_hi x_rax) c) /\ a64_at M P u1 (Tb1 (Tb0 (Tb0 (Tb1 u2))))) /\ (a64_at M P u2 (a64_modrm (bk_lo x_rax) d) /\ (pAdd P (Tb1 u1) = pAdd P (Tb1 u1) /\ (a64_arith R (n1f_bank R x_rcx V) (a64_gpr c d) (x_reg (n1f_bank R x_rcx V) (a64_gpr c d)) /\ (x_word (x_reg (n1f_bank R x_rcx V) (a64_gpr c d)) /\ a64_wrap (pAdd (x_reg R (a64_gpr (bk_hi x_rax) (bk_lo x_rax))) (x_reg (n1f_bank R x_rcx V) (a64_gpr c d))) = a64_wrap (x_reg R (a64_gpr c d))))))))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30 aux31 aux32 aux33 aux34 aux35 aux36 aux37 aux38 aux39 aux40 aux41 aux42 aux43 aux44 aux45 aux46 aux47 aux48 aux49 aux50 aux51 aux52)
					(tac-bind
						(tac-bind p4t-subRE
							(lambda (%v412)
								(n1f-dex xic-tab %v412 '((bk_hi x_rcx)) '((La1i (xi_natSet bkMe_hiNat))) (sApp 'p4t_subRCD (sH 3 1) (sH 3 2) (sH 3 3)))))
						(lambda (%v413) (tac-return (sExps 3 %v413)))))))
		(theorem F p4t_subRD ((M P R V class))
			#"bk_slot M P (bk_eSub x_rax x_rcx) -> x_word V -> a64_wrap (pAdd (x_reg R x_rax) V) = a64_wrap (x_reg R x_rcx) -> a64_ins M P R (pAdd P (Tb1 u1)) (n1f_bank R x_rcx V) M"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30 aux31 aux32 aux33 aux34 aux35 aux36 aux37 aux38 aux39 aux40 aux41 aux42 aux43 aux44 aux45 aux46 aux47)
					(tac-bind
						(tac-bind
							(tac-bind
								(tac-bind (tac-bind (tac-bind (tac-bind (xs-dbody 'a64_sub) (lambda (%v415) (n1f-dex xic-tab %v415 '((bk_hi x_rax) (bk_lo x_rax)) '((La1i (xi_natSet bkMe_hiNat)) (La1i (xi_natSet bkMe_loNat))) (sApp 'p4t_subRCD2 (sH 3 1) (sH 3 2) (sH 3 3))))) (lambda (%v416) (tac-return (list 'orrd %v416)))) (lambda (%v417) (tac-return (list 'orld %v417)))) (lambda (%v418) (tac-return (list 'orrd %v418))))
								(lambda (%v419) (tac-return (list 'iand '(La1i mEqId) %v419))))
							(lambda (%v420) (tac-return (list 'orld %v420))))
						(lambda (%v421) (tac-return (sExps 3 %v421)))))))
		(theorem F p4t_idxLtQ ((L D class) (j M T set) (Q class))
			#"p4c_src L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> pNat Q -> paLT Q (p4c_size L j M T) -> paLT (p4c_idx L j M T Q) (p4c_total L)"
			(mm1-proof
				(let* ((up (lambda (k) (list 'Lsyl (sH 6 k) 'anl))) (qQ '(Lsyl anr anr)))
					(let
						((wq (list 'iand '(Lsyl anl anr) (list 'mpbird (list 'Lsyl 'word_ltCongL qQ) (up 6)))))
						(let ((lt (sApp 'p4c_idxLt (up 1) (up 2) (up 3) (up 4) wq)))
							(refine
								(sExps 6 (list '!! 'opsUseNat 'q (sH 6 5) (list 'mpbid (list 'Lsyl 'word_ltCongL (list 'Lsyl 'p4cLc_k_idx_4 qQ)) (list 'Lsyl 'anr lt))))))))))
		# Template `eq`: `SUB RCX, RAX` leaves `V` with `va + V = vb`; `JRCXZ` skips `mov rax, 0` exactly when `V = 0`
		(define (p4t-qn n) (if (= n 0) 'mz (list 'ms (p4t-qn (- n 1)))))
		(define (p4t-ol n p) (if (= n 0) p (list 'orld (p4t-ol (- n 1) p))))
		(define (p4t-segEq taken)
			(mm1-lazy
				(let ((qn p4t-qn))
					(let ((ol p4t-ol))
						(letrec
							((H (lambda (d i) (if (= d 0) (sH 14 i) (list 'Lsyl (sH 14 i) (mm1-apply-variadic p4t-p (p4t-ls d)))))))
							(letrec ((src (lambda (d) (list 'Lsyl 'anl (H d 1)))))
								(letrec ((SIZE (lambda (d) (sApp 'p4cP3_szEq (H d 5) (H d 6))))) (letrec ((sizeLt (lambda (d q) (mm1-lazy (tac-bind (tac-bind (xs-clt q 7) (lambda (%v674) (tac-return (list 'La1i %v674)))) (lambda (%v675) (tac-return (list 'mpbird (list 'Lsyl 'ordLtCongR (SIZE d)) %v675)))))))) (letrec ((natQ (lambda (q) (mm1-lazy (tac-bind (xs-cnat q) (lambda (%v677) (tac-return (list 'La1i %v677)))))))) (letrec ((QE (lambda (q n) (mm1-lazy (tac-bind (tac-bind (p4t-eq q n) (lambda (%v680) (tac-return (list 'La1i %v680)))) (lambda (%v681) (tac-return (list 'iand %v681 '(La1i mEqId))))))))) (letrec ((INS (lambda (d n) (mm1-lazy (tac-bind (let ((fE (H d 6))) (tac-bind (mm1-call qn n) (lambda (q) (if (= n 0) (mm1-call ol 4 (list 'iand (list 'orrd fE) (list 'orld '(iand (La1i mEqId) (La1i mEqId))))) (if (= n 1) (tac-bind (tac-bind (tac-bind (QE q 'u1) (lambda (%v691) (tac-return (list 'orrd %v691)))) (lambda (%v692) (tac-return (list 'iand (list 'orrd fE) %v692)))) (lambda (%v693) (mm1-call ol 4 %v693))) (tac-bind (tac-bind (if (= n 6) (tac-bind (QE q '(Tb0 (Tb1 u1))) (lambda (%v694) (tac-return (list 'orrd %v694)))) (tac-bind (if (= n 2) (QE q 'u2) (tac-bind (QE q (mm1-nth (- n 3) '((Tb1 u1) u4 (Tb1 u2)))) (lambda (%v695) (tac-return (list 'orrd %v695))))) (lambda (%v696) (mm1-call ol (- 6 n) %v696)))) (lambda (%v697) (tac-return (list 'iand fE %v697)))) (lambda (%v698) (tac-return (list 'orrd %v698))))))))) (lambda (%v699) (tac-return (sApp 'p4cP3_insB (H d 5) %v699)))))))) (letrec ((slot (lambda (d n mem) (mm1-lazy (tac-bind (tac-bind (mm1-call qn n) (lambda (%v705) (natQ %v705))) (lambda (%v707) (tac-bind (tac-bind (mm1-call qn n) (lambda (%v706) (sizeLt d %v706))) (lambda (%v708) (tac-bind (INS d n) (lambda (%v709) (tac-return (sApp 'p4t_slotQ (H d 1) mem (H d 2) (H d 3) (H d 4) %v707 %v708 %v709)))))))))))) (letrec ((nK (lambda (d n) (mm1-lazy (tac-bind (tac-bind (mm1-call qn n) (lambda (%v714) (natQ %v714))) (lambda (%v716) (tac-bind (tac-bind (mm1-call qn n) (lambda (%v715) (sizeLt d %v715))) (lambda (%v717) (tac-return (sApp 'p4t_idxNatQ (src d) (H d 2) (H d 3) (H d 4) %v716 %v717)))))))))) (letrec ((nP (lambda (d n) (mm1-lazy (tac-bind (nK d n) (lambda (%v719) (tac-return (list 'Lsyl 'bk_addrNat %v719)))))))) (letrec ((next (lambda (d n) (mm1-lazy (tac-bind (tac-bind (mm1-call qn n) (lambda (%v723) (natQ %v723))) (lambda (%v724) (tac-bind (nK d n) (lambda (%v725) (tac-return (sApp 'p4t_nextSlot (src d) (H d 2) (H d 3) (H d 4) %v724 %v725)))))))))) (letrec ((moveTo (lambda (d n s) (mm1-lazy (tac-bind (tac-bind (tac-bind (next d n) (lambda (%v729) (tac-return (list 'opsSym %v729)))) (lambda (%v730) (tac-return (list 'Lsyl 'p4t_seenCongP %v730)))) (lambda (%v731) (tac-return (list 'mpbird %v731 s)))))))) (letrec ((binA (lambda (d) (sApp 'p4cP3_binA (src d) (H d 2) (H d 3) (H d 4) (H d 5) (list 'orld (list 'orrd (H d 6))))))) (letrec ((enLe (lambda (d) (sApp 'bkK_asym '(La1i bkS_enNat) (list 'Lsyl 'anl (binA d)))))) (letrec ((XA (lambda (d) (sApp 'p4cK_xaLt (H d 1) (list 'Lsyl 'anrl (binA d)) (enLe d))))) (letrec ((YA (lambda (d) (sApp 'p4cK_xaLt (H d 1) (list 'Lsyl 'anrr (binA d)) (enLe d))))) (letrec ((nva (lambda (d) (list 'Lsyl 'anl (H d 11))))) (letrec ((nvb (lambda (d) (list 'Lsyl 'anl (H d 12))))) (letrec ((nV (lambda (d) (list 'Lsyl 'anl (H d 13))))) (let ((sM '(La1i ir_setIsSet))) (letrec ((R1s (lambda (d) (sApp 'a64f_bankSet '(La1i ir_setIsSet) '(La1i (bkLc_natSet pZeroNat)) (list 'Lsyl 'bkLc_natSet (nva d)))))) (letrec ((R2s (lambda (d) (sApp 'a64f_bankSet (R1s d) (list 'La1i (list 'bkLc_natSet (bkM-nat 1))) (list 'Lsyl 'bkLc_natSet (nvb d)))))) (letrec ((R3s (lambda (d) (sApp 'a64f_bankSet (sApp 'a64f_bankSet (R2s d) '(La1i (xi_natSet tu10)) '(La1i (xi_natSet pZeroNat))) (list 'La1i (list 'xi_natSet (bkM-nat 1))) (list 'Lsyl 'xi_natSet (nV d)))))) (letrec ((R4s (lambda (d) (sApp 'a64f_bankSet (R3s d) '(La1i (xi_natSet pZeroNat)) (list 'La1i (list 'xi_natSet (bkM-nat 1))))))) (letrec ((R5s (lambda (d) (sApp 'a64f_bankSet (R4s d) '(La1i (xi_natSet pZeroNat)) '(La1i (xi_natSet pZeroNat)))))) (letrec ((adv (lambda (d ins n len S W s) (mm1-lazy (tac-bind (tac-bind (tac-bind (nP d n) (lambda (%v735) (tac-return (list 'sylc 'pAddNat %v735 len)))) (lambda (%v736) (tac-return (list 'Lsyl 'bkLc_natSet %v736)))) (lambda (%v737) (tac-return (sApp 'p4t_adv ins %v737 S W s)))))))) (letrec ((pads (lambda (d sl n J N S W s nops) (mm1-lazy (tac-bind (nP d n) (lambda (%v748) (tac-bind (tac-bind (xs-cnat J) (lambda (%v745) (tac-return (list 'La1i %v745)))) (lambda (%v749) (tac-bind (tac-bind (xs-cnat N) (lambda (%v746) (tac-return (list 'La1i %v746)))) (lambda (%v750) (tac-bind (tac-bind (p4t-eq (list 'pAdd J N) 'bk_ten) (lambda (%v747) (tac-return (list 'La1i %v747)))) (lambda (%v751) (tac-return (sApp 'p4t_pads sl %v748 S W %v749 %v750 %v751 nops s)))))))))))))) (let ((low0 (list 'La1i (list 'iani 'pZeroNat (bkM-lt 0 8))))) (let ((low1 (list 'La1i (list 'iani (bkM-nat 1) (bkM-lt 1 8))))) (let ((padAbs '(La1i (!! ax_gen a bk_padAbs)))) (letrec ((NEgt (lambda (a b) (list 'La1i (list 'mt (list 'mpbid '(Lsyl ordLtCongR Lid) (list 'La1i (bkM-lt b a))) (list 'ordIrrefl (bkM-nat b))))))) (letrec ((NEq (lambda (a b) (if (< b a) (NEgt a b) (list 'Lsyl '(con3 Teqcom) (NEgt b a)))))) (letrec ((r2rax (lambda (d) (list 'mEqTrd (sApp 'bkK_movO '(La1i pZeroNat) (sApp 'x_putMove (list 'La1i (bkM-nat 1)) (nvb d)) (NEq 0 1)) (sApp 'bankValue '(La1i pZeroNat) (nva d)))))) (letrec ((r2rcx (lambda (d) (sApp 'bankValue (list 'La1i (bkM-nat 1)) (nvb d))))) (letrec ((SUMR (lambda (d) (list 'mEqTrd (list 'Lsyl 'bkM_wrapCong (list 'Taddeqd (r2rax d) '(La1i mEqId))) (list 'mEqTrd (H d 14) (list 'mEqTrd (list 'opsSym (sApp 'bkM_wrapId (nvb d) (list 'Lsyl 'anr (H d 12)))) (list 'opsSym (list 'Lsyl 'bkM_wrapCong (r2rcx d))))))))) (letrec ((s4 (lambda (d) (mm1-lazy (tac-bind (tac-bind (slot d 0 (H d 7)) (lambda (%v770) (tac-return (sApp 'p4t_loadD %v770 low0 (list 'Lsyl 'anl (XA d)) (list 'Lsyl 'anr (XA d)) (nva d) (H d 9))))) (lambda (ld0) (tac-bind (tac-bind (tac-bind (slot d 0 (H d 7)) (lambda (%v771) (tac-bind (adv d ld0 0 '(La1i tu8) (R1s d) sM (H d 8)) (lambda (%v772) (pads d %v771 0 'u8 'u2 (R1s d) sM %v772 padAbs))))) (lambda (%v773) (moveTo d 0 %v773))) (lambda (s1) (tac-bind (tac-bind (slot d 1 (H d 7)) (lambda (%v774) (tac-return (sApp 'p4t_loadD %v774 low1 (list 'Lsyl 'anl (YA d)) (list 'Lsyl 'anr (YA d)) (nvb d) (H d 10))))) (lambda (ld1) (tac-bind (tac-bind (tac-bind (slot d 1 (H d 7)) (lambda (%v775) (tac-bind (adv d ld1 1 '(La1i tu8) (R2s d) sM s1) (lambda (%v776) (pads d %v775 1 'u8 'u2 (R2s d) sM %v776 padAbs))))) (lambda (%v777) (moveTo d 1 %v777))) (lambda (s2) (tac-bind (tac-bind (slot d 2 (H d 7)) (lambda (%v778) (tac-return (sApp 'p4t_subRD %v778 (H d 13) (SUMR d))))) (lambda (sb) (tac-bind (tac-bind (tac-bind (slot d 2 (H d 7)) (lambda (%v781) (tac-bind (tac-bind (tac-bind (xs-cnat '(Tb1 u1)) (lambda (%v779) (tac-return (list 'La1i %v779)))) (lambda (%v780) (adv d sb 2 %v780 (R3s d) sM s2))) (lambda (%v782) (pads d %v781 2 '(Tb1 u1) '(Tb1 (Tb1 u1)) (R3s d) sM %v782 '(La1i (!! ax_gen a bk_padE3))))))) (lambda (%v783) (moveTo d 2 %v783))) (lambda (s3) (tac-bind (tac-bind (slot d 3 (H d 7)) (lambda (%v784) (tac-return (sApp 'p4t_moveD %v784 '(La1i pZeroNat) (list 'La1i (bkM-lt 0 16)) (list 'La1i (bkM-nat 1)))))) (lambda (mv) (tac-bind (tac-bind (tac-bind (xs-cnat 'bk_ten) (lambda (%v785) (tac-return (list 'La1i %v785)))) (lambda (%v786) (adv d mv 3 %v786 (R4s d) sM s3))) (lambda (%v787) (moveTo d 3 %v787))))))))))))))))))))) (letrec ((rcxV (lambda (d) (list 'mEqTrd (sApp 'bkK_movO (list 'La1i (bkM-nat 1)) (sApp 'x_putMove '(La1i pZeroNat) (list 'La1i (bkM-nat 1))) (NEq 1 0)) (sApp 'bankValue (list 'La1i (bkM-nat 1)) (nV d)))))) (letrec ((eq6 (lambda (d) (mm1-lazy (tac-bind (tac-bind (nP d 4) (lambda (%v809) (tac-bind (tac-bind (xs-cnat '(Tb0 (Tb1 u4))) (lambda (%v808) (tac-return (list 'La1i %v808)))) (lambda (%v810) (tac-return (list 'Daddass %v809 '(La1i tu2) %v810)))))) (lambda (%v826) (tac-bind (tac-bind (tac-bind (tac-bind (p4t-eq '(pAdd u2 (Tb0 (Tb1 u4))) '(pAdd bk_ten bk_ten)) (lambda (%v811) (tac-return (list 'La1i %v811)))) (lambda (%v812) (tac-return (list 'Lsyl 'Taddeq2 %v812)))) (lambda (%v824) (tac-bind (tac-bind (tac-bind (tac-bind (nP d 4) (lambda (%v815) (tac-bind (tac-bind (xs-cnat 'bk_ten) (lambda (%v813) (tac-return (list 'La1i %v813)))) (lambda (%v816) (tac-bind (tac-bind (xs-cnat 'bk_ten) (lambda (%v814) (tac-return (list 'La1i %v814)))) (lambda (%v817) (tac-return (list 'Daddass %v815 %v816 %v817)))))))) (lambda (%v818) (tac-return (list 'opsSym %v818)))) (lambda (%v822) (tac-bind (tac-bind (tac-bind (next d 4) (lambda (%v819) (tac-return (list 'Lsyl 'Taddeq1 %v819)))) (lambda (%v820) (tac-bind (next d 5) (lambda (%v821) (tac-return (list 'mEqTrd %v820 %v821)))))) (lambda (%v823) (tac-return (list 'mEqTrd %v822 %v823)))))) (lambda (%v825) (tac-return (list 'mEqTrd %v824 %v825)))))) (lambda (%v827) (tac-return (list 'mEqTrd %v826 %v827)))))))))) (letrec ((END (lambda (d) (mm1-lazy (tac-bind (tac-bind (nK d 6) (lambda (%v844) (tac-bind (tac-bind (tac-bind (mm1-call qn 6) (lambda (%v840) (natQ %v840))) (lambda (%v842) (tac-bind (tac-bind (mm1-call qn 6) (lambda (%v841) (sizeLt d %v841))) (lambda (%v843) (tac-return (sApp 'p4t_idxLtQ (src d) (H d 2) (H d 3) (H d 4) %v842 %v843)))))) (lambda (%v845) (tac-return (sApp 'p4cK_ripLt (H d 1) %v844 %v845 '(La1i pZeroNat) (list 'La1i (bkM-lt 0 10)))))))) (lambda (RL) (tac-bind (tac-bind (tac-bind (eq6 d) (lambda (%v848) (tac-bind (tac-bind (tac-bind (nP d 6) (lambda (%v846) (tac-return (list 'Dadd02 %v846)))) (lambda (%v847) (tac-return (list 'opsSym %v847)))) (lambda (%v849) (tac-return (list 'mEqTrd %v848 %v849)))))) (lambda (%v850) (tac-return (list 'Lsyl 'word_ltCongL %v850)))) (lambda (%v851) (tac-return (list 'mpbird %v851 (list 'Lsyl 'anr (sApp 'bkK_31w (list 'Lsyl 'anl RL) (list 'Lsyl 'anr RL))))))))))))) (letrec ((s6T (lambda (d) (mm1-lazy (tac-bind (tac-bind (slot d 4 (H d 7)) (lambda (%v867) (tac-bind (nP d 4) (lambda (%v868) (tac-bind (tac-bind (xs-cnat '(Tb0 (Tb1 u4))) (lambda (%v866) (tac-return (list 'La1i %v866)))) (lambda (%v869) (tac-bind (END d) (lambda (%v870) (tac-return (sApp 'p4t_takeD %v867 %v868 %v869 (list 'La1i (bkM-lt 18 128)) %v870 (list 'mEqTrd (rcxV d) 'anr))))))))))) (lambda (tk) (tac-bind (tac-bind (tac-bind (eq6 d) (lambda (%v871) (tac-return (list 'opsSym %v871)))) (lambda (%v872) (tac-return (list 'Lsyl 'p4t_seenCongP %v872)))) (lambda (%v878) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (nP d 4) (lambda (%v873) (tac-return (list 'sylc 'pAddNat %v873 '(La1i tu2))))) (lambda (%v874) (tac-return (list 'Lsyl 'bkS_TaddNat %v874)))) (lambda (%v875) (tac-return (list 'Lsyl 'bkLc_natSet %v875)))) (lambda (%v876) (tac-bind (s4 d) (lambda (%v877) (tac-return (sApp 'p4t_adv tk %v876 (R4s d) sM %v877)))))) (lambda (%v879) (tac-return (list 'mpbird %v878 %v879)))))))))))) (letrec ((s6F (lambda (d) (mm1-lazy (tac-bind (tac-bind (slot d 4 (H d 7)) (lambda (%v889) (tac-return (sApp 'p4t_fallD %v889 (list 'mpbird (list 'noteqd (list 'Lsyl 'Teqeq1 (rcxV d))) 'anr))))) (lambda (fl) (tac-bind (tac-bind (tac-bind (slot d 4 (H d 7)) (lambda (%v891) (tac-bind (tac-bind (s4 d) (lambda (%v890) (adv d fl 4 '(La1i tu2) (R4s d) sM %v890))) (lambda (%v892) (pads d %v891 4 'u2 'u8 (R4s d) sM %v892 '(La1i (!! ax_gen a bk_padE2))))))) (lambda (%v893) (moveTo d 4 %v893))) (lambda (s5) (tac-bind (tac-bind (slot d 5 (H d 7)) (lambda (%v894) (tac-return (sApp 'p4t_moveD %v894 '(La1i pZeroNat) (list 'La1i (bkM-lt 0 16)) '(La1i pZeroNat))))) (lambda (mv) (tac-bind (tac-bind (tac-bind (xs-cnat 'bk_ten) (lambda (%v895) (tac-return (list 'La1i %v895)))) (lambda (%v896) (adv d mv 5 %v896 (R5s d) sM s5))) (lambda (%v897) (moveTo d 5 %v897))))))))))))) (letrec ((ENC (lambda (d) (sApp 'wrW_ltAddR '(La1i bkS_enNat) '(La1i (ax_mp pTheNat (ax_mp pTheNat pMulNat))) (list 'Lsyl 'anl (binA d)))))) (letrec ((CA (lambda (d) (sApp 'p4cK_caLt (H d 1) '(La1i bkS_enNat) (ENC d))))) (letrec ((tail (lambda (cv s6 Rs rax) (mm1-lazy (let ((XW (list 'La1i (list 'iani (bkM-nat cv) (bkM-lt cv 18446744073709551616))))) (let ((WR0 (sApp 'p4t_storeW (H 1 1) (H 1 7) '(La1i bkS_enNat) (ENC 1) XW))) (let ((WR (list 'Lsyl WR0 'anl))) (let ((WR3 (list 'mpbid (list 'bkM_wrD '(La1i mEqId) '(La1i mEqId) (list 'opsSym rax)) WR))) (let ((mem2 (sApp 'p4c_wrMem (H 2 7) (list 'mpbird '(Lsyl p4t_cWr3 anr) WR) (list 'Lsyl 'anl (CA 2)) '(La1i (ax_mp bkS_enNat p4cP2_caNlt))))) (tac-bind (tac-bind (slot 2 6 (H 2 7)) (lambda (%v908) (tac-return (sApp 'p4t_storeD %v908 low0 (list 'Lsyl 'anl (CA 2)) (list 'Lsyl 'anr (CA 2)) WR3)))) (lambda (st) (tac-bind (tac-bind (adv 2 st 6 '(La1i tu8) Rs '(Lsyl (!! iex w2) anr) (list 'Lsyl s6 'anl)) (lambda (%v909) (tac-return (list 'mpbird (sApp 'p4t_seenCongSM '(La1i mEqId) 'anr) %v909)))) (lambda (stw) (tac-bind (tac-bind (tac-bind (slot 2 6 mem2) (lambda (%v910) (pads 2 %v910 6 'u8 'u2 Rs sM stw padAbs))) (lambda (%v911) (moveTo 2 6 %v911))) (lambda (s7) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call qn 7) (lambda (%v912) (p4t-eq '(Tb1 (Tb1 u1)) %v912))) (lambda (%v913) (tac-return (list 'La1i %v913)))) (lambda (%v914) (tac-return (list 'Lsyl 'p4cLc_k_idx_4 %v914)))) (lambda (%v915) (tac-return (list 'Lsyl 'bkL_addrCong %v915)))) (lambda (%v916) (tac-return (list 'Lsyl 'p4t_seenCongP %v916)))) (lambda (%v917) (tac-return (list 'mpbird %v917 s7)))) (lambda (s7u) (tac-return (list 'Lmpd (list 'Lsyl 'bytes_materialize (list 'Lsyl 'anl (list 'Lsyl 'anl (list 'Lsyl 'anl WR0)))) (sElim '(w2) (list 'iand WR (list 'mpbid (sApp 'p4t_seenCongSM '(La1i mEqId) 'anr) s7u)))))))))))))))))))))) (tac-bind (if (mm1-truthy taken) (tac-bind (s6T 1) (lambda (%v918) (tail 1 %v918 (R4s 2) (sApp 'bankValue '(La1i pZeroNat) (list 'La1i (bkM-nat 1)))))) (tac-bind (s6F 1) (lambda (%v919) (tail 0 %v919 (R5s 2) (sApp 'bankValue '(La1i pZeroNat) '(La1i pZeroNat)))))) (lambda (%v920) (tac-return (sExps 15 %v920))))))))))))))))))))))))))))))))))))))))))))))))))))
		(theorem F p4t_segEqT
			((L D Y class) (p r set) (bound tr set) (j M T b m va vb V set) (bound f x y k set))
			#"p4c_ok L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> bk_node L j M T = ir_op f (ir_l2 x y) k -> f = ir_fEq64 -> p4c_mem L D m -> p4f_seen Y p r tr (bk_addr (p4c_idx L j M T mz)) b m -> a64_rd m (p4c_xa L (bk_en L j M T) x) va -> a64_rd m (p4c_xa L (bk_en L j M T) y) vb -> x_word va -> x_word vb -> x_word V -> a64_wrap (pAdd va V) = vb -> V = mz -> a64_wr m (p4c_ca L (bk_en L j M T)) u1 (seq_write m (p4cM_off L (bk_en L j M T)) (wr_le64 u1) u8) /\ p4f_seen Y p r tr (bk_addr (p4c_idx L j M T (Tb1 (Tb1 u1)))) (x_put (n1f_bank (x_put (x_put b x_rax va) x_rcx vb) x_rcx V) x_rax u1) (seq_write m (p4cM_off L (bk_en L j M T)) (wr_le64 u1) u8)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30 aux31 aux32 aux33 aux34 aux35 aux36) (p4t-segEq #true))))
		(theorem F p4t_segEqF
			((L D Y class) (p r set) (bound tr set) (j M T b m va vb V set) (bound f x y k set))
			#"p4c_ok L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> bk_node L j M T = ir_op f (ir_l2 x y) k -> f = ir_fEq64 -> p4c_mem L D m -> p4f_seen Y p r tr (bk_addr (p4c_idx L j M T mz)) b m -> a64_rd m (p4c_xa L (bk_en L j M T) x) va -> a64_rd m (p4c_xa L (bk_en L j M T) y) vb -> x_word va -> x_word vb -> x_word V -> a64_wrap (pAdd va V) = vb -> ~ V = mz -> a64_wr m (p4c_ca L (bk_en L j M T)) mz (seq_write m (p4cM_off L (bk_en L j M T)) (wr_le64 mz) u8) /\ p4f_seen Y p r tr (bk_addr (p4c_idx L j M T (Tb1 (Tb1 u1)))) (x_put (x_put (n1f_bank (x_put (x_put b x_rax va) x_rcx vb) x_rcx V) x_rax u1) x_rax mz) (seq_write m (p4cM_off L (bk_en L j M T)) (wr_le64 mz) u8)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30 aux31 aux32 aux33 aux34 aux35 aux36) (p4t-segEq #false))))
		(define (p4t-stepE taken)
			(define h
				(lambda (D i)
					(if (= D 0) (sH 17 i) (list 'Lsyl (sH 17 i) (mm1-apply-variadic p4t-p (p4t-ls D))))))
			(define lv (lambda (D j . xs) (mm1-apply-variadic p4t-lv D j xs)))
			(define (src D) (list 'Lsyl 'anl (h D 1)))
			(define (binA D)
				(sApp 'p4cP3_binA (src D) (h D 2) (h D 3) (h D 4) (h D 8) (list 'orld (list 'orrd (h D 9)))))
			(define (wbA D) (list 'Lsyl 'p4cS_fvalW64 (lv D 1 'anr 'anl)))
			(define (wbB D) (list 'Lsyl 'p4cS_fvalW64 (lv D 2 'anr 'anl)))
			(define (rdV D i)
				(list 'mpbid '(bkM_rdD sem_ceqidd sem_ceqidd (La1i p4cS_encW64)) (lv D i 'anr 'anr)))
			(define (nv wb) (list 'Lsyl 'anl (list 'Lsyl 'bkP3_w64W wb)))
			(define (lw wb) (list 'Lsyl 'anr (list 'Lsyl 'bkP3_w64W wb)))
			(define (HS D . xs) (mm1-apply-spread lv D 3 xs))
			(define teqF
				(list 'mEqTrd (HS 3 'anr 'anl)
					(list 'mEqTrd (h 3 8)
						(list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq (h 3 9) '(La1i mEqId))))))
			(define ROP
				(sApp '(p4t_rOp2 (ir_pairIsSet ir_n2IsSet ir_czIsSet) bkS_shcEq bkS_shsEq) (HS 3 'anl 'anl)
					(HS 3 'anl 'anr) (lv 3 1 'anl) (lv 3 2 'anl) (wbA 3) (wbB 3) teqF (HS 3 'anr 'anr)))
			(define (RB D . xs) (mm1-apply-spread lv D 4 xs))
			(define (xwV D)
				(list 'Lsyl 'bkP3_w64W (list 'Lsyl 'anr (list 'Lsyl 'anl (list 'Lsyl 'anl (h D 16))))))
			(define (wrapV D) (sApp 'bkM_wrapEq (list 'iand (nv (wbB D)) (list 'Lsyl 'anr (h D 16)))))
			(define (SEG D)
				(sApp (if (mm1-truthy taken) 'p4t_segEqT 'p4t_segEqF) (h D 1) (h D 2) (h D 3) (h D 4) (h D 8)
					(h D 9) (h D 6) (h D 5) (rdV D 1) (rdV D 2) (list 'Lsyl 'bkP3_w64W (wbA D))
					(list 'Lsyl 'bkP3_w64W (wbB D)) (xwV D) (wrapV D) (h D 17)))
			(define (VEQ D)
				(list 'mEqTrd (list 'opsSym (sApp 'bkM_wrapId (nv (wbA D)) (lw (wbA D))))
					(list 'mEqTrd
						(list 'Lsyl 'bkM_wrapCong
							(list 'opsSym
								(list 'mEqTrd (list 'Lsyl 'Taddeq2 (h D 17)) (list 'Dadd02 (nv (wbA D))))))
						(wrapV D))))
			(define (NE D)
				(let* ((U (lambda (p) (list 'Lsyl p 'anl))))
					(list 'mtd (h D 17)
						(list 'exp
							(list 'opsSym
								(sApp 'bkS_fRsub '(La1i entryZeroWord) (list 'mEqTrd (list 'Lsyl 'bkM_wrapCong (list 'Dadd02 (U (nv (wbA D))))) (list 'mEqTrd (sApp 'bkM_wrapId (U (nv (wbA D))) (U (lw (wbA D)))) 'anr)) (U (h D 16))))))))
			(define (CvEq D)
				(let* ((Q (RB D 'anl 'anl 'anl)))
					(if (mm1-truthy taken)
						(list 'mEqTrd '(La1i p4t_u1c1)
							(list 'opsSym
								(list 'Lmpd Q (list 'eord '(exp (Lsyl anr anr)) (list 'exp (list 'sylc 'absurd '(Lsyl anl anr) (list 'Lsyl (VEQ D) 'anl)))))))
						(list 'mEqTrd '(La1i bkS_LmzCz)
							(list 'opsSym
								(list 'Lmpd Q (list 'eord (list 'exp (list 'sylc 'absurd (list 'Lsyl (NE D) 'anl) '(Lsyl anl anr))) '(exp (Lsyl anr anr)))))))))
			(define (ENC D)
				(sApp 'wrW_ltAddR '(La1i bkS_enNat) '(La1i (ax_mp pTheNat (ax_mp pTheNat pMulNat)))
					(list 'Lsyl 'anl (binA D))))
			(define (CA D) (sApp 'p4cK_caLt (h D 1) '(La1i bkS_enNat) (ENC D)))
			(define (WRc D)
				(list 'mpbird (list 'Lsyl 'p4t_cWr3 (lv D 5))
					(list 'mpbid (list 'bkM_wrD '(La1i mEqId) '(La1i mEqId) (CvEq D))
						(list 'Lsyl 'anl (SEG D)))))
			(define (mem2 D)
				(sApp 'p4c_wrMem (h D 6) (WRc D) (list 'Lsyl 'anl (CA D)) '(La1i (ax_mp bkS_enNat p4cP2_caNlt))))
			(define NEXT
				(sApp 'p4t_binE (h 5 1) (h 5 3) (h 5 4) (h 5 7) (h 5 8) (list 'Lsyl 'anl (binA 5))
					(lv 5 1 'anl) (lv 5 2 'anl) (wbA 5) (wbB 5) (h 5 9) (RB 5 'anl 'anl 'anl) (WRc 5)
					(RB 5 'anl 'anl 'anr))) (define (H3 . xs) (mm1-apply-spread lv 7 7 xs))
			(define t3k (list 'mEqTrd (H3 'anr 'anl) (sApp 'p4t_fnextOp (h 7 3) (h 7 4) (h 7 8))))
			(define st3
				(list 'mpbid (list 'Lsyl 'sem_stCq (sApp 'bkS_demptyEq (H3 'anl 'anr) (HS 7 'anl 'anr)))
					(list 'mpbid (list 'Lsyl 'sem_stCb (list 'Lsyl '(bi1i mSetEq) t3k))
						(list 'mpbid
							(list 'Lsyl 'sem_stCp (sApp 'bkS_demptyEq (H3 'anl 'anl) (HS 7 'anl 'anl)))
							(H3 'anr 'anr))))) (define s3s2 (sApp 'bkS_sstFun st3 (RB 7 'anl 'anr 'anl)))
			(define here2 (list 'Lsyl (list 'mpbid (list 'Lsyl 'p4cSc_hereCs s3s2) (lv 7 6)) 'anl))
			(define NX
				(sApp 'p4c_idxNext (src 8) (h 8 2) (h 8 3) (h 8 4)
					(list 'orld (list 'Lsyl 'p4t_isOpL2 (h 8 8)))))
			(define eqK
				(list 'mEqTrd (list 'Lsyl 'p4cLc_k_idx_4 (list 'opsSym (sApp 'p4cP3_szEq (h 8 8) (h 8 9))))
					(list 'Lsyl 'anl NX)))
			(define seenN
				(list 'mpbird (sApp 'p4t_seenCongSM (lv 8 8) (lv 8 5))
					(list 'mpbid (list 'Lsyl 'p4t_seenCongP (list 'Lsyl 'bkL_addrCong eqK))
						(list 'Lsyl 'anr (SEG 8)))))
			(define NODE
				(sApp 'p4t_mkNode (h 8 1) (h 8 2) (list 'Lsyl 'anl (list 'Lsyl 'anr NX))
					(list 'Lsyl 'anr (list 'Lsyl 'anr NX)) seenN (mem2 8) here2
					(sApp 'p4t_readyStep (h 8 11) (RB 8 'anr 'anl))))
			(define OUT2 (list 'mpbid (list 'Lsyl '(!! eal o) (RB 8 'anl 'anr 'anr)) (h 8 10)))
			(define IH (list 'mpbid (list 'Lsyl 'p4t_qCong eqK) (h 8 13)))
			(define GOAL
				(list 'Lmpd OUT2
					(list 'Lmpd NODE
						(list 'Lmpd (h 8 12)
							(list 'Lsyl '(!! eal o) (list 'Lsyl '(!! eal s2) (list 'Lsyl '(!! eal c) IH)))))))
			(define R4S
				(let* ((nva (nv (wbA 7))) (nvb (nv (wbB 7))))
					(sApp 'a64f_bankSet
						(sApp 'a64f_bankSet
							(sApp 'a64f_bankSet
								(sApp 'a64f_bankSet (sApp 'a64f_bankSet '(La1i ir_setIsSet) '(La1i (bkLc_natSet pZeroNat)) (list 'Lsyl 'bkLc_natSet nva)) (list 'La1i (list 'bkLc_natSet (bkM-nat 1))) (list 'Lsyl 'bkLc_natSet nvb))
								'(La1i (xi_natSet tu10)) '(La1i (xi_natSet pZeroNat)))
							(list 'La1i (list 'xi_natSet (bkM-nat 1)))
							(list 'Lsyl 'xi_natSet (list 'Lsyl 'anl (xwV 7)))) '(La1i (xi_natSet pZeroNat))
						(list 'La1i (list 'xi_natSet (bkM-nat 1))))))
			(define RS
				(if (mm1-truthy taken) R4S
					(sApp 'a64f_bankSet R4S '(La1i (xi_natSet pZeroNat)) '(La1i (xi_natSet pZeroNat)))))
			(sExps 17
				(list 'Lmpd (h 0 14)
					(list 'exp
						(list 'Lmpd (h 1 15)
							(list 'exp
								(list 'Lmpd (list 'Lsyl 'p4t_hereState (h 2 7)) (sElim '(z n t) (list 'Lmpd ROP (sElim '(c9 g2 s2) (list 'Lmpd (list 'Lsyl 'bytes_materialize (list 'Lsyl 'anl (list 'Lsyl 'anl (list 'Lsyl 'anl (list 'Lsyl 'anl (SEG 4)))))) (sElim '(m2) (list 'Lmpd NEXT (sElim '(s3) (list 'Lmpd (list 'Lsyl 'p4t_hereState (lv 6 6)) (sElim '(z3 n3 t3) (list '!! 'opsUse 'b3 RS GOAL)))))))))))))))))
		(theorem F p4t_stepEqT
			((L D class) (c0 set) (Y class) (p r set) (bound tr set) (j M T set)
				(bound g w s b m f x y k c o va vb V set))
			#"p4c_ok L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> p4f_seen Y p r tr (bk_addr (p4c_idx L j M T mz)) b m -> p4c_mem L D m -> p4c_here L D c0 j M T g w s m -> bk_node L j M T = ir_op f (ir_l2 x y) k -> f = ir_fEq64 -> ir_out word_V (bk_prog L) s o -> p4t_ready (bk_prog L) c s -> yReach (bk_mach L) c0 c -> p4t_q L D c0 Y p r tr (p4c_idx L j M T (Tb1 (Tb1 u1))) -> ir_look g x va /\ (p4c_val L D (ir_tWord ir_w64) va /\ a64_rd m (p4c_xa L (bk_en L j M T) x) (p4c_enc L D (ir_tWord ir_w64) va)) -> ir_look g y vb /\ (p4c_val L D (ir_tWord ir_w64) vb /\ a64_rd m (p4c_xa L (bk_en L j M T) y) (p4c_enc L D (ir_tWord ir_w64) vb)) -> word_subAt word_mod64 vb va V -> V = mz -> p4t_goal L D c0 Y p r tr o"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13) (p4t-stepE #true)))
		(theorem F p4t_stepEqF
			((L D class) (c0 set) (Y class) (p r set) (bound tr set) (j M T set)
				(bound g w s b m f x y k c o va vb V set))
			#"p4c_ok L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> p4f_seen Y p r tr (bk_addr (p4c_idx L j M T mz)) b m -> p4c_mem L D m -> p4c_here L D c0 j M T g w s m -> bk_node L j M T = ir_op f (ir_l2 x y) k -> f = ir_fEq64 -> ir_out word_V (bk_prog L) s o -> p4t_ready (bk_prog L) c s -> yReach (bk_mach L) c0 c -> p4t_q L D c0 Y p r tr (p4c_idx L j M T (Tb1 (Tb1 u1))) -> ir_look g x va /\ (p4c_val L D (ir_tWord ir_w64) va /\ a64_rd m (p4c_xa L (bk_en L j M T) x) (p4c_enc L D (ir_tWord ir_w64) va)) -> ir_look g y vb /\ (p4c_val L D (ir_tWord ir_w64) vb /\ a64_rd m (p4c_xa L (bk_en L j M T) y) (p4c_enc L D (ir_tWord ir_w64) vb)) -> word_subAt word_mod64 vb va V -> ~ V = mz -> p4t_goal L D c0 Y p r tr o"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13) (p4t-stepE #false)))
		# Template `eq`: the node step, by the frame values and the native difference, then the 2 native paths
		(theorem F p4t_stepEq
			((L D class) (c0 set) (Y class) (p r set) (bound tr set) (j M T set)
				(bound g w s b m f x y k c o set))
			#"p4c_ok L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> p4f_seen Y p r tr (bk_addr (p4c_idx L j M T mz)) b m -> p4c_mem L D m -> p4c_here L D c0 j M T g w s m -> bk_node L j M T = ir_op f (ir_l2 x y) k -> f = ir_fEq64 -> ir_out word_V (bk_prog L) s o -> p4t_ready (bk_prog L) c s -> yReach (bk_mach L) c0 c -> p4t_q L D c0 Y p r tr (p4c_idx L j M T (Tb1 (Tb1 u1))) -> p4t_goal L D c0 Y p r tr o"
			(mm1-proof
				(let*
					((h
							(lambda (d i)
								(if (= d 0) (sH 13 i) (list 'Lsyl (sH 13 i) (mm1-apply-variadic p4t-p (p4t-ls d)))))))
					(letrec
						((binA
								(lambda (d) (sApp 'p4cP3_binA (list 'Lsyl 'anl (h d 1)) (h d 2) (h d 3) (h d 4) (h d 8) (list 'orld (list 'orrd (h d 9)))))))
						(letrec ((W (lambda (v) (list 'Lsyl 'p4cS_fvalW64 (p4t-at v 'anr 'anl)))))
							(letrec
								((br (lambda (th) (mm1-apply-variadic sApp th (sCat (map (lambda (i) (h 4 i)) '(1 2 3 4 5 6 7 8 9 10 11 12 13)) (list (p4t-at 3) (p4t-at 2) (p4t-at 1) 'anr))))))
								(refine (sExps 13 (list 'Lmpd (sApp 'p4c_hereArg (h 0 7) (list 'Lsyl 'anrl (binA 0))) (sElim '(va) (list 'Lmpd (sApp 'p4c_hereArg (h 1 7) (list 'Lsyl 'anrr (binA 1))) (sElim '(vb) (list 'Lmpd (list 'Lsyl 'bkS_shcSub (list 'iand (W 0) (W 1))) (sElim '(V) (list 'casesd (list 'exp (br 'p4t_stepEqT)) (list 'exp (br 'p4t_stepEqF)))))))))))))))))
		# `JMP RCX` in implication form, and the branch step of YAIR in constructor form
		(theorem F p4t_jmpD ((M P R class)) #"bk_slot M P bk_eJmp -> a64_ins M P R (x_reg R x_rcx) R M"
			(list 'Lsyl 'n1f_jumpI
				(list 'iand
					(list 'iand (bkx-at 'Lid 0 (list 'La1i (list 'bkMe_e2At0 (bkM-nat 255))))
						(bkx-at 'Lid 1 (list 'La1i (list 'bkMe_e2At1 (bkM-nat 225)))))
					'(iand (La1i mEqId) (La1i mEqId)))))
		(theorem F p4t_sBr1 ((V P class) (p b g w q s i k1 k2 set) (bound v d set))
			#"ir_state p b g w q s -> zEmpty p -> b = ir_br i k1 k2 -> ir_look g i v -> wNum V c1 c1 v -> E. d (ir_state p k1 g w q d /\ ir_step V P s d)"
			(sExps 5
				(list 'Lmpd '(La1i ir_stateExists)
					(list '!! 'eximd 'd
						(list 'exp
							(list 'iand 'anr (list 'mpbird (sApp 'ir_stepBr '(Lsyl anl (Lsyl anl (Lsyl anl (Lsyl anl anl)))) '(Lsyl anr (Lsyl anl (Lsyl anl (Lsyl anl anl)))) '(Lsyl anr (Lsyl anl (Lsyl anl anl)))) (list 'Lsyl '(!! iex v) '(iand (Lsyl anr (Lsyl anl anl)) (orld (iand (Lsyl anr anl) anr)))))))))))
		(theorem F p4t_sBr0 ((V P class) (p b g w q s i k1 k2 set) (bound v d set))
			#"ir_state p b g w q s -> zEmpty p -> b = ir_br i k1 k2 -> ir_look g i v -> wNum V c1 cz v -> E. d (ir_state p k2 g w q d /\ ir_step V P s d)"
			(sExps 5
				(list 'Lmpd '(La1i ir_stateExists)
					(list '!! 'eximd 'd
						(list 'exp
							(list 'iand 'anr (list 'mpbird (sApp 'ir_stepBr '(Lsyl anl (Lsyl anl (Lsyl anl (Lsyl anl anl)))) '(Lsyl anr (Lsyl anl (Lsyl anl (Lsyl anl anl)))) '(Lsyl anr (Lsyl anl (Lsyl anl anl)))) (list 'Lsyl '(!! iex v) '(iand (Lsyl anr (Lsyl anl anl)) (orrd (iand (Lsyl anr anl) anr)))))))))))
		# Template `branch`: load the bit into rcx; `JRCXZ` to the else arm's `mov rcx`; `JMP RCX` to the arm's node
		(define (p4t-segBr then)
			(mm1-lazy
				(letrec ((H (lambda (i) (sH 10 i))))
					(let ((qn p4t-qn))
						(let ((ol p4t-ol))
							(let ((src (list 'Lsyl 'anl (H 1))))
								(let ((SIZE (sApp 'p4c_sizeBr (H 5)))) (letrec ((sizeLt (lambda (q) (mm1-lazy (tac-bind (tac-bind (xs-clt q 6) (lambda (%v1118) (tac-return (list 'La1i %v1118)))) (lambda (%v1119) (tac-return (list 'mpbird (list 'Lsyl 'ordLtCongR SIZE) %v1119)))))))) (letrec ((natQ (lambda (q) (mm1-lazy (tac-bind (xs-cnat q) (lambda (%v1121) (tac-return (list 'La1i %v1121)))))))) (letrec ((QE (lambda (q n) (mm1-lazy (tac-bind (tac-bind (p4t-eq q n) (lambda (%v1124) (tac-return (list 'La1i %v1124)))) (lambda (%v1125) (tac-return (list 'iand %v1125 '(La1i mEqId))))))))) (letrec ((INS (lambda (n) (mm1-lazy (tac-bind (if (= n 0) (mm1-call ol 5 '(iand (La1i mEqId) (La1i mEqId))) (tac-bind (tac-bind (tac-bind (mm1-call qn n) (lambda (%v1130) (QE %v1130 (mm1-nth (- n 1) '(u1 u2 (Tb1 u1) u4 (Tb1 u2)))))) (lambda (%v1131) (tac-return (list 'orrd %v1131)))) (lambda (%v1132) (mm1-call ol (- 5 n) %v1132)))) (lambda (%v1133) (tac-return (sApp 'p4cP4_insBr (H 5) %v1133)))))))) (letrec ((slot (lambda (n) (mm1-lazy (tac-bind (tac-bind (mm1-call qn n) (lambda (%v1139) (natQ %v1139))) (lambda (%v1141) (tac-bind (tac-bind (mm1-call qn n) (lambda (%v1140) (sizeLt %v1140))) (lambda (%v1142) (tac-bind (INS n) (lambda (%v1143) (tac-return (sApp 'p4t_slotQ (H 1) (H 6) (H 2) (H 3) (H 4) %v1141 %v1142 %v1143)))))))))))) (letrec ((nK (lambda (n) (mm1-lazy (tac-bind (tac-bind (mm1-call qn n) (lambda (%v1148) (natQ %v1148))) (lambda (%v1150) (tac-bind (tac-bind (mm1-call qn n) (lambda (%v1149) (sizeLt %v1149))) (lambda (%v1151) (tac-return (sApp 'p4t_idxNatQ src (H 2) (H 3) (H 4) %v1150 %v1151)))))))))) (letrec ((nP (lambda (n) (mm1-lazy (tac-bind (nK n) (lambda (%v1153) (tac-return (list 'Lsyl 'bk_addrNat %v1153)))))))) (letrec ((next (lambda (n) (mm1-lazy (tac-bind (tac-bind (mm1-call qn n) (lambda (%v1157) (natQ %v1157))) (lambda (%v1158) (tac-bind (nK n) (lambda (%v1159) (tac-return (sApp 'p4t_nextSlot src (H 2) (H 3) (H 4) %v1158 %v1159)))))))))) (letrec ((moveTo (lambda (n s) (mm1-lazy (tac-bind (tac-bind (tac-bind (next n) (lambda (%v1163) (tac-return (list 'opsSym %v1163)))) (lambda (%v1164) (tac-return (list 'Lsyl 'p4t_seenCongP %v1164)))) (lambda (%v1165) (tac-return (list 'mpbird %v1165 s)))))))) (letrec ((adv (lambda (ins n len S s) (mm1-lazy (tac-bind (tac-bind (tac-bind (nP n) (lambda (%v1169) (tac-return (list 'sylc 'pAddNat %v1169 len)))) (lambda (%v1170) (tac-return (list 'Lsyl 'bkLc_natSet %v1170)))) (lambda (%v1171) (tac-return (sApp 'p4t_adv ins %v1171 S '(La1i ir_setIsSet) s)))))))) (letrec ((pads (lambda (n J N S s nops) (mm1-lazy (tac-bind (slot n) (lambda (%v1183) (tac-bind (nP n) (lambda (%v1184) (tac-bind (tac-bind (xs-cnat J) (lambda (%v1180) (tac-return (list 'La1i %v1180)))) (lambda (%v1185) (tac-bind (tac-bind (xs-cnat N) (lambda (%v1181) (tac-return (list 'La1i %v1181)))) (lambda (%v1186) (tac-bind (tac-bind (p4t-eq (list 'pAdd J N) 'bk_ten) (lambda (%v1182) (tac-return (list 'La1i %v1182)))) (lambda (%v1187) (tac-return (sApp 'p4t_pads %v1183 %v1184 S '(La1i ir_setIsSet) %v1185 %v1186 %v1187 nops s)))))))))))))))) (let ((K (sApp 'p4cP4_brK src (H 2) (H 3) (H 4) (H 5)))) (let ((XA (sApp 'p4cK_xaLt (H 1) (list 'Lsyl 'anrl K) (list 'Lsyl 'anrr K)))) (let ((nI (list 'sylc 'pAddNat '(La1i p4cL_bsNat) (list 'sylc 'pAddNat '(La1i bkS_sumNat) (list 'sylc 'pAddNat '(La1i bkS_sumNat) '(La1i pZeroNat)))))) (let ((nA (list 'Lsyl 'bk_addrNat nI))) (let ((R1s (sApp 'a64f_bankSet '(La1i ir_setIsSet) (list 'La1i (list 'bkLc_natSet (bkM-nat 1))) (list 'Lsyl 'bkLc_natSet (H 9))))) (let ((R2s (sApp 'a64f_bankSet R1s (list 'La1i (list 'bkLc_natSet (bkM-nat 1))) (list 'Lsyl 'bkLc_natSet nA)))) (let ((low1 (list 'La1i (list 'iani (bkM-nat 1) (bkM-lt 1 8))))) (tac-bind (tac-bind (slot 0) (lambda (%v1188) (tac-return (sApp 'p4t_loadD %v1188 low1 (list 'Lsyl 'anl XA) (list 'Lsyl 'anr XA) (H 9) (H 8))))) (lambda (ld) (tac-bind (tac-bind (tac-bind (adv ld 0 '(La1i tu8) R1s (H 7)) (lambda (%v1189) (pads 0 'u8 'u2 R1s %v1189 '(La1i (!! ax_gen a bk_padAbs))))) (lambda (%v1190) (moveTo 0 %v1190))) (lambda (s1) (let ((rcxc (sApp 'bankValue (list 'La1i (bkM-nat 1)) (H 9)))) (letrec ((NEgt (lambda (a b) (list 'La1i (list 'mt (list 'mpbid '(Lsyl ordLtCongR Lid) (list 'La1i (bkM-lt b a))) (list 'ordIrrefl (bkM-nat b))))))) (letrec ((jump (lambda (n s) (mm1-lazy (let* ((eqA (sApp 'bankValue (list 'La1i (bkM-nat 1)) nA))) (tac-bind (tac-bind (tac-bind (slot n) (lambda (%v1194) (tac-return (list 'Lsyl 'p4t_jmpD %v1194)))) (lambda (%v1195) (tac-return (sApp 'p4t_adv %v1195 (list 'Lsyl 'bkLc_natSet (list 'mpbird (list 'Lsyl 'bNatCong eqA) nA)) R2s '(La1i ir_setIsSet) s)))) (lambda (%v1196) (tac-return (list 'mpbird (list 'Lsyl 'p4t_seenCongP (list 'opsSym eqA)) %v1196))))))))) (letrec ((mov (lambda (n s) (mm1-lazy (tac-bind (tac-bind (tac-bind (slot n) (lambda (%v1202) (tac-return (sApp 'p4t_moveD %v1202 (list 'La1i (bkM-nat 1)) (list 'La1i (bkM-lt 1 16)) nA)))) (lambda (%v1204) (tac-bind (tac-bind (xs-cnat 'bk_ten) (lambda (%v1203) (tac-return (list 'La1i %v1203)))) (lambda (%v1205) (adv %v1204 n %v1205 R2s s))))) (lambda (%v1206) (moveTo n %v1206))))))) (tac-bind (let* ((nz (list 'mpbird (list 'noteqd (list 'Lsyl 'Teqeq1 (list 'mEqTrd rcxc (list 'mEqTrd (H 10) '(La1i (Teqcom p4t_u1c1)))))) (NEgt 1 0)))) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (slot 1) (lambda (%v1207) (tac-return (sApp 'p4t_fallD %v1207 nz)))) (lambda (%v1208) (adv %v1208 1 '(La1i tu2) R1s s1))) (lambda (%v1209) (pads 1 'u2 'u8 R1s %v1209 '(La1i (!! ax_gen a bk_padE2))))) (lambda (%v1210) (moveTo 1 %v1210))) (lambda (%v1211) (mov 2 %v1211))) (lambda (%v1212) (jump 3 %v1212)))) (lambda (sT) (letrec ((eq4 (lambda () (mm1-lazy (tac-bind (tac-bind (nP 1) (lambda (%v1249) (tac-bind (tac-bind (xs-cnat '(Tb0 (Tb0 (Tb1 (Tb1 u1))))) (lambda (%v1248) (tac-return (list 'La1i %v1248)))) (lambda (%v1250) (tac-return (list 'Daddass %v1249 '(La1i tu2) %v1250)))))) (lambda (%v1281) (tac-bind (tac-bind (tac-bind (tac-bind (p4t-eq '(pAdd u2 (Tb0 (Tb0 (Tb1 (Tb1 u1))))) '(pAdd bk_ten (pAdd bk_ten bk_ten))) (lambda (%v1251) (tac-return (list 'La1i %v1251)))) (lambda (%v1252) (tac-return (list 'Lsyl 'Taddeq2 %v1252)))) (lambda (%v1279) (tac-bind (tac-bind (tac-bind (tac-bind (nP 1) (lambda (%v1255) (tac-bind (tac-bind (xs-cnat 'bk_ten) (lambda (%v1253) (tac-return (list 'La1i %v1253)))) (lambda (%v1256) (tac-bind (tac-bind (xs-cnat '(pAdd bk_ten bk_ten)) (lambda (%v1254) (tac-return (list 'La1i %v1254)))) (lambda (%v1257) (tac-return (list 'Daddass %v1255 %v1256 %v1257)))))))) (lambda (%v1258) (tac-return (list 'opsSym %v1258)))) (lambda (%v1277) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (nP 1) (lambda (%v1260) (tac-bind (tac-bind (xs-cnat 'bk_ten) (lambda (%v1259) (tac-return (list 'La1i %v1259)))) (lambda (%v1261) (tac-return (list 'sylc 'pAddNat %v1260 %v1261)))))) (lambda (%v1264) (tac-bind (tac-bind (xs-cnat 'bk_ten) (lambda (%v1262) (tac-return (list 'La1i %v1262)))) (lambda (%v1265) (tac-bind (tac-bind (xs-cnat 'bk_ten) (lambda (%v1263) (tac-return (list 'La1i %v1263)))) (lambda (%v1266) (tac-return (list 'Daddass %v1264 %v1265 %v1266)))))))) (lambda (%v1267) (tac-return (list 'opsSym %v1267)))) (lambda (%v1274) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (next 1) (lambda (%v1268) (tac-return (list 'Lsyl 'Taddeq1 %v1268)))) (lambda (%v1269) (tac-bind (next 2) (lambda (%v1270) (tac-return (list 'mEqTrd %v1269 %v1270)))))) (lambda (%v1271) (tac-return (list 'Lsyl 'Taddeq1 %v1271)))) (lambda (%v1272) (tac-bind (next 3) (lambda (%v1273) (tac-return (list 'mEqTrd %v1272 %v1273)))))) (lambda (%v1275) (tac-return (list 'mEqTrd %v1274 %v1275)))))) (lambda (%v1276) (tac-return (list 'mEqTrd (list 'opsSym (list 'Taddeq2d (list 'La1i (list 'Teqcom '(Teqtr (Taddeq1 mEqId) mEqId))))) %v1276)))) (lambda (%v1278) (tac-return (list 'mEqTrd %v1277 %v1278)))))) (lambda (%v1280) (tac-return (list 'mEqTrd %v1279 %v1280)))))) (lambda (%v1282) (tac-return (list 'mEqTrd %v1281 %v1282)))))))))) (tac-bind (let ((z (list 'mEqTrd rcxc (list 'mEqTrd (H 10) '(La1i (Teqcom bkS_LmzCz)))))) (tac-bind (tac-bind (nK 4) (lambda (%v1287) (tac-bind (tac-bind (tac-bind (mm1-call qn 4) (lambda (%v1283) (natQ %v1283))) (lambda (%v1285) (tac-bind (tac-bind (mm1-call qn 4) (lambda (%v1284) (sizeLt %v1284))) (lambda (%v1286) (tac-return (sApp 'p4t_idxLtQ src (H 2) (H 3) (H 4) %v1285 %v1286)))))) (lambda (%v1288) (tac-return (sApp 'p4cK_ripLt (H 1) %v1287 %v1288 '(La1i pZeroNat) (list 'La1i (bkM-lt 0 10)))))))) (lambda (RL) (tac-bind (tac-bind (tac-bind (tac-bind (eq4) (lambda (%v1291) (tac-bind (tac-bind (tac-bind (nP 4) (lambda (%v1289) (tac-return (list 'Dadd02 %v1289)))) (lambda (%v1290) (tac-return (list 'opsSym %v1290)))) (lambda (%v1292) (tac-return (list 'mEqTrd %v1291 %v1292)))))) (lambda (%v1293) (tac-return (list 'Lsyl 'word_ltCongL %v1293)))) (lambda (%v1294) (tac-return (list 'mpbird %v1294 (list 'Lsyl 'anr (sApp 'bkK_31w (list 'Lsyl 'anl RL) (list 'Lsyl 'anr RL))))))) (lambda (END) (tac-bind (tac-bind (slot 1) (lambda (%v1296) (tac-bind (nP 1) (lambda (%v1297) (tac-bind (tac-bind (xs-cnat '(Tb0 (Tb0 (Tb1 (Tb1 u1))))) (lambda (%v1295) (tac-return (list 'La1i %v1295)))) (lambda (%v1298) (tac-return (sApp 'p4t_takeD %v1296 %v1297 %v1298 (list 'La1i (bkM-lt 28 128)) END z)))))))) (lambda (tk) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (eq4) (lambda (%v1299) (tac-return (list 'opsSym %v1299)))) (lambda (%v1300) (tac-return (list 'Lsyl 'p4t_seenCongP %v1300)))) (lambda (%v1305) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (nP 1) (lambda (%v1301) (tac-return (list 'sylc 'pAddNat %v1301 '(La1i tu2))))) (lambda (%v1302) (tac-return (list 'Lsyl 'bkS_TaddNat %v1302)))) (lambda (%v1303) (tac-return (list 'Lsyl 'bkLc_natSet %v1303)))) (lambda (%v1304) (tac-return (sApp 'p4t_adv tk %v1304 R1s '(La1i ir_setIsSet) s1)))) (lambda (%v1306) (tac-return (list 'mpbird %v1305 %v1306)))))) (lambda (%v1307) (mov 4 %v1307))) (lambda (%v1308) (jump 5 %v1308)))))))))) (lambda (sF) (tac-return (sExps 10 (if (mm1-truthy then) sT sF)))))))))))))))))))))))))))))))))))))))))
		(theorem F p4t_segBrT
			((L D Y class) (p r set) (bound tr set) (j M T rb m cv set) (bound x b d set))
			#"p4c_ok L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> bk_node L j M T = ir_br x b d -> p4c_mem L D m -> p4f_seen Y p r tr (bk_addr (p4c_idx L j M T mz)) rb m -> a64_rd m (p4c_xa L (bk_en L j M T) x) cv -> pNat cv -> cv = c1 -> p4f_seen Y p r tr (bk_addr (p4c_idx L j M u1 mz)) (x_put (x_put rb x_rcx cv) x_rcx (bk_addr (p4c_idx L j M u1 mz))) m"
			(mm1-proof (p4t-segBr #true)))
		(theorem F p4t_segBrF
			((L D Y class) (p r set) (bound tr set) (j M T rb m cv set) (bound x b d set))
			#"p4c_ok L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> bk_node L j M T = ir_br x b d -> p4c_mem L D m -> p4f_seen Y p r tr (bk_addr (p4c_idx L j M T mz)) rb m -> a64_rd m (p4c_xa L (bk_en L j M T) x) cv -> pNat cv -> cv = cz -> p4f_seen Y p r tr (bk_addr (p4c_idx L j (ms M) mz mz)) (x_put (x_put rb x_rcx cv) x_rcx (bk_addr (p4c_idx L j (ms M) mz mz))) m"
			(mm1-proof (p4t-segBr #false)))
		(define (p4t-stepB then)
			(define h
				(lambda (D i)
					(if (= D 0) (sH 14 i) (list 'Lsyl (sH 14 i) (mm1-apply-variadic p4t-p (p4t-ls D))))))
			(define lv (lambda (D j . xs) (mm1-apply-variadic p4t-lv D j xs)))
			(define (src D) (list 'Lsyl 'anl (h D 1)))
			(define (K D) (sApp 'p4cP4_brK (src D) (h D 2) (h D 3) (h D 4) (h D 8)))
			(define (FR D . xs) (mm1-apply-variadic p4t-p (h D 13) xs))
			(define (wb1 D) (list 'Lsyl 'p4cP4_fvalW1 (FR D 'anr 'anl)))
			(define (ncv D) (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (wb1 D))))
			(define (rd D) (list 'mpbid '(bkM_rdD sem_ceqidd sem_ceqidd (La1i p4cS_encW1)) (FR D 'anr 'anr)))
			(define (HS D . xs) (mm1-apply-spread lv D 1 xs))
			(define (teq D) (list 'mEqTrd (HS D 'anr 'anl) (h D 8)))
			(define SBR
				(sApp (if (mm1-truthy then) 'p4t_sBr1 'p4t_sBr0) (HS 1 'anr 'anr) (HS 1 'anl 'anl) (teq 1)
					(FR 1 'anl) (list 'mpbird '(La1i word_Num1) (list 'iand (wb1 1) (h 1 14)))))
			(define SRC
				(list 'Lmpd (h 2 14)
					(list 'Lsyl (if (mm1-truthy then) 'anl 'anr)
						(sApp 'bkS_srcBr (HS 2 'anl 'anl) (HS 2 'anl 'anr) (FR 2 'anl) (wb1 2) (teq 2)
							(HS 2 'anr 'anr)))))
			(define NEXT
				(sApp (if (mm1-truthy then) 'p4c_brThen 'p4c_brElse) (h 3 1) (h 3 2) (h 3 3)
					(list 'Lsyl 'anl (K 3)) (h 3 7) (h 3 8) (FR 3 'anl) (h 3 14)))
			(define (H3 . xs) (mm1-apply-spread lv 5 5 xs)) (define nM (list 'word_belowNat (h 5 3)))
			(define nodeT
				(list 'mEqTrd (list 'Lsyl 'bkS_nCongT (list 'Lsyl 'Teqcom (list 'Lsyl 'anl (K 5)))) (h 5 8)))
			(define t3b
				(list 'mEqTrd (H3 'anr 'anl)
					(sApp (if (mm1-truthy then) 'bkS_nodeThen 'bkS_nodeElse) nM nodeT)))
			(define st3
				(list 'mpbid (list 'Lsyl 'sem_stCq (sApp 'bkS_demptyEq (H3 'anl 'anr) (HS 5 'anl 'anr)))
					(list 'mpbid (list 'Lsyl 'sem_stCb (list 'Lsyl '(bi1i mSetEq) t3b))
						(list 'mpbid
							(list 'Lsyl 'sem_stCp (sApp 'bkS_demptyEq (H3 'anl 'anl) (HS 5 'anl 'anl)))
							(H3 'anr 'anr))))) (define s3d (sApp 'bkS_sstFun st3 (lv 5 2 'anl)))
			(define s2d (sApp 'bkS_sstFun (lv 5 3 'anl) (lv 5 2 'anl))) (define (U p) (list 'Lsyl p 'anl))
			(define here2 (U (list 'mpbid (list 'Lsyl 'p4cSc_hereCs s3d) (lv 5 4))))
			(define out2
				(U
					(list 'mpbid (list 'Lsyl 'p4t_outCongS s2d)
						(list 'mpbid (list 'Lsyl '(!! eal o) (lv 5 3 'anr)) (h 5 9)))))
			(define ready2 (sApp 'p4t_readyStep (h 6 10) (list 'Lsyl 'p4t_rStep (lv 6 2 'anr))))
			(define SEG
				(sApp (if (mm1-truthy then) 'p4t_segBrT 'p4t_segBrF) (h 6 1) (h 6 2) (h 6 3) (h 6 4) (h 6 8)
					(h 6 6) (h 6 5) (rd 6) (ncv 6) (h 6 14)))
			(define seenN (list 'mpbird (sApp 'p4t_seenCongSM (lv 6 6) '(La1i mEqId)) SEG))
			(define IB (sApp 'p4c_idxBr (src 6) (h 6 2) (h 6 3) (list 'Lsyl 'bkL_isBrI (U nodeT))))
			(define NODE
				(sApp 'p4t_mkNode (h 6 1) (h 6 2)
					(if (mm1-truthy then) (list 'iand (U nM) (list 'Lsyl 'anr (h 6 3)))
						(list 'iand (list 'Lsyl 'pSuccNat (U nM)) (list 'Lsyl 'anl (list 'Lsyl 'anr IB))))
					(if (mm1-truthy then) (list 'iand '(La1i tu1) (list 'Lsyl 'anl IB))
						(list 'iand '(La1i pZeroNat) (list 'Lsyl 'anr (list 'Lsyl 'anr IB)))) seenN (h 6 6)
					here2 ready2))
			(define GOAL
				(list 'Lmpd out2
					(list 'Lmpd NODE
						(list 'Lmpd (h 6 11)
							(list 'Lsyl '(!! eal o)
								(list 'Lsyl '(!! eal d2) (list 'Lsyl '(!! eal c) (h 6 12))))))))
			(define nA
				(list 'Lsyl 'bk_addrNat
					(list 'sylc 'pAddNat '(La1i p4cL_bsNat)
						(list 'sylc 'pAddNat '(La1i bkS_sumNat)
							(list 'sylc 'pAddNat '(La1i bkS_sumNat) '(La1i pZeroNat))))))
			(define BS
				(sApp 'a64f_bankSet
					(sApp 'a64f_bankSet '(La1i ir_setIsSet) (list 'La1i (list 'bkLc_natSet (bkM-nat 1)))
						(list 'Lsyl 'bkLc_natSet (ncv 5))) (list 'La1i (list 'bkLc_natSet (bkM-nat 1)))
					(list 'Lsyl 'bkLc_natSet nA)))
			(sExps 14
				(list 'Lmpd (list 'Lsyl 'p4t_hereState (h 0 7))
					(sElim '(z n t)
						(list 'Lmpd SBR
							(sElim '(d2)
								(list 'Lmpd SRC (sElim '(s2) (list 'Lmpd NEXT (sElim '(s3) (list 'Lmpd (list 'Lsyl 'p4t_hereState (lv 4 4)) (sElim '(z3 n3 t3) (list '!! 'opsUse 'b3 BS GOAL)))))))))))))
		(theorem F p4t_stepBrT
			((L D class) (c0 set) (Y class) (p r set) (bound tr set) (j M T set)
				(bound g w s rb m x b d c o cv set))
			#"p4c_ok L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> p4f_seen Y p r tr (bk_addr (p4c_idx L j M T mz)) rb m -> p4c_mem L D m -> p4c_here L D c0 j M T g w s m -> bk_node L j M T = ir_br x b d -> ir_out word_V (bk_prog L) s o -> p4t_ready (bk_prog L) c s -> yReach (bk_mach L) c0 c -> p4t_q L D c0 Y p r tr (p4c_idx L j M u1 mz) -> ir_look g x cv /\ (p4c_val L D (ir_tWord ir_w1) cv /\ a64_rd m (p4c_xa L (bk_en L j M T) x) (p4c_enc L D (ir_tWord ir_w1) cv)) -> cv = c1 -> p4t_goal L D c0 Y p r tr o"
			(p4t-stepB #true))
		(theorem F p4t_stepBrF
			((L D class) (c0 set) (Y class) (p r set) (bound tr set) (j M T set)
				(bound g w s rb m x b d c o cv set))
			#"p4c_ok L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> p4f_seen Y p r tr (bk_addr (p4c_idx L j M T mz)) rb m -> p4c_mem L D m -> p4c_here L D c0 j M T g w s m -> bk_node L j M T = ir_br x b d -> ir_out word_V (bk_prog L) s o -> p4t_ready (bk_prog L) c s -> yReach (bk_mach L) c0 c -> p4t_q L D c0 Y p r tr (p4c_idx L j (ms M) mz mz) -> ir_look g x cv /\ (p4c_val L D (ir_tWord ir_w1) cv /\ a64_rd m (p4c_xa L (bk_en L j M T) x) (p4c_enc L D (ir_tWord ir_w1) cv)) -> cv = cz -> p4t_goal L D c0 Y p r tr o"
			(p4t-stepB #false))
		# Template `branch`: the node step, by the bit of the condition
		(theorem F p4t_stepBr
			((L D class) (c0 set) (Y class) (p r set) (bound tr set) (j M T set)
				(bound g w s rb m x b d c o set))
			#"p4c_ok L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> p4f_seen Y p r tr (bk_addr (p4c_idx L j M T mz)) rb m -> p4c_mem L D m -> p4c_here L D c0 j M T g w s m -> bk_node L j M T = ir_br x b d -> ir_out word_V (bk_prog L) s o -> p4t_ready (bk_prog L) c s -> yReach (bk_mach L) c0 c -> p4t_q L D c0 Y p r tr (p4c_idx L j M u1 mz) -> p4t_q L D c0 Y p r tr (p4c_idx L j (ms M) mz mz) -> p4t_goal L D c0 Y p r tr o"
			(mm1-proof
				(let*
					((h
							(lambda (d i)
								(if (= d 0) (sH 13 i) (list 'Lsyl (sH 13 i) (mm1-apply-variadic p4t-p (p4t-ls d)))))))
					(let ((K (sApp 'p4cP4_brK (list 'Lsyl 'anl (h 0 1)) (h 0 2) (h 0 3) (h 0 4) (h 0 8))))
						(letrec
							((br (lambda (th ih) (mm1-apply-variadic sApp th (sCat (map (lambda (i) (h 2 i)) '(1 2 3 4 5 6 7 8 9 10 11)) (list (h 2 ih) (p4t-at 1) 'anr))))))
							(refine
								(sExps 13 (list 'Lmpd (sApp 'p4c_hereArg (h 0 7) (list 'Lsyl 'anrl K)) (sElim '(cv) (list 'Lmpd (list 'Lsyl 'bkP4_bit (list 'Lsyl 'p4cP4_fvalW1 '(Lsyl anl (Lsyl anr anr)))) (list 'eord (list 'exp (br 'p4t_stepBrF 13)) (list 'exp (br 'p4t_stepBrT 12)))))))))))))
		# `MOV RAX, [RDX + 8 RCX]`, `MOV [RDX + 8 RCX], RAX`, `SHR RCX, K`, `MOV r, r` in implication form (`get`, `set`, `ltu`)
		(theorem F p4t_idxBytesD ((M P O class))
			#"bk_slot M P (bk_e4 x_rexW O u4 (Tb0 (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 u1)))))))) -> pNat O -> a64_idxOp M P O"
			(mm1-proof
				(let* ((SL 'anl))
					(refine
						(list 'exp
							(list 'iand
								(list 'iand (bkx-at SL 0 (list 'La1i (list 'bkMe_e4At0 (bkM-nat 72)))) (bkx-at SL 1 '(Lsyl bkMe_e4At1 anr)))
								(list 'iand (bkx-at SL 2 '(La1i (bkMe_e4At2 tu4))) (bkx-at SL 3 (list 'La1i (list 'bkMe_e4At3 (bkM-nat 202)))))))))))
		(theorem F p4t_ldxD ((M P R V class))
			#"bk_slot M P bk_eLdx -> a64_rd M (a64_idx R) V -> a64_ins M P R (pAdd P u4) (x_put R x_rax V) M"
			(mm1-proof
				(let ((nv '(Lsyl anl (Lsyl bk_rdWord anr))))
					(tac-bind (tac-bind (xs-dbody 'a64_ldx) (lambda (%v1311) (tac-return (mm1-nth 2 %v1311))))
						(lambda (ex)
							(mm1-with-dummies (aux1 aux2)
								(tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (n1f-dex xic-tab ex '(V) (list (list 'Lsyl 'xi_natSet nv)) (list 'iand '(iand (La1i mEqId) anr) (list 'sylc 'x_putMove '(La1i pZeroNat) nv))) (lambda (%v1312) (tac-return (list 'iand (sApp 'p4t_idxBytesD 'anl (list 'La1i (bkM-nat 139))) %v1312)))) (lambda (%v1313) (tac-return (list 'orrd %v1313)))) (lambda (%v1314) (tac-return (list 'orld %v1314)))) (lambda (%v1315) (tac-return (list 'iand '(La1i mEqId) %v1315)))) (lambda (%v1316) (tac-return (list 'orld %v1316)))) (lambda (%v1317) (tac-return (list 'orrd %v1317)))) (lambda (%v1318) (tac-return (list 'exp %v1318))))))))))
		(theorem F p4t_stxD ((M P R A N T class))
			#"bk_slot M P bk_eStx -> bytes_seq M N -> x_word (x_reg R x_rax) -> a64_idx R = x_addr A -> pNat A -> pNat T -> pAdd (pAdd A u8) T = N -> a64_ins M P R (pAdd P u4) R (seq_write M A (wr_le64 (x_reg R x_rax)) u8)"
			(mm1-proof
				(let* ((H (lambda (i) (sH 7 i))))
					(refine
						(sExps 7
							(list 'orrd
								(list 'orrd (list 'orrd (list 'iand (sApp 'p4t_idxBytesD (H 1) (list 'La1i (bkM-nat 137))) (list 'iand '(La1i (iani mEqId mEqId)) (list 'mpbird (list 'bkM_wrD 'sem_ceqidd (H 4) 'sem_ceqidd) (sApp 'p4t_store64 (H 2) (H 3) (H 5) (H 6) (H 7)))))))))))))
		(theorem F p4t_shrD ((M P R K Q T class))
			#"bk_slot M P (bk_eShr K) -> pNat K -> paLT K u40 -> n1f_div (x_reg R x_rcx) (a64_pow2 K) Q T -> a64_ins M P R (pAdd P u4) (n1f_bank R x_rcx Q) M"
			(mm1-proof
				(let ((SL (sH 4 1)))
					(let ((NK (sH 4 2)))
						(let ((LK (sH 4 3)))
							(let ((dv (lambda (p) (list 'Lsyl p 'anr))))
								(tac-bind (tac-bind (tac-bind (xs-dbody 'a64_shr) (lambda (%v1320) (tac-return (mm1-nth 2 %v1320)))) (lambda (%v1321) (tac-return (mm1-nth 2 %v1321)))) (lambda (body) (let ((code (list 'mEqTrd (bkx-code SL 3) (list 'Lsyl 'bkMe_e4At3 NK)))) (let ((e (list 'bkM_pow2D code))) (let ((F3 (list 'Lsyl 'anl (list 'Lmpd (list 'La1i (bkM-lt 3 10)) (list 'Lmpd (list 'La1i (bkM-nat 3)) (list 'Lsyl 'bkM_slotAt SL)))))) (let ((at (list 'iand (list 'iand (bkx-at SL 0 (list 'La1i (list 'bkMe_e4At0 (bkM-nat 72)))) (bkx-at SL 1 (list 'La1i (list 'bkMe_e4At1 (bkM-nat 193))))) (list 'iand (bkx-at SL 2 (list 'La1i (list 'bkMe_e4At2 (bkM-nat 233)))) (list 'iand F3 (list 'mpbird (list 'Lsyl 'word_ltCongL code) LK)))))) (let ((div (list 'iand (list 'iand (dv 'anll) (list 'iand (dv '(Lsyl anl anlr)) (list 'mpbird (list 'Lsyl 'ordLtCongR e) (dv '(Lsyl anr anlr))))) (list 'iand (list 'mEqTrd (dv 'anr) (list 'opsSym (list 'Lsyl 'Taddeq1 (list 'Lsyl 'Tmuleq2 e)))) (list 'Lsyl (list 'n1f_arithV 'tu1 (bkM-lt 1 16)) (dv 'anll)))))) (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18) (tac-bind (tac-bind (tac-bind (tac-bind (n1f-dex xic-tab body '(Q T) (list (list 'Lsyl 'xi_natSet (dv 'anll)) (list 'Lsyl 'xi_natSet (dv '(Lsyl anl anlr)))) div) (lambda (%v1322) (tac-return (list 'iand '(La1i mEqId) %v1322)))) (lambda (%v1323) (tac-return (list 'iand at %v1323)))) (lambda (%v1324) (tac-return (list 'Lsyl 'n1f_shiftI %v1324)))) (lambda (%v1325) (tac-return (sExps 4 %v1325))))))))))))))))))
		(theorem F p4t_effJ ((R S J K V class)) #"J = K -> (x_movEffect R S J V <-> x_movEffect R S K V)"
			'(bkM_effD sem_ceqidd sem_ceqidd Lid sem_ceqidd))
		(theorem F p4t_effV ((R S J V W class)) #"V = W -> (x_movEffect R S J V <-> x_movEffect R S J W)"
			'(bkM_effD sem_ceqidd sem_ceqidd sem_ceqidd Lid))
		(define xic-tab (xic-lemma xic-tab 'x_movEffect mm1-undef mm1-undef 'p4t_effJ 'p4t_effV))
		(define xic-tab (xic-lemma xic-tab 'pMul 'Tmuleq1 'Tmuleq2))
		(theorem F p4t_movRD ((M P R G H class))
			#"bk_slot M P (bk_eMovR G H) -> pNat G -> paLT G u10 -> pNat H -> paLT H u10 -> pNat (x_reg R G) -> a64_ins M P R (pAdd P (Tb1 u1)) (x_put R H (x_reg R G)) M"
			(mm1-proof
				(let*
					((SL (sH 6 1)) (g (sApp 'bkMe_hiLo (sH 6 2) (sH 6 3)))
						(h (sApp 'bkMe_hiLo (sH 6 4) (sH 6 5))))
					(letrec ((oct (lambda (k r) (bkx-at SL k r))))
						(let
							((last (list 'mpbird (list 'bkM_effD 'sem_ceqidd 'sem_ceqidd (list 'Lsyl 'anr h) (list 'Lsyl 'x_atCong (list 'Lsyl 'anr g))) (sApp 'x_putMove (sH 6 4) (sH 6 6)))))
							(let
								((body (list 'iand (list 'iand (list 'Lsyl 'anl g) (list 'Lsyl 'anl h)) (list 'iand (list 'iand (oct 0 '(La1i (bkMe_e3At0 (bkMe_rexNat bkMe_hiNat bkMe_hiNat)))) (oct 1 (list 'La1i (list 'bkMe_e3At1 (bkM-nat 137))))) (list 'iand (oct 2 '(La1i (bkMe_e3At2 (bkMe_modrmNat bkMe_loNat bkMe_loNat)))) (list 'iand '(La1i mEqId) last))))))
								(let ((sets '((La1i (xi_natSet bkMe_hiNat)) (La1i (xi_natSet bkMe_loNat)) (La1i (xi_natSet bkMe_hiNat)) (La1i (xi_natSet bkMe_loNat))))) (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30 aux31 aux32 aux33 aux34 aux35 aux36 aux37 aux38 aux39 aux40 aux41 aux42) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (xs-dbody 'a64_movR) (lambda (%v1327) (n1f-dex xic-tab %v1327 '((bk_hi G) (bk_lo G) (bk_hi H) (bk_lo H)) sets body))) (lambda (%v1328) (tac-return (list 'orrd %v1328)))) (lambda (%v1329) (tac-return (list 'orld %v1329)))) (lambda (%v1330) (tac-return (list 'iand '(La1i mEqId) %v1330)))) (lambda (%v1331) (tac-return (list 'orld %v1331)))) (lambda (%v1332) (tac-return (sExps 6 %v1332))))))))))))))
