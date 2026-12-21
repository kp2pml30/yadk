# Transpiled once from R2.3.4/yair/irTsem.mm1 at 2e9842bb916d; this is the source
(define-library (model yair any irTsem)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair any irWalk) F) model/yair/any/irWalk:)
		(only (logic zf logic) foldl))
	(export F orsd ex ts-f ts-q ts-fq u-emp u-t1 u-b u-tsg u-look u-tspg u-tspgq iss isP is2 is3 isN neN codeR codeNe kR kIs kNe nex kill bt nor peq pid cvr cvf hb eexn h1 e31 e32 e33 e21 e22 p-emp p-t1 d-emp d-t1)
	(begin
		(define F (unit "model/yair/any/irTsem"))
		(import-unit F model/yair/any/irWalk:F)
		(theorem F ir_tsCongP ((p p2 b g q s set))
			#"p =s p2 -> (ir_tstate p b g q s <-> ir_tstate p2 b g q s)"
			'(!! exeqd x @ !! exeqd y @ aneq2d opCongA))
		(theorem F ir_tsCongB ((p b b2 g q s set))
			#"b =s b2 -> (ir_tstate p b g q s <-> ir_tstate p b2 g q s)"
			'(!! exeqd x @ !! exeqd y @ aneq1d @ aneq2d opCongA))
		(theorem F ir_tsCongG ((p b g g2 q s set))
			#"g =s g2 -> (ir_tstate p b g q s <-> ir_tstate p b g2 q s)"
			'(!! exeqd x @ !! exeqd y @ aneq1d @ aneq1d opCongA))
		(theorem F ir_tsCongQ ((p b g q q2 s set))
			#"q =s q2 -> (ir_tstate p b g q s <-> ir_tstate p b g q2 s)"
			'(!! exeqd x @ !! exeqd y @ aneq1d @ aneq1d opCongB))
		(theorem F ir_tsCongS ((p b g q s s2 set))
			#"s =s s2 -> (ir_tstate p b g q s <-> ir_tstate p b g q s2)"
			'(!! exeqd x @ !! exeqd y @ aneq2d opCongP))
		(theorem F ir_tsT1Cong ((p p2 set)) #"p =s p2 -> (yT1 p <-> yT1 p2)"
			'(!! exeqd z @ aneq2d upCongU))
		(theorem F ir_tsT1NE ((p set)) #"yT1 p -> ~ zEmpty p"
			'(!! eex z @ Lsyl (Lcon2 emptyNo) (Lsyl upLeft anr)))
		(theorem F ir_tsLookG ((g g2 i t set)) #"g =s g2 -> (ir_look g i t <-> ir_look g2 i t)"
			'(!! exeqd c @ !! exeqd d @ !! exeqd z @ !! exeqd h @ !! exeqd y @ aneq1d @ aneq1d @ aneq1d @
				aneq1d opCongB))
		(theorem F ir_tsLookI ((g i i2 t set)) #"i =s i2 -> (ir_look g i t <-> ir_look g i2 t)"
			'(!! exeqd c @ !! exeqd d @ !! exeqd z @ !! exeqd h @ !! exeqd y @ aneq1d @ aneq1d @ aneq1d @
				aneq1d opCongA))
		(theorem F ir_tsEqShl ((A B C class)) #"A = B -> (A = C <-> B = C)"
			'(!! aleqd x @ bieq1d (!! eal x)))
		(theorem F ir_tsEqShr ((A B C class)) #"A = B -> (C = A <-> C = B)"
			'(!! aleqd x @ bieq2d (!! eal x)))
		(theorem F ir_tsCv ((a b set)) #"a =s b -> a = b"
			'(bi2i mSetEq))
		(theorem F ir_tsSetEq ((a b set) (A class)) #"a =s b -> (a = A <-> b = A)"
			'(Lsyl ir_tsEqShl ir_tsCv))
		(theorem F ir_tstateInj ((p b g q s p2 b2 g2 q2 set))
			#"ir_tstate p b g q s -> ir_tstate p2 b2 g2 q2 s -> p =s p2 /\ b =s b2 /\ g =s g2 /\ q =s q2"
			'(!! eex x @ !! eex y @ Lcom12 @ !! eex x2 @ !! eex y2 @ exp @ Lmpd
				(sylc opInject (Lsyl anr anr) (Lsyl anr anl)) @ exp @ Lmpd
				(sylc opInject (Lsyl anlr (Lsyl anr anl))
					(mpbird (Lsyl opCongP (Lsyl anr anr)) (Lsyl anlr (Lsyl anl anl)))) @ exp @ Lmpd
				(sylc opInject (Lsyl anll (Lsyl anr (Lsyl anl anl)))
					(mpbird (Lsyl opCongP (Lsyl anr anr)) (Lsyl anll (Lsyl anl (Lsyl anl anl))))) @ exp @
				iand (iand (iand (Lsyl anl (Lsyl anr anll)) (Lsyl anl anlr)) anrl) anrr))
		(theorem F ir_tstateExists ((bound s set) (p b g q set)) #"E. s ir_tstate p b g q s"
			'(ax_mp orderedPairExists @ !! eex x @ mpi orderedPairExists @ Lcom12 @ !! eex y @ Lcom12 @
				exp @ mpi orderedPairExists @ !! eximd s @ exp @ Lsyl (!! iex x) @ Lsyl (!! iex y) Lid))
		(theorem F ir_tsReachA ((Pc class) (s s2 d set)) #"s =s s2 -> (yReach Pc s d <-> yReach Pc s2 d)"
			'(!! exeqd T @ aneqd elemEq @ !! aleqd X @ imeq1d elemEq))
		(theorem F ir_tsReachB ((Pc class) (s d d2 set)) #"d =s d2 -> (yReach Pc s d <-> yReach Pc s d2)"
			'(!! exeqd T @ aneq2d @ !! aleqd X @ imeq2d @ imeq2d elemEq))
		(theorem F ir_tsStepS ((P class) (s s2 d set)) #"s =s s2 -> (ir_tstep P s d <-> ir_tstep P s2 d)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15) '(exeqd @ exeqd @ exeqd @ exeqd @ aneq1d ir_tsCongS)))
		(theorem F ir_tsStepD ((P class) (s d d2 set)) #"d =s d2 -> (ir_tstep P s d <-> ir_tstep P s d2)"
			'(!! exeqd aux12 @ !! exeqd aux1 @ !! exeqd aux14 @ !! exeqd aux15 @ aneq2d @ oreqd
				(oreqd
					(oreqd
						(oreqd
							(aneq2d @ !! exeqd aux6 @ !! exeqd aux11 @ !! exeqd aux13 @ !! exeqd aux2 @ !! exeqd aux3 @ !! exeqd aux8 @ aneq1d @ aneq2d ir_tsCongS)
							(aneq2d @ !! exeqd aux9 @ exeqd @ exeqd @ !! exeqd aux10 @ exeqd @ exeqd @ aneq2d ir_tsCongS))
						(aneq2d @ exeqd @ exeqd @ aneq2d @ !! exeqd aux4 @ aneq2d @ !! exeqd aux7 @ !! exeqd aux5 @ exeqd @ aneq2d
							ir_tsCongS))
					(aneq2d @ exeqd @ exeqd @ aneq2d @ exeqd @ exeqd @ aneq2d ir_tsCongS))
				(aneq2d @ exeqd @ exeqd @ exeqd @ exeqd @ aneq2d @ oreqd ir_tsCongS ir_tsCongS)))
		(theorem F ir_tsDoneS ((s s2 set)) #"s =s s2 -> (ir_tdone s <-> ir_tdone s2)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) '(exeqd @ exeqd @ exeqd @ exeqd @ aneq1d ir_tsCongS)))
		(theorem F ir_tWStep ((P class) (s d set)) #"yStep (ir_tW P) s d <-> ir_tstep P s d"
			'(!! ir_relStep c e @ exp @ bitrd (Lsyl ir_tsStepS anl) (Lsyl ir_tsStepD anr)))
		(theorem F ir_tsGet3
			((bound x y z set) (a b c set) (p (wff x y z)) (q wff)
				(h #"x =s a /\ y =s b /\ z =s c -> (p <-> q)"))
			#"A. x A. y A. z p -> q"
			'(!! get x @ Lcom12 @ !! get y @ Lcom12 @ !! get z @ exp @ exp @ exp @ mpbid
				(Lsyl h (iand (iand anr anlr) (Lsyl anl anll))) (Lsyl anr anll)))
		(theorem F ir_tsBlk ((v q b v2 q2 b2 set) (P class))
			#"v =s v2 /\ q =s q2 /\ b =s b2 -> (ir_block v q b e. P <-> ir_block v2 q2 b2 e. P)"
			'(!! exeqd x @ aneq1d @ Lsyl ir_tsEqShr @ sylc ir_pairEq (Lsyl ir_tsCv anll)
				(sylc ir_pairEq (Lsyl ir_tsCv anlr) (Lsyl ir_tsCv anr))))
		(theorem F ir_validE ((bound y set) (P class) (v q b s z n d set))
			#"ir_valid P -> ir_block v q b e. P -> zEmpty z -> zEmpty n -> ir_tstate z b q n s -> yReach (ir_tW P) s d -> E. y ir_tstep P d y \/ ir_tdone d"
			'(syl6
				(imim2i @ imim2i @ imim2i @ !! get aux1 @ bi1d @ imeqd ir_tsReachB @ oreqd (exeqd ir_tsStepS)
					ir_tsDoneS) @ syl6
				(!! ir_tsGet3 aux7 aux4 aux6 @ imeqd (Lsyl emptyCong anlr) @ imeqd (Lsyl emptyCong anr) @ imeqd
					(bitrd (Lsyl ir_tsCongS anll) @ bitrd (Lsyl ir_tsCongP anlr) (Lsyl ir_tsCongQ anr)) @
					aleqd @ imeq1d @ Lsyl ir_tsReachA anll) @ !! ir_tsGet3 aux2 aux5 aux3 @ imeqd ir_tsBlk @ aleqd @ aleqd @
				aleqd @ imeq2d @ imeq2d @ imeq1d @ bitrd (Lsyl ir_tsCongB anr) (Lsyl ir_tsCongG anlr)))
		(theorem F ir_validI
			((bound v q b s z n d y set) (P class)
				(h
					#"ir_block v q b e. P -> zEmpty z -> zEmpty n -> ir_tstate z b q n s -> yReach (ir_tW P) s d -> E. y ir_tstep P d y \/ ir_tdone d"))
			#"ir_valid P"
			'(!! ax_gen v @ !! ax_gen q @ !! ax_gen b @ !! iald s @ !! iald z @ !! iald n @ exp @ exp @ exp @
				!! iald d @ imp @ imp @ imp h))
		(define (orsd l) (foldl (cdr l) (car l) (lambda (a x) (list 'oreqd a x))))
		(define (ex n x) (if (= n 0) x (list 'exeqd (ex (- n 1) x))))
		(define ts-f '(Lsyl ir_tsSetEq anl))
		(define ts-q '(Lsyl ir_tsSetEq anr))
		(define ts-fq `(aneqd ,ts-f ,ts-q))
		(theorem F ir_tsOpTyC ((P class) (f q r f2 q2 set))
			#"f =s f2 /\ q =s q2 -> (ir_opTy P f q r <-> ir_opTy P f2 q2 r)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5)
				(orsd
					(list (ex 1 `(aneq1d ,ts-fq)) (ex 1 `(aneq1d ,ts-fq)) `(aneq1d ,ts-fq) `(aneq1d ,ts-fq)
						`(aneq1d ,ts-fq) `(aneq1d ,ts-fq) `(aneq1d ,ts-fq) (ex 1 `(aneq1d ,ts-fq))
						(ex 2 `(aneq1d (aneq1d ,ts-fq))) (ex 1 `(aneq1d ,ts-fq)) (ex 2 `(aneq1d ,ts-fq))
						`(aneq1d ,ts-fq) `(aneq1d ,ts-fq) (ex 1 `(aneq1d (aneq1d ,ts-fq)))
						(ex 1 `(aneq1d (aneq1d ,ts-fq))) (ex 1 `(aneq1d (aneq1d ,ts-fq)))))))
		(theorem F ir_tsEffTyC ((f q f2 q2 set)) #"f =s f2 /\ q =s q2 -> (ir_effTy f q <-> ir_effTy f2 q2)"
			(with-dummies (aux1) `(oreqd ,ts-fq ,(ex 1 ts-fq))))
		(theorem F ir_tsAll ((p b g q p2 b2 g2 q2 s set))
			#"p =s p2 /\ b =s b2 /\ g =s g2 /\ q =s q2 -> (ir_tstate p b g q s <-> ir_tstate p2 b2 g2 q2 s)"
			'(bitrd (Lsyl ir_tsCongP an3l) @ bitrd (Lsyl ir_tsCongB anllr) @ bitrd (Lsyl ir_tsCongG anlr)
				(Lsyl ir_tsCongQ anr)))
		(theorem F ir_tsUnfold
			((bound p b g q set) (p0 b0 g0 q0 s set) (D (wff p b g q)) (E wff)
				(h #"p =s p0 /\ b =s b0 /\ g =s g0 /\ q =s q0 -> (D <-> E)"))
			#"ir_tstate p0 b0 g0 q0 s -> (E. p E. b E. g E. q (ir_tstate p b g q s /\ D) <-> E)"
			(mm1-proof
				(let ((r2 '(Lsyl anr anr)))
					(let ((r3 `(Lsyl anr ,r2)))
						(let ((r4 `(Lsyl anr ,r3)))
							(let ((G `(iand (iand (iand (Lsyl anl ,r3) (Lsyl anl ,r2)) (Lsyl anl anr)) anl)))
								(refine `(ibid (Lcom12 (!! eex p (!! eex b (!! eex g (!! eex q (expcom (mpbid (Lsyl h (sylc ir_tstateInj anrl anl)) anrr))))))) (exp (!! put p (exp (!! put b (exp (!! put g (exp (!! put q (exp (iand (mpbird (Lsyl ir_tsAll ,G) (Lsyl anl ,r4)) (mpbird (Lsyl h ,G) (Lsyl anr ,r4))))))))))))))))))))
		(define u-emp '(Lsyl emptyCong an3l))
		(define u-t1 '(Lsyl ir_tsT1Cong an3l))
		(define u-b '(Lsyl ir_tsSetEq anllr))
		(define u-tsg '(Lsyl ir_tsCongG anlr))
		(define u-look '(Lsyl ir_tsLookG anlr))
		(define u-tspg `(bitrd (Lsyl ir_tsCongP an3l) ,u-tsg))
		(define u-tspgq `(bitrd ,u-tspg (Lsyl ir_tsCongQ anr)))
		# The type step from a state with known components
		(theorem F ir_tsStepE ((bound f a k y c n i t z h r set) (P class) (s d p b g q set))
			#"ir_tstate p b g q s -> (ir_tstep P s d <-> zEmpty p /\ E. f E. a E. k E. y E. c E. n (yT1 y /\ zEmpty n /\ ir_tstate y c g n d /\ (b = ir_op f a k /\ c = ir_pair a (ir_kOp f k) \/ b = ir_eff f a k /\ c = ir_pair a (ir_kEff f k) \/ b = ir_jmp f a /\ c = ir_pair a (ir_kJmp f))) \/ yT1 p /\ E. i E. a E. k E. t E. c E. n (b = ir_pair (ir_pair i a) k /\ ir_look g i t /\ c = ir_pair a k /\ zOp t q n /\ ir_tstate p c g n d) \/ yT1 p /\ E. f E. k (b = ir_pair cz (ir_kOp f k) /\ E. r (ir_opTy P f q r /\ E. z E. h E. n (zEmpty z /\ zOp r g h /\ zEmpty n /\ ir_tstate z k h n d))) \/ yT1 p /\ E. f E. k (b = ir_pair cz (ir_kEff f k) /\ ir_effTy f q /\ E. z E. n (zEmpty z /\ zEmpty n /\ ir_tstate z k g n d)) \/ zEmpty p /\ E. i E. a E. k E. t (b = ir_br i a k /\ t = ir_tWord ir_w1 /\ ir_look g i t /\ (ir_tstate p a g q d \/ ir_tstate p k g q d)))"
			`(!! ir_tsUnfold aux2 aux1 aux3 aux4
				,(orsd
					(list
						`(aneqd ,u-emp
							,(ex 6 `(aneqd (aneq2d ,u-tsg) (oreqd (oreqd (aneq1d ,u-b) (aneq1d ,u-b)) (aneq1d ,u-b)))))
						`(aneqd ,u-t1
							,(ex 6 `(aneqd (aneqd (aneq1d (aneqd ,u-b ,u-look)) (Lsyl opCongB anr)) ,u-tspg)))
						`(aneqd ,u-t1
							,(ex 2 `(aneqd ,u-b ,(ex 1 `(aneqd (Lsyl ir_tsOpTyC (iand eqidd anr)) ,(ex 3 '(aneq1d (aneq1d (aneq2d (Lsyl opCongB anlr))))))))))
						`(aneqd ,u-t1
							,(ex 2 `(aneqd (aneqd ,u-b (Lsyl ir_tsEffTyC (iand eqidd anr))) ,(ex 2 `(aneq2d ,u-tsg)))))
						`(aneqd ,u-emp
							,(ex 4 `(aneqd (aneqd (aneq1d ,u-b) ,u-look) (oreqd ,u-tspgq ,u-tspgq))))))))
		# The successful end from a state with known components
		(theorem F ir_tsDoneE ((bound i t set) (s p b g q set))
			#"ir_tstate p b g q s -> (ir_tdone s <-> yT1 p /\ E. i E. t (b = ir_pair cz (ir_kJmp i) /\ t = ir_tCode q /\ ir_look g i t) \/ zEmpty p /\ E. i E. t (b = ir_exit i /\ t = ir_tWord ir_w1 /\ ir_look g i t))"
			`(!! ir_tsUnfold aux2 aux3 aux4 aux1 @ oreqd
				(aneqd ,u-t1
					,(ex 2
						`(aneqd
							(aneqd ,u-b (Lsyl ir_tsEqShr (sylc ir_pairEq (La1i mEqId) (Lsyl ir_tsCv anr))))
							,u-look))) (aneqd ,u-emp ,(ex 2 `(aneqd (aneq1d ,u-b) ,u-look)))))
		(theorem F ir_tsNeq ((A B class) (b set) (h #"~ A = B")) #"b = A -> ~ b = B"
			'(mtd (La1i h) @ exp @ sylc ir_eqtr (Lsyl ir_eqcom anl) anr))
		(theorem F ir_tsPairNe1
			((A B C D class) (ha #"ir_isSet A") (hb #"ir_isSet B") (hc #"ir_isSet C") (hd #"ir_isSet D")
				(h #"~ A = C"))
			#"~ ir_pair A B = ir_pair C D"
			'(mt (Lsyl anl (ir_pairInjC ha hb hc hd)) h))
		(theorem F ir_tsPairNe2
			((A B C D class) (ha #"ir_isSet A") (hb #"ir_isSet B") (hc #"ir_isSet C") (hd #"ir_isSet D")
				(h #"~ B = D"))
			#"~ ir_pair A B = ir_pair C D"
			'(mt (Lsyl anr (ir_pairInjC ha hb hc hd)) h))
		(theorem F ir_tsNeZ ((A B class) (h #"ir_isSet A")) #"~ cz = ir_pair A B"
			'(mt ir_eqcom (ir_pairNeCz h)))
		(theorem F ir_tsNoT1 ((p set) (X wff)) #"zEmpty p -> ~ (yT1 p /\ X)"
			'(Lsyl (con3 anl) (Lcon2 ir_tsT1NE)))
		(theorem F ir_tsNoE ((p set) (X wff)) #"yT1 p -> ~ (zEmpty p /\ X)"
			'(Lsyl (con3 anl) ir_tsT1NE))
		(theorem F ir_tsExAn ((bound x set) (a (wff x)) (b wff)) #"E. x (a /\ b) <-> E. x a /\ b"
			'(ibii (iand (eximi anl) (eex anr)) (impcom @ eximd @ Lcom12 ian)))
		(theorem F ir_tsRe1 ((G X T B C C2 wff) (hB #"G -> B") (hC #"G -> (C <-> C2)"))
			#"G -> ((X /\ T) /\ (B /\ C) <-> (X /\ C2) /\ T)"
			'(ibida
				(iand (iand (Lsyl anl (Lsyl anl anr)) (mpbid (Lsyl hC anl) (Lsyl anr (Lsyl anr anr))))
					(Lsyl anr (Lsyl anl anr)))
				(iand (iand (Lsyl anl (Lsyl anl anr)) (Lsyl anr anr))
					(iand (Lsyl hB anl) (mpbird (Lsyl hC anl) (Lsyl anr (Lsyl anl anr)))))))
		(theorem F ir_tsM1
			((bound x set) (u set) (G wff) (F (wff x)) (S wff) (h1 #"G /\ F -> x =s u")
				(h2 #"G /\ x =s u -> (F <-> S)"))
			#"G -> (E. x F <-> S)"
			'(ibid (Lcom12 @ eex @ expcom @ mpbid (Lsyl h2 (iand anl h1)) anr)
				(exp @ !! put x @ exp @ mpbird (Lsyl h2 (iand (Lsyl anl anr) anl)) (Lsyl anr anr))))
		(theorem F ir_tsM2
			((bound x y set) (u v set) (G wff) (F (wff x y)) (S wff) (h1 #"G /\ F -> x =s u /\ y =s v")
				(h2 #"G /\ (x =s u /\ y =s v) -> (F <-> S)"))
			#"G -> (E. x E. y F <-> S)"
			'(ibid (Lcom12 @ eex @ eex @ expcom @ mpbid (Lsyl h2 (iand anl h1)) anr)
				(exp @ !! put x @ exp @ !! put y @ exp @ mpbird
					(Lsyl h2 (iand (Lsyl anl (Lsyl anr anr)) (iand (Lsyl anl anr) anl)))
					(Lsyl anr (Lsyl anr anr)))))
		(theorem F ir_tsM3
			((bound x y z set) (u v w set) (G wff) (F (wff x y z)) (S wff)
				(h1 #"G /\ F -> x =s u /\ y =s v /\ z =s w")
				(h2 #"G /\ (x =s u /\ y =s v /\ z =s w) -> (F <-> S)"))
			#"G -> (E. x E. y E. z F <-> S)"
			(begin (define r3 '(Lsyl anr (Lsyl anr anr)))
				`(ibid (Lcom12 (eex (eex (eex (expcom (mpbid (Lsyl h2 (iand anl h1)) anr))))))
					(exp
						(!! put x
							(exp
								(!! put y (exp (!! put z (exp (mpbird (Lsyl h2 (iand (Lsyl anl ,r3) (iand (iand (Lsyl anl (Lsyl anr anr)) (Lsyl anl anr)) anl))) (Lsyl anr ,r3))))))))))))
		(define iss 'ir_setIsSet)
		(define (isP a b) `(ir_pairIsSet ,a ,b))
		(define is2 (isP iss iss))
		(define is3 (isP iss is2))
		(define (isN k) (if (= k 0) 'ir_czIsSet (isP 'ir_czIsSet (isN (- k 1)))))
		# `~ ir_nI = ir_nJ`
		(define (neN i j)
			(if (< i j)
				(if (= i 0) '(ir_tsNeZ ir_czIsSet)
					`(ir_tsPairNe2 ir_czIsSet ,(isN (- i 1)) ir_czIsSet ,(isN (- j 1)) ,(neN (- i 1) (- j 1))))
				`(mt ir_eqcom ,(neN j i))))
		# code tags: op 0, eff 1, br 2, jmp 3, exit 4; `b = code i -> ~ b = code j`
		(define (codeR k) (if (< k 3) is3 (if (= k 3) is2 iss)))
		(define (codeNe i j) `(ir_tsNeq (ir_tsPairNe1 ,(isN i) ,(codeR i) ,(isN j) ,(codeR j) ,(neN i j))))
		# consumers: kOp 0, kEff 1, kJmp 2, argument cell 3
		(define (kR k) (if (< k 2) is2 iss))
		(define (kIs k) (if (= k 3) is2 (isP (isN k) (kR k))))
		(define (kNe i j)
			(if (= i 3) `(ir_tsNeq (ir_tsPairNe1 ,is2 ,iss ir_czIsSet ,(kIs j) (mt ir_eqcom (ir_tsNeZ ,iss))))
				(if (= j 3) `(ir_tsNeq (ir_tsPairNe1 ir_czIsSet ,(kIs i) ,is2 ,iss (ir_tsNeZ ,iss)))
					`(ir_tsNeq
						(ir_tsPairNe2 ir_czIsSet ,(kIs i) ir_czIsSet ,(kIs j)
							(ir_tsPairNe1 ,(isN i) ,(kR i) ,(isN j) ,(kR j) ,(neN i j)))))))
		(define (nex n x) (if (= n 0) x (list 'nexd (nex (- n 1) x))))
		# `G -> ~ (ph /\ E. x1 .. xn body)` where `left` projects the code equation out of `body`
		(define (kill n left ne) `(Lsyl (con3 anr) ,(nex n `(Lsyl (con3 ,left) (Lsyl ,ne anr)))))
		# drop false right disjuncts, innermost first
		(define (bt l x) (foldl l x (lambda (acc k) `(bitrd (Lsyl bior2 ,k) ,acc))))
		(define (nor l) (foldl (cdr l) (car l) (lambda (a x) `(sylibr notor (iand ,a ,x)))))
		(define (peq a b) `(sylc ir_pairEq ,a ,b))
		(define pid '(La1i mEqId))
		(define (cvr e) `(Lsyl ir_tsCv (Lsyl eqcom ,e)))
		(define (cvf e) `(Lsyl ir_tsCv ,e))
		(define (hb sh) `(mEqTrd (Lsyl anr anl) ,sh))
		(define (eexn n x) (if (= n 0) x (list 'eex (eexn (- n 1) x))))
		# `G /\ F -> eqs` for `ir_tsM*`, through `n` existentials of `F`
		(define (h1 n thm left)
			(if (= n 0) `(sylc ,thm (Lsyl ,left anr) (Lsyl anr anl))
				`(imp (Lcom12 ,(eexn n `(Lcom12 (exp (sylc ,thm (Lsyl ,left anr) (Lsyl anr anl)))))))))
		(define e31 '(Lsyl anll anr))
		(define e32 '(Lsyl anlr anr))
		(define e33 '(Lsyl anr anr))
		(define e21 '(Lsyl anl anr))
		(define e22 '(Lsyl anr anr))
		(define p-emp '(Lsyl ir_tsNoT1 anlr))
		(define p-t1 '(Lsyl ir_tsNoE anlr))
		(theorem F ir_tsIs ((a b set)) #"a = b -> a =s b"
			'(bi1i mSetEq))
		(theorem F ir_tsEqP
			((b set) (A B C D class) (hA #"ir_isSet A") (hB #"ir_isSet B") (hC #"ir_isSet C")
				(hD #"ir_isSet D"))
			#"b = ir_pair A B -> b = ir_pair C D -> A = C /\ B = D"
			'(exp @ Lsyl (ir_pairInjC hA hB hC hD) @ sylc ir_eqtr (Lsyl ir_eqcom anl) anr))
		(theorem F ir_tsI3 ((T class) (b x y z u v w set) (hT #"ir_isSet T"))
			#"b = ir_pair T (ir_pair x (ir_pair y z)) -> b = ir_pair T (ir_pair u (ir_pair v w)) -> x =s u /\ y =s v /\ z =s w"
			`(syl6
				(Lsyl
					(iand (iand (Lsyl ir_tsIs anl) (Lsyl anl (Lsyl ir_pairInj anr)))
						(Lsyl anr (Lsyl ir_pairInj anr))) @ Lsyl (ir_pairInjC ,iss ,is2 ,iss ,is2) anr)
				(ir_tsEqP hT ,is3 hT ,is3)))
		(theorem F ir_tsI2 ((T class) (b x y u v set) (hT #"ir_isSet T"))
			#"b = ir_pair T (ir_pair x y) -> b = ir_pair T (ir_pair u v) -> x =s u /\ y =s v"
			`(syl6 (Lsyl ir_pairInj anr) (ir_tsEqP hT ,is2 hT ,is2)))
		(theorem F ir_tsI1 ((T class) (b x u set) (hT #"ir_isSet T"))
			#"b = ir_pair T x -> b = ir_pair T u -> x =s u"
			`(syl6 (Lsyl ir_tsIs anr) (ir_tsEqP hT ,iss hT ,iss)))
		(theorem F ir_tsIA ((b x y z u v w set))
			#"b = ir_pair (ir_pair x y) z -> b = ir_pair (ir_pair u v) w -> x =s u /\ y =s v /\ z =s w"
			`(syl6 (iand (Lsyl ir_pairInj anl) (Lsyl ir_tsIs anr)) (ir_tsEqP ,is2 ,iss ,is2 ,iss)))
		(theorem F ir_tsIK2 ((T class) (b x y u v set) (hT #"ir_isSet T"))
			#"b = ir_pair cz (ir_pair T (ir_pair x y)) -> b = ir_pair cz (ir_pair T (ir_pair u v)) -> x =s u /\ y =s v"
			`(syl6 (Lsyl ir_pairInj @ Lsyl anr @ Lsyl (ir_pairInjC hT ,is2 hT ,is2) anr)
				(ir_tsEqP ir_czIsSet (ir_pairIsSet hT ,is2) ir_czIsSet (ir_pairIsSet hT ,is2))))
		(theorem F ir_tsIK1 ((T class) (b x u set) (hT #"ir_isSet T"))
			#"b = ir_pair cz (ir_pair T x) -> b = ir_pair cz (ir_pair T u) -> x =s u"
			`(syl6 (Lsyl ir_tsIs @ Lsyl anr @ Lsyl (ir_pairInjC hT ,iss hT ,iss) anr)
				(ir_tsEqP ir_czIsSet (ir_pairIsSet hT ,iss) ir_czIsSet (ir_pairIsSet hT ,iss))))
		# Type steps and successful ends by the shape of the code
		(theorem F ir_tstepOp ((bound y c n set) (P class) (s d p b g q f a k set))
			#"ir_tstate p b g q s -> zEmpty p -> b = ir_op f a k -> (ir_tstep P s d <-> E. y E. c E. n (yT1 y /\ zEmpty n /\ c = ir_pair a (ir_kOp f k) /\ ir_tstate y c g n d))"
			`(exp @ exp @ bitrd (Lsyl (!! ir_tsStepE aux7 aux6 aux8 _ _ _ aux5 aux4 aux1 aux2 aux3) anll)
				,(bt (list p-emp p-emp p-emp (kill 4 'an3l (codeNe 0 2)))
					`(bitrd (Lsyl bian1 anlr)
						(bitrd
							,(ex 6 `(aneq2d (bitrd (Lsyl bior2 (Lsyl (con3 anl) (Lsyl ,(codeNe 0 3) anr))) (Lsyl bior2 (Lsyl (con3 anl) (Lsyl ,(codeNe 0 1) anr))))))
							(ir_tsM3 ,(h1 3 '(ir_tsI3 ir_czIsSet) '(Lsyl anl anr)) ,(ex 3 `(ir_tsRe1 ,(hb (peq pid (peq (cvr e31) (peq (cvr e32) (cvr e33))))) (Lsyl ir_tsEqShr ,(peq (cvf e32) (peq pid (peq (cvf e31) (cvf e33)))))))))))))
		(theorem F ir_tstepEff ((bound y c n set) (P class) (s d p b g q f a k set))
			#"ir_tstate p b g q s -> zEmpty p -> b = ir_eff f a k -> (ir_tstep P s d <-> E. y E. c E. n (yT1 y /\ zEmpty n /\ c = ir_pair a (ir_kEff f k) /\ ir_tstate y c g n d))"
			`(exp @ exp @ bitrd (Lsyl (!! ir_tsStepE aux7 aux6 aux8 _ _ _ aux5 aux4 aux1 aux2 aux3) anll)
				,(bt (list p-emp p-emp p-emp (kill 4 'an3l (codeNe 1 2)))
					`(bitrd (Lsyl bian1 anlr)
						(bitrd
							,(ex 6 `(aneq2d (bitrd (Lsyl bior2 (Lsyl (con3 anl) (Lsyl ,(codeNe 1 3) anr))) (Lsyl bior1 (Lsyl (con3 anl) (Lsyl ,(codeNe 1 0) anr))))))
							(ir_tsM3 ,(h1 3 `(ir_tsI3 ,(isN 1)) '(Lsyl anl anr)) ,(ex 3 `(ir_tsRe1 ,(hb (peq pid (peq (cvr e31) (peq (cvr e32) (cvr e33))))) (Lsyl ir_tsEqShr ,(peq (cvf e32) (peq pid (peq (cvf e31) (cvf e33)))))))))))))
		(theorem F ir_tstepJmp ((bound y c n set) (P class) (s d p b g q i a set))
			#"ir_tstate p b g q s -> zEmpty p -> b = ir_jmp i a -> (ir_tstep P s d <-> E. y E. c E. n (yT1 y /\ zEmpty n /\ c = ir_pair a (ir_kJmp i) /\ ir_tstate y c g n d))"
			`(exp @ exp @ bitrd (Lsyl (!! ir_tsStepE aux8 aux7 aux6 _ _ _ aux5 aux4 aux1 aux2 aux3) anll)
				,(bt (list p-emp p-emp p-emp (kill 4 'an3l (codeNe 3 2)))
					`(bitrd (Lsyl bian1 anlr)
						(bitrd
							,(ex 6 `(aneq2d (Lsyl bior1 ,(nor (list `(Lsyl (con3 anl) (Lsyl ,(codeNe 3 0) anr)) `(Lsyl (con3 anl) (Lsyl ,(codeNe 3 1) anr)))))))
							(bitrd ,(ex 2 '(La1i exbi)) (ir_tsM2 ,(h1 3 `(ir_tsI2 ,(isN 3)) '(Lsyl anl anr)) ,(ex 3 `(ir_tsRe1 ,(hb (peq pid (peq (cvr e21) (cvr e22)))) (Lsyl ir_tsEqShr ,(peq (cvf e22) (peq pid (cvf e21)))))))))))))
		(theorem F ir_tstepArg ((bound t c n set) (P class) (s d p b g q i a k set))
			#"ir_tstate p b g q s -> yT1 p -> b = ir_pair (ir_pair i a) k -> (ir_tstep P s d <-> E. t E. c E. n (ir_look g i t /\ c = ir_pair a k /\ zOp t q n /\ ir_tstate p c g n d))"
			`(exp @ exp @ bitrd (Lsyl (!! ir_tsStepE aux5 aux7 aux8 aux1 _ _ aux6 _ aux2 aux3 aux4) anll)
				,(bt (list (kill 2 'anl (kNe 3 0)) (kill 2 'anll (kNe 3 1)) p-t1)
					`(bitrd (Lsyl bior1 ,p-t1)
						(bitrd (Lsyl bian1 anlr)
							(ir_tsM3 ,(h1 3 'ir_tsIA 'an4l) ,(ex 3 `(aneq1d (aneq1d (aneqd (bitrd (Lsyl bian1 ,(hb (peq (peq (cvr e31) (cvr e32)) (cvr e33)))) (Lsyl ir_tsLookI ,e31)) (Lsyl ir_tsEqShr ,(peq (cvf e32) (cvf e33)))))))))))))
		(theorem F ir_tstepKOp ((bound r z h n set) (P class) (s d p b g q f k set))
			#"ir_tstate p b g q s -> yT1 p -> b = ir_pair cz (ir_kOp f k) -> (ir_tstep P s d <-> E. r (ir_opTy P f q r /\ E. z E. h E. n (zEmpty z /\ zOp r g h /\ zEmpty n /\ ir_tstate z k h n d)))"
			`(exp @ exp @ bitrd (Lsyl (!! ir_tsStepE aux6 aux4 aux7 aux1 aux3 _ aux5 aux2) anll)
				,(bt (list (kill 2 'anll (kNe 0 1)) p-t1)
					`(bitrd (Lsyl bior1 ,(nor (list p-t1 (kill 6 'an4l (kNe 0 3)))))
						(bitrd (Lsyl bian1 anlr)
							(ir_tsM2 ,(h1 0 '(ir_tsIK2 ir_czIsSet) 'anl) (bitrd (Lsyl bian1 ,(hb (peq pid (peq pid (peq (cvr e21) (cvr e22)))))) ,(ex 1 `(aneqd (Lsyl ir_tsOpTyC (iand ,e21 eqidd)) ,(ex 3 `(aneq2d (Lsyl ir_tsCongB ,e22))))))))))))
		(theorem F ir_tstepKEff ((bound z n set) (P class) (s d p b g q f k set))
			#"ir_tstate p b g q s -> yT1 p -> b = ir_pair cz (ir_kEff f k) -> (ir_tstep P s d <-> ir_effTy f q /\ E. z E. n (zEmpty z /\ zEmpty n /\ ir_tstate z k g n d))"
			`(exp @ exp @ bitrd (Lsyl (!! ir_tsStepE aux8 aux6 aux9 aux1 aux5 _ aux7 aux4 _ aux2 aux3) anll)
				,(bt (list p-t1)
					`(bitrd
						(Lsyl bior1 ,(nor (list p-t1 (kill 6 'an4l (kNe 1 3)) (kill 2 'anl (kNe 1 0)))))
						(bitrd (Lsyl bian1 anlr)
							(ir_tsM2 ,(h1 0 `(ir_tsIK2 ,(isN 1)) 'anll) (aneqd (bitrd (Lsyl bian1 ,(hb (peq pid (peq pid (peq (cvr e21) (cvr e22)))))) (Lsyl ir_tsEffTyC (iand ,e21 eqidd))) ,(ex 2 `(aneq2d (Lsyl ir_tsCongB ,e22))))))))))
		(theorem F ir_tstepBr ((bound t set) (P class) (s d p b g q i k1 k2 set))
			#"ir_tstate p b g q s -> zEmpty p -> b = ir_br i k1 k2 -> (ir_tstep P s d <-> E. t (t = ir_tWord ir_w1 /\ ir_look g i t) /\ (ir_tstate p k1 g q d \/ ir_tstate p k2 g q d))"
			`(exp @ exp @ bitrd (Lsyl (!! ir_tsStepE aux7 _ _ aux4 aux5 aux6 _ _ aux1 aux2 aux3) anll) @ bitrd
				(Lsyl bior1
					,(nor
						(list
							`(Lsyl (con3 anr) ,(nex 6 `(Lsyl (con3 anr) ,(nor (list `(Lsyl (con3 anl) (Lsyl ,(codeNe 2 0) anr)) `(Lsyl (con3 anl) (Lsyl ,(codeNe 2 1) anr)) `(Lsyl (con3 anl) (Lsyl ,(codeNe 2 3) anr)))))))
							p-emp p-emp p-emp))) @ bitrd (Lsyl bian1 anlr) @ !! ir_tsM3 aux8 aux9 aux10
				,(h1 1 `(ir_tsI3 ,(isN 2)) 'an3l)
				(bitrd
					,(ex 1
						`(aneqd
							(aneqd (Lsyl bian1 ,(hb (peq pid (peq (cvr e31) (peq (cvr e32) (cvr e33)))))) (Lsyl ir_tsLookI ,e31))
							(oreqd (Lsyl ir_tsCongB ,e32) (Lsyl ir_tsCongB ,e33)))) (La1i ir_tsExAn))))
		(theorem F ir_tstepKJmp ((P class) (s d p b g q i set))
			#"ir_tstate p b g q s -> yT1 p -> b = ir_pair cz (ir_kJmp i) -> ~ ir_tstep P s d"
			`(exp @ exp @ mtbird (Lsyl (!! ir_tsStepE aux11 aux8 aux10 aux1 aux6 aux7 aux9 aux5 aux2 aux3 aux4) anll)
				,(nor
					(list p-t1 (kill 6 'an4l (kNe 2 3)) (kill 2 'anl (kNe 2 0)) (kill 2 'anll (kNe 2 1))
						p-t1))))
		(theorem F ir_tstepExit ((P class) (s d p b g q i set))
			#"ir_tstate p b g q s -> zEmpty p -> b = ir_exit i -> ~ ir_tstep P s d"
			`(exp @ exp @ mtbird (Lsyl (!! ir_tsStepE aux7 aux10 aux9 aux4 aux5 aux6 aux11 aux8 aux1 aux2 aux3) anll)
				,(nor
					(list
						`(Lsyl (con3 anr)
							,(nex 6 `(Lsyl (con3 anr) ,(nor (list `(Lsyl (con3 anl) (Lsyl ,(codeNe 4 0) anr)) `(Lsyl (con3 anl) (Lsyl ,(codeNe 4 1) anr)) `(Lsyl (con3 anl) (Lsyl ,(codeNe 4 3) anr)))))))
						p-emp p-emp p-emp (kill 4 'an3l (codeNe 4 2))))))
		(define (d-emp i)
			`(exp (exp (mtbird (Lsyl ir_tsDoneE anll) ,(nor (list p-emp (kill 2 'anll (codeNe i 4))))))))
		(define (d-t1 i)
			`(exp (exp (mtbird (Lsyl ir_tsDoneE anll) ,(nor (list (kill 2 'anll (kNe i 2)) p-t1))))))
		(theorem F ir_tdoneOp ((s p b g q f a k set))
			#"ir_tstate p b g q s -> zEmpty p -> b = ir_op f a k -> ~ ir_tdone s"
			(with-dummies (aux1 aux2) (d-emp 0)))
		(theorem F ir_tdoneEff ((s p b g q f a k set))
			#"ir_tstate p b g q s -> zEmpty p -> b = ir_eff f a k -> ~ ir_tdone s"
			(with-dummies (aux1 aux2) (d-emp 1)))
		(theorem F ir_tdoneJmp ((s p b g q i a set))
			#"ir_tstate p b g q s -> zEmpty p -> b = ir_jmp i a -> ~ ir_tdone s"
			(with-dummies (aux1 aux2) (d-emp 3)))
		(theorem F ir_tdoneArg ((s p b g q i a k set))
			#"ir_tstate p b g q s -> yT1 p -> b = ir_pair (ir_pair i a) k -> ~ ir_tdone s"
			(with-dummies (aux1 aux2) (d-t1 3)))
		(theorem F ir_tdoneKOp ((s p b g q f k set))
			#"ir_tstate p b g q s -> yT1 p -> b = ir_pair cz (ir_kOp f k) -> ~ ir_tdone s"
			(with-dummies (aux1 aux2) (d-t1 0)))
		(theorem F ir_tdoneKEff ((s p b g q f k set))
			#"ir_tstate p b g q s -> yT1 p -> b = ir_pair cz (ir_kEff f k) -> ~ ir_tdone s"
			(with-dummies (aux1 aux2) (d-t1 1)))
		(theorem F ir_tdoneBr ((s p b g q i k1 k2 set))
			#"ir_tstate p b g q s -> zEmpty p -> b = ir_br i k1 k2 -> ~ ir_tdone s"
			(with-dummies (aux1 aux2) (d-emp 2)))
		(theorem F ir_tdoneKJmp ((bound t set) (s p b g q i set))
			#"ir_tstate p b g q s -> yT1 p -> b = ir_pair cz (ir_kJmp i) -> (ir_tdone s <-> E. t (t = ir_tCode q /\ ir_look g i t))"
			`(exp @ exp @ bitrd (Lsyl ir_tsDoneE anll) @ bitrd (Lsyl bior2 ,p-t1) @ bitrd
				(Lsyl bian1 anlr) @ !! ir_tsM1 aux1 ,(h1 1 `(ir_tsIK1 ,(isN 2)) 'anll)
				,(ex 1 `(aneqd (Lsyl bian1 ,(hb (peq pid (peq pid (cvr 'anr))))) (Lsyl ir_tsLookI anr)))))
		(theorem F ir_tdoneExit ((bound t set) (s p b g q i set))
			#"ir_tstate p b g q s -> zEmpty p -> b = ir_exit i -> (ir_tdone s <-> E. t (t = ir_tWord ir_w1 /\ ir_look g i t))"
			`(exp @ exp @ bitrd (Lsyl ir_tsDoneE anll) @ bitrd (Lsyl bior1 ,p-emp) @ bitrd
				(Lsyl bian1 anlr) @ !! ir_tsM1 aux1 ,(h1 1 `(ir_tsI1 ,(isN 4)) 'anll)
				,(ex 1 `(aneqd (Lsyl bian1 ,(hb (peq pid (cvr 'anr)))) (Lsyl ir_tsLookI anr)))))))
