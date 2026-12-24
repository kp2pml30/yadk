# The pure primitives take related arguments both or none, and what they give the dialect is related to what they may give the meaning
(define-library (frontend lisp push prims)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset the)
		(prefix (only (frontend lisp push kinds) F) frontend/lisp/push/kinds:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/prims"))
		(import-unit F frontend/lisp/push/kinds:F)
		# only the way from the dialect, K = 0, needs that the results are related
		(def F local lqmThen ((M K V W class)) wff #"K = mz -> lpr_value M V W")
		(theorem F lqmThenOf ((M class) (k v w set)) #"lqaEither M k v w -> lqmThen M k v w"
			`(exp ,(cases* 'anl '(Lsyl anr anr) `(sylc absurd (La1i ,(ne 0 1)) ,(tr (sym (at 2 1)) (fst 'anr))))))
		(theorem F lqmPlain ((M K class) (v set)) #"lpr_plain v -> lqmThen M K v v" '(exp (Lsyl lpiPlain anl)))

		# -- 1 argument
		(theorem F lqmSays ((A B wff) (v set)) #"(A <-> B) /\ lp_says v A -> lp_says v B"
			(cases* 'anr
				`(orld (iand ,(fst 'anr) (mpbid ,(down 'anl) ,(snd 'anr))))
				`(orrd (iand ,(fst 'anr) (mpbid (noteqd ,(down 'anl)) ,(snd 'anr))))))
		(theorem F lqmSaid ((A wff) (v set)) #"lp_says v A -> lpr_plain v" '(eor (Lsyl lqkTrue anl) (Lsyl lqkFalse anl)))
		(def F local lqmUnaryTo ((M K N Y V class) (dummy w set)) wff #"E. w (lp_unary N Y w /\ lqmThen M K V w)")
		(theorem F lqmUnaryC ((M K N Y V W U class)) #"W = U -> (lp_unary N Y W /\ lqmThen M K V W <-> lp_unary N Y U /\ lqmThen M K V U)" (proof (by congr)))
		(theorem F lqmUnaryPut ((M K N Y V class) (w set)) #"lp_unary N Y w /\ lqmThen M K V w -> lqmUnaryTo M K N Y V"
			'(!! xPut w1 xSetS (mpbird (Lsyl lqmUnaryC anr) anl)))
		# the I-th of N rows
		(define (row i n p) (cond ((= n 1) p) ((= i n) `(orrd ,p)) (else `(orld ,(row i (- n 1) p)))))
		(define (dummies n) (map (λ (i) (string->symbol (str "z" i))) (iota 1 1 (+ n 1))))
		# the case of each of N rows in P, by its number and by how many facts are behind the goal's
		(define (rows n p case)
			(split (fold cons 1 (iota 2 1 (+ n 1))) p (λ (i p d) (case i d))))
		(def F local lqmHead ((X V class) (dummy y set)) wff #"E. y X = lm_pair V y")
		(def F local lqmTail ((X V class) (dummy y set)) wff #"E. y X = lm_pair y V")
		(theorem F lqmThenC ((M K V W U class)) #"W = U -> (lqmThen M K V W <-> lqmThen M K V U)" (proof (by congr)))
		# with the parts C1 and D1 of the other pair, by the 1 of 2 that is the value
		(define (part value a d)
			(open 'anl
				(list '(b1)
					(open `(Lsyl lqaPair (iand anr ,(snd (up 1))))
						(list '(c1 d1)
							`(!! xPut w xSetS (iand
								(!! xPut e1 xSetS ,(tr (fst (at 3 1)) `(sylc xPairEq ,refl (sylc xPairEq ,(sym a) ,(sym d)))))
								(mpbird (Lsyl lqmThenC anr) (Lsyl lqmThenOf ,(value (snd (at 2 1))))))))))))
		(theorem F lqmCar ((M class) (k x y v set) (bound w set)) #"lqmHead x v /\ lqaEither M k x y -> E. w (lqmHead y w /\ lqmThen M k v w)"
			(part fst (at 2 1) (at 2 2)))
		(theorem F lqmCdr ((M class) (k x y v set) (bound w set)) #"lqmTail x v /\ lqaEither M k x y -> E. w (lqmTail y w /\ lqmThen M k v w)"
			(part snd (at 2 2) (at 2 1)))
		(theorem F lqmUnary ((M class) (k n x y v set)) #"lp_unary n x v /\ lqaEither M k x y -> lqmUnaryTo M k n y v"
			(let* ((test (λ (iff) (λ (i d)
							`(Lsyl lqmUnaryPut (iand ,(row i 8 `(iand ,(fst 'anr) (Lsyl lqmSays (iand (Lsyl ,iff ,(downs d 'anr)) ,(snd 'anr)))))
								(Lsyl lqmPlain (Lsyl lqmSaid ,(snd 'anr))))))))
					(part (λ (lemma) (λ (i d)
							(open `(Lsyl ,lemma (iand ,(snd 'anr) ,(downs d 'anr)))
								(list '(w0) `(Lsyl lqmUnaryPut (iand ,(row i 8 `(iand ,(fst (at 2 1)) ,(fst 'anr))) ,(snd 'anr))))))))
					(all (list (part 'lqmCar) (part 'lqmCdr) (test 'lqkIsNil) (test 'lqkIsPair) (test 'lqkIsInt) (test 'lqkIsSym) (test 'lqkIsBool) (test 'lqkIsProc))))
				(with-dummies ,(dummies 18) (rows 8 'anl (λ (i d) ((list-ref all (- i 1)) i d))))))

		# -- 2 arguments
		(theorem F lqmSmall ((x set)) #"lp_small x -> lpr_plain x"
			(proof (by decide lpr_plain (back lpyNilPlain lqkFalse lqkTrue lqkSys lqkSym lqkNat lqkNeg) (same lpiPlainC))))
		(theorem F lqmNum ((v set) (A B M class)) #"lp_num v A B M -> lpr_plain v"
			(proof (by decide lpr_plain lp_ratio (through lqkRatio) (back lqkRat) (same lpiPlainC))))
		(theorem F lqmSmallNum ((x set)) #"lp_small x \/ lp_isNum x -> lpr_plain x" '(eor lqmSmall (!! eex a (!! eex b (!! eex m lqmNum)))))
		(theorem F lqmPlainTo ((M class) (k v w set)) #"lpr_plain w /\ lqaEither M k v w -> v = w"
			(proof (by decide lpr_plain lqaEither lt_isPair lqkClo (through lqkEither lqkNotPair lqkNotClo) (same lpiPlainC))))
		(theorem F lqmBoth ((M class) (k x y c d set) (B wff) (hb #"B -> lpr_plain c"))
			#"((lqaEither M k x c /\ lqaEither M k y d) /\ c = d) /\ B -> x = y /\ x = c"
			(let ((x-is `(Lsyl lqmPlainTo (iand (Lsyl hb anr) ,(fst (fst 'anl)))))
					(y-is `(Lsyl lqmPlainTo (iand (mpbid (Lsyl lpiPlainC ,(snd 'anl)) (Lsyl hb anr)) ,(snd (fst 'anl))))))
				`(iand ,(tr x-is (tr (snd 'anl) (sym y-is))) ,x-is)))
		(def F local lqmSameTo ((M K C D V class) (B wff) (dummy w set)) wff #"E. w (lp_same w C D B /\ lqmThen M K V w)")
		(theorem F lqmSameC ((M K C D V W U class) (B wff)) #"W = U -> (lp_same W C D B /\ lqmThen M K V W <-> lp_same U C D B /\ lqmThen M K V U)" (proof (by congr)))
		(theorem F lqmSamePut ((M K C D V W class) (B wff) (hw #"xSet W")) #"lp_same W C D B /\ lqmThen M K V W -> lqmSameTo M K C D V B"
			'(!! xPut w1 hw (mpbird (Lsyl lqmSameC anr) anl)))
		(theorem F lqmThenBack ((M K V W class)) #"K = u1 -> lqmThen M K V W" `(exp (sylc absurd (La1i ,(ne 0 1)) ,(tr '(opsSym anr) 'anl))))
		# the way from the dialect, where equal values are equal in the meaning
		(theorem F lqmSameThere ((M class) (k x y c d v set) (A B wff) (hb #"B -> lpr_plain c") (ha #"B /\ x = c -> A"))
			#"(lp_same v x y A /\ (lqaEither M k x c /\ lqaEither M k y d)) /\ k = mz -> lqmSameTo M k c d v B"
			(let ((value (λ (p) `(Lmpd anr (Lsyl lqmThenOf ,p)))) (two (snd 'anl)))
				(cases* (fst 'anl)
					`(Lsyl (lqmSamePut xSetS) (iand
						(orld (iand ,(fst 'anr) (Lsyl lpr_valueOnce (iand ,(down (value (fst two)))
							(mpbird (Lsyl lpoValueC (iand ,refl (iand ,(snd 'anr) ,refl))) ,(down (value (snd two))))))))
						(Lsyl lqmPlain (Lsyl lqkTrue ,(fst 'anr)))))
					`(Lsyl (lqmSamePut xSetS) (iand
						(orrd (iand ,(fst 'anr) (mtand ,(snd 'anr)
							,(let ((both `(Lsyl (lqmBoth hb) (iand (iand ,(downs 2 two) ,(fst 'anr)) ,(snd 'anr)))))
								`(iand ,(fst both) (Lsyl ha (iand ,(snd 'anr) ,(snd both))))))))
						(Lsyl lqmPlain (Lsyl lqkFalse ,(fst 'anr))))))))
		(theorem F lqmSame ((M class) (k x y c d v set) (A B wff) (hb #"B -> lpr_plain c") (ha #"B /\ x = c -> A"))
			#"lp_same v x y A /\ (lqaEither M k x c /\ lqaEither M k y d) -> lqmSameTo M k c d v B"
			(cases* (fst 'anr)
				`(Lsyl (lqmSameThere hb ha) (iand anl ,(fst 'anr)))
				(let ((back `(Lsyl lqmThenBack ,(down (fst 'anr)))))
					(cases* '(La1i em)
						`(Lsyl (lqmSamePut ,(tset '(7 . 0))) (iand (orld (iand ,refl anr)) ,back))
						`(Lsyl (lqmSamePut ,(tset '(1 . 0))) (iand (orrd (iand ,refl (Lsyl (con3 anl) anr))) ,back))))))))
