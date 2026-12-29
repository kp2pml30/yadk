# The pure primitives take related arguments both or none, and what they give the dialect is related to what they give the meaning
(define-library (frontend lisp push prims)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(prefix (only (frontend lisp push solids) F) frontend/lisp/push/solids:)
		(prefix (only (frontend lisp source bits) F) frontend/lisp/source/bits:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/prims"))
		(import-unit F frontend/lisp/push/solids:F)
		(import-unit F frontend/lisp/source/bits:F)
		# only the way from the dialect, K = 0, needs that the results are related
		(def F local lqmThen ((M K V W class)) wff #"K = mz -> lpr_value M V W")
		(theorem F lqmThenOf ((M class) (k v w set)) #"lqaEither M k v w -> lqmThen M k v w"
			`(exp ,(cases* 'anl '(Lsyl anr anr) `(sylc absurd (La1i ,(ne 0 1)) ,(tr (sym (at 2 1)) (fst 'anr))))))
		(theorem F lqmPlain ((M K class) (v set)) #"lpr_plain v -> lqmThen M K v v" '(exp (Lsyl lpiPlain anl)))
		(theorem F lqmThenC ((M K V W U class)) #"W = U -> (lqmThen M K V W <-> lqmThen M K V U)" (proof (by congr)))
		# the I-th of N rows
		(define (row i n p) (cond ((= n 1) p) ((= i n) `(orrd ,p)) (else `(orld ,(row i (- n 1) p)))))
		(define (dummies n) (map (λ (i) (string->symbol (str "z" i))) (iota 1 1 (+ n 1))))
		# the case of each of N rows in P, by its number and by how many facts are behind the goal's
		(define (rows n p case)
			(split (fold cons 1 (iota 2 1 (+ n 1))) p (λ (i p d) (case i d))))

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
		(def F local lqmHead ((X V class) (dummy y set)) wff #"E. y X = lm_pair V y")
		(def F local lqmTail ((X V class) (dummy y set)) wff #"E. y X = lm_pair y V")
		(def F local lqmName ((X V class) (dummy y set)) wff #"E. y X = lp_typed V y")
		(def F local lqmInner ((X V class) (dummy y set)) wff #"E. y X = lp_typed y V")
		# W is what THERE says of Y, whose parts are A and D by IS; it is in the relation by THEN
		(define (found there is a d then)
			(open 'anl
				(list '(b1)
					(open `(Lsyl ,(car there) (iand anr ,(snd (up 1))))
						(list (cdr there)
							`(!! xPut w xSetS (iand
								(!! xPut e1 xSetS ,(tr (is (at 3 1)) `(sylc xPairEq ,refl (sylc xPairEq ,(sym a) ,(sym d)))))
								(mpbird (Lsyl lqmThenC anr) ,then))))))))
		(define related (λ (side) `(Lsyl lqmThenOf ,(side (snd (at 2 1))))))
		(theorem F lqmCar ((M class) (k x y v set) (bound w set)) #"lqmHead x v /\ lqaEither M k x y -> E. w (lqmHead y w /\ lqmThen M k v w)"
			(found '(lqaPair c1 d1) fst (at 2 1) (at 2 2) (related fst)))
		(theorem F lqmCdr ((M class) (k x y v set) (bound w set)) #"lqmTail x v /\ lqaEither M k x y -> E. w (lqmTail y w /\ lqmThen M k v w)"
			(found '(lqaPair c1 d1) fst (at 2 2) (at 2 1) (related snd)))
		(define (inner-is p) (snd (fst p)))
		(theorem F lqmTypeName ((M class) (k x y v set) (bound w set)) #"lqmName x v /\ lqaEither M k x y -> E. w (lqmName y w /\ lqmThen M k v w)"
			(found '(lqnTypedOf l1 c1) inner-is (at 2 1) (at 2 2) `(Lsyl lqmPlain (Lsyl lqkSym ,(fst (fst (at 2 1)))))))
		(theorem F lqmIn ((M class) (k x y v set) (bound w set)) #"lqmInner x v /\ lqaEither M k x y -> E. w (lqmInner y w /\ lqmThen M k v w)"
			(found '(lqnTypedOf l1 c1) inner-is (at 2 2) (at 2 1) (related (λ (p) p))))
		(def F local lqmMade ((X V class) (dummy y set)) wff #"E. y (lp_octets X y /\ V = lp_bytes y)")
		(theorem F lqmMadeC ((X Y V class)) #"X = Y -> (lqmMade X V <-> lqmMade Y V)" (proof (by congr)))
		(theorem F lqmMadeX ((M class) (x v set)) #"lqmMade x v -> lqnSolid M x" '(!! eex y (Lsyl lqnOctets anl)))
		(theorem F lqmMadeV ((x v set)) #"lqmMade x v -> lpr_plain v" '(!! eex y (Lsyl lqkBytes anr)))
		(def F local lqmLong ((X V class) (dummy y n set)) wff #"E. y E. n (X = lp_bytes y /\ (bytes_seq y n /\ V = lp_nat n))")
		(theorem F lqmLongC ((X Y V class)) #"X = Y -> (lqmLong X V <-> lqmLong Y V)" (proof (by congr)))
		(theorem F lqmLongX ((M class) (x v set)) #"lqmLong x v -> lqnSolid M x" '(Lsyl lqnPlain (!! eex y (!! eex n (Lsyl lqkBytes anl)))))
		(theorem F lqmLongV ((x v set)) #"lqmLong x v -> lpr_plain v" '(!! eex y (!! eex n (Lsyl lqkNat (Lsyl anr anr)))))
		(theorem F lqmUnary ((M class) (k n x y v set)) #"lp_unary n x v /\ lqaEither M k x y -> lqmUnaryTo M k n y v"
			(let* ((test (λ (iff) (λ (i d)
							`(Lsyl lqmUnaryPut (iand ,(row i 14 `(iand ,(fst 'anr) (Lsyl lqmSays (iand (Lsyl ,iff ,(downs d 'anr)) ,(snd 'anr)))))
								(Lsyl lqmPlain (Lsyl lqmSaid ,(snd 'anr))))))))
					(part (λ (lemma) (λ (i d)
							(open `(Lsyl ,lemma (iand ,(snd 'anr) ,(downs d 'anr)))
								(list '(w0) `(Lsyl lqmUnaryPut (iand ,(row i 14 `(iand ,(fst (at 2 1)) ,(fst 'anr))) ,(snd 'anr))))))))
					# the argument is related to itself alone, and what the row gives is plain
					(own (λ (congr solid plain) (λ (i d)
							(let ((is `(Lsyl lqnIs (iand (Lsyl ,solid ,(snd 'anr)) ,(downs d 'anr)))))
								`(Lsyl lqmUnaryPut (iand ,(row i 14 `(iand ,(fst 'anr) (mpbird (Lsyl ,congr ,is) ,(snd 'anr))))
									(Lsyl lqmPlain (Lsyl ,plain ,(snd 'anr)))))))))
					(all
						(list (part 'lqmCar) (part 'lqmCdr) (test 'lqkIsNil) (test 'lqkIsPair) (test 'lqkIsInt) (test 'lqkIsSym) (test 'lqkIsBool)
							(test 'lqkIsProc) (test 'lqkIsBytes) (own 'lqmMadeC 'lqmMadeX 'lqmMadeV) (own 'lqmLongC 'lqmLongX 'lqmLongV)
							(test 'lqkIsTyped) (part 'lqmTypeName) (part 'lqmIn))))
				(with-dummies ,(dummies 30) (rows 14 'anl (λ (i d) ((list-ref all (- i 1)) i d))))))

		# -- 2 arguments
		(theorem F lqmSmall ((x set)) #"lp_small x -> lpr_plain x"
			(proof (by decide lpr_plain (back lpyNilPlain lqkFalse lqkTrue lqkSym lqkNat lqkNeg) (same lpiPlainC))))
		(theorem F lqmSmallC ((X Y class)) #"X = Y -> (lp_small X <-> lp_small Y)" (proof (by congr)))
		(theorem F lqmSame ((M class) (k x y c d set)) #"lqaEither M k x c /\ lqaEither M k y d -> (x = y /\ lp_small x <-> c = d /\ lp_small c)"
			(let ((way (λ (lemma)
						(let ((x-is `(Lsyl ,lemma (iand (Lsyl lqmSmall ,(snd 'anr)) ,(fst 'anl))))
								(y-is `(Lsyl ,lemma (iand (mpbid (Lsyl lpiPlainC ,(fst 'anr)) (Lsyl lqmSmall ,(snd 'anr))) ,(snd 'anl)))))
							`(exp (iand ,(tr x-is (tr (fst 'anr) (sym y-is))) (mpbird (Lsyl lqmSmallC ,x-is) ,(snd 'anr))))))))
				`(ibid ,(way 'lqkPlainOf) ,(way 'lqkPlainTo))))
		(def F local lqmBinaryTo ((M K N C D V class) (dummy w set)) wff #"E. w (lp_binary N C D w /\ lqmThen M K V w)")
		(theorem F lqmBinaryC ((M K N C D V W U class)) #"W = U -> (lp_binary N C D W /\ lqmThen M K V W <-> lp_binary N C D U /\ lqmThen M K V U)" (proof (by congr)))
		(theorem F lqmBinaryPut ((M K N C D V W class) (hw #"xSet W")) #"lp_binary N C D W /\ lqmThen M K V W -> lqmBinaryTo M K N C D V"
			'(!! xPut w1 hw (mpbird (Lsyl lqmBinaryC anr) anl)))
		(def F local lqmAt ((X Y V class) (dummy y n b set)) wff
			#"E. y E. n E. b ((X = lp_bytes y /\ Y = lp_nat n) /\ ((x_seq y /\ bytes_at y n b) /\ V = lp_nat b))")
		(theorem F lqmAtC ((X Y V C D class)) #"X = C /\ Y = D -> (lqmAt X Y V <-> lqmAt C D V)" (proof (by congr)))
		(define (inside p) `(!! eex p (!! eex q (!! eex r ,p))))
		(theorem F lqmAtX ((x y v set)) #"lqmAt x y v -> lpr_plain x" (inside '(Lsyl lqkBytes (Lsyl anl anl))))
		(theorem F lqmAtY ((x y v set)) #"lqmAt x y v -> lpr_plain y" (inside '(Lsyl lqkNat (Lsyl anr anl))))
		(theorem F lqmAtV ((x y v set)) #"lqmAt x y v -> lpr_plain v" (inside '(Lsyl lqkNat (Lsyl anr anr))))
		(def F local lqmMakes ((X Y V class) (dummy n set)) wff #"E. n (X = lp_sym n /\ V = lp_typed X Y)")
		(theorem F lqmMake ((M class) (k x y c d v set))
			#"lqmMakes x y v /\ (lqaEither M k x c /\ lqaEither M k y d) -> lqmMakes c d (lp_typed c d) /\ lqmThen M k v (lp_typed c d)"
			(open 'anl
				(list '(m1)
					(let ((name-is (tr `(Lsyl lqkPlainOf (iand (Lsyl lqkSym ,(fst 'anr)) ,(fst (snd (up 1))))) (fst 'anr))))
						`(iand ,(ex '(m1) `(iand ,name-is ,refl))
							(exp (mpbird (Lsyl lpoValueC (iand ,refl (iand
									,(down (tr (snd 'anr) `(sylc xPairEq ,refl (sylc xPairEq ,(fst 'anr) ,refl))))
									(sylc xPairEq ,refl (sylc xPairEq ,(down name-is) ,refl)))))
								(Lsyl lpiTyped (Lmpd anr (Lsyl lqmThenOf ,(down (snd (snd (up 1))))))))))))))
		(theorem F lqmBinary ((M class) (k n x y c d v set)) #"lp_binary n x y v /\ (lqaEither M k x c /\ lqaEither M k y d) -> lqmBinaryTo M k n c d v"
			(let* ((value (λ (p) `(Lmpd anr (Lsyl lqmThenOf ,(down p)))))
					(all
						(list
							(λ (e)
								`(Lsyl (lqmBinaryPut ,(tset '(2 c . d))) (iand ,(row 1 4 `(iand ,(fst 'anr) ,refl))
									(exp (mpbird (Lsyl lpoValueC (iand ,refl (iand ,(down (snd 'anr)) ,refl)))
										(Lsyl lpiPair (iand ,(value (fst (downs e 'anr))) ,(value (snd (downs e 'anr))))))))))
							(λ (e)
								`(Lsyl (lqmBinaryPut xSetS) (iand ,(row 2 4 `(iand ,(fst 'anr) (Lsyl lqmSays (iand (Lsyl lqmSame ,(downs e 'anr)) ,(snd 'anr)))))
									(Lsyl lqmPlain (Lsyl lqmSaid ,(snd 'anr))))))
							(λ (e)
								(let ((is (λ (lemma side) `(Lsyl lqkPlainOf (iand (Lsyl ,lemma ,(snd 'anr)) ,(side (downs e 'anr)))))))
									`(Lsyl (lqmBinaryPut xSetS) (iand
										,(row 3 4 `(iand ,(fst 'anr) (mpbird (Lsyl lqmAtC (iand ,(is 'lqmAtX fst) ,(is 'lqmAtY snd))) ,(snd 'anr))))
										(Lsyl lqmPlain (Lsyl lqmAtV ,(snd 'anr)))))))
							(λ (e)
								(let ((is `(Lsyl lqmMake (iand ,(snd 'anr) ,(downs e 'anr)))))
									`(Lsyl (lqmBinaryPut ,(tset '(11 c . d))) (iand ,(row 4 4 `(iand ,(fst 'anr) ,(fst is))) ,(snd is))))))))
				(with-dummies ,(dummies 15) (rows 4 'anl (λ (i d) ((list-ref all (- i 1)) d))))))

		# -- Integers, which stand for themselves
		(theorem F lqmArithX ((n x y v set)) #"lp_arith n x y v -> lpr_plain x"
			(proof (by decide lpr_plain lp_says lp_diff (through lqkDiff))))
		(theorem F lqmArithY ((n x y v set)) #"lp_arith n x y v -> lpr_plain y"
			(proof (by decide lpr_plain lp_says lp_diff (through lqkDiff))))
		(theorem F lqmArithV ((n x y v set)) #"lp_arith n x y v -> lpr_plain v"
			(proof (by decide lpr_plain lp_says lp_diff (through lqmSaid lqkDiff))))
		(theorem F lqmArithC ((N X Y V C D class)) #"X = C /\ Y = D -> (lp_arith N X Y V <-> lp_arith N C D V)" (proof (by congr)))
		(theorem F lqmInt ((x set)) #"lp_isInt x -> lpr_plain x" (proof (by decide lpr_plain lp_diff (through lqkDiff))))
		(theorem F lqmBitsC ((N X Y V C D class)) #"X = C /\ Y = D -> (lp_bits N X Y V <-> lp_bits N C D V)" (proof (by congr)))
		(define (kept op) (str op #" n x y v /\ (lqaEither M k x c /\ lqaEither M k y d) -> " op #" n c d v /\ lqmThen M k v v"))
		# from what is plain, by the lemmas X, Y and V
		(define (keep cong x y v)
			(let ((same (λ (lemma side) `(Lsyl lqkPlainOf (iand (Lsyl ,lemma anl) ,(side 'anr))))))
				`(iand (mpbird (Lsyl ,cong (iand ,(same x fst) ,(same y snd))) anl) (Lsyl lqmPlain (Lsyl ,v anl)))))
		(theorem F lqmArith ((M class) (k n x y c d v set)) (kept "lp_arith") (keep 'lqmArithC 'lqmArithX 'lqmArithY 'lqmArithV))
		(theorem F lqmBits ((M class) (k n x y c d v set)) (kept "lp_bits")
			(let ((int (λ (p) `(Lsyl lqmInt ,p)))) (keep 'lqmBitsC (int (fst (fst 'lp_bitsInts))) (int (snd (fst 'lp_bitsInts))) (int (snd 'lp_bitsInts)))))

		# -- The arguments
		(def F local lqmOneTo ((M K X C class) (dummy y set)) wff #"E. y (C = lm_one y /\ lqaEither M K X y)")
		(theorem F lqmOne ((M class) (k x a c set)) #"a = lm_one x /\ lqaEither M k a c -> lqmOneTo M k x c"
			`(!! opsUse n1 (La1i ,(tset '(0 . 0)))
				,(open `(Lsyl lqaPair (iand ,(tr (fst 'anl) `(sylc xPairEq ,refl (sylc xPairEq ,refl ,(sym 'anr)))) ,(snd 'anl)))
					(list '(c1 d1)
						(ex '(c1)
							`(iand ,(tr (fst 'anr) `(sylc xPairEq ,refl (sylc xPairEq ,refl (Lsyl lqaNone (iand ,(at 2 1) ,(snd (snd 'anr)))))))
								,(fst (snd 'anr))))))))
		(def F local lqmTwoTo ((M K X Y C class) (dummy z w set)) wff #"E. z E. w (C = lp_two z w /\ (lqaEither M K X z /\ lqaEither M K Y w))")
		(theorem F lqmTwo ((M class) (k x y a c set)) #"a = lp_two x y /\ lqaEither M k a c -> lqmTwoTo M k x y c"
			`(!! opsUse n1 (La1i ,(tset '(2 y 0 . 0)))
				,(open `(Lsyl lqaPair (iand ,(tr (fst 'anl) `(sylc xPairEq ,refl (sylc xPairEq ,refl ,(sym 'anr)))) ,(snd 'anl)))
					(list '(c1 d1)
						(open `(Lsyl lqmOne (iand ,(at 2 1) ,(snd (snd 'anr))))
							(list '(c2)
								(ex '(c1 c2)
									`(iand ,(tr (fst (at 2 1)) `(sylc xPairEq ,refl (sylc xPairEq ,refl ,(fst 'anr))))
										(iand ,(fst (snd (at 2 1))) ,(snd 'anr))))))))))

		# -- Any pure primitive
		(def F local lqmPureTo ((M K N C V class) (dummy w set)) wff #"E. w (lp_pure N C w /\ lqmThen M K V w)")
		(theorem F lqmPureC ((M K N C V W U class)) #"W = U -> (lp_pure N C W /\ lqmThen M K V W <-> lp_pure N C U /\ lqmThen M K V U)" (proof (by congr)))
		(theorem F lqmPurePut ((M K N C V class) (w set)) #"lp_pure N C w /\ lqmThen M K V w -> lqmPureTo M K N C V"
			'(!! xPut w1 xSetS (mpbird (Lsyl lqmPureC anr) anl)))
		(def F local lqmOneIs ((N C X W class)) wff #"C = lm_one X /\ lp_unary N X W")
		(def F local lqmTwoIs ((N C X Y W class)) wff #"C = lp_two X Y /\ (lp_binary N X Y W \/ lp_arith N X Y W \/ lp_bits N X Y W)")
		(theorem F lqmOneIsC ((N C X W U class)) #"X = U -> (lqmOneIs N C X W <-> lqmOneIs N C U W)" (proof (by congr)))
		(theorem F lqmTwoIsC ((N C X Y W U V class)) #"X = U /\ Y = V -> (lqmTwoIs N C X Y W <-> lqmTwoIs N C U V W)" (proof (by congr)))
		(theorem F lqmPureOne ((n c x w set)) #"lqmOneIs n c x w -> lp_pure n c w"
			(with-dummies (d1) '(orld (!! xPut x1 xSetS (mpbird (Lsyl lqmOneIsC anr) anl)))))
		(theorem F lqmPureTwo ((n c x y w set)) #"lqmTwoIs n c x y w -> lp_pure n c w"
			`(orrd (!! xPut x1 xSetS (!! xPut y1 xSetS (mpbird (Lsyl lqmTwoIsC (iand ,(at 2 1) ,(at 2 2))) ,(up 2))))))
		(theorem F lqmPure ((M class) (k n a c v set)) #"lp_pure n a v /\ lqaEither M k a c -> lqmPureTo M k n c v"
			(open 'anl
				(list '(x1)
					(open `(Lsyl lqmOne (iand ,(fst 'anr) ,(snd 'anl)))
						(list '(c1)
							(open `(Lsyl lqmUnary (iand ,(snd (at 2 1)) ,(snd 'anr)))
								(list '(w1) `(Lsyl lqmPurePut (iand (Lsyl lqmPureOne (iand ,(fst (at 2 1)) ,(fst 'anr))) ,(snd 'anr))))))))
				(list '(x1 y1)
					(open `(Lsyl lqmTwo (iand ,(fst 'anr) ,(snd 'anl)))
						(list '(c1 d1)
							(let ((put (λ (is head side) `(Lsyl lqmPurePut (iand (Lsyl lqmPureTwo (iand ,(fst head) ,(side (fst is)))) ,(snd is))))))
								(cases* (snd (at 2 1))
									(cases* 'anr
										(open `(Lsyl lqmBinary (iand anr ,(snd (at 3 1)))) (list '(w1) (put 'anr (at 4 1) (λ (p) `(orld (orld ,p))))))
										(put `(Lsyl lqmArith (iand anr ,(snd (at 3 1)))) (at 3 1) (λ (p) `(orld (orrd ,p)))))
									(put `(Lsyl lqmBits (iand anr ,(snd (at 2 1)))) (at 2 1) (λ (p) `(orrd ,p))))))))))))
