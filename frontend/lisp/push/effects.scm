# What a primitive or an operation of the runner says to the world has no lambda in it; then all rows of both tables
(define-library (frontend lisp push effects)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp push solids) word utf8)
		(prefix (only (frontend lisp push prims) F) frontend/lisp/push/prims:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/effects"))
		(import-unit F frontend/lisp/push/prims:F)
		# -- What a row takes: a list of 1 value, which X1 is, a set by SET
		(define (one-of set solid)
			`(!! opsUse x1 (La1i ,(tset set)) (Lsyl lqnOne (iand ,(tr (up 1) `(sylc xPairEq ,refl (sylc xPairEq ,(sym 'anr) ,refl))) (Lsyl ,solid anr)))))
		(theorem F lqnPlainNat ((M class) (a n set)) #"a = lp_nat n -> lqnSolid M a" '(Lsyl lqnPlain lqkNat))
		(theorem F lqnPlainBytes ((M class) (a s set)) #"a = lp_bytes s -> lqnSolid M a" '(Lsyl lqnPlain lqkBytes))
		(theorem F lqnOneNat ((M class) (a n set)) #"a = lm_one (lp_nat n) -> lqnSolid M a" (one-of '(8 . n) 'lqnPlainNat))
		(theorem F lqnOneBytes ((M class) (a s set)) #"a = lm_one (lp_bytes s) -> lqnSolid M a" (one-of '(4 . s) 'lqnPlainBytes))
		(theorem F lqnOneText ((M class) (a s set)) #"a = lm_one (lp_utf8 s) -> lqnSolid M a" (one-of `(11 (10 . ,utf8) 4 . s) 'lqnUtf8))

		# -- What a row gives: nothing or 1 value
		(def F local lqnGiven ((M V class) (dummy w set)) wff #"E. w (V = lm_one w /\ lpr_value M w w)")
		(def F local lqnGives ((M V W class)) wff #"V = lm_one W /\ lpr_value M W W")
		(theorem F lqnGivesC ((M V W U class)) #"W = U -> (lqnGives M V W <-> lqnGives M V U)" (proof (by congr)))
		(theorem F lqnGivenPut ((M V class) (w set)) #"lqnGives M V w -> lqnGiven M V" '(!! xPut w1 xSetS (mpbird (Lsyl lqnGivesC anr) anl)))
		(define (told set solid)
			`(!! opsUse x1 (La1i ,(tset set)) (Lsyl lqnGivenPut (iand ,(tr (up 1) `(sylc xPairEq ,refl (sylc xPairEq ,(sym 'anr) ,refl))) (Lsyl anl ,solid)))))
		(define ok (cons 10 (word '(79 107))))
		(theorem F lqnToldDone ((M class) (v set)) #"v = lm_one (lp_ok lm_nil) -> lqnGiven M v"
			(told `(2 ,ok 2 (0 . 0) 0 . 0)
				`(!! opsUse n1 (La1i ,(tset '(0 . 0))) (Lsyl lqnOk (iand
					,(tr (at 2 1) `(sylc xPairEq ,refl (sylc xPairEq ,refl (sylc xPairEq ,refl (sylc xPairEq ,(sym 'anr) ,refl)))))
					(Lsyl lqnPlain (Lsyl lpyNilPlain anr)))))))
		(theorem F lqnToldBytes ((M class) (v s set)) #"v = lm_one (lp_ok (lp_bytes s)) -> lqnGiven M v"
			(told `(2 ,ok 2 (4 . s) 0 . 0)
				`(!! opsUse n1 (La1i ,(tset '(4 . s))) (Lsyl lqnOk (iand
					,(tr (at 2 1) `(sylc xPairEq ,refl (sylc xPairEq ,refl (sylc xPairEq ,refl (sylc xPairEq ,(sym 'anr) ,refl)))))
					(Lsyl lqnPlainBytes anr))))))
		(theorem F lqnToldErr ((M class) (v set)) #"v = lm_one lp_errIo -> lqnGiven M v"
			(told `(2 (10 . ,(word '(69 114 114))) 2 (10 . ,(word '(105 111))) 0 . 0) '(Lsyl lqnErr anr)))

		# -- The operations
		(define (symbol-is codes) `(!! opsUse l1 (La1i ,(tset (word codes))) (Lsyl lqnPlain (Lsyl lqkSym ,(tr 'anl `(sylc xPairEq ,refl ,(sym 'anr)))))))
		(theorem F lqnWrite ((M class) (n set)) #"n = ln_write -> lqnSolid M n" (symbol-is '(119 114 105 116 101)))
		(theorem F lqnRead ((M class) (n set)) #"n = ln_read -> lqnSolid M n" (symbol-is '(114 101 97 100)))
		(theorem F lqnFail ((M class) (n set)) #"n = ln_fail -> lqnSolid M n" (symbol-is '(102 97 105 108)))
		(theorem F lqnOperName ((M class) (n a e v set)) #"lp_operation n a e v -> lqnSolid M n"
			(with-dummies (d1 d2 d3 d4) '(eor (eor (Lsyl lqnWrite anl) (Lsyl lqnRead anl)) (Lsyl lqnFail (Lsyl anl anl)))))
		(theorem F lqnOperArgs ((M class) (n a e v set)) #"lp_operation n a e v -> lqnSolid M a"
			'(eor
				(eor
					(Lsyl (!! eex s (!! eex k (!! eex t (Lsyl lqnOneBytes (Lsyl anl (Lsyl anl anl)))))) anr)
					(Lsyl (!! eex p (Lsyl lqnOneNat (Lsyl anl anl))) anr))
				(Lsyl (!! eex s (!! eex k (Lsyl lqnOneText (Lsyl anl anl)))) anr)))
		(theorem F lqnOperGives ((M class) (n a e v set)) #"lp_operation n a e v -> v = mz \/ lqnGiven M v"
			'(eor
				(eor
					(Lsyl orr (Lsyl (!! eex s (!! eex k (!! eex t (Lsyl (eor (Lsyl lqnToldDone anr) (Lsyl lqnToldErr anr)) anr)))) anr))
					(Lsyl orr (Lsyl (!! eex p (Lsyl (eor (Lsyl lqnToldErr anr) (!! eex s (!! eex k (Lsyl lqnToldBytes (Lsyl anr anr))))) anr)) anr)))
				(Lsyl orl (Lsyl anr anl))))
		(def F local lqnOperRow ((N Y class) (dummy a e v set)) wff #"E. a E. e E. v (Y = pr a (pr e v) /\ lp_operation N a e v)")
		(theorem F lqnOperRowC ((n m y x set)) #"n = m /\ y = x -> (lqnOperRow n y <-> lqnOperRow m x)" (proof (by congr)))
		(theorem F lqnOperAt ((n y set)) #"pr n y e. lp_operations <-> lqnOperRow n y"
			`(bitr (ax_mp xEdge bicom) (!! relationAt n1 y1 @ exp @ Lsyl lqnOperRowC (iand ,(eqs 'anl) ,(eqs 'anr)))))
		(theorem F lqnOperC ((N A E V B D W class)) #"A = B /\ (E = D /\ V = W) -> (lp_operation N A E V <-> lp_operation N B D W)" (proof (by congr)))
		(theorem F lqnOperOf ((n y a e v set)) #"lqnOperRow n y /\ y = pr a (pr e v) -> lp_operation n a e v" (proof (by decide lp_operation (same lqnOperC))))

		# -- The table of the primitives
		(def F local lqnMade ((N A V class) (dummy w set)) wff #"E. w (V = lm_one w /\ lp_pure N A w)")
		(def F local lqnEnds ((N A E V class) (dummy s k set)) wff #"(N = lp_error /\ V = mz) /\ E. s E. k ((A = lm_one (lp_utf8 s) /\ bytes_seq s k) /\ E = lm_err s)")
		(def F local lqnSays ((N A E V class)) wff #"E = mz /\ lqnMade N A V \/ lqnEnds N A E V")
		(theorem F lqnSaysC ((N A E V B D W class)) #"A = B /\ (E = D /\ V = W) -> (lqnSays N A E V <-> lqnSays N B D W)" (proof (by congr)))
		(def F local lqnEntry ((N Y class) (dummy a e v set)) wff #"E. a E. e E. v (Y = pr a (pr e v) /\ lqnSays N a e v)")
		(theorem F lqnEntryC ((n m y x set)) #"n = m /\ y = x -> (lqnEntry n y <-> lqnEntry m x)" (proof (by congr)))
		(theorem F lqnEntryAt ((n y set)) #"pr n y e. lp_table <-> lqnEntry n y"
			`(bitr (ax_mp xEdge bicom) (!! relationAt n1 y1 @ exp @ Lsyl lqnEntryC (iand ,(eqs 'anl) ,(eqs 'anr)))))
		(theorem F lqnSaysOf ((n y a e v set)) #"lqnEntry n y /\ y = pr a (pr e v) -> lqnSays n a e v" (proof (by decide lqnSays (same lqnSaysC))))
		(theorem F lqnOut ((n a e v set)) #"pr n (pr a (pr e v)) e. lp_table -> lqnSays n a e v"
			`(!! opsUse y1 (La1i ,(tset '(a e . v)))
				(Lsyl lqnSaysOf (iand (Lsyl (bi1i lqnEntryAt) (sylc xElL (sylc xPairEq ,refl ,(sym 'anr)) anl)) anr))))
		(def F local lqnAt ((N Y A E V class)) wff #"Y = pr A (pr E V) /\ lqnSays N A E V")
		(theorem F lqnAtC ((N Y A E V B D W class)) #"A = B /\ (E = D /\ V = W) -> (lqnAt N Y A E V <-> lqnAt N Y B D W)" (proof (by congr)))
		(theorem F lqnEntryPut ((n y a e v set)) #"lqnAt n y a e v -> lqnEntry n y"
			`(!! xPut a1 xSetS (!! xPut e1 xSetS (!! xPut v1 xSetS (mpbird (Lsyl lqnAtC (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))) ,(up 3))))))
		(theorem F lqnIn ((n a e v set)) #"lqnSays n a e v -> pr n (pr a (pr e v)) e. lp_table"
			`(!! opsUse y1 (La1i ,(tset '(a e . v)))
				(sylc xElL (sylc xPairEq ,refl anr) (Lsyl (bi2i lqnEntryAt) (Lsyl lqnEntryPut (iand anr anl))))))
		(def F local lqnHas ((N A V W class)) wff #"V = lm_one W /\ lp_pure N A W")
		(theorem F lqnHasC ((N A V W U class)) #"W = U -> (lqnHas N A V W <-> lqnHas N A V U)" (proof (by congr)))
		(theorem F lqnPureIn ((n a e v w set)) #"e = mz /\ lqnHas n a v w -> pr n (pr a (pr e v)) e. lp_table"
			'(Lsyl lqnIn (orld (anim2 (!! xPut w1 xSetS (mpbird (Lsyl lqnHasC anr) anl))))))

		# -- The values V and W that rows of the table Q give for related arguments
		(def F local lqnPairs ((M K V W A B class)) wff #"(V = lm_one A /\ W = lm_one B) /\ lqmThen M K A B")
		(theorem F lqnPairsC ((M K V W A B C D class)) #"A = C /\ B = D -> (lqnPairs M K V W A B <-> lqnPairs M K V W C D)" (proof (by congr)))
		(def F local lqnOuts ((M K V W class) (dummy a b set)) wff #"V = mz /\ W = mz \/ E. a E. b lqnPairs M K V W a b")
		(theorem F lqnOutsPut ((M K V W class) (a b set)) #"lqnPairs M K V W a b -> lqnOuts M K V W"
			`(orrd (!! xPut a1 xSetS (!! xPut b1 xSetS (mpbird (Lsyl lqnPairsC (iand ,(at 2 1) ,(at 2 2))) ,(up 2))))))
		(def F local lqnLineAt ((Q M K N C E V W class)) wff #"pr N (pr C (pr E W)) e. Q /\ lqnOuts M K V W")
		(theorem F lqnLineAtC ((Q M K N C E V W U class)) #"W = U -> (lqnLineAt Q M K N C E V W <-> lqnLineAt Q M K N C E V U)" (proof (by congr)))
		(def F local lqnLineTo ((Q M K N C E V class) (dummy w set)) wff #"E. w lqnLineAt Q M K N C E V w")
		(theorem F lqnLinePut ((Q M K N C E V class) (w set)) #"lqnLineAt Q M K N C E V w -> lqnLineTo Q M K N C E V"
			'(!! xPut w1 xSetS (mpbird (Lsyl lqnLineAtC anr) anl)))
		(theorem F lqnGiveOuts ((M K class) (v set)) #"v = mz \/ lqnGiven M v -> lqnOuts M K v v"
			(with-dummies (d1 d2) (open 'Lid
				(list '() '(orld (iand anr anr)))
				(list '(w0) `(Lsyl lqnOutsPut (iand (iand ,(fst 'anr) ,(fst 'anr)) (exp ,(snd (at 2 1)))))))))
		(theorem F lqnPureLine ((M class) (k n a c e v w set))
			#"(lqaEither M k a c /\ e = mz) /\ lqnHas n a v w -> lqnLineTo lp_table M k n c e v"
			(open `(Lsyl lqmPure (iand ,(snd 'anr) ,(fst 'anl)))
				(list '(w1)
					`(!! opsUse v1 (La1i ,(tset '(2 w1 0 . 0)))
						(Lsyl lqnLinePut (iand
							(Lsyl lqnPureIn (iand ,(snd (fst (up 2))) (iand anr ,(fst (at 2 1)))))
							(Lsyl lqnOutsPut (iand (iand ,(fst (snd (up 2))) anr) ,(snd (at 2 1))))))))))
		(theorem F lqnEndsArgs ((M class) (n a e v set)) #"lqnEnds n a e v -> lqnSolid M a"
			'(Lsyl (!! eex s (!! eex k (Lsyl lqnOneText (Lsyl anl anl)))) anr))
		(theorem F lqnEndsGives ((n a e v set)) #"lqnEnds n a e v -> v = mz" (with-dummies (d1 d2) '(Lsyl anr anl)))
		(theorem F lqnLine ((M class) (k n a c e v set)) #"lqaEither M k a c /\ pr n (pr a (pr e v)) e. lp_table -> lqnLineTo lp_table M k n c e v"
			(cases* '(Lsyl lqnOut anr)
				(open (snd 'anr) (list '(w0) `(Lsyl lqnPureLine (iand (iand ,(fst (up 2)) ,(fst (at 2 1))) anr))))
				`(Lsyl lqnLinePut (iand
					(sylc xElL (sylc xPairEq ,refl (sylc xPairEq ,(sym `(Lsyl lqnIs (iand (Lsyl lqnEndsArgs anr) ,(fst 'anl)))) ,refl)) ,(snd 'anl))
					(Lsyl lqnGiveOuts (orld (Lsyl lqnEndsGives anr)))))))
		(theorem F lqnOperOut ((n a e v set)) #"pr n (pr a (pr e v)) e. lp_operations -> lp_operation n a e v"
			`(!! opsUse y1 (La1i ,(tset '(a e . v)))
				(Lsyl lqnOperOf (iand (Lsyl (bi1i lqnOperAt) (sylc xElL (sylc xPairEq ,refl ,(sym 'anr)) anl)) anr))))
		(theorem F lqnOperLine ((M class) (k n m a c e v set))
			#"(lqaEither M k n m /\ lqaEither M k a c) /\ pr n (pr a (pr e v)) e. lp_operations -> lqnLineTo lp_operations M k m c e v"
			(let ((is (λ (lemma side) (sym `(Lsyl lqnIs (iand (Lsyl ,lemma (Lsyl lqnOperOut anr)) ,(side 'anl)))))))
				`(Lsyl lqnLinePut (iand
					(sylc xElL (sylc xPairEq ,(is 'lqnOperName fst) (sylc xPairEq ,(is 'lqnOperArgs snd) ,refl)) anr)
					(Lsyl lqnGiveOuts (Lsyl lqnOperGives (Lsyl lqnOperOut anr)))))))))
