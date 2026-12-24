# What a primitive says to the world has no lambda in it, so it stands for itself; then all rows of the table of the primitives
(define-library (frontend lisp push effects)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset the)
		(only (frontend lisp push ops) use-all)
		(prefix (only (frontend lisp push prims) F) frontend/lisp/push/prims:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/effects"))
		(import-unit F frontend/lisp/push/prims:F)
		# -- Values that are related to themselves alone, either way round
		(def F local lqnStay ((M K A B class)) wff #"lqaEither M K A B -> B = A")
		(theorem F lqnStayC ((M K A B L D class)) #"K = L /\ B = D -> (lqnStay M K A B <-> lqnStay M L A D)" (proof (by congr)))
		(def F local lqnAlone ((M A class) (dummy k b set)) wff #"A. k A. b lqnStay M k A b")
		(theorem F lqnAloneAt ((M A class) (k b set)) #"lqnAlone M A -> lqnStay M k A b" (use-all '(k1 b1) '(k b) 'lqnStayC))
		(def F local lqnSolid ((M A class)) wff #"lpr_value M A A /\ lqnAlone M A")
		(theorem F lqnSolidC ((M A B class)) #"A = B -> (lqnSolid M A <-> lqnSolid M B)" (proof (by congr)))
		(theorem F lqnIs ((M class) (k a b set)) #"lqnSolid M a /\ lqaEither M k a b -> b = a" '(imp (Lsyl lqnAloneAt anr)))
		(theorem F lqnPlain ((M class) (a set)) #"lpr_plain a -> lqnSolid M a" '(iand lpiPlain (!! iald k (!! iald b (exp lqkPlainOf)))))
		(theorem F lqnPair ((M class) (p a b set)) #"p = lm_pair a b /\ (lqnSolid M a /\ lqnSolid M b) -> lqnSolid M p"
			`(iand
				(mpbird (Lsyl lpoValueC (iand ,refl (iand anl anl))) (Lsyl lpiPair (iand ,(fst (fst 'anr)) ,(fst (snd 'anr)))))
				(!! iald k (!! iald q (exp
					,(open `(Lsyl lqaPair (iand ,(fst 'anl) anr))
						(list '(c1 d1)
							(let ((is (λ (side) `(Lsyl lqnIs (iand ,(side (snd (fst (up 1)))) ,(side (snd 'anr)))))))
								(tr (fst 'anr) (tr `(sylc xPairEq ,refl (sylc xPairEq ,(is fst) ,(is snd))) (sym (fst (fst (up 1))))))))))))))

		# -- Octets
		(def F local lqnOct ((I Y class) (dummy b l s set)) wff
			#"Y = pr lm_nil bytes_empty \/ E. b E. l E. s ((pr l s e. I /\ word_below word_mod8 b) /\ Y = pr (lm_pair (lp_nat b) l) (seq_cons b s))")
		(theorem F lqnOctC ((i y j x set)) #"i = j /\ y = x -> (lqnOct i y <-> lqnOct j x)" (proof (by congr)))
		(theorem F lqnOctAt ((i y set)) #"iterEdge i y lp_octetsRule <-> lqnOct i y"
			(with-dummies (d1 d2 d3) `(!! relationAt i1 y1 @ exp @ Lsyl lqnOctC (iand ,(eqs 'anl) ,(eqs 'anr)))))
		(def F local lqnFine ((M Y L S class)) wff #"Y = pr L S /\ (lqnSolid M L /\ sxrSeq S)")
		(theorem F lqnFineC ((M Y L S K T class)) #"L = K /\ S = T -> (lqnFine M Y L S <-> lqnFine M Y K T)" (proof (by congr)))
		(def F local lqnText ((M Y class) (dummy l s set)) wff #"E. l E. s lqnFine M Y l s")
		(theorem F lqnTextC ((M Y X class)) #"Y = X -> (lqnText M Y <-> lqnText M X)" (proof (by congr)))
		(theorem F lqnTextPut ((M Y class) (l s set)) #"lqnFine M Y l s -> lqnText M Y"
			`(!! xPut l1 xSetS (!! xPut s1 xSetS (mpbird (Lsyl lqnFineC (iand ,(at 2 1) ,(at 2 2))) ,(up 2)))))
		(theorem F lqnTextOf ((M class) (l s set)) #"lqnText M (pr l s) -> lqnSolid M l /\ sxrSeq s"
			(open 'Lid
				(list '(l1 s1)
					(let ((is '(xInjD xSetS xSetS xSetS xSetS (Lsyl anl anr))))
						`(iand (mpbird (Lsyl lqnSolidC ,(fst is)) ,(fst (snd 'anr))) (mpbird (Lsyl sxrSeqC ,(snd is)) ,(snd (snd 'anr))))))))
		(def F local lqnTexts ((M class) (dummy y set)) class #"{y | lqnText M y}")
		(theorem F lqnTextsAt ((M X class)) #"X e. lqnTexts M -> lqnText M X" '(!! sx_abE y v lqnTextC))
		(theorem F lqnTextsIn ((M class) (y set)) #"lqnText M y -> y ec. lqnTexts M" '(bi2i (ax_mp mEqId (!! indBeta x lqnTextC))))
		(theorem F lqnNoText ((M class) (y set)) #"y = pr lm_nil bytes_empty -> lqnText M y"
			`(!! opsUse n1 (La1i ,(tset '(0 . 0))) (!! opsUse s1 (La1i (ax_mp sxrSeq0 sxrSeqSet))
				(Lsyl lqnTextPut (iand ,(tr (up 2) `(sylc xPairEq ,(sym (at 2 1)) ,(sym (at 2 2))))
					(iand (Lsyl lqnPlain (Lsyl lpyNilPlain ,(at 2 1))) (mpbird (Lsyl sxrSeqC anr) (La1i sxrSeq0))))))))
		(theorem F lqnMoreText ((M class) (y b l s set)) #"y = pr (lm_pair (lp_nat b) l) (seq_cons b s) /\ (lqnSolid M l /\ sxrSeq s) -> lqnText M y"
			(let ((seq `(sylc sxrSeqCons (La1i xSetS) ,(snd (snd 'Lid)))))
				`(!! opsUse o1 (La1i ,(tset '(8 . b))) (!! opsUse n1 (La1i ,(tset '(2 o1 . l))) (!! opsUse s1 ,(downs 2 `(Lsyl sxrSeqSet ,seq))
					(Lsyl lqnTextPut (iand
						,(tr (fst (up 3)) `(sylc xPairEq ,(sym (tr (at 3 2) `(sylc xPairEq ,refl (sylc xPairEq ,(at 3 1) ,refl)))) ,(sym (at 3 3))))
						(iand (Lsyl lqnPair (iand ,(at 3 2) (iand (Lsyl lqnPlain (Lsyl lqkNat ,(at 3 1))) ,(fst (snd (up 3))))))
							(mpbird (Lsyl sxrSeqC anr) ,(downs 3 seq))))))))))
		(theorem F lqnOctets ((M class) (l s set)) #"lp_octets l s -> lqnSolid M l"
			`(Lsyl anl (Lsyl lqnTextOf (Lsyl lqnTextsAt (!! sx_indInd2 i y z (exp (Lsyl lqnTextsIn
				,(open '(Lsyl (bi1i lqnOctAt) anr)
					(list '() '(Lsyl lqnNoText anr))
					(list '(b1 l1 s1)
						`(Lsyl lqnMoreText (iand ,(snd 'anr) (Lsyl lqnTextOf (Lsyl lqnTextsAt
							(sylc (!! sxuSub z) ,(fst (up 1)) ,(fst (fst 'anr))))))))))))))))

		# -- The primitives with an effect
		(theorem F lqnTwo ((M class) (a x y set)) #"a = lp_two x y /\ (lqnSolid M x /\ lqnSolid M y) -> lqnSolid M a"
			`(!! opsUse n1 (La1i ,(tset '(0 . 0))) (!! opsUse n2 (La1i ,(tset '(2 y . n1)))
				(Lsyl lqnPair (iand ,(tr (fst (up 2)) `(sylc xPairEq ,refl (sylc xPairEq ,refl ,(sym (tr (at 2 2) `(sylc xPairEq ,refl (sylc xPairEq ,refl ,(at 2 1))))))))
					(iand ,(fst (snd (up 2)))
						(Lsyl lqnPair (iand ,(at 2 2) (iand ,(snd (snd (up 2))) (Lsyl lqnPlain (Lsyl lpyNilPlain ,(at 2 1))))))))))))
		(theorem F lqnOne ((M class) (a x set)) #"a = lm_one x /\ lqnSolid M x -> lqnSolid M a"
			`(!! opsUse n1 (La1i ,(tset '(0 . 0)))
				(Lsyl lqnPair (iand ,(tr (fst 'anl) `(sylc xPairEq ,refl (sylc xPairEq ,refl ,(sym 'anr))))
					(iand ,(snd 'anl) (Lsyl lqnPlain (Lsyl lpyNilPlain anr)))))))
		(theorem F lqnMessage ((M class) (a l set)) #"a = lm_one (lp_str l) -> lqnSolid M a"
			`(!! opsUse n1 (La1i ,(tset '(13 . l)))
				(Lsyl lqnOne (iand ,(tr 'anl `(sylc xPairEq ,refl (sylc xPairEq ,(sym 'anr) ,refl))) (Lsyl lqnPlain (Lsyl lqkStr anr))))))
		(theorem F lqnToSys ((M class) (a x set)) #"a = lp_two lp_sys x /\ lqnSolid M x -> lqnSolid M a"
			`(!! opsUse n1 (La1i ,(tset '(11 . 0)))
				(Lsyl lqnTwo (iand ,(tr (fst 'anl) `(sylc xPairEq ,refl (sylc xPairEq ,(sym 'anr) ,refl)))
					(iand (Lsyl lqnPlain (Lsyl lqkSys anr)) ,(snd 'anl))))))
		(theorem F lqnNumber ((M class) (a n set)) #"a = lp_two lp_sys (lp_nat n) -> lqnSolid M a"
			`(!! opsUse n1 (La1i ,(tset '(8 . n)))
				(Lsyl lqnToSys (iand ,(tr 'anl `(sylc xPairEq ,refl (sylc xPairEq ,refl (sylc xPairEq ,refl (sylc xPairEq ,(sym 'anr) ,refl)))))
					(Lsyl lqnPlain (Lsyl lqkNat anr))))))
		(theorem F lqnListed ((M class) (a l s set)) #"a = lp_two lp_sys l /\ lp_octets l s -> lqnSolid M a" '(Lsyl lqnToSys (anim2 lqnOctets)))
		(theorem F lqnAsks ((M class) (n a e v set)) #"lp_effect n a e v -> lqnSolid M a"
			(proof (by decide word_below io_starts bytes_seq lp_says (back lqnMessage lqnNumber) (through lqnListed) (same lqnSolidC))))
		(def F local lqnGiven ((M V class) (dummy w set)) wff #"E. w (V = lm_one w /\ lpr_value M w w)")
		(def F local lqnGives ((M V W class)) wff #"V = lm_one W /\ lpr_value M W W")
		(theorem F lqnGivesC ((M V W U class)) #"W = U -> (lqnGives M V W <-> lqnGives M V U)" (proof (by congr)))
		(theorem F lqnGivenPut ((M V class) (w set)) #"lqnGives M V w -> lqnGiven M V" '(!! xPut w1 xSetS (mpbird (Lsyl lqnGivesC anr) anl)))
		(theorem F lqnSaid ((M class) (A wff) (v w set)) #"v = lm_one w /\ lp_says w A -> lqnGiven M v"
			'(Lsyl lqnGivenPut (anim2 (Lsyl lpiPlain lqmSaid))))
		(theorem F lqnNo ((M class) (v set)) #"v = lm_one lm_false -> lqnGiven M v"
			`(!! opsUse n1 (La1i ,(tset '(1 . 0)))
				(Lsyl lqnGivenPut (iand ,(tr 'anl `(sylc xPairEq ,refl (sylc xPairEq ,(sym 'anr) ,refl))) (Lsyl lpiPlain (Lsyl lqkFalse anr))))))
		(theorem F lqnTold ((M class) (v x s set)) #"v = lm_one x /\ lp_octets x s -> lqnGiven M v"
			'(Lsyl lqnGivenPut (anim2 (Lsyl anl lqnOctets))))
		(theorem F lqnGive ((M class) (n a e v set)) #"lp_effect n a e v -> v = mz \/ lqnGiven M v"
			(proof (by decide word_below io_starts bytes_seq lp_says lqnGiven (back lqnNo) (through lqnSaid lqnTold))))

		# -- The table
		(def F local lqnMade ((N A V class) (dummy w set)) wff #"E. w (V = lm_one w /\ lp_pure N A w)")
		(def F local lqnSays ((N A E V class)) wff #"E = mz /\ lqnMade N A V \/ lp_effect N A E V")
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

		# the values V and W that 2 rows give
		(def F local lqnPairs ((M K V W A B class)) wff #"(V = lm_one A /\ W = lm_one B) /\ lqmThen M K A B")
		(theorem F lqnPairsC ((M K V W A B C D class)) #"A = C /\ B = D -> (lqnPairs M K V W A B <-> lqnPairs M K V W C D)" (proof (by congr)))
		(def F local lqnOuts ((M K V W class) (dummy a b set)) wff #"V = mz /\ W = mz \/ E. a E. b lqnPairs M K V W a b")
		(theorem F lqnOutsPut ((M K V W class) (a b set)) #"lqnPairs M K V W a b -> lqnOuts M K V W"
			`(orrd (!! xPut a1 xSetS (!! xPut b1 xSetS (mpbird (Lsyl lqnPairsC (iand ,(at 2 1) ,(at 2 2))) ,(up 2))))))
		(def F local lqnLineAt ((M K N C E V W class)) wff #"pr N (pr C (pr E W)) e. lp_table /\ lqnOuts M K V W")
		(theorem F lqnLineAtC ((M K N C E V W U class)) #"W = U -> (lqnLineAt M K N C E V W <-> lqnLineAt M K N C E V U)" (proof (by congr)))
		(def F local lqnLineTo ((M K N C E V class) (dummy w set)) wff #"E. w lqnLineAt M K N C E V w")
		(theorem F lqnLinePut ((M K N C E V class) (w set)) #"lqnLineAt M K N C E V w -> lqnLineTo M K N C E V"
			'(!! xPut w1 xSetS (mpbird (Lsyl lqnLineAtC anr) anl)))
		(theorem F lqnPureLine ((M class) (k n a c e v w set) (bound x y set))
			#"((~ E. x E. y n = pr x y /\ lqaEither M k a c) /\ e = mz) /\ lqnHas n a v w -> lqnLineTo M k n c e v"
			(open `(Lsyl (!! lqmPure x y) (iand (iand ,(fst (fst 'anl)) ,(snd 'anr)) ,(snd (fst 'anl))))
				(list '(w1)
					`(!! opsUse v1 (La1i ,(tset '(2 w1 0 . 0)))
						(Lsyl lqnLinePut (iand
							(Lsyl lqnPureIn (iand ,(snd (fst (up 2))) (iand anr ,(fst (at 2 1)))))
							(Lsyl lqnOutsPut (iand (iand ,(fst (snd (up 2))) anr) ,(snd (at 2 1))))))))))
		(theorem F lqnGiveOuts ((M K class) (v set)) #"v = mz \/ lqnGiven M v -> lqnOuts M K v v"
			(with-dummies (d1 d2) (open 'Lid
				(list '() '(orld (iand anr anr)))
				(list '(w0) `(Lsyl lqnOutsPut (iand (iand ,(fst 'anr) ,(fst 'anr)) (exp ,(snd (at 2 1)))))))))
		(theorem F lqnEffectLine ((M class) (k n a c e v set)) #"lp_effect n a e v /\ lqaEither M k a c -> lqnLineTo M k n c e v"
			`(Lsyl lqnLinePut (iand
				(sylc xElL (sylc xPairEq ,refl (sylc xPairEq ,(sym '(Lsyl lqnIs (anim1 lqnAsks))) ,refl)) (Lsyl lqnIn (orrd anl)))
				(Lsyl lqnGiveOuts (Lsyl lqnGive anl)))))
		(theorem F lqnLine ((M class) (k n a c e v set) (bound x y set))
			#"(~ E. x E. y n = pr x y /\ lqaEither M k a c) /\ pr n (pr a (pr e v)) e. lp_table -> lqnLineTo M k n c e v"
			(cases* '(Lsyl lqnOut anr)
				(open (snd 'anr) (list '(w0) `(Lsyl (!! lqnPureLine x y) (iand (iand ,(fst (up 2)) ,(fst (at 2 1))) anr))))
				`(Lsyl lqnEffectLine (iand anr ,(snd (fst (up 1)))))))))
