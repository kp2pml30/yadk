# Values with no lambda in them are related to themselves alone, either way round: octets as a list, texts, results of the runner
(define-library (frontend lisp push solids)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp push ops) use-all)
		(prefix (only (frontend lisp push kinds) F) frontend/lisp/push/kinds:))
	(export F word utf8)
	(begin
		(define F (unit "frontend/lisp/push/solids"))
		(import-unit F frontend/lisp/push/kinds:F)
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

		# -- A typed value, by the relation of the values for K = 0, or the other way round
		(def F local lqnInner ((M K N Y B class) (dummy l c set)) wff #"E. l E. c ((N = lp_sym l /\ B = lp_typed N c) /\ lqaEither M K Y c)")
		(theorem F lqnTypedOf ((M class) (k a b n y set)) #"a = lp_typed n y /\ lqaEither M k a b -> lqnInner M k n y b"
			(let ((way (λ (lemma side)
						(open `(Lsyl ,lemma (iand ,(fst 'anl) ,(snd 'anr)))
							(list '(l1 c1) (ex '(l1 c1) `(iand ,(fst 'anr) (,side (iand ,(down (fst 'anr)) ,(snd 'anr))))))))))
				(cases* (snd 'Lid) (way 'lpvTyped 'orld) (way 'lpvOfTyped 'orrd))))
		(theorem F lqnTyped ((M class) (p n l a set)) #"(p = lp_typed n a /\ n = lp_sym l) /\ lqnSolid M a -> lqnSolid M p"
			(let ((is (tr (fst 'anl) `(sylc xPairEq ,refl (sylc xPairEq ,(snd 'anl) ,refl)))))
				`(iand (mpbird (Lsyl lpoValueC (iand ,refl (iand ,is ,is))) (Lsyl lpiTyped ,(fst 'anr)))
					(!! iald k (!! iald q (exp
						,(open `(Lsyl lqnTypedOf (iand ,(fst (fst 'anl)) anr))
							(list '(l1 c1)
								(tr (snd (fst 'anr)) (tr `(sylc xPairEq ,refl (sylc xPairEq ,refl (Lsyl lqnIs (iand ,(snd (fst (up 1))) ,(snd 'anr)))))
									(sym (fst (fst (fst (up 1)))))))))))))))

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

		# -- Lists of 1 and of 2; texts and results
		(theorem F lqnOne ((M class) (a x set)) #"a = lm_one x /\ lqnSolid M x -> lqnSolid M a"
			`(!! opsUse n1 (La1i ,(tset '(0 . 0)))
				(Lsyl lqnPair (iand ,(tr (fst 'anl) `(sylc xPairEq ,refl (sylc xPairEq ,refl ,(sym 'anr))))
					(iand ,(snd 'anl) (Lsyl lqnPlain (Lsyl lpyNilPlain anr)))))))
		(theorem F lqnTwo ((M class) (a x y set)) #"a = lp_two x y /\ (lqnSolid M x /\ lqnSolid M y) -> lqnSolid M a"
			`(!! opsUse n1 (La1i ,(tset '(2 y 0 . 0)))
				(Lsyl lqnPair (iand ,(tr (fst 'anl) `(sylc xPairEq ,refl (sylc xPairEq ,refl ,(sym 'anr))))
					(iand ,(down (fst 'anr)) (Lsyl lqnOne (iand anr ,(down (snd 'anr)))))))))
		# the list of the code points CODES
		(define (word codes) (foldr (λ (c l) `(2 (8 . ,c) . ,l)) '(0 . 0) codes))
		(define utf8 (word '(117 116 102 56)))
		(theorem F lqnUtf8 ((M class) (a s set)) #"a = lp_utf8 s -> lqnSolid M a"
			`(!! opsUse l1 (La1i ,(tset utf8)) (!! opsUse n1 (La1i ,(tset (cons 10 utf8))) (!! opsUse b1 (La1i ,(tset '(4 . s)))
				(Lsyl lqnTyped (iand
					(iand ,(tr (up 3) `(sylc xPairEq ,refl (sylc xPairEq ,(sym (at 3 2)) ,(sym (at 3 3))))) ,(tr (at 3 2) `(sylc xPairEq ,refl ,(sym (at 3 1)))))
					(Lsyl lqnPlain (Lsyl lqkBytes ,(at 3 3)))))))))
		# N is the symbol with the list L in P
		(define (named l n codes p) `(!! opsUse ,l (La1i ,(tset (word codes))) (!! opsUse ,n (La1i ,(tset (cons 10 (word codes)))) ,p)))
		# the name whose list is the I-th of D facts, and which is the next one
		(define (name-plain d i) `(Lsyl lqnPlain (Lsyl lqkSym ,(tr (at d (+ i 1)) `(sylc xPairEq ,refl ,(sym (at d i)))))))
		(theorem F lqnOk ((M class) (a x set)) #"a = lp_ok x /\ lqnSolid M x -> lqnSolid M a"
			(named 'l1 'n1 '(79 107)
				`(Lsyl lqnTwo (iand ,(tr (fst (up 2)) `(sylc xPairEq ,refl (sylc xPairEq ,(sym 'anr) ,refl))) (iand ,(name-plain 2 1) ,(snd (up 2)))))))
		(theorem F lqnErr ((M class) (a set)) #"a = lp_errIo -> lqnSolid M a"
			(named 'l1 'n1 '(69 114 114) (named 'l2 'n2 '(105 111)
				`(Lsyl lqnTwo (iand
					,(tr (up 4) `(sylc xPairEq ,refl (sylc xPairEq ,(sym (at 4 2)) (sylc xPairEq ,refl (sylc xPairEq ,(sym (at 4 4)) ,refl)))))
					(iand ,(name-plain 4 1) ,(name-plain 4 3)))))))))
