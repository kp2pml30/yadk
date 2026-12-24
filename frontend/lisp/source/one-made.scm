# What the reader makes of a list that it turned round is 1 value: digits are of 1 number, and code points of 1 list of octets
(define-library (frontend lisp source one-made)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (logic word lia) lia-add)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp source once) grows same-out use-in same-of same-in)
		(prefix (only (frontend lisp source one-octets) F) frontend/lisp/source/one-octets:)
		(prefix (only (frontend lisp source ground) F) frontend/lisp/source/ground:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/source/one-made"))
		(import-unit F frontend/lisp/source/one-octets:F)
		(import-unit F frontend/lisp/source/ground:F)
		(define (step-at c) `(!! relationAt i1 y1 @ exp @ Lsyl ,c (iand ,(eqs 'anl) ,(eqs 'anr))))
		# the last steps of 2 derivations by the rule R, of Y with M for what is below it, and of X
		(define (last-steps r m step y x)
			(str "((A. z (z es. i -> z ec. loWith seq_univ " r " " m #") /\ " step #" i y) /\ (A. u (u es. j -> u ec. sxuOf " r #") /\ " step
				#" j x)) /\ (y = " y #" /\ x = " x ")"))
		(define (sets n) (map (λ (i) '(La1i xSetS)) (iota 0 1 n)))

		# -- Numbers
		(theorem F lbDiffFun ((V W A B class)) #"lp_diff V A B /\ lp_diff W A B -> V = W"
			(let ((nats '(Lsyl luDiffNat anl))) `(Lsyl luDiffFun (iand Lid (Daddcom ,(fst nats) ,(snd nats))))))
		(theorem F lbNumberFun ((S N V W class)) #"lr_number S N V /\ lr_number S N W -> V = W" (proof (by decide lbDiffFun)))
		(theorem F lbNumberC ((S N T O V class)) #"S = T /\ N = O -> (lr_number S N V <-> lr_number T O V)" (proof (by congr)))
		(theorem F lbNumberTwo ((S N T O V W class)) #"(S = T /\ N = O) /\ (lr_number S N V /\ lr_number T O W) -> V = W"
			`(Lsyl lbNumberFun (iand ,(fst 'anr) (mpbird (Lsyl lbNumberC anl) ,(snd 'anr)))))

		# -- Digits
		(def F local lbDigits ((b i y set) (dummy n m c v l set)) wff
			(flat #"E. n y = pr (pr n lm_nil) n \/
				E. n E. m E. c E. v E. l ((pr (pr (pAdd (pMul b n) v) l) m e. i /\ (sxt_digit u10 c v /\ paLT v b)) /\ y = pr (pr n (lp_c c l)) m)"))
		(theorem F lbDigitsC ((b i y j x set)) #"i = j /\ y = x -> (lbDigits b i y <-> lbDigits b j x)" (proof (by congr)))
		(theorem F lbDigitsAt ((b i y set)) #"iterEdge i y (lr_digitsRule b) <-> lbDigits b i y"
			(with-dummies (n1 n2 n3 n4 n5) (step-at 'lbDigitsC)))
		(theorem F lbDigitsMore ((b r s y set) (bound z set)) #"A. z (z es. r -> z ec. s) /\ lbDigits b r y -> lbDigits b s y" (proof (by decide sxt_digit)))
		(theorem F lbDigitsMono ((b set)) #"sx_mono (lr_digitsRule b)" (grows 'lbDigitsAt 'lbDigitsMore))
		(def F local lbNumber ((b set) (Y X class) (dummy n l m w set)) wff
			#"A. n A. l A. m A. w (Y = pr (pr n l) m /\ X = pr (pr n l) w -> pNat b /\ pNat n -> m = w)")
		(theorem F lbNumbersC ((b set) (Y X Z W class)) #"Y = Z /\ X = W -> (lbNumber b Y X <-> lbNumber b Z W)" (proof (by congr)))
		(def F local lbNumbers ((b set) (dummy y x set)) class #"relationClass y x (lbNumber b y x)")
		(theorem F lbNumbersAt ((b y x set) (bound n l m w set))
			#"pr y x e. lbNumbers b <-> A. n A. l A. m A. w (y = pr (pr n l) m /\ x = pr (pr n l) w -> pNat b /\ pNat n -> m = w)" (same-in 'lbNumbersC))
		(theorem F lbDigitsUse ((N M class) (b l m k w set))
			(flat #"((pr (pr N l) m e. loWith seq_univ (lr_digitsRule b) (lbNumbers b) /\ sx_ind (lr_digitsRule b) (pr (pr M k) w)) /\ (pNat b /\ pNat N)) /\
				(N = M /\ l = k) -> m = w")
			(use-in '(bi1i (!! lbNumbersAt n1 l1 m1 w1))
				`(Lsyl loUse (iand ,(fst (fst 'anl))
						(mpbird (Lsyl sx_indCong (sylc xPairEq (sylc xPairEq ,(fst 'anr) ,(snd 'anr)) ,refl)) ,(snd (fst 'anl)))))
				'(n1 l1 m1 w1) (cons `(Lsyl ws_natSet ,(snd (snd 'anl))) (sets 3)) '((n1 . l1) . m1) '((n1 . l1) . w1)
				(λ (p is)
					(let ((nats (snd (fst (up 6)))))
						(tr (sym (is 'm1)) (tr `(Lmpd (iand ,(fst nats) (mpbird (Lsyl lgNatC ,(is 'n1)) ,(snd nats))) ,p) (is 'w1)))))))
		(theorem F lbValue ((c v set)) #"sxt_digit u10 c v -> pNat v" '(Lsyl sxuDigitNat (iand (La1i xSetS) Lid)))
		(theorem F lbValueTwo ((c d v w set)) #"c = d /\ (sxt_digit u10 c v /\ sxt_digit u10 d w) -> v = w"
			`(Lsyl sxuDigitFun (iand (iand (La1i xSetS) ,(fst 'anr)) (mpbird (Lsyl sxrDigitC (iand (iand ,refl anl) ,refl)) ,(snd 'anr)))))
		(theorem F lbDigitsNext ((b n v l m k u d w set))
			(flat #"((pr (pr (pAdd (pMul b n) v) l) m e. loWith seq_univ (lr_digitsRule b) (lbNumbers b) /\ sx_ind (lr_digitsRule b) (pr (pr (pAdd (pMul b k) u) d) w)) /\
				((pNat b /\ pNat n) /\ pNat v)) /\ ((n = k /\ v = u) /\ l = d) -> m = w")
			(let ((nats (snd 'anl)))
				`(Lsyl lbDigitsUse
					(iand (iand ,(fst 'anl) (iand ,(fst (fst nats)) (sylc pAddNat (sylc pMulNat ,(fst (fst nats)) ,(snd (fst nats))) ,(snd nats))))
						(iand (sylc pAddEq (Lsyl Tmuleq2 ,(fst (fst 'anr))) ,(snd (fst 'anr))) ,(snd 'anr))))))
		(define two-digits (last-steps "(lr_digitsRule b)" "(lbNumbers b)" "lbDigits b" "pr (pr n l) m" "pr (pr n l) w"))
		(theorem F lbDigitsEnd ((b i j y x set) (bound n l m w z u set)) (str two-digits #" /\ (pNat b /\ pNat n) -> m = w")
			(proof (by decide lbValue lbValueTwo lbDigitsNext pNat)))
		(theorem F lbDigitsOnce ((b set) (Y class)) #"sx_ind (lr_digitsRule b) Y -> Y e. loWith seq_univ (lr_digitsRule b) (lbNumbers b)"
			`(!! loOnce i j x y z u lbDigitsMono (La1i seq_univAt)
				,(same-out 'lbDigitsAt '(bi2i (!! lbNumbersAt n l m w)) '(n l m w) '(exp (!! lbDigitsEnd n l m w z u)))))
		(theorem F lbDigitsTwo ((b d l k n m set)) #"(pNat b /\ (b = d /\ l = k)) /\ (lr_digits b l n /\ lr_digits d k m) -> n = m"
			(let ((is (snd 'anl)))
				`(Lsyl lbDigitsUse
					(iand
						(iand (iand (Lsyl lbDigitsOnce ,(snd (fst 'anr))) (mpbird (Lsyl lgDigitsC (iand ,(fst is) ,refl)) ,(snd (snd 'anr))))
							(iand ,(fst 'anl) (La1i ,(nat 0))))
						(iand ,refl ,(snd is))))))
		# a sign is no digit
		(theorem F lbPlusStep ((i y b c l m set)) #"(lbDigits b i y /\ y = pr (pr mz (lp_c c l)) m) /\ c = sxt_plus -> mz = u1" (proof (by decide)))
		(theorem F lbMinusStep ((i y b c l m set)) #"(lbDigits b i y /\ y = pr (pr mz (lp_c c l)) m) /\ c = sxt_minus -> mz = u1" (proof (by decide)))
		(theorem F lbSignStep ((i y b c l m set)) #"(lbDigits b i y /\ y = pr (pr mz (lp_c c l)) m) /\ (c = sxt_plus \/ c = sxt_minus) -> mz = u1"
			(cases* 'anr '(Lsyl lbPlusStep (anim1 anl)) '(Lsyl lbMinusStep (anim1 anl))))
		(theorem F lbSign ((b k c l m set)) #"(lr_digits b k m /\ k = lp_c c l) /\ (c = sxt_plus \/ c = sxt_minus) -> mz = u1"
			`(Lmpd anr (Lsyl
					(!! sxuInv x1 j1 z1 lbDigitsMono
						(exp (Lsyl lbSignStep (iand (iand (Lsyl (bi1i lbDigitsAt) ,(snd (fst 'anl))) ,(snd 'anl)) anr))))
					(mpbid (Lsyl sx_indCong (sylc xPairEq (sylc xPairEq ,refl ,(snd 'anl)) ,refl)) ,(snd (fst 'anl))))))
		(theorem F lbCode ((c v set)) #"sxt_digit u10 c v -> pNat c"
			(let ((below (λ (n p) `(sxuBelow ,(nat n) (La1i xSetS) ,(snd p)))))
				(cases* 'Lid (cases* 'anr `(sylc absurd (La1i ,(ne 16 256)) ,(fst 'anr)) (below 57 (fst (snd 'anr))))
					(cases* (snd 'anr) (below 102 (fst 'anr)) (below 70 (fst 'anr))))))
		(theorem F lbCodeStep ((i y b c l m set)) #"lbDigits b i y /\ y = pr (pr mz (lp_c c l)) m -> pNat c" (proof (by decide lbCode)))
		(theorem F lbCodeOf ((b k c l m set)) #"lr_digits b k m /\ k = lp_c c l -> pNat c"
			`(Lsyl (!! sxuInv x1 j1 z1 lbDigitsMono (Lsyl lbCodeStep (anim1 (Lsyl (bi1i lbDigitsAt) anr))))
				(mpbid (Lsyl sx_indCong (sylc xPairEq (sylc xPairEq ,refl anr) ,refl)) ,(snd 'anl))))
		(theorem F lbHashedFun ((l v w set)) #"lr_hashed l v /\ lr_hashed l w -> v = w"
			(proof (by decide lbDigitsTwo lbCodeOf lbSign lbNumberTwo)))

		# -- The octets of a code point: how many there are is seen from the range that it is in
		(def F local lbMore ((A B C class)) wff #"(pNat A /\ pNat B) /\ lp_more A B C")
		(def F local lbRune ((C L M class) (dummy a b c d e f set)) wff
			(flat #"paLT C u80 /\ L = lp_c C M \/
				E. a E. b (((~ paLT C u80 /\ paLT C u800) /\ lbMore a b C) /\ L = lp_c2 (pAdd (pAdd u80 u40) a) (pAdd u80 b) M) \/
				E. a E. b E. c E. e ((((~ paLT C u80 /\ ~ paLT C u800) /\ paLT C u10000) /\ (lbMore a b e /\ lbMore e c C)) /\
					L = lp_c3 (pAdd (pAdd u80 (pAdd u40 u20)) a) (pAdd u80 b) (pAdd u80 c) M) \/
				E. a E. b E. c E. d E. e E. f ((((~ paLT C u80 /\ ~ paLT C u800) /\ ~ paLT C u10000) /\ (lbMore a b e /\ (lbMore e c f /\ lbMore f d C))) /\
					L = lp_c2 (pAdd (pAdd (pAdd u80 u40) (pAdd u20 u10)) a) (pAdd u80 b) (lp_c2 (pAdd u80 c) (pAdd u80 d) M))"))
		(theorem F lbLow ((A B D E class))
			#"((pNat A /\ pNat B) /\ (pNat D /\ pNat E)) /\ (paLT A D /\ pAdd (pMul A u40) B = pAdd (pMul D u40) E) -> ~ paLT B u40"
			(proof (by lia :cert ((1 64) (0 -1)))))
		(theorem F lbHead ((A B D E class))
			#"((pNat A /\ pNat B) /\ (pNat D /\ pNat E)) /\ ((paLT B u40 /\ paLT E u40) /\ pAdd (pMul A u40) B = pAdd (pMul D u40) E) -> A = D"
			(let ((low (λ (nats below same) `(Lsyl inot (exp (sylc absurd (Lsyl lbLow (iand ,(down nats) (iand anr ,(down same)))) ,(down below)))))))
				`(Lsyl luTri (iand (iand ,(fst (fst 'anl)) ,(fst (snd 'anl)))
						(iand ,(low 'anl (fst (fst 'anr)) (snd 'anr))
							,(low `(iand ,(snd 'anl) ,(fst 'anl)) (snd (fst 'anr)) (sym (snd 'anr))))))))
		(theorem F lbRest ((A B D E class)) #"((pNat A /\ pNat B) /\ (pNat D /\ pNat E)) /\ (A = D /\ pAdd (pMul A u40) B = pAdd (pMul D u40) E) -> B = E"
			(proof (by lia :cert ((1 1) (0 -64)))))
		(theorem F lbMoreFun ((A B C D E G class)) #"C = G /\ (lbMore A B C /\ lbMore D E G) -> A = D /\ B = E"
			(lets
				((m (fst 'anr)) (n (snd 'anr)) (nats `(iand ,(fst m) ,(fst n))) (same (tr2 (snd (snd m)) (tr 'anl (snd (snd n)))))
					(a=d `(Lsyl lbHead (iand ,nats (iand (iand ,(fst (snd m)) ,(fst (snd n))) ,same)))))
				`(iand ,a=d (Lsyl lbRest (iand ,nats (iand ,a=d ,same))))))
		(theorem F lbRuneFun ((c d m k set) (L K class)) #"(c = d /\ m = k) /\ (lbRune c L m /\ lbRune d K k) -> L = K" (proof (by decide lbMoreFun)))
		(theorem F lbNatOf ((A B C class)) #"lbMore A B C -> pNat C"
			`(mpbird (Lsyl lgNatC ,(snd 'anr)) (sylc pAddNat (sylc pMulNat ,(fst 'anl) (La1i ,(nat 64))) ,(snd 'anl))))
		(theorem F lbBelow ((G wff) (A N B class) (nb #"pNat B") (e #"ms B = N") (ha #"xSet A") (h #"G -> paLT A N")) #"G -> pNat A"
			'(sxuBelow nb (La1i ha) (mpbird (La1i (ax_mp e ordLtCongR)) h)))
		(define (high a c) (str "(paLT A " a #" /\ (pNat A /\ pNat B)) /\ (pNat C /\ (paLT B u40 /\ C = pAdd (pMul A u40) B)) -> paLT C " c))
		(theorem F lbHigh1 ((A B C class)) (high "u20" "u800") (proof (by lia :cert ((0 1) (2 1) (1 64)))))
		(theorem F lbHigh2 ((A B C class)) (high "u10" "u400") (proof (by lia :cert ((0 1) (2 1) (1 64)))))
		(theorem F lbHigh3 ((A B C class)) (high "u400" "u10000") (proof (by lia :cert ((0 1) (2 1) (1 64)))))
		(theorem F lbOver1 ((C class)) #"pNat C /\ ~ paLT C u800 -> ~ paLT C u80" (proof (by lia :cert ((0 1)))))
		(theorem F lbOver2 ((C class)) #"pNat C /\ ~ paLT C u10000 -> ~ paLT C u800" (proof (by lia :cert ((0 1)))))
		(theorem F lbRuneOf ((c set) (L M class)) #"lp_rune c L M -> lbRune c L M"
			(lets
				((below (λ (n p) `(lbBelow ,(nat (- n 1)) ,(suc (- n 1)) xSetS ,p))) (r (at 1 1)) (h (fst (fst r))) (l (snd r)) (over (fst (snd (fst r))))
					(more (λ (a m) `(iand (iand ,a ,(below 64 (fst m))) ,m))) (nat-of (λ (m) `(Lsyl lbNatOf ,m)))
					(limit (λ (lemma a m) `(Lsyl ,lemma (iand (iand ,a ,(fst m)) (iand ,(nat-of m) ,(snd m)))))) (high? (λ (lemma m p) `(Lsyl ,lemma (iand ,(nat-of m) ,p)))))
				(with-dummies (n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12) (open 'Lid
					(list '() (nth-or 0 4 'anr))
					(list '(a b)
						(lets ((a (fst h)) (m (more (below 32 a) (snd h))))
							(nth-or 1 4 (ex '(a b) `(iand (iand (iand ,(snd (fst r)) ,(limit 'lbHigh1 a m)) ,m) ,l)))))
					(list '(a b c1 e)
						(lets ((a (fst h)) (m (more (below 16 a) (fst (snd h)))) (n (more (nat-of m) (snd (snd h)))))
							(nth-or 2 4 (ex '(a b c1 e)
								`(iand (iand (iand (iand ,(high? 'lbOver1 n over) ,over) ,(limit 'lbHigh3 (limit 'lbHigh2 a m) n)) (iand ,m ,n)) ,l)))))
					(list '(a b c1 d e f)
						(lets
							((m (more (below 8 (fst h)) (fst (snd h)))) (n (more (nat-of m) (fst (snd (snd h))))) (o (more (nat-of n) (snd (snd (snd h)))))
								(over2 (high? 'lbOver2 o over)))
							(nth-or 3 4 (ex '(a b c1 d e f)
								`(iand (iand (iand (iand ,(high? 'lbOver1 o over2) ,over2) ,over) (iand ,m (iand ,n ,o))) ,l)))))))))
		(theorem F lbRuneTwo ((c d l k m n set)) #"(c = d /\ m = n) /\ (lp_rune c l m /\ lp_rune d k n) -> l = k"
			'(Lsyl lbRuneFun (anim2 (anim lbRuneOf lbRuneOf))))

		# -- The octets of a text
		(def F local lbDecodes ((i y set) (dummy c o p l set)) wff
			#"y = pr lm_nil lm_nil \/ E. c E. o E. p E. l ((pr p l e. i /\ lp_rune c o p) /\ y = pr o (lp_c c l))")
		(theorem F lbDecodesC ((i y j x set)) #"i = j /\ y = x -> (lbDecodes i y <-> lbDecodes j x)" (proof (by congr)))
		(theorem F lbDecodesAt ((i y set)) #"iterEdge i y lp_decodesRule <-> lbDecodes i y" (with-dummies (n1 n2 n3 n4) (step-at 'lbDecodesC)))
		(theorem F lbDecodesMore ((r s y set) (bound z set)) #"A. z (z es. r -> z ec. s) /\ lbDecodes r y -> lbDecodes s y" (proof (by decide lp_rune)))
		(theorem F lbDecodesMono () #"sx_mono lp_decodesRule" (grows 'lbDecodesAt 'lbDecodesMore))
		(def F local lbOctet ((Y X class) (dummy l o p set)) wff #"A. l A. o A. p (Y = pr o l /\ X = pr p l -> o = p)")
		(theorem F lbOctetC ((Y X Z W class)) #"Y = Z /\ X = W -> (lbOctet Y X <-> lbOctet Z W)" (proof (by congr)))
		(def F local lbOctets ((dummy y x set)) class #"relationClass y x (lbOctet y x)")
		(theorem F lbOctetsAt ((y x set) (bound l o p set)) #"pr y x e. lbOctets <-> A. l A. o A. p (y = pr o l /\ x = pr p l -> o = p)" (same-in 'lbOctetC))
		(theorem F lbDecodesUse ((L K class) (o p set))
			#"(pr o L e. loWith seq_univ lp_decodesRule lbOctets /\ sx_ind lp_decodesRule (pr p K)) /\ (xSet L /\ L = K) -> o = p"
			(same-of '(bi1i (!! lbOctetsAt l3 o3 p3))
				`(Lsyl loUse (iand ,(fst 'anl) (mpbird (Lsyl sx_indCong (sylc xPairEq ,refl ,(snd 'anr))) ,(snd 'anl))))
				'(l3 o3 p3) (cons (fst 'anr) (sets 2)) '(o3 . l3) '(p3 . l3) 'o3 'p3))
		(theorem F lbDecodesNext ((o p l k set)) #"(pr o l e. loWith seq_univ lp_decodesRule lbOctets /\ sx_ind lp_decodesRule (pr p k)) /\ l = k -> o = p"
			'(Lsyl lbDecodesUse (anim2 (iand (La1i xSetS) Lid))))
		(theorem F lbDecodesEnd ((i j y x set) (bound l o p z u set))
			(str (last-steps "lp_decodesRule" "lbOctets" "lbDecodes" "pr o l" "pr p l") " -> o = p") (proof (by decide lbDecodesNext lbRuneTwo)))
		(theorem F lbDecodesOnce ((Y class)) #"sx_ind lp_decodesRule Y -> Y e. loWith seq_univ lp_decodesRule lbOctets"
			`(!! loOnce i j x y z u lbDecodesMono (La1i seq_univAt)
				,(same-out 'lbDecodesAt '(bi2i (!! lbOctetsAt l o p)) '(l o p) '(!! lbDecodesEnd l o p z u))))
		(theorem F lbDecodesFun ((o p set) (B class)) #"xSet B /\ (lp_decodes o B /\ lp_decodes p B) -> o = p"
			`(Lsyl lbDecodesUse (iand (iand (Lsyl lbDecodesOnce ,(fst 'anr)) ,(snd 'anr)) (iand anl ,refl))))))
