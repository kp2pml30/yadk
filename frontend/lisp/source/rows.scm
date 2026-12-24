# The rows of the table of the primitives give 1 answer to each call, but for `eq?` and `eqv?` and for what the platform does
(define-library (frontend lisp source rows)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp source primitives) flat)
		(only (frontend lisp source once) grows same-out same-of same-in)
		(only (frontend lisp source one-datum) steps seqs-step with-seq)
		(prefix (only (frontend lisp source one-datum) F) frontend/lisp/source/one-datum:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/source/rows"))
		(import-unit F frontend/lisp/source/one-datum:F)

		# -- An integer is A - B in 1 way, where A or B is 0
		(theorem F rwLow ((B N class)) #"(pNat B /\ pNat N) /\ mz = pAdd B N -> ~ paLT mz B" (proof (by lia :cert ((0 -1)))))
		(theorem F rwLow0 ((B class)) #"pNat B -> ~ paLT B mz" (proof (by lia)))
		(theorem F rwZero ((B N class)) #"(pNat B /\ pNat N) /\ mz = pAdd B N -> B = mz"
			`(Lsyl luTri (iand (iand ,(fst 'anl) (La1i pZeroNat)) (iand (Lsyl rwLow0 ,(fst 'anl)) rwLow))))
		(def F local rwInt ((Z A B class) (dummy n set)) wff #"Z = lp_nat A /\ B = mz \/ A = mz /\ E. n (Z = lp_neg n /\ B = ms n)")
		(theorem F rwIntOf ((Z A B class)) #"lp_diff Z A B /\ (A = mz \/ B = mz) -> rwInt Z A B"
			(lets ((nats '(Lsyl luDiffNat (Lsyl anl (Lsyl anl (Lsyl anl (Lsyl anl anl)))))) (n (at 4 2)) (row (at 4 3))
					(zero (λ (nat-b by) `(Lsyl rwZero (iand (iand ,nat-b ,by) ,(tr2 'anr (snd row))))))
					(alone (λ (by) (tr (snd row) (tr '(Lsyl Taddeq1 anr) (list 'Dadd01 by))))))
				(with-dummies (d1)
					(open (snd (fst 'Lid)) (list '(n)
						(note `(Lsyl indNatCv ,(fst 'anr))
							(cases* (snd (at 2 1))
								(note (cases* (snd (up 3)) (zero (snd nats) n) 'anr)
									`(orld (iand ,(tr (fst row) `(sylc xPairEq ,refl ,(sym (alone n)))) anr)))
								(note (cases* (snd (up 3)) 'anr (zero (fst nats) `(Lsyl pSuccNat ,n)))
									`(orrd (iand anr ,(ex '(n) `(iand ,(fst row) ,(alone `(Lsyl pSuccNat ,n))))))))))))))
		(theorem F rwIntFun ((z a b c d set)) #"rwInt z a b /\ rwInt z c d -> a = c /\ b = d" (proof (by decide)))
		(theorem F rwIntC ((Z W A B class)) #"Z = W -> (rwInt Z A B <-> rwInt W A B)" (proof (by congr)))
		(theorem F rwDiffTwo ((z y a b c d set))
			#"(lp_diff z a b /\ lp_diff y c d) /\ (z = y /\ ((a = mz \/ b = mz) /\ (c = mz \/ d = mz))) -> a = c /\ b = d"
			`(Lsyl rwIntFun (iand (Lsyl rwIntOf (iand ,(fst 'anl) ,(fst (snd 'anr))))
				(mpbird (Lsyl rwIntC ,(fst 'anr)) (Lsyl rwIntOf (iand ,(snd 'anl) ,(snd (snd 'anr))))))))
		(theorem F rwIntOnce ((z set) (A B C D class) (ha #"xSet A") (hb #"xSet B") (hc #"xSet C") (hd #"xSet D")) #"rwInt z A B /\ rwInt z C D -> A = C /\ B = D"
			(proof (by decide)))
		(define (at-zero a b c d)
			`(Lsyl (rwIntOnce ,a ,b ,c ,d) (iand (Lsyl rwIntOf (iand ,(fst 'anl) (La1i (ax_mp mEqId ,(if (eq? a 'xSetS) 'orr 'orl)))))
				(mpbird (Lsyl rwIntC anr) (Lsyl rwIntOf (iand ,(snd 'anl) (La1i (ax_mp mEqId ,(if (eq? c 'xSetS) 'orr 'orl)))))))))
		(theorem F rwDiffOver ((z y a c set)) #"(lp_diff z a mz /\ lp_diff y c mz) /\ z = y -> a = c" (list 'Lsyl 'anl (at-zero 'xSetS (num-set 0) 'xSetS (num-set 0))))
		(theorem F rwDiffUnder ((z y b d set)) #"(lp_diff z mz b /\ lp_diff y mz d) /\ z = y -> b = d" (list 'Lsyl 'anr (at-zero (num-set 0) 'xSetS (num-set 0) 'xSetS)))
		(theorem F rwDiffSides ((z y a d set)) #"(lp_diff z a mz /\ lp_diff y mz d) /\ z = y -> a = mz" (list 'Lsyl 'anl (at-zero 'xSetS (num-set 0) (num-set 0) 'xSetS)))
		(def F local rwWhole ((X class) (dummy n set)) wff #"E. n (X = lp_nat n \/ X = lp_neg n)")
		(theorem F rwDiffIs ((X A B class)) #"lp_diff X A B -> rwWhole X"
			`(Lsyl (!! eximi n ,(cases* 'anr `(orld ,(fst 'anr)) `(orrd ,(fst 'anr)))) anr))
		(theorem F rwDiffVal ((Z W A B C D class)) #"(lp_diff Z A B /\ lp_diff W C D) /\ (A = C /\ B = D) -> Z = W"
			`(Lsyl luDiffFun (iand anl ,(let ((nats (λ (side) `(Lsyl luDiffNat (Lsyl ,side anl)))))
				(tr `(sylc pAddEq ,(fst 'anr) ,(sym (snd 'anr))) `(Daddcom ,(fst (nats 'anr)) ,(snd (nats 'anl))))))))
		(theorem F rwPartsFun ((x y a b m c d n set)) #"(lp_parts x a b m /\ lp_parts y c d n) /\ x = y -> (a = c /\ b = d) /\ m = n"
			(proof (by decide rwDiffTwo rwDiffIs)))
		(theorem F rwNumTwo ((V W A B M C D N class)) #"(lp_num V A B M /\ lp_num W C D N) /\ ((A = C /\ B = D) /\ M = N) -> V = W"
			`(Lsyl luNumFun (iand ,(fst 'anl) (mpbird (Lsyl lmnSwap anr) ,(snd 'anl)))))

		# -- 1 quotient and 1 remainder
		(def F local rwPart ((A M P R class)) wff #"((pNat M /\ pNat P) /\ pNat R) /\ (A = pAdd (pMul M P) R /\ paLT R M)")
		(theorem F rwPartC ((A B M N P R class)) #"A = B /\ M = N -> (rwPart A M P R <-> rwPart B N P R)" (proof (by congr)))
		(theorem F rwMore ((M R class)) #"(pNat M /\ pNat R) /\ paLT R M -> ~ M = mz" (proof (by lia :cert (gt ((0 1))))))
		(theorem F rwPartPos ((A M P R class)) #"rwPart A M P R -> ~ M = mz"
			`(Lsyl rwMore (iand (iand ,(fst (fst 'anl)) ,(snd 'anl)) ,(snd 'anr))))
		(theorem F rwPartRem ((A M P R class)) #"rwPart A M P R -> paRem A M R"
			(lets ((m (fst (fst 'anl))) (p (snd (fst 'anl))))
				`(iand ,(snd 'anr) (word_quoI ,p ,(tr `(Lsyl Taddeq1 (Dmulcom ,p ,m)) (sym (fst 'anr)))))))
		(theorem F rwPartFun ((A M P R Q S class)) #"rwPart A M P R /\ rwPart A M Q S -> P = Q /\ R = S"
			(lets ((of (λ (side p) (p (list 'Lsyl side 'Lid)))) (nats (λ (side) (list 'Lsyl 'anl side))) (m (fst (fst (nats 'anl)))) (p (snd (fst (nats 'anl)))) (q (snd (fst (nats 'anr))))
					(r (snd (nats 'anl))) (s (snd (nats 'anr))) (sum (λ (side) (fst (list 'Lsyl 'anr side))))
					(r=s `(Lmpd (Lsyl rwPartRem anr) (Lmpd (Lsyl rwPartRem anl) (Lmpd ,s (sylc word_remUnique ,m ,r))))))
				`(iand
					(Lsyl (!! luTimesFun d) (iand (iand (iand ,m (Lsyl rwPartPos anl)) (iand ,p ,q))
							,(tr `(Dmulcom ,p ,m) (tr
									`(Lmpd ,(tr `(Daddcom ,r (sylc pMulNat ,m ,p)) (tr (tr2 (sum 'anl) (sum 'anr)) (tr `(Daddcom (sylc pMulNat ,m ,q) ,s) `(Lsyl Taddeq1 ,(sym r=s)))))
										(Lmpd ,r (Lmpd (sylc pMulNat ,m ,q) (Lsyl word_cancel (sylc pMulNat ,m ,p)))))
									`(Dmulcom ,m ,q)))))
					,r=s)))
		(theorem F rwPartTwo ((A B M N P R Q S class)) #"(rwPart A M P R /\ rwPart B N Q S) /\ (A = B /\ M = N) -> P = Q /\ R = S"
			`(Lsyl rwPartFun (iand ,(fst 'anl) (mpbird (Lsyl rwPartC anr) ,(snd 'anl)))))
		(def F local rwDivides ((Q R X Y class) (dummy a b m p q r s set)) wff
			(flat #"E. a E. b E. m E. p E. q E. r E. s (((lp_diff X a b /\ (a = mz \/ b = mz)) /\ (rwPart a m p r /\ rwPart b m q s)) /\
				(lp_diff R r s /\ (lp_diff Y m mz /\ lp_diff Q p q \/ lp_diff Y mz m /\ lp_diff Q q p)))"))
		(theorem F rwDividesOf ((Q R X Y class)) #"lp_divides Q R X Y -> rwDivides Q R X Y"
			(lets ((x (fst 'anl)) (rem (fst 'anr)) (by (snd 'anr)) (nats (λ (p) `(Lsyl luDiffNat ,p)))
					(mpq
						(cases* by
							`(iand ,(fst (nats (fst 'anr))) ,(nats (snd 'anr)))
							`(iand ,(snd (nats (fst 'anr))) (iand ,(snd (nats (snd 'anr))) ,(fst (nats (snd 'anr)))))))
					(m (fst mpq)) (rs (nats (snd rem)))
					(part (λ (n r i) `(iand (iand (iand ,m ,n) ,r) (iand ,(i (snd 'anl)) ,(i (fst rem)))))))
				(open 'Lid
					(list '(a b m p q r s)
						(ex '(a b m p q r s)
							`(Lsyl
								(iand (iand ,x (iand ,(part (fst (snd mpq)) (fst rs) fst) ,(part (snd (snd mpq)) (snd rs) snd))) (iand ,(snd rem) ,by))
								anr))))))
		(theorem F rwDividesFun ((q r p s x y set)) #"rwDivides q r x y /\ rwDivides p s x y -> q = p /\ r = s"
			(proof (by decide rwDiffTwo rwDiffOver rwDiffUnder rwDiffSides rwPartTwo rwPartPos rwDiffVal)))
		(theorem F rwDivideTwo ((q r p s x y set)) #"lp_divides q r x y /\ lp_divides p s x y -> q = p /\ r = s"
			'(Lsyl rwDividesFun (iand (Lsyl rwDividesOf anl) (Lsyl rwDividesOf anr))))
		(def F local rwIsPair ((X class) (dummy y n set)) wff #"E. y E. n X = lm_pair y n")
		(def F local rwIsSymbol ((X class) (dummy n set)) wff #"E. n X = lp_sym n")
		(def F local rwUnary ((N X V class) (dummy y set)) wff
			(flat #"N = lp_car /\ E. y X = lm_pair V y \/ N = lp_cdr /\ E. y X = lm_pair y V \/ N = lp_isNull /\ lp_says V (X = lm_nil) \/
				N = lp_isPair /\ lp_says V (rwIsPair X) \/ N = lp_isInteger /\ lp_says V (lp_isInt X) \/ N = lp_isSymbol /\ lp_says V (rwIsSymbol X) \/
				N = lp_isBoolean /\ lp_says V (X = lp_true \/ X = lm_false) \/ N = lp_isProcedure /\ lp_says V (lp_isProc X)"))
		(theorem F rwUnaryOf ((N X V class)) #"lp_unary N X V -> rwUnary N X V" 'Lid)
		(theorem F rwUnaryOnce ((n x v w set)) #"rwUnary n x v /\ rwUnary n x w -> v = w" (proof (by decide lp_isInt rwIsPair rwIsSymbol lp_isProc)))
		(theorem F rwUnaryFun ((n x v w set)) #"lp_unary n x v /\ lp_unary n x w -> v = w"
			'(Lsyl rwUnaryOnce (iand (Lsyl rwUnaryOf anl) (Lsyl rwUnaryOf anr))))
		(theorem F rwBinaryFun ((n x y v w set)) #"(lp_binary n x y v /\ lp_binary n x y w) /\ (~ n = lp_eq /\ ~ n = lp_eqv) -> v = w" (proof (by decide)))
		(theorem F rwArithFun ((n x y v w set)) #"lp_arith n x y v /\ lp_arith n x y w -> v = w"
			(proof (by decide rwPartsFun rwNumTwo rwDivideTwo)))
		(theorem F rwNotBoth ((n x y v w set)) #"lp_binary n x y v /\ lp_arith n x y w -> mz = u1" (proof (by decide lp_parts lp_num lp_divides lp_same)))

		# -- 1 list of octets for a list of integers, 1 list of octets for a list of characters
		(theorem F rwBelow64 ((B class)) #"paLT B u40 -> paLT B (ms (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1))))))" `(bi1i (ax_mp (Teqcom ,(suc 63)) ordLtCongR)))
		(theorem F rwMorePart ((a b c set)) #"lp_more a b c /\ pNat a -> rwPart c u40 a b"
			`(iand (iand (iand (La1i ,(nat 64)) anr) (sxuBelow ,(nat 63) (La1i xSetS) (Lsyl rwBelow64 anll)))
				(iand ,(tr (snd 'anl) `(Lsyl Taddeq1 (Dmulcom anr (La1i ,(nat 64))))) anll)))
		(theorem F rwPartNat ((A M P R class)) #"rwPart A M P R -> pNat A"
			`(mpbird (Lsyl lgNatC ,(fst 'anr)) (sylc pAddNat (sylc pMulNat ,(fst (fst 'anl)) ,(snd (fst 'anl))) ,(snd 'anl))))
		# a is below a limit, so it is a natural, and what more adds to it is below 64 times that
		(define (natural-below n) `(sxuBelow ,(nat (- n 1)) (La1i xSetS) (mpbird (La1i (ax_mp ,(suc (- n 1)) ordLtCongR)) Lid)))
		(theorem F rwNat8 ((a set)) #"paLT a u8 -> pNat a" (natural-below 8))
		(theorem F rwNat10 ((a set)) #"paLT a u10 -> pNat a" (natural-below 16))
		(theorem F rwNat20 ((a set)) #"paLT a u20 -> pNat a" (natural-below 32))
		(define (limited lemma)
			`(Lsyl ,lemma (iand (iand (iand ,(fst 'anr) (sxuBelow ,(nat 63) (La1i xSetS) (Lsyl rwBelow64 anll))) ,(snd 'anl)) (iand ,(fst 'anl) ,(snd 'anr)))))
		(theorem F rwSum10 ((A B C class)) #"((pNat A /\ pNat B) /\ C = pAdd (pMul A u40) B) /\ (paLT B u40 /\ paLT A u10) -> paLT C u400"
			(proof (by lia :cert ((0 1) (1 1) (2 64)))))
		(theorem F rwSum20 ((A B C class)) #"((pNat A /\ pNat B) /\ C = pAdd (pMul A u40) B) /\ (paLT B u40 /\ paLT A u20) -> paLT C u800"
			(proof (by lia :cert ((0 1) (1 1) (2 64)))))
		(theorem F rwSum400 ((A B C class)) #"((pNat A /\ pNat B) /\ C = pAdd (pMul A u40) B) /\ (paLT B u40 /\ paLT A u400) -> paLT C u10000"
			(proof (by lia :cert ((0 1) (1 1) (2 64)))))
		(theorem F rwMore10 ((a b c set)) #"lp_more a b c /\ (pNat a /\ paLT a u10) -> paLT c u400" (limited 'rwSum10))
		(theorem F rwMore20 ((a b c set)) #"lp_more a b c /\ (pNat a /\ paLT a u20) -> paLT c u800" (limited 'rwSum20))
		(theorem F rwMore400 ((a b c set)) #"lp_more a b c /\ (pNat a /\ paLT a u400) -> paLT c u10000" (limited 'rwSum400))
		(define (wider n m) `(Lmpd (La1i ,(lt n m)) (sylc ordTrans ,(natural-below n) Lid)))
		(theorem F rwUp80 ((c set)) #"paLT c u80 -> paLT c u800" (wider 128 2048))
		(theorem F rwUp800 ((c set)) #"paLT c u800 -> paLT c u10000" (wider 2048 65536))
		(theorem F rwRuneFun ((c d o r p q set)) #"(lp_rune c o p /\ lp_rune d r q) /\ (c = d /\ p = q) -> o = r"
			(proof (by decide rwNat8 rwNat10 rwNat20 rwMore10 rwMore20 rwMore400 rwUp80 rwUp800 rwMorePart rwPartNat rwPartTwo lp_scalar)))
		# 2 derivations by a rule of pairs <Y, X>, with the same X
		(def F local rwText ((Y X class) (dummy l s t set)) wff #"A. l A. s A. t (Y = pr l s /\ X = pr l t -> s = t)")
		(theorem F rwTextC ((Y X Z W class)) #"Y = Z /\ X = W -> (rwText Y X <-> rwText Z W)" (proof (by congr)))
		(def F local rwTexts ((dummy y x set)) class #"relationClass y x (rwText y x)")
		(theorem F rwTextsAt ((y x set) (bound l s t set)) #"pr y x e. rwTexts <-> A. l A. s A. t (y = pr l s /\ x = pr l t -> s = t)" (same-in 'rwTextC))
		(define (one-text mem) (same-of '(bi1i (!! rwTextsAt l3 s3 t3)) mem '(l3 s3 t3) '((La1i xSetS) (La1i xSetS) (La1i xSetS)) '(l3 . s3) '(l3 . t3) 's3 't3))
		(theorem F rwOctUse ((l k s t set))
			#"(pr l s e. loWith loSeqs lp_octetsRule rwTexts /\ sx_ind lp_octetsRule (pr k t)) /\ l = k -> s = t"
			(one-text `(Lsyl loUse (iand ,(fst 'anl) (mpbird (Lsyl sx_indCong (sylc xPairEq anr ,refl)) ,(snd 'anl))))))
		(theorem F rwOctOut ((i j y x set) (bound l s t z u set))
			#"((A. z (z es. i -> z ec. loWith loSeqs lp_octetsRule rwTexts) /\ loNamed i y) /\ (A. u (u es. j -> u ec. sxuOf lp_octetsRule) /\ loNamed j x)) /\ (y = pr l s /\ x = pr l t) -> s = t"
			(proof (by decide rwOctUse word_below sxrSeq)))
		(theorem F rwOctOnce ((bound l s t set)) #"lp_octets l s /\ lp_octets l t -> s = t"
			(one-text
				`(Lsyl loUse (anim1
						(!! loOnce i j x y z u loOctMono ,(seqs-step with-seq)
							(Lsyl (bi2i (!! rwTextsAt l2 s2 t2)) (!! iald l2 (!! iald s2 (!! iald t2 (exp
								(Lsyl (!! rwOctOut l2 s2 t2 z u) (iand
									(iand (iand ,(fst (fst 'anl)) (Lsyl ,(steps 'z with-seq) ,(fst 'anl)))
										(iand ,(fst (snd 'anl)) (Lsyl ,(steps 'u '(Lsyl loOctSeq sxuOfAt)) ,(snd 'anl))))
									anr))))))))))))
		(def F local rwRunes ((i y set) (dummy c o p l set)) wff
			#"y = pr lm_nil lm_nil \/ E. c E. o E. p E. l ((pr p l e. i /\ lp_rune c o p) /\ y = pr o (lp_c c l))")
		(theorem F rwRunesC ((i y j x set)) #"i = j /\ y = x -> (rwRunes i y <-> rwRunes j x)" (proof (by congr)))
		(theorem F rwRunesAt ((i y set)) #"iterEdge i y lp_decodesRule <-> rwRunes i y"
			(with-dummies (d1 d2 d3 d4) `(!! relationAt i1 y1 @ exp @ Lsyl rwRunesC (iand ,(eqs 'anl) ,(eqs 'anr)))))
		(theorem F rwRunesMore ((r s y set) (bound z set)) #"A. z (z es. r -> z ec. s) /\ rwRunes r y -> rwRunes s y" (proof (by decide lp_rune)))
		(theorem F rwRunesMono () #"sx_mono lp_decodesRule" (grows 'rwRunesAt 'rwRunesMore))
		(def F local rwCode ((Y X class) (dummy l s t set)) wff #"A. l A. s A. t (Y = pr s l /\ X = pr t l -> s = t)")
		(theorem F rwCodeC ((Y X Z W class)) #"Y = Z /\ X = W -> (rwCode Y X <-> rwCode Z W)" (proof (by congr)))
		(def F local rwCodes ((dummy y x set)) class #"relationClass y x (rwCode y x)")
		(theorem F rwCodesAt ((y x set) (bound l s t set)) #"pr y x e. rwCodes <-> A. l A. s A. t (y = pr s l /\ x = pr t l -> s = t)" (same-in 'rwCodeC))
		(define (one-code mem) (same-of '(bi1i (!! rwCodesAt l3 s3 t3)) mem '(l3 s3 t3) '((La1i xSetS) (La1i xSetS) (La1i xSetS)) '(s3 . l3) '(t3 . l3) 's3 't3))
		(theorem F rwCodeUse ((l k s t set))
			#"(pr s l e. loWith seq_univ lp_decodesRule rwCodes /\ sx_ind lp_decodesRule (pr t k)) /\ l = k -> s = t"
			(one-code `(Lsyl loUse (iand ,(fst 'anl) (mpbird (Lsyl sx_indCong (sylc xPairEq ,refl anr)) ,(snd 'anl))))))
		(theorem F rwCodeOut ((i j y x set) (bound l s t z u set))
			#"((A. z (z es. i -> z ec. loWith seq_univ lp_decodesRule rwCodes) /\ rwRunes i y) /\ (A. u (u es. j -> u ec. sxuOf lp_decodesRule) /\ rwRunes j x)) /\ (y = pr s l /\ x = pr t l) -> s = t"
			(proof (by decide rwCodeUse rwRuneFun)))
		(theorem F rwCodeOnce ((bound l s t set)) #"lp_decodes s l /\ lp_decodes t l -> s = t"
			(one-code
				`(Lsyl loUse (anim1
						(!! loOnce i j x y z u rwRunesMono (La1i seq_univAt)
							,(same-out 'rwRunesAt '(bi2i (!! rwCodesAt l2 s2 t2)) '(l2 s2 t2) '(!! rwCodeOut l2 s2 t2 z u)))))))
		))
