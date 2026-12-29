# The rows of the table of the primitives give 1 answer to each call, and the operations 1 result for each event
(define-library (frontend lisp source rows)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp source machine) flat)
		(prefix (only (frontend lisp source bits) F) frontend/lisp/source/bits:)
		(prefix (only (frontend lisp source one-octets) F) frontend/lisp/source/one-octets:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/source/rows"))
		(import-unit F frontend/lisp/source/bits:F)
		(import-unit F frontend/lisp/source/one-octets:F)

		# -- An integer is A - B in 1 way, where A or B is 0
		(theorem F rwLow ((B N class)) #"(pNat B /\ pNat N) /\ mz = pAdd B N -> ~ paLT mz B" (proof (by lia :cert ((0 -1)))))
		(theorem F rwLow0 ((B class)) #"pNat B -> ~ paLT B mz" (proof (by lia)))
		(theorem F rwAddsNone ((B N class)) #"(pNat B /\ pNat N) /\ mz = pAdd B N -> B = mz"
			`(Lsyl luTri (iand (iand ,(fst 'anl) (La1i pZeroNat)) (iand (Lsyl rwLow0 ,(fst 'anl)) rwLow))))
		(def F local rwInt ((Z A B class) (dummy n set)) wff #"Z = lp_nat A /\ B = mz \/ A = mz /\ E. n (Z = lp_neg n /\ B = ms n)")
		(theorem F rwIntOf ((Z A B class)) #"lp_diff Z A B /\ (A = mz \/ B = mz) -> rwInt Z A B"
			(lets ((nats '(Lsyl luDiffNat (Lsyl anl (Lsyl anl (Lsyl anl (Lsyl anl anl)))))) (n (at 4 2)) (row (at 4 3))
					(zero (λ (nat-b by) `(Lsyl rwAddsNone (iand (iand ,nat-b ,by) ,(tr2 'anr (snd row))))))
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
		(theorem F rwDiffVal ((Z W A B C D class)) #"(lp_diff Z A B /\ lp_diff W C D) /\ (A = C /\ B = D) -> Z = W"
			`(Lsyl luDiffFun (iand anl ,(let ((nats (λ (side) `(Lsyl luDiffNat (Lsyl ,side anl)))))
				(tr `(sylc pAddEq ,(fst 'anr) ,(sym (snd 'anr))) `(Daddcom ,(fst (nats 'anr)) ,(snd (nats 'anl))))))))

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
			(lets ((nats (λ (side) (list 'Lsyl 'anl side))) (m (fst (fst (nats 'anl)))) (p (snd (fst (nats 'anl)))) (q (snd (fst (nats 'anr))))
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

		# -- Sums, products and the order do not see which A - B an integer is
		(define nats8 #"(((pNat A /\ pNat B) /\ (pNat C /\ pNat D)) /\ ((pNat E /\ pNat K) /\ (pNat G /\ pNat H))) /\ ")
		(define cross #"(pAdd A K = pAdd B E /\ pAdd C H = pAdd D G)")
		(theorem F rwAdd ((A B C D E K G H class)) (string-append nats8 cross #" -> pAdd (pAdd A C) (pAdd K H) = pAdd (pAdd B D) (pAdd E G)")
			(proof (by lia :cert ((0 1) (1 1)))))
		(theorem F rwCrossed ((A B C D E K G H class)) (string-append nats8 cross #" -> pAdd (pAdd A D) (pAdd K G) = pAdd (pAdd B C) (pAdd E H)")
			(proof (by lia :cert ((0 1) (1 -1)))))
		(theorem F rwLess ((A B C D E K G H class)) (string-append nats8 "(" cross #" /\ paLT (pAdd A D) (pAdd B C)) -> paLT (pAdd E H) (pAdd K G)")
			(proof (by lia :cert ((2 1) (0 -1) (1 1)))))
		(theorem F rwTerms ((X1 X2 X3 X4 Y1 Y2 Y3 Y4 Z1 Z2 Z3 Z4 class))
			(string-append #"(((pNat X1 /\ pNat X2) /\ (pNat X3 /\ pNat X4)) /\ (((pNat Y1 /\ pNat Y2) /\ (pNat Y3 /\ pNat Y4)) /\ ((pNat Z1 /\ pNat Z2) /\ (pNat Z3 /\ pNat Z4)))) /\ "
				#"((pAdd X1 Z1 = pAdd X4 Z2 /\ pAdd X3 Z3 = pAdd X2 Z4) /\ (pAdd Z2 Y3 = pAdd Z4 Y1 /\ pAdd Z1 Y2 = pAdd Z3 Y4)) -> "
				#"pAdd (pAdd X1 X2) (pAdd Y3 Y4) = pAdd (pAdd X3 X4) (pAdd Y1 Y2)")
			(proof (by lia :cert ((0 1) (1 -1) (2 1) (3 -1)))))
		(define (mul a b) `(sylc pMulNat ,a ,b))
		(theorem F rwMul ((A B C D E K G H class))
			(string-append nats8 cross #" -> pAdd (pAdd (pMul A C) (pMul B D)) (pAdd (pMul E H) (pMul K G)) = pAdd (pAdd (pMul A D) (pMul B C)) (pAdd (pMul E G) (pMul K H))")
			(lets ((n (λ (i j k) (i (j (k 'anl))))) (a (n fst fst fst)) (b (n snd fst fst)) (c (n fst snd fst)) (d (n snd snd fst))
					(e (n fst fst snd)) (k (n snd fst snd)) (g (n fst snd snd)) (h (n snd snd snd))
					(times (λ (c) (tr (sym `(Daddmul ,a ,k ,c)) (tr `(Lsyl Tmuleq1 ,(fst 'anr)) `(Daddmul ,b ,e ,c)))))
					(of (λ (e) (tr (sym `(Dmuladd ,e ,c ,h)) (tr `(Lsyl Tmuleq2 ,(snd 'anr)) `(Dmuladd ,e ,d ,g)))))
					(four (λ (w x y z) `(iand (iand ,w ,x) (iand ,y ,z)))))
				`(Lsyl rwTerms
					(iand
						(iand ,(four (mul a c) (mul b d) (mul a d) (mul b c))
							(iand ,(four (mul e g) (mul k h) (mul e h) (mul k g)) ,(four (mul k c) (mul e c) (mul k d) (mul e d))))
						,(four (times c) (times d) (of e) (of k))))))
		(define diffs #"((lp_diff x a b /\ lp_diff y c d) /\ (lp_diff x e k /\ lp_diff y g h))")
		# the premises of the ones above, from DIFFS by the proof P
		(define (parts p)
			(lets ((nats (λ (i j) `(Lsyl luDiffNat ,(i (j p))))) (is (λ (i) `(Lsyl lfCross (iand ,(i (fst p)) ,(i (snd p)))))))
				(values `(iand (iand ,(nats fst fst) ,(nats snd fst)) (iand ,(nats fst snd) ,(nats snd snd))) `(iand ,(is fst) ,(is snd)))))
		(define (same lemma) (lets ((ns is (parts 'anl))) `(Lsyl luDiffFun (iand anr (Lsyl ,lemma (iand ,ns ,is))))))
		(theorem F rwAddTwo ((x y a b c d e k g h v w set)) (string-append diffs #" /\ (lp_diff v (pAdd a c) (pAdd b d) /\ lp_diff w (pAdd e g) (pAdd k h)) -> v = w") (same 'rwAdd))
		(theorem F rwSubTwo ((x y a b c d e k g h v w set)) (string-append diffs #" /\ (lp_diff v (pAdd a d) (pAdd b c) /\ lp_diff w (pAdd e h) (pAdd k g)) -> v = w") (same 'rwCrossed))
		(theorem F rwMulTwo ((x y a b c d e k g h v w set))
			(string-append diffs #" /\ (lp_diff v (pAdd (pMul a c) (pMul b d)) (pAdd (pMul a d) (pMul b c)) /\ lp_diff w (pAdd (pMul e g) (pMul k h)) (pAdd (pMul e h) (pMul k g))) -> v = w")
			(same 'rwMul))
		(theorem F rwLessTwo ((x y a b c d e k g h set)) (string-append diffs #" /\ paLT (pAdd a d) (pAdd b c) -> paLT (pAdd e h) (pAdd k g)")
			(lets ((ns is (parts 'anl))) `(Lsyl rwLess (iand ,ns (iand ,is anr)))))

		# -- Octets
		(theorem F rwOctetsC ((A B C D class)) #"A = B /\ C = D -> (lp_octets A C <-> lp_octets B D)" (proof (by congr)))
		(theorem F rwOctets ((l s t set)) #"lp_octets l s /\ lp_octets l t -> s = t"
			(let ((read (λ (i side) `(mpbird (Lsyl rwOctetsC (iand ,(at 3 1) ,(at 3 i))) ,(side (up 3))))))
				`(!! opsUse l1 (La1i xSetS) (!! opsUse s1 (La1i xSetS) (!! opsUse t1 (La1i xSetS)
							,(tr2 (at 3 2) (tr `(Lsyl (!! loBytesOnce l1 s1 t1) (iand ,(read 2 fst) ,(read 3 snd))) (at 3 3))))))))
		(theorem F rwSeqC ((B C N class)) #"B = C -> (bytes_seq B N <-> bytes_seq C N)" (proof (by congr)))
		(theorem F rwLength ((B C N M class)) #"(bytes_seq B N /\ bytes_seq C M) /\ B = C -> N = M"
			`(Lmpd (mpbird (Lsyl rwSeqC anr) ,(snd 'anl)) (Lsyl bytes_lengthUnique ,(fst 'anl))))
		(theorem F rwByte ((s set) (bound i b c set)) #"x_seq s /\ (bytes_at s i b /\ bytes_at s i c) -> b = c"
			`(Lsyl (bi2i mSetEq) (Lmpd ,(snd 'anr) (Lmpd ,(fst 'anr) (Lsyl (!! bytes_unique i b c) anl)))))
		(theorem F rwByteC ((s t i j b c set)) #"s = t /\ (i = j /\ b = c) -> (bytes_at s i b <-> bytes_at t j c)"
			`(bitrd (La1i xEdge) (bitrd (Lsyl lnInC (iand (sylc xPairEq ,(fst 'anr) ,(snd 'anr)) anl)) (La1i (ax_mp xEdge bicom)))))
		(theorem F rwByteTwo ((s t i j b c set)) #"((x_seq s /\ bytes_at s i b) /\ bytes_at t j c) /\ (s = t /\ i = j) -> b = c"
			(lets ((h (up 3)) (read (λ (s i b p) `(mpbird (Lsyl rwByteC (iand ,s (iand ,i ,b))) ,p))))
				`(!! opsUse i1 (La1i xSetS) (!! opsUse b1 (La1i xSetS) (!! opsUse c1 (La1i xSetS)
							,(tr2 (at 3 2) (tr
									`(Lsyl (!! rwByte i1 b1 c1) (iand ,(fst (fst (fst h)))
										(iand ,(read refl (at 3 1) (at 3 2) (snd (fst (fst h)))) ,(read (fst (snd h)) (tr (at 3 1) (snd (snd h))) (at 3 3) (snd (fst h))))))
									(at 3 3))))))))

		# -- The rows
		(def F local rwIsPair ((X class) (dummy y n set)) wff #"E. y E. n X = lm_pair y n")
		(def F local rwIsSymbol ((X class) (dummy n set)) wff #"E. n X = lp_sym n")
		(def F local rwIsBytes ((X class) (dummy n set)) wff #"E. n X = lp_bytes n")
		(def F local rwIsTyped ((X class) (dummy y n set)) wff #"E. y E. n X = lp_typed y n")
		(def F local rwUnary ((N X V class) (dummy y n set)) wff
			(flat #"N = lp_car /\ E. y X = lm_pair V y \/ N = lp_cdr /\ E. y X = lm_pair y V \/ N = lp_isNull /\ lp_says V (X = lm_nil) \/
				N = lp_isPair /\ lp_says V (rwIsPair X) \/ N = lp_isInteger /\ lp_says V (lp_isInt X) \/ N = lp_isSymbol /\ lp_says V (rwIsSymbol X) \/
				N = lp_isBoolean /\ lp_says V (X = lp_true \/ X = lm_false) \/ N = lp_isProcedure /\ lp_says V (lp_isProc X) \/
				N = lp_isBytes /\ lp_says V (rwIsBytes X) \/ N = lp_ofList /\ E. y (lp_octets X y /\ V = lp_bytes y) \/
				N = lp_length /\ E. y E. n (X = lp_bytes y /\ (bytes_seq y n /\ V = lp_nat n)) \/ N = lp_isTyped /\ lp_says V (rwIsTyped X) \/
				N = lp_typeName /\ E. y X = lp_typed V y \/ N = lp_inner /\ E. y X = lp_typed y V"))
		(theorem F rwUnaryOf ((N X V class)) #"lp_unary N X V -> rwUnary N X V" 'Lid)
		(theorem F rwUnaryOnce ((n x v w set)) #"rwUnary n x v /\ rwUnary n x w -> v = w"
			(proof (by decide lp_isInt rwIsPair rwIsSymbol lp_isProc rwIsBytes rwIsTyped rwOctets rwLength)))
		(theorem F rwUnaryC ((N X Y V class)) #"X = Y -> (lp_unary N X V <-> lp_unary N Y V)" (proof (by congr)))
		(theorem F rwUnaryTwo ((n x y v w set)) #"(lp_unary n x v /\ lp_unary n y w) /\ x = y -> v = w"
			`(Lsyl rwUnaryOnce (iand (Lsyl rwUnaryOf ,(fst 'anl)) (Lsyl rwUnaryOf (mpbird (Lsyl rwUnaryC anr) ,(snd 'anl))))))
		(def F local rwTwo ((N X Y V class)) wff #"lp_binary N X Y V \/ lp_arith N X Y V \/ lp_bits N X Y V")
		(theorem F rwBinaryFun ((n x y v w set)) #"lp_binary n x y v /\ lp_binary n x y w -> v = w" (proof (by decide lp_small rwByteTwo)))
		(theorem F rwArithFun ((n x y v w set)) #"lp_arith n x y v /\ lp_arith n x y w -> v = w"
			(proof (by decide rwAddTwo rwSubTwo rwMulTwo rwLessTwo rwDivideTwo)))
		(theorem F rwNotBoth ((n x y v w set)) #"lp_binary n x y v /\ lp_arith n x y w -> mz = u1" (proof (by decide lp_diff lp_divides lp_says x_seq bytes_at)))
		(theorem F rwNotBits ((n x y v set)) #"lbiIsBits n /\ (lp_binary n x y v \/ lp_arith n x y v) -> mz = u1"
			(proof (by decide lp_diff lp_divides lp_says x_seq bytes_at)))
		(theorem F rwBitsOnly ((n x y a b v w set)) #"lp_bits n y b w /\ (lp_binary n x a v \/ lp_arith n x a v) -> mz = u1" '(Lsyl rwNotBits (anim1 lbiBitsIs)))
		(theorem F rwBinaryBits ((n x y v w set)) #"lp_binary n x y v /\ lp_bits n x y w -> mz = u1" '(Lsyl rwBitsOnly (iand anr (Lsyl orl anl))))
		(theorem F rwArithBits ((n x y v w set)) #"lp_arith n x y v /\ lp_bits n x y w -> mz = u1" '(Lsyl rwBitsOnly (iand anr (Lsyl orr anl))))
		(theorem F rwTwoOnce ((n x y v w set)) #"rwTwo n x y v /\ rwTwo n x y w -> v = w"
			(proof (by decide rwBinaryFun rwArithFun lp_bitsOnce rwNotBoth rwBinaryBits rwArithBits)))
		(theorem F rwTwoC ((N X Y Z W V class)) #"X = Z /\ Y = W -> (rwTwo N X Y V <-> rwTwo N Z W V)" (proof (by congr)))
		(theorem F rwTwoTwo ((n x y z u v w set)) #"(rwTwo n x y v /\ rwTwo n z u w) /\ (x = z /\ y = u) -> v = w"
			`(Lsyl rwTwoOnce (iand ,(fst 'anl) (mpbird (Lsyl rwTwoC anr) ,(snd 'anl)))))
		(def F local rwPure ((N A V class) (dummy x y set)) wff #"E. x (A = lm_one x /\ lp_unary N x V) \/ E. x E. y (A = lp_two x y /\ rwTwo N x y V)")
		(theorem F rwPureOf ((N A V class)) #"lp_pure N A V -> rwPure N A V" 'Lid)
		(theorem F rwPureOnce ((n a v w set)) #"rwPure n a v /\ rwPure n a w -> v = w" (proof (by decide rwUnaryTwo rwTwoTwo)))
		(theorem F rwPureC ((N A B V class)) #"A = B -> (lp_pure N A V <-> lp_pure N B V)" (proof (by congr)))
		(theorem F rwPureTwo ((n a b v w set)) #"(lp_pure n a v /\ lp_pure n b w) /\ a = b -> v = w"
			`(Lsyl rwPureOnce (iand (Lsyl rwPureOf ,(fst 'anl)) (Lsyl rwPureOf (mpbird (Lsyl rwPureC anr) ,(snd 'anl))))))
		(theorem F rwPureError ((n a v set)) #"lp_pure n a v /\ n = lp_error -> mz = u1"
			(proof (by decide lp_diff lp_divides lp_says lp_octets bytes_seq x_seq bytes_at)))

		# -- The table and the operations, as wffs
		(define y-is #"(y = pr a (pr e v) /\ x = pr a (pr f w))")
		(def F local rwRow ((N Y class) (dummy a e v w s k set)) wff
			(flat #"E. a E. e E. v (Y = pr a (pr e v) /\ (e = mz /\ E. w (v = lm_one w /\ lp_pure N a w) \/
				(N = lp_error /\ v = mz) /\ E. s E. k ((a = lm_one (lp_utf8 s) /\ bytes_seq s k) /\ e = lm_err s)))"))
		(def F local rwOperation ((N Y class) (dummy a e v set)) wff #"E. a E. e E. v (Y = pr a (pr e v) /\ lp_operation N a e v)")
		(theorem F rwRowC ((N Y M X class)) #"N = M /\ Y = X -> (rwRow N Y <-> rwRow M X)" (proof (by congr)))
		(theorem F rwOperationC ((N Y M X class)) #"N = M /\ Y = X -> (rwOperation N Y <-> rwOperation M X)" (proof (by congr)))
		(define (is-row c) `(!! relationAt n1 y1 @ exp @ Lsyl ,c (iand ,(eqs 'anl) ,(eqs 'anr))))
		(theorem F rwRowAt ((n y set)) #"iterEdge n y lp_table <-> rwRow n y" (with-dummies (d1 d2 d3 d4 d5 d6) (is-row 'rwRowC)))
		(theorem F rwOperationAt ((n y set)) #"iterEdge n y lp_operations <-> rwOperation n y" (with-dummies (d1 d2 d3) (is-row 'rwOperationC)))
		(theorem F rwRowOnce ((n y x a e v f w set)) (string-append #"(rwRow n y /\ rwRow n x) /\ " y-is #" -> e = f /\ v = w")
			(proof (by decide rwPureTwo rwPureError bytes_seq)))
		# the operations that `lp_gives` tells of
		(theorem F rwGivesName ((n a v set)) #"lp_gives n a v -> ((n = ln_put \/ n = ln_get) \/ (n = ln_open \/ n = ln_seek)) \/ n = ln_close"
			(proof (by decide ln_put ln_get ln_open ln_seek ln_close bytes_seq finiteNat lp_isFile lp_isDir)))
		(theorem F rwOperationOnce ((n a e v w set)) #"lp_operation n a e v /\ lp_operation n a e w -> v = w"
			(proof (by decide io_starts bytes_seq finiteNat lp_gives lp_failed (through rwGivesName))))
		(theorem F rwOperationD ((N A E B K V class)) #"A = B /\ E = K -> (lp_operation N A E V <-> lp_operation N B K V)" (proof (by congr)))
		(theorem F rwOperationTwo ((n a e b f v w set)) #"(lp_operation n a e v /\ lp_operation n b f w) /\ (a = b /\ e = f) -> v = w"
			`(Lsyl rwOperationOnce (iand ,(fst 'anl) (mpbird (Lsyl rwOperationD anr) ,(snd 'anl)))))
		(theorem F rwOperationRow ((n y x a e v w set)) #"(rwOperation n y /\ rwOperation n x) /\ (y = pr a (pr e v) /\ x = pr a (pr e w)) -> v = w"
			(proof (by decide rwOperationTwo)))
		# from <N, Y> and <N, X> in the class of which EDGES says what its edges are
		(define (once edges row)
			(let ((edge (λ (i side) `(Lsyl (bi1i ,edges) (Lsyl (bi2i xEdge) (sylc xElL (sylc xPairEq ,refl ,(sym (at 2 i))) ,(side (up 2))))))) (set '(La1i (xSetP xSetS (xSetP xSetS xSetS)))))
				`(!! opsUse y1 ,set (!! opsUse x1 ,set (Lsyl ,row (iand (iand ,(edge 1 fst) ,(edge 2 snd)) (iand ,(at 2 1) ,(at 2 2))))))))
		(theorem F pub lp_tableOnce ((n a e v f w set)) #"pr n (pr a (pr e v)) e. lp_table /\ pr n (pr a (pr f w)) e. lp_table -> e = f /\ v = w"
			(once 'rwRowAt 'rwRowOnce))
		(theorem F pub lp_operationsOnce ((n a e v w set)) #"pr n (pr a (pr e v)) e. lp_operations /\ pr n (pr a (pr e w)) e. lp_operations -> v = w"
			(once 'rwOperationAt 'rwOperationRow))))
