# The primitives of 2 integers in the runtime: `arithmetic`, `compute`, `divide`, `divide-by` and `divided`
(define-library (frontend lisp lower proof arith)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-add)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) ANY BV64 enter)
		(only (frontend sx baseline proof blocks) number-text)
		(only (frontend lisp lower proof makes) body-of)
		(only (frontend lisp lower proof answers) run-to BIT)
		(frontend lisp lower proof lets)
		(only (frontend lisp lower proof sumset) sums-in bits-by)
		(only (frontend lisp lower proof quotients) no-sum)
		(prefix (only (frontend lisp lower proof same) F) frontend/lisp/lower/proof/same:)
		(prefix (only (frontend lisp lower proof rests) F) frontend/lisp/lower/proof/rests:)
		(prefix (only (frontend lisp lower proof shifts) F) frontend/lisp/lower/proof/shifts:)
		(prefix (only (frontend lisp lower proof sumset) F) frontend/lisp/lower/proof/sumset:)
		(prefix (only (frontend lisp lower proof result) F) frontend/lisp/lower/proof/result:)
		(prefix (only (frontend lisp lower proof shiftcount) F) frontend/lisp/lower/proof/shiftcount:)
		(prefix (only (frontend lisp lower proof bigbits) F) frontend/lisp/lower/proof/bigbits:)
		(prefix (only (frontend lisp lower proof orwords) F) frontend/lisp/lower/proof/orwords:)
		(prefix (only (frontend lisp lower proof bigcmp) F) frontend/lisp/lower/proof/bigcmp:))
	(export F some-primitive)
	(begin
		(define F (unit "frontend/lisp/lower/proof/arith"))
		(import-unit F frontend/lisp/lower/proof/same:F)
		(import-unit F frontend/lisp/lower/proof/rests:F)
		(import-unit F frontend/lisp/lower/proof/shifts:F)
		(import-unit F frontend/lisp/lower/proof/sumset:F)
		(import-unit F frontend/lisp/lower/proof/result:F)
		(import-unit F frontend/lisp/lower/proof/shiftcount:F)
		(import-unit F frontend/lisp/lower/proof/bigbits:F)
		(import-unit F frontend/lisp/lower/proof/orwords:F)
		(import-unit F frontend/lisp/lower/proof/bigcmp:F)
		(define V 'xSetS)
		(define half (expt 2 29))

		# -- The results

		(theorem F lzSumInts ((I A B set) (bound v set)) #"~ (lp_isInt A /\ lp_isInt B) -> ~ E. v v e. lz_sums I A B"
			'(con3 (!! eex v (syl (eori lz_arithInts (syl anl lp_bitsInts)) lzSumsE))))
		(theorem F lzBitsCount ((I A B C V class)) #"B = C -> (lp_bits I A B V <-> lp_bits I A C V)" (proof (by congr)))
		(theorem F lzNotPast ((N Y class)) #"pNat N /\ Y = pAdd u20000000 N -> ~ paLT Y u20000000" (proof (by lia :cert ((0 -1)))))
		(theorem F lzSignCount ((i A B v y set)) #"((i = lp_shl \/ i = lp_shr) /\ (lp_diff B y u20000000 /\ paLT y u20000000)) /\ lp_bits i A B v -> mz = u1"
			(uses '(n) `(Lsyl anr (Lsyl (!! lzDiffE n) ,(pth 'anl 'anr 'anl))) (split (snd 'anr)
				`(sylc absurd (Lsyl lzNotPast (iand (Lsyl indNatCv ,(fst 'anlr)) ,(snd 'anr))) ,(pth (up 2) 'anl 'anr 'anr))
				`(sylc absurd (Lsyl lp_shiftNeg ,(pth (up 2) 'anl 'anl)) (mpbid (Lsyl lzBitsCount ,(fst 'anr)) ,(snd (up 2)))))))
		(theorem F lzShlPast ((i set)) (str "i = " (number-text 26) " -> ~ paLT i " (number-text 13)) (proof (by lia :cert ((0 -1)))))
		(theorem F lzShrPast ((i set)) (str "i = " (number-text 27) " -> ~ paLT i " (number-text 13)) (proof (by lia :cert ((0 -1)))))
		(theorem F lzShiftPast ((i set)) (str #"i = lp_shl \/ i = lp_shr -> ~ paLT i " (number-text 13)) '(eori lzShlPast lzShrPast))
		(theorem F lzSumNeg ((B A i y set) (bound v set)) #"(i = lp_shl \/ i = lp_shr) /\ (lp_diff B y u20000000 /\ paLT y u20000000) -> ~ E. v v e. lz_sums i A B"
			(no-sum `(sylc absurd (Lsyl lzShiftPast ,(pth (up 2) 'anl)) (Lsyl anr (Lsyl lzArithRange anr))) `(Lsyl lzSignCount (iand ,(up 2) anr))))

		(define (given-sums facts) (given "(lz_sums i A B)" facts))

		# the names 1, 2 .. of a block with the types and values ROWS, how a proof looks them up, and their proofs
		(define (frame-of names rows)
			(foldr (λ (a s) (if s (str a " /\\ (" s ")") a)) #f (zip (λ (r n) (str "skv_is G " n " (pr " (car r) " " (cadr r) ")")) rows names)))
		(define (frame-text rows) (frame-of (map number-text (iota 1 1 (+ 1 (length rows)))) rows))
		(define (framed n) (λ (look) (ands (map look (iota 1 1 (+ n 1))))))
		(define (frame-env n)
			(let loop ((i 1) (path '(anr)))
				(if (= i n) (list (here-at i (apply base path)))
					(cons (here-at i (apply base (append path '(anl)))) (loop (+ i 1) (append path '(anr)))))))
		(define W64 "(yb_bv u40)")
		(define W1 "(yb_bv u1)")
		(define rest-rows '(("yo_any" "K") ("yo_any" "Z")))
		(define (self nat low) (λ (d) `(Lsyl skxRemSelf (iand ,(nat d) ,(low d)))))
		(define (wider nat low) (λ (d) `(Lsyl lzWide1 (iand ,(nat d) ,(low d)))))
		# the entry K of ENV with the value that the equality at depth E gives
		(define (entry-as k e env)
			(map (λ (r) (if (= (car r) k) (here-at k (λ (d) `(mpbid (Lsyl sklIsC ,(at d e)) ,((cadr r) d)))) r)) env))
		(define all-of-it (* 2 half))
		(define product-c (+ (expt 2 58) all-of-it))

		(theorem F lzMinus ((X Y class) (bound k set)) #"pNat X /\ (pNat Y /\ ~ paLT X Y) -> E. k (finiteNat k /\ pAdd k Y = X)"
			(split `(Lmpd ,(fst 'anr) (Lmpd anl (La1i word_compare)))
				(map-ex '(k) '(Lsyl (!! lzLeE k) anr) `(iand ,(fst 'anr) (mEqTrd (Lsyl lzPlusTurn (iand (Lsyl indNatCv ,(fst 'anr)) ,(pth 'anl 'anl 'anr 'anl))) ,(snd 'anr))))
				`(sylc absurd ,(pth 'anl 'anr 'anr) anr)))
		(theorem F lzUnder ((Y M class)) #"(pNat Y /\ pNat M) /\ paLT Y M -> ~ paLT M Y" (proof (by lia :cert ((0 1)))))
		(theorem F lzLeast ((M class)) #"pNat M /\ paLT mz M -> ~ paLT M u1" (proof (by lia :cert ((0 1)))))
		(theorem F lzMulSplit ((A B K M class)) #"((pNat A /\ pNat B) /\ pNat K) /\ pAdd K B = M -> pAdd (pMul A K) (pMul A B) = pMul A M"
			`(mEqTrd (opsSym (Dmuladd ,(pth 'anl 'anl 'anl) ,(pth 'anl 'anr) ,(pth 'anl 'anl 'anr))) (Lsyl Tmuleq2 anr)))
		(theorem F lzMulLow_ ((A P K class)) #"((pNat A /\ pNat P) /\ pNat K) /\ (pAdd K P = pMul A u40000000 /\ paLT A u40000000) -> paLT P u1000000000000000"
			(proof (by lia :cert ((0 1) (1 1073741824)))))
		(define low-product #"(pNat X /\ pNat Y) /\ (paLT X u40000000 /\ paLT Y u40000000) -> paLT (pMul X Y) u1000000000000000")
		(theorem F lzMulLow1 ((X Y class) (bound k set)) low-product
			(let ((x (λ (d) (pth (up d) 'anl 'anl))) (y (λ (d) (pth (up d) 'anl 'anr))) (big `(La1i ,(bkM-nat all-of-it))))
				(named (uses '(k) `(Lsyl (!! lzMinus k) (iand ,big (iand ,(y 0) (Lsyl lzUnder (iand (iand ,(y 0) ,big) ,(pth 'anr 'anr))))))
					(let ((k `(Lsyl indNatCv ,(fst 'anr))))
						`(Lsyl lzMulLow_ (iand (iand (iand ,(x 1) (sylc pMulNat ,(x 1) ,(y 1))) (sylc pMulNat ,(x 1) ,k))
							(iand (Lsyl lzMulSplit (iand (iand (iand ,(x 1) ,(y 1)) ,k) ,(snd 'anr))) ,(pth (up 1) 'anr 'anl)))))))))
		(theorem F lzMulLow ((X Y class)) low-product (named 'lzMulLow1))
		(theorem F lzMulGe_ ((Q P K class)) #"((pNat Q /\ pNat P) /\ pNat K) /\ pAdd K (pMul Q u1) = P -> ~ paLT P Q" (proof (by lia :cert ((0 1)))))
		(define not-less #"(pNat M /\ pNat Q) /\ paLT mz M -> ~ paLT (pMul M Q) Q")
		(theorem F lzMulGe1 ((M Q class) (bound k set)) not-less
			(let ((m (λ (d) (pth (up d) 'anl 'anl))) (q (λ (d) (pth (up d) 'anl 'anr))) (one `(La1i ,(bkM-nat 1))))
				(named (uses '(k) `(Lsyl (!! lzMinus k) (iand ,(m 0) (iand ,one (Lsyl lzLeast (iand ,(m 0) anr)))))
					(let ((k `(Lsyl indNatCv ,(fst 'anr))))
						`(Lsyl lzMulGe_ (iand (iand (iand ,(q 1) (sylc pMulNat ,(m 1) ,(q 1))) (sylc pMulNat ,(q 1) ,k))
							(mEqTrd (Lsyl lzMulSplit (iand (iand (iand ,(q 1) ,one) ,k) ,(snd 'anr))) (Dmulcom ,(q 1) ,(m 1))))))))))
		(theorem F lzMulGe ((M Q class)) not-less (named 'lzMulGe1))

		# -- The number for `result` is below 2^63, or 2^64 less than a number below 2^60

		(define top-half (number-text (expt 2 63)))
		(define short (str " " top-half))
		(theorem F lzShortWide ((X class)) (str #"pNat X /\ paLT X" short " -> paLT X word_mod64") (proof (by lia :cert ((0 1)))))
		(define (widened nat low) (λ (d) `(Lsyl lzShortWide (iand ,(nat d) ,(low d)))))
		# `lz_lifted` for the number of NAT below 2^63, with the integer DIFF
		(define (plain diff nat low) `(Lsyl lwdLiftedI (orld (iand ,diff (iand ,nat ,low)))))

		# -- `divided`

		(theorem F lzQuoLow ((A P Q R class)) #"((pNat P /\ pNat Q) /\ (pNat R /\ pNat A)) /\ ((A = pAdd P R /\ ~ paLT P Q) /\ paLT A u40000000) -> paLT Q u40000000"
			(proof (by lia :cert ((0 -1) (1 1) (2 1)))))
		(theorem F lzRestLow ((A P R class)) #"(pNat P /\ (pNat R /\ pNat A)) /\ (A = pAdd P R /\ paLT A u40000000) -> paLT R u40000000" (proof (by lia :cert ((0 -1) (1 1)))))
		(theorem F lzRaisedBy ((N class)) (str #"pNat N /\ paLT N u40000000 -> paLT (pAdd u40000000 N)" short) (proof (by lia :cert ((0 1)))))
		(theorem F lzPartWide ((S V N class)) (str #"((pNat S /\ pNat V) /\ pNat N) /\ (pAdd S V = N /\ paLT N" short ") -> paLT S" short) (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F lzSignedBit ((C V N class)) #"lz_signed C V N -> C = mz \/ C = u1" (split 'Lid '(orld (Lsyl anl anr)) '(orrd (Lsyl anl anr))))
		(theorem F lzDifferBit ((C E O class)) #"lz_differ C E O /\ (E = mz \/ E = u1) -> O = mz \/ O = u1"
			(split 'anl
				(split (snd 'anl) `(orld (mEqTrd ,(snd 'anlr) anr)) `(orrd (mEqTrd ,(snd 'anlr) anr)))
				(split (snd 'anr) `(orrd ,(snd 'anr)) `(orld ,(snd 'anr)))))
		(define which "(i = lp_quotient \\/ i = lp_remainder)")
		(define divided-facts (str "((lz_signed c A a /\\ lz_signed e B m) /\\ (lz_differ c e w /\\ ((pNat a /\\ paLT a u40000000) /\\ (pNat m /\\ paLT mz m)))) /\\ " which))
		# 2 the cut, 3 and 4 the quotient and the rest, 5 which one, 6 its sign
		(define divided
			(let*
				((k (body-of 68)) (signs (fact 'anl 'anl)) (differ (fact 'anl 'anr 'anl)) (nat-a (fact 'anl 'anr 'anr 'anl 'anl)) (low-a (fact 'anl 'anr 'anr 'anl 'anr))
					(nat-m (fact 'anl 'anr 'anr 'anr 'anl)) (some-m (fact 'anl 'anr 'anr 'anr 'anr)) (cut (λ (d) (snd (at d 2))))
					(fin-q (λ (d) (pth (at d 2) 'anl 'anl))) (fin-r (λ (d) (pth (at d 2) 'anl 'anr))) (nat-q (λ (d) `(Lsyl indNatCv ,(fin-q d)))) (nat-r (λ (d) `(Lsyl indNatCv ,(fin-r d))))
					(times (λ (d) `(sylc pMulNat ,(nat-m d) ,(nat-q d))))
					(low-q (λ (d) `(Lsyl lzQuoLow (iand (iand (iand ,(times d) ,(nat-q d)) (iand ,(nat-r d) ,(nat-a d)))
						(iand (iand ,(fst (cut d)) (Lsyl lzMulGe (iand (iand ,(nat-m d) ,(nat-q d)) ,(some-m d)))) ,(low-a d))))))
					(low-r (λ (d) `(Lsyl lzRestLow (iand (iand ,(times d) (iand ,(nat-r d) ,(nat-a d))) (iand ,(fst (cut d)) ,(low-a d))))))
					(rows (λ (d) `(Lsyl (lz_divideRow ,V ,V) (iand (iand ,(signs d) (iand ,(differ d) (iand ,(at d 3) ,(at d 4)))) (iand (iand ,(nat-m d) (iand ,(nat-q d) ,(nat-r d))) ,(cut d))))))
					(bit-c (λ (d) `(Lsyl lzSignedBit ,(fst (signs d))))) (bit-w (λ (d) `(Lsyl lzDifferBit (iand ,(differ d) (Lsyl lzSignedBit ,(snd (signs d)))))))
					(big (lit all-of-it))
					# the run where i is LIT, whose number is N, with the integer at depth E, by the op OP and with the sign at the name NAME
					(side (λ (bit lit-i nat-n low-n e op part name bit-of)
						(let*
							((wide (wider nat-n low-n)) (nat-i (λ (d) `(mpbird (Lsyl bNatCong ,(at d 5)) (La1i ,(bkM-nat lit-i)))))
								(is-9 (λ (d) (if (= bit 1) (at d 5) `(mpbird (noteqd (Lsyl Teqeq1 ,(at d 5))) (La1i ,(ne lit-i 9))))))
								(start (after 3 k)) (go ((if (= bit 1) then else-of) start)) (end (after 1 go))
								(done (λ (k d env nat low case)
									(finish 'lz_toResult k d env V (sums-in V `(orld (mpbird (Lsyl lzArithC (iand ,(at d 5) ,refl)) (Lsyl ,part ,(rows d)))))
										(plain `(Lsyl lz_signedShift (iand ,(at d e) (iand (iand ,(nat-n d) ,(nat d)) ,case))) (nat d) (low d)))))
								(up (λ (env)
									(let ((nat (λ (d) `(sylc pAddNat ,(big d) ,(nat-n d)))) (low (λ (d) `(Lsyl lzRaisedBy (iand ,(nat-n d) ,(low-n d))))) (k (else-of end)))
										((sum 64 big nat-n nat (widened nat low) (self nat (widened nat low))) k 6 env (λ (env) (done (after 1 k) 6 env nat low `(orld (iand ,(at 6 6) ,refl))))))))
								(down (λ (env)
									(let* ((is (λ (d) (snd (at d 7)))) (nat (λ (d) `(Lsyl indNatCv ,(fst (at d 7))))) (wide-big (lit-below all-of-it (expt 2 64))) (k (then end))
											(low (λ (d) `(Lsyl lzPartWide (iand (iand (iand ,(nat d) ,(nat-n d)) ,(big d)) (iand ,(is d) ,((lit-below all-of-it (expt 2 63)) d)))))))
										(uses '(s) `(Lsyl (!! lzMinus s) (iand ,(big 6) (iand ,(nat-n 6) (Lsyl lzUnder (iand (iand ,(nat-n 6) ,(big 6)) ,(low-n 6))))))
											((difference big nat-n nat (widened nat low) (λ (d) `(mpbird (Lsyl skxRemC ,(is d)) ,((self big wide-big) d)))) k 7 env
												(λ (env) (done (after 1 k) 7 env nat low `(orrd (iand ,(at 7 6) ,(is 7))))))))))
								(run (λ (sign)
									((const 64 all-of-it) k 6 (entry-as name 6 (frame-env 7)) (λ (env) ((const 64 9) (after 1 k) 6 env (λ (env)
										((equal64 bit nat-i (lit 9) is-9) (after 2 k) 6 env (λ (env) (branch start 6 env bit
											((op nat-a nat-m nat-n wide) go 6 env (λ (env) (branch end 6 env sign (if (= sign 1) (down env) (up env)))))))))))))))
							(split (bit-of 5) (run 0) (run 1))))))
				`(!! iald g (skr_sets ,(uses '(r q) `(Lsyl (!! lz_cutSome q r) (iand ,(nat-a 1) (iand ,(nat-m 1) ,(some-m 1))))
					(uses '(z) `(Lsyl (!! lz_signedSome z) (iand ,(bit-w 2) ,(nat-q 2))) (uses '(v) `(Lsyl (!! lz_signedSome v) (iand ,(bit-c 3) ,(nat-r 3)))
						(split ((fact 'anr) 4)
							(side 1 9 nat-q low-q 3 (λ (a m n wide) (divu a m n wide (λ (d) `(Lsyl lz_cutDiv (iand (iand ,(nat-m d) (iand ,(nat-q d) ,(fin-r d))) ,(cut d)))))) 'anl 3 bit-w)
							(side 0 10 nat-r low-r 4 (λ (a m n wide) (remu a m n wide (λ (d) `(Lsyl lz_cutRem (iand (iand ,(nat-m d) (iand ,(fin-q d) ,(nat-r d))) ,(cut d)))))) 'anr 2 bit-c)))))))))
		(define divided-rows `((,W64 "i") (,W1 "c") (,W1 "w") (,W64 "a") (,W64 "m") ,@rest-rows))
		(theorem F lzDivided ((U I T P Y C L H M G W S K Z E A B c e w class) (i a m set) (bound g r q z s v set) (hK #"xSet K") (hZ #"xSet Z") (hE #"xSet E") (hS #"xSet S"))
			(str (given-sums divided-facts) " /\\ (" (frame-text divided-rows) ")" (goes 68)) divided)

		# -- `divide-by`

		(theorem F lzTopShift ((A X class)) #"(pNat A /\ pNat X) /\ pAdd A u20000000 = X -> pAdd X mz = pAdd A u20000000" (proof (by lia :cert ((0 -1)))))
		(theorem F lzLowShift ((A X class)) #"(pNat A /\ pNat X) /\ pAdd A X = u20000000 -> pAdd X A = pAdd mz u20000000" (proof (by lia :cert ((0 1)))))
		(theorem F lzTopLow ((A X class)) #"((pNat A /\ pNat X) /\ pAdd A u20000000 = X) /\ paLT X u40000000 -> paLT A u40000000" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F lzLowLow ((A X class)) #"((pNat A /\ pNat X) /\ pAdd A X = u20000000) /\ paLT X u40000000 -> paLT A u40000000" (proof (by lia :cert ((0 1)))))
		(theorem F lzLowSome ((A X class)) #"((pNat A /\ pNat X) /\ pAdd A X = u20000000) /\ paLT X u20000000 -> paLT mz A" (proof (by lia :cert ((0 -1) (1 1)))))
		(theorem F lzTopNone_ ((A X class)) #"((pNat A /\ pNat X) /\ pAdd A u20000000 = X) /\ A = mz -> X = u20000000" (proof (by lia :cert ((0 -1) (1 1)))))
		(theorem F lzTopSome ((A X class)) #"((pNat A /\ pNat X) /\ pAdd A u20000000 = X) /\ ~ X = u20000000 -> paLT mz A"
			`(Lsyl sklPos (iand ,(pth 'anl 'anl 'anl) (mtd anr (exp (Lsyl lzTopNone_ (iand ,(pth 'anl 'anl) anr)))))))
		(theorem F lzDifferI ((C E O class)) #"C = mz /\ O = E \/ C = u1 /\ (E = mz /\ O = u1 \/ E = u1 /\ O = mz) -> lz_differ C E O" 'Lid)
		# the number without its sign, where depth E says what it is with the number NAT below 2^30, and the sign BIT: a natural, how the
		# runtime gets it, below 2^30, and `lz_signed` from the integer DIFF
		(define (unsigned e bit nat low diff)
			(let*
				((n (λ (d) `(Lsyl indNatCv ,(fst (at d e))))) (is (λ (d) (snd (at d e)))) (known (λ (d) `(iand (iand ,(n d) ,(nat d)) ,(is d)))) (h (lit half)) (zero (lit 0))
					(less (λ (d) `(Lsyl ,(if (= bit 1) 'lzLowLow 'lzTopLow) (iand ,(known d) ,(low d)))))
					(minus (if (= bit 1) (difference h nat n (wider n less) (λ (d) `(mpbird (Lsyl skxRemC ,(is d)) ,((self h (lit-below half (expt 2 64))) d))))
						(difference nat h n (wider n less) (λ (d) `(mpbird (Lsyl skxRemC ,(is d)) ,((self nat (wider nat low)) d)))))))
				(list n minus less known
					(λ (d) `(Lsyl lzSignedI ,(if (= bit 1) `(orrd (iand ,refl (Lsyl lz_diffShift (iand ,(diff d) (iand (iand ,(zero d) ,(n d)) (Lsyl lzLowShift ,(known d)))))))
						`(orld (iand ,refl (Lsyl lz_diffShift (iand ,(diff d) (iand (iand ,(n d) ,(zero d)) (Lsyl lzTopShift ,(known d)))))))))))))
		# the number of NAT without its sign, a new name N, in the context of depth D that ends with whether it is below 2^29
		(define (without-sign n d nat bit body)
			(uses (list n) (if (= bit 1) `(Lsyl (!! lzMinus ,n) (iand ,((lit half) d) (iand ,(nat d) (Lsyl lzUnder (iand (iand ,(nat d) ,((lit half) d)) anr)))))
				`(Lsyl (!! lzMinus ,n) (iand ,(nat d) (iand ,((lit half) d) anr)))) body))
		(define (known-bit b) (cons BIT `(La1i ,(num b))))
		(define by-facts (str "((lz_signed c A a /\\ (pNat a /\\ paLT a u40000000)) /\\ ((lp_diff B y u20000000 /\\ paLT y u40000000) /\\ ~ y = u20000000)) /\\ " which))
		(define divide-by
			(let*
				((k (body-of 67)) (sign (fact 'anl 'anl 'anl)) (diff (fact 'anl 'anr 'anl 'anl)) (nat (λ (d) `(Lsyl anl (Lsyl lzDiffNats ,(diff d))))) (low (fact 'anl 'anr 'anl 'anr))
					(run (λ (c e)
						(let* ((u (unsigned 4 e nat low diff)) (u (λ (i) (list-ref u i))) (same (if (= c e) 1 0)) (other (- 1 same)) (end (after 5 k)) (go ((if (= e 1) then else-of) end))
								(bit-is (λ (a b) (λ (d) (if (= a b) refl `(La1i ,(ne a b)))))))
							(without-sign 'm 3 nat e
								((const 64 half) k 4 (entry-as 2 2 (frame-env 6)) (λ (env) ((below e nat (lit half) (λ (d) (at d 3))) (after 1 k) 4 env (λ (env)
									((equal 1 same (lit c) (lit e) (bit-is c e)) (after 2 k) 4 env (λ (env) ((const 1 0) (after 3 k) 4 env (λ (env)
										((equal 1 other (lit same) (lit 0) (bit-is same 0)) (after 4 k) 4 env (λ (env) (branch end 4 env e
											((u 1) go 4 env (λ (env)
												(go-on '(lzDivided g r q z s v) (after 1 go) 4 env (list WORD (known-bit c) (known-bit other) WORD WORD (known 'hK) (known 'hZ))
													`(iand (iand (iand (Lsyl lzSignedI (,(if (= c 0) 'orld 'orrd) (iand ,refl (Lsyl ,(if (= c 0) 'lzSigned0 'lzSigned1) (iand ,(sign 4) ,(at 4 2)))))) ,((u 4) 4))
															(iand (Lsyl lzDifferI ,(if (= c 0) `(orld (iand ,refl ,refl)) `(orrd (iand ,refl (,(if (= e 0) 'orld 'orrd) (iand ,refl ,refl))))))
																(iand ,((fact 'anl 'anl 'anr) 4) (iand ,((u 0) 4)
																	(Lsyl ,(if (= e 1) 'lzLowSome 'lzTopSome) (iand ,((u 3) 4) ,(if (= e 1) (at 4 3) ((fact 'anl 'anr 'anr) 4))))))))
														,((fact 'anr) 4))
													(framed 7))))))))))))))))))))
				`(!! iald g (skr_sets ,(split `(Lsyl lzSignedBit ,(sign 1)) (split '(La1i em) (run 0 1) (run 0 0)) (split '(La1i em) (run 1 1) (run 1 0)))))))
		(define by-rows `((,W64 "i") (,W1 "c") (,W64 "a") (,W64 "y") ,@rest-rows))
		(theorem F lzDivideBy ((U I T P Y C L H M G W S K Z E A B c class) (i a y set) (bound g m r q z s v set) (hK #"xSet K") (hZ #"xSet Z") (hE #"xSet E") (hS #"xSet S"))
			(str (given-sums by-facts) " /\\ (" (frame-text by-rows) ")" (goes 67)) divide-by)

		# -- `divide`

		(define (at5-of n1 n2 n3 n4 n5 x y)
			(str "(((skv_is G " n1 " (pr (yb_bv u40) i) /\\ skv_is G " n2 " (pr (yb_bv u40) " x ")) /\\ skv_is G " n3 " (pr (yb_bv u40) " y ")) /\\ "
				"(skv_is G " n4 " (pr yo_any K) /\\ skv_is G " n5 " (pr yo_any Z)))"))
		(define at5 (at5-of "u1" "u2" "(Tb1 u1)" "u4" "(Tb1 u2)" "x" "y"))
		(define (n5 look) `(iand (iand (iand ,(look 1) ,(look 2)) ,(look 3)) (iand ,(look 4) ,(look 5))))
		(define env5 (named-at (base 'anr 'anl 'anl 'anl) (base 'anr 'anl 'anl 'anr) (base 'anr 'anl 'anr) (base 'anr 'anr 'anl) (base 'anr 'anr 'anr)))
		(define two-ints "(lp_diff A x u20000000 /\\ lp_diff B y u20000000) /\\ (paLT x u40000000 /\\ paLT y u40000000)")
		(define (nat-x d) `(Lsyl anl (Lsyl lzDiffNats ,((fact 'anl 'anl 'anl) d))))
		(define (nat-y d) `(Lsyl anl (Lsyl lzDiffNats ,((fact 'anl 'anl 'anr) d))))
		(define low-x (fact 'anl 'anr 'anl))
		(define low-y (fact 'anl 'anr 'anr))
		(define (dividing bit)
			(let* ((k (body-of 66)) (u (unsigned 3 bit nat-x low-x (fact 'anl 'anl 'anl))) (u (λ (i) (list-ref u i))) (go ((if (= bit 1) then else-of) (after 2 k))))
				(without-sign 'a 2 nat-x bit
					((const 64 half) k 3 env5 (λ (env) ((below bit nat-x (lit half) (λ (d) (at d 2))) (after 1 k) 3 env (λ (env) (branch (after 2 k) 3 env bit
						((u 1) go 3 env (λ (env)
							(go-on '(lzDivideBy g m r q z s v) (after 1 go) 3 env (list WORD (known-bit bit) WORD WORD (known 'hK) (known 'hZ))
								`(iand (iand (iand ,((u 4) 3) (iand ,((u 0) 3) ,((u 2) 3))) (iand (iand ,((fact 'anl 'anl 'anr) 3) ,(low-y 3)) ,((fact 'anr 'anl) 3))) ,((fact 'anr 'anr) 3))
								(framed 6))))))))))))
		(theorem F lzDivide ((U I T P Y C L H M G W S K Z E A B class) (i x y set) (bound g a m r q z s v set) (hK #"xSet K") (hZ #"xSet Z") (hE #"xSet E") (hS #"xSet S"))
			(str (given-sums (str two-ints " /\\ (~ y = u20000000 /\\ " which ")")) " /\\ " at5 (goes 66))
			`(!! iald g (skr_sets ,(split '(La1i em) (dividing 1) (dividing 0)))))

		# -- `compute`

		(define nat-i (fact 'anr 'anl))
		# the row RULE of the primitive that depth E says I to be, at depth D
		(define (row-of rule d e case) `(orld (mpbird (Lsyl lzArithC (iand ,(at d e) ,refl)) (Lsyl ,rule (iand ,((fact 'anl 'anl) d) ,case)))))
		(define (bits-row d e row) (bits-by (at d e) row))
		(define two-nats "(pNat X /\\ pNat Y) /\\ ")
		(theorem F lzSumWide ((X Y class)) (str two-nats "(paLT X u40000000 /\\ paLT Y u40000000) -> paLT (pAdd X Y)" short) (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F lzRaised ((X class)) (str #"pNat X /\ paLT X u40000000 -> paLT (pAdd X u40000000)" short) (proof (by lia :cert ((0 1)))))
		(theorem F lzNoBorrow ((X Y class)) (str two-nats "paLT Y u40000000 -> ~ paLT (pAdd X u40000000) Y") (proof (by lia :cert ((0 1)))))
		(theorem F lzLessWide ((X Y S class)) (str #"(pNat S /\ (pNat X /\ pNat Y)) /\ (pAdd S Y = pAdd X u40000000 /\ paLT X u40000000) -> paLT S" short) (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F lzNotBefore ((I K M class)) #"(pNat I /\ (pNat K /\ pNat M)) /\ (paLT K I /\ M = pAdd K u1) -> ~ paLT I M" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F lzSkip ((I K M class)) #"(pNat I /\ (pNat K /\ pNat M)) /\ (paLT K I /\ (M = pAdd K u1 /\ ~ I = M)) -> paLT M I"
			(split '(La1i em) 'anr
				`(sylc absurd ,(pth 'anl 'anr 'anr 'anr)
					(Lsyl lzEqual (iand (iand ,(pth 'anl 'anl 'anl) ,(pth 'anl 'anl 'anr 'anr))
						(iand (Lsyl lzNotBefore (iand ,(fst 'anl) (iand ,(pth 'anl 'anr 'anl) ,(pth 'anl 'anr 'anr 'anl)))) anr))))))
		(theorem F lzNoRoom ((I class)) #"pNat I /\ paLT (Tb0 (Tb0 (Tb1 u1))) I -> ~ paLT I (Tb1 (Tb0 (Tb1 u1)))" (proof (by lia :cert ((0 1)))))
		# LESS says that K is below the primitive, NOT that K + 1 isn't it, both in a context with N more parts
		(define (skip n k less not)
			`(Lsyl lzSkip (iand (iand ,(pth (up n) 'anl 'anl) (La1i (iani ,(bkM-nat k) ,(bkM-nat (+ k 1))))) (iand ,less (iand (La1i (Teqcom ,(bkM-add k 1))) ,not)))))
		(theorem F lzLastTwo ((I class)) (str "(pNat I /\\ (paLT (Tb1 u2) I /\\ paLT I (Tb1 (Tb0 (Tb1 u1))))) /\\ (~ I = Tb0 (Tb1 u1) /\\ (~ I = Tb1 (Tb1 u1) /\\ "
				"(~ I = Tb1 (Tb1 u2) /\\ (~ I = Tb0 (Tb0 (Tb1 u1)) /\\ ~ I = u8)))) -> I = Tb1 u4 \\/ I = Tb0 (Tb1 u2)")
			(split '(La1i em) '(orld anr) (split '(La1i em) '(orrd anr)
				(let*
					((not (λ path (apply pth (append (list (up 2) 'anr) path))))
						(p8 (skip 2 7 (skip 2 6 (skip 2 5 (pth (up 2) 'anl 'anr 'anl) (not 'anl)) (not 'anr 'anl)) (not 'anr 'anr 'anr 'anr)))
						(p12 (skip 2 11 (skip 2 10 (skip 2 9 (skip 2 8 p8 'anlr) 'anr) (not 'anr 'anr 'anl)) (not 'anr 'anr 'anr 'anl))))
					`(sylc absurd (Lsyl lzNoRoom (iand ,(pth (up 2) 'anl 'anl) ,p12)) ,(pth (up 2) 'anl 'anr 'anr))))))
		(define (nats d) `(iand ,(nat-x d) ,(nat-y d)))
		(define (to-result k d env nat low rule)
			(uses '(z) `(Lsyl (!! lz_diffSome z) (iand ,(nat d) ,((lit (* 2 half)) d)))
				(let ((d (+ d 1))) (finish 'lz_toResult k d env V (sums-in V (rule d)) (plain 'anr (nat d) (low d))))))
		# the sum and the difference of 2 words, the number of NAT, below 2^63 by LOW
		(define (plus a b nat low) (sum 64 a b nat (widened nat low) (self nat (widened nat low))))
		(define (minus a b nat low rem) (difference a b nat (widened nat low) rem))
		(define (add k e env)
			(let ((nat (λ (d) `(sylc pAddNat ,(nat-x d) ,(nat-y d)))) (low (λ (d) `(Lsyl lzSumWide (iand ,(nats d) (iand ,(low-x d) ,(low-y d)))))))
				((plus nat-x nat-y nat low) k e env (λ (env) (to-result (after 1 k) e env nat low (λ (d) (row-of 'lz_addRow d e 'anr)))))))
		(define (subtract k e env)
			(let*
				((big (* 2 half)) (nat (λ (d) `(sylc pAddNat ,(nat-x d) ,((lit big) d)))) (low (λ (d) `(Lsyl lzRaised (iand ,(nat-x d) ,(low-x d))))) (is (λ (d) (snd (at d (+ e 1)))))
					(nat-s (λ (d) `(Lsyl indNatCv ,(fst (at d (+ e 1)))))) (low-s (λ (d) `(Lsyl lzLessWide (iand (iand ,(nat-s d) ,(nats d)) (iand ,(is d) ,(low-x d)))))))
				((const 64 big) k e env (λ (env) ((plus nat-x (lit big) nat low) (after 1 k) e env (λ (env)
					(uses '(s) `(Lsyl (!! lzMinus s) (iand ,(nat e) (iand ,(nat-y e) (Lsyl lzNoBorrow (iand ,(nats e) ,(low-y e))))))
						((minus nat nat-y nat-s low-s (λ (d) `(mpbird (Lsyl skxRemC ,(is d)) ,((self nat (widened nat low)) d)))) (after 2 k) (+ e 1) env
							(λ (env) (to-result (after 3 k) (+ e 1) env nat-s low-s (λ (d) (row-of 'lz_subRow d e `(iand anr ,(is d))))))))))))))
		# the product: P the one of the numbers, Z it and C, V their sum by 2^29; Z - V may be from below 0
		(theorem F lzMulWide ((P class)) #"pNat P /\ paLT P u1000000000000000 -> paLT P word_mod64" (proof (by lia :cert ((0 1)))))
		(theorem F lzMulRaised ((P class)) (str #"pNat P /\ paLT P u1000000000000000 -> paLT (pAdd P " (number-text product-c) ")" short) (proof (by lia :cert ((0 1)))))
		(theorem F lzMulShift ((X Y class)) (str two-nats "(paLT X u40000000 /\\ paLT Y u40000000) -> paLT (pMul u20000000 (pAdd X Y)) u1000000000000000")
			(proof (by lia :cert ((0 536870912) (1 536870912)))))
		(theorem F lzMulTurn ((X class)) #"pNat X -> pMul X u20000000 = pMul u20000000 X" (proof (by lia)))
		(define wrapped "((pNat S /\\ pNat T) /\\ (pNat V /\\ pNat N)) /\\ ((pAdd T N = V /\\ pAdd S T = word_mod64) /\\ ")
		(theorem F lzWrapSum ((S T V N class)) (str wrapped "paLT N V) -> pAdd S V = pAdd word_mod64 N") (proof (by lia :cert ((0 -1) (1 1)))))
		(theorem F lzWrapLow ((S T V N class)) (str wrapped "paLT N V) -> paLT S word_mod64") (proof (by lia :cert ((0 -1) (1 1) (2 1)))))
		(theorem F lzWrapHigh ((S T V N class)) (str wrapped "paLT V u1000000000000000) -> ~ paLT S (pAdd" short " u40000000)") (proof (by lia :cert ((0 1) (1 -1) (2 1)))))
		(theorem F lzWrapDiff ((T V N class)) #"((pNat T /\ pNat V) /\ pNat N) /\ (pAdd T N = V /\ paLT V u1000000000000000) -> ~ paLT word_mod64 T" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F lzWrapProduct ((P class))
			(str "pNat P -> pAdd word_mod64 (pAdd P " (number-text product-c) ") = pAdd P (pAdd u400000000000000 (pAdd word_mod64 u40000000))") (proof (by lia)))
		(theorem F lzWrapShifted ((P class)) "pNat P -> pAdd word_mod64 (pAdd P u40000000) = pAdd P (pAdd word_mod64 u40000000)" (proof (by lia)))
		(theorem F lzOnce ((N class)) #"pNat N -> pAdd (pMul u1 word_mod64) N = pAdd word_mod64 N" (proof (by lia)))
		(theorem F lzWrapRem1 ((X N class) (bound q set)) #"(pNat N /\ paLT N word_mod64) /\ X = pAdd word_mod64 N -> paRem X word_mod64 N"
			`(iand ,(snd 'anl) ,(put-as 'q (num 1) `(iand (Lsyl lit_fin (mpbird (Lsyl bNatCong anr) (La1i ,(bkM-nat 1))))
				(mEqTrd (Lsyl Taddeq1 (Lsyl Tmuleq1 anr)) (mEqTrd (Lsyl lzOnce ,(pth 'anl 'anl 'anl)) (opsSym anlr)))))))
		(theorem F lzWrapRem ((X N class)) #"(pNat N /\ paLT N word_mod64) /\ X = pAdd word_mod64 N -> paRem X word_mod64 N" (named 'lzWrapRem1))
		# the let K of S = Z - V, for V below 2^60, and `result` with S: RULE makes the row from the depth and that S + V = Z, and WRAP-RULE the
		# one with the offset 2^64 + 2^30 where S + V = 2^64 + Z
		(define (less-by k e env nat-z low-z nat-v low-v rule wrap-rule)
			(let*
				((f (+ e 1)) (nat-at (λ (i) (λ (d) `(Lsyl indNatCv ,(fst (at d (+ f i))))))) (is (λ (i) (λ (d) (snd (at d (+ f i))))))
					(fits
						(let* ((nat-s (nat-at 1)) (low-s (λ (d) `(Lsyl lzPartWide (iand (iand (iand ,(nat-s d) ,(nat-v d)) ,(nat-z d)) (iand ,((is 1) d) ,(low-z d)))))))
							(uses '(s) `(Lsyl (!! lzMinus s) (iand ,(nat-z f) (iand ,(nat-v f) anr)))
								((minus nat-z nat-v nat-s low-s (λ (d) `(mpbird (Lsyl skxRemC ,((is 1) d)) ,((self nat-z (widened nat-z low-z)) d)))) k (+ f 1) env
									(λ (env) (to-result (after 1 k) (+ f 1) env nat-s low-s (λ (d) (rule d ((is 1) d)))))))))
					(wraps
						(let*
							((nat-t (nat-at 1)) (nat-s (nat-at 2)) (d (+ f 2)) (top (λ (d) `(La1i ,(bkM-nat (expt 2 64)))))
								(sums (λ (d last) `(iand (iand (iand ,(nat-s d) ,(nat-t d)) (iand ,(nat-v d) ,(nat-z d))) (iand (iand ,((is 1) d) ,((is 2) d)) ,last)))) (less (λ (d) (at d f)))
								(low-s (λ (d) `(Lsyl lzWrapLow ,(sums d (less d))))) (whole (λ (d) `(Lsyl lzWrapSum ,(sums d (less d))))))
							(uses '(t) `(Lsyl (!! lzMinus t) (iand ,(nat-v f) (iand ,(nat-z f) (Lsyl lzUnder (iand (iand ,(nat-z f) ,(nat-v f)) anr)))))
								(uses '(s) `(Lsyl (!! lzMinus s) (iand ,(top (+ f 1)) (iand ,(nat-t (+ f 1)) (Lsyl lzWrapDiff (iand (iand (iand ,(nat-t (+ f 1)) ,(nat-v (+ f 1))) ,(nat-z (+ f 1))) (iand ,((is 1) (+ f 1)) ,(low-v (+ f 1))))))))
									((difference nat-z nat-v nat-s low-s
											(λ (d) `(Lsyl (lzRemPow abp_pow64) (Lsyl lzWrapRem (iand (iand ,(nat-z d) ,((widened nat-z low-z) d)) ,(whole d))))))
										k d env (λ (env)
											(uses '(z) `(Lsyl (!! lz_diffSome z) (iand ,(nat-s d) (sylc pAddNat ,(top d) ,((lit (* 2 half)) d))))
												(let ((d (+ d 1)))
													(finish 'lz_toResult (after 1 k) d env V (sums-in V (wrap-rule d (whole d)))
														`(Lsyl lwdLiftedI (orrd (iand anr (iand (iand ,(nat-s d) ,(low-s d)) (Lsyl lzWrapHigh ,(sums d (low-v d)))))))))))))))))
				(split '(La1i em) wraps fits)))
		(define (multiply k e env)
			(let*
				((nat-p (λ (d) `(sylc pMulNat ,(nat-x d) ,(nat-y d)))) (low-p (λ (d) `(Lsyl lzMulLow (iand ,(nats d) (iand ,(low-x d) ,(low-y d)))))) (known-p (λ (d) `(iand ,(nat-p d) ,(low-p d))))
					(wide-p (λ (d) `(Lsyl lzMulWide ,(known-p d)))) (nat-z (λ (d) `(sylc pAddNat ,(nat-p d) ,((lit product-c) d)))) (low-z (λ (d) `(Lsyl lzMulRaised ,(known-p d))))
					(nat-u (λ (d) `(sylc pAddNat ,(nat-x d) ,(nat-y d)))) (low-u (λ (d) `(Lsyl lzSumWide (iand ,(nats d) (iand ,(low-x d) ,(low-y d))))))
					(nat-v (λ (d) `(sylc pMulNat ,((lit half) d) ,(nat-u d)))) (low-v (λ (d) `(Lsyl lzMulShift (iand ,(nats d) (iand ,(low-x d) ,(low-y d)))))) (wide-v (λ (d) `(Lsyl lzMulWide (iand ,(nat-v d) ,(low-v d)))))
					(split-c `(La1i (Taddeq2 (Teqcom ,(bkM-add (expt 2 58) all-of-it))))))
				((product nat-x nat-y nat-p wide-p (self nat-p wide-p)) k e env (λ (env) ((const 64 product-c) (after 1 k) e env (λ (env)
					((plus nat-p (lit product-c) nat-z low-z) (after 2 k) e env (λ (env) ((plus nat-x nat-y nat-u low-u) (after 3 k) e env (λ (env)
						((shl nat-u nat-v wide-v (λ (d) `(Lsyl lzMulTurn ,(nat-u d)))) (after 4 k) e env (λ (env)
							(less-by (after 5 k) e env nat-z low-z nat-v low-v (λ (d is) (row-of 'lz_mulRow d e `(iand anr (mEqTrd ,is ,split-c))))
								(λ (d is) (row-of 'lz_mulRow d e `(iand anr (mEqTrd ,is (Lsyl lzWrapProduct ,(nat-p d)))))))))))))))))))
		# a test by OP, with its row RULE
		(define (answer op rule)
			(λ (k e env)
				(let ((side (λ (bit value or) ((op bit nat-x nat-y (λ (d) 'anr)) k (+ e 1) env
							(λ (env)
								(let ((hv (pS (num value) (num 0))))
									(finish 'lz_toAnswer (after 1 k) (+ e 1) env hv (sums-in hv (row-of rule (+ e 1) e `(,or (iand ,refl anr)))) `(,or (iand ,refl ,refl)))))))))
					(split '(La1i em) (side 1 7 'orld) (side 0 1 'orrd)))))

		# -- `shift`: the count is c, below 30

		(define (is-number n) (str "i = " (number-text n)))
		(define (count-facts near) (str two-ints " /\\ ((pNat c /\\ pAdd c u20000000 = y) /\\ (" near (number-text 30) " /\\ (" (is-number 26) " \\/ " (is-number 27) ")))"))
		(define nat-c (fact 'anr 'anl 'anl))
		(define short-c (fact 'anr 'anr 'anl))
		(define which-shift (fact 'anr 'anr 'anr))
		(define (row-ints d) `(iand ,((fact 'anl 'anl) d) ,((fact 'anr 'anl) d)))
		(define (pow-c d) '(La1i word_powNat))
		(define (low-pow d) `(Lsyl lbsPowLow (iand ,(nat-c d) ,(short-c d))))
		(define (near-c d) `(iand ,(nat-c d) ,(short-c d)))
		# whether i is N, in the context where it is KNOWN
		(define (nat-of known) (λ (d) `(mpbird (Lsyl bNatCong ,(at d 2)) (La1i ,(bkM-nat known)))))
		(define (is-or-not n known bit) (λ (d) (if (= bit 1) (at d 2) `(mpbird (noteqd (Lsyl Teqeq1 ,(at d 2))) (La1i ,(ne known n))))))
		(theorem F lzMulUp ((P class)) (str #"pNat P /\ paLT P u1000000000000000 -> paLT (pAdd P u40000000)" short) (proof (by lia :cert ((0 1)))))
		(theorem F lzHalfSum ((C T class)) (str "(pNat C /\\ pNat T) /\\ pAdd (ms C) T = " (number-text 30) " -> " (number-text 29) " = pAdd T C") (proof (by lia :cert ((0 -1)))))
		(theorem F lzHalfRoom ((C T class)) (str "(pNat C /\\ pNat T) /\\ pAdd (ms C) T = " (number-text 30) " -> paLT T " (number-text 30)) (proof (by lia :cert ((0 1)))))
		(theorem F lzHalfPow ((C T class)) (str "(pNat C /\\ pNat T) /\\ pAdd (ms C) T = " (number-text 30) " -> u20000000 = pMul (pow2 T) (pow2 C)")
			`(mEqTrd (La1i (Teqcom lboPow29)) (mEqTrd (Lsyl word_powIdx lzHalfSum) (Lmpd ,(fst 'anl) (Lmpd ,(snd 'anl) (La1i (ax_mp ,(bkM-nat 2) word_powAdd)))))))
		(theorem F lzHalfDiv ((C T class)) (str "(pNat C /\\ pNat T) /\\ pAdd (ms C) T = " (number-text 30) " -> word_div u20000000 (pow2 C) (pow2 T)")
			(wits `((r ,(num 0))) `(Lsyl lz_cutDiv (iand (iand (La1i word_powNat) (iand (La1i word_powNat) (Lsyl lit_fin (mpbird (Lsyl bNatCong anr) (La1i ,(bkM-nat 0))))))
				(iand (mEqTrd (Lsyl lzHalfPow anl) (mEqTrd (Dmulcom (La1i word_powNat) (La1i word_powNat)) (mEqTrd (opsSym (Dadd02 (sylc pMulNat (La1i word_powNat) (La1i word_powNat)))) (Lsyl Taddeq2 (opsSym anr)))))
					(mpbird (Lsyl word_ltCongL anr) (Lsyl abw_powPos ,(pth 'anl 'anl 'anl))))))))
		(define left
			(let*
				((go (then (after 4 (body-of 113)))) (big (* 2 half)) (nat-a (λ (d) `(sylc pMulNat ,(nat-x d) ,(pow-c d)))) (nat-b (λ (d) `(sylc pMulNat ,((lit half) d) ,(pow-c d))))
					(low (λ (nat less) (λ (d) `(Lsyl lzMulLow (iand (iand ,(nat d) ,(pow-c d)) (iand ,(less d) ,(low-pow d))))))) (low-a (low nat-x low-x)) (low-b (low (lit half) (lit-below half big)))
					(wide (λ (nat low) (λ (d) `(Lsyl lzMulWide (iand ,(nat d) ,(low d)))))) (wide-a (wide nat-a low-a)) (wide-b (wide nat-b low-b))
					(by (λ (nat wide) (λ (d) `(Lsyl lbsShlI (iand ,(near-c d) ,((self nat wide) d))))))
					(nat-z (λ (d) `(sylc pAddNat ,(nat-a d) ,((lit big) d)))) (low-z (λ (d) `(Lsyl lzMulUp (iand ,(nat-a d) ,(low-a d))))))
				(λ (env)
					((shl-by nat-x nat-c nat-a wide-a (by nat-a wide-a)) go 2 env (λ (env) ((shl-by (lit half) nat-c nat-b wide-b (by nat-b wide-b)) (after 1 go) 2 env (λ (env)
						((plus nat-a (lit big) nat-z low-z) (after 2 go) 2 env (λ (env)
							(less-by (after 3 go) 2 env nat-z low-z nat-b low-b (λ (d is) (bits-row d 2 `(Lsyl lz_shlRow (iand ,(row-ints d) (iand anr ,is)))))
								(λ (d is) (bits-row d 2 `(Lsyl lz_shlRow (iand ,(row-ints d) (iand anr (mEqTrd ,is (Lsyl lzWrapShifted ,(nat-a d))))))))))))))))))
		# the number x at 2 names, q and r, is q M + r, with M the number that NAT-M proves above 0 and the parts at depth E
		(define (cut-parts e nat-m some-m)
			(let*
				((fin-q (λ (d) (pth (at d e) 'anl 'anl))) (fin-r (λ (d) (pth (at d e) 'anl 'anr))) (nat-q (λ (d) `(Lsyl indNatCv ,(fin-q d)))) (nat-r (λ (d) `(Lsyl indNatCv ,(fin-r d))))
					(cut (λ (d) (snd (at d e)))) (times (λ (d) `(sylc pMulNat ,(nat-m d) ,(nat-q d)))))
				(list nat-q nat-r cut (λ (d) `(Lsyl lz_cutDiv (iand (iand ,(nat-m d) (iand ,(nat-q d) ,(fin-r d))) ,(cut d))))
					(λ (d) `(Lsyl lzQuoLow (iand (iand (iand ,(times d) ,(nat-q d)) (iand ,(nat-r d) ,(nat-x d)))
						(iand (iand ,(fst (cut d)) (Lsyl lzMulGe (iand (iand ,(nat-m d) ,(nat-q d)) ,(some-m d)))) ,(low-x d))))))))
		(define right
			(let*
				((go (else-of (after 4 (body-of 113)))) (big (* 2 half)) (some-pow (λ (d) `(Lsyl abw_powPos ,(nat-c d)))) (p (cut-parts 3 pow-c some-pow)) (p (λ (i) (list-ref p i)))
					(nat-q (p 0)) (nat-r (p 1)) (cut (p 2)) (div (p 3)) (low-q (p 4))
					(nat-t (λ (d) `(Lsyl indNatCv ,(fst (at d 4))))) (sum-t (λ (d) `(iand (iand ,(nat-c d) ,(nat-t d)) ,(snd (at d 4)))))
					(low-d (λ (d) `(Lsyl lbsPowLow (iand ,(nat-t d) (Lsyl lzHalfRoom ,(sum-t d))))))
					(nat-z (λ (d) `(sylc pAddNat ,(nat-q d) ,((lit big) d)))) (low-z (λ (d) `(Lsyl lzRaised (iand ,(nat-q d) ,(low-q d)))))
					(nat-s (λ (d) `(Lsyl indNatCv ,(fst (at d 5))))) (is (λ (d) (snd (at d 5)))) (two (λ (d) `(iand ,(nat-q d) ,(pow-c d))))
					(low-s (λ (d) `(Lsyl lzLessWide (iand (iand ,(nat-s d) ,(two d)) (iand ,(is d) ,(low-q d))))))
					(row (λ (d) (bits-row d 2 `(Lsyl lz_shrRow (iand ,(row-ints d) (iand
						(iand (iand ,(two d) (iand ,(nat-r d) ,(snd (cut d)))) (iand (mEqTrd ,(fst (cut d)) (Lsyl Taddeq1 (Dmulcom ,(pow-c d) ,(nat-q d)))) (Lsyl lzHalfPow ,(sum-t d))))
						(iand anr ,(is d)))))))))
				(λ (env)
					(uses '(r q) `(Lsyl (!! lz_cutSome q r) (iand ,(nat-x 2) (iand ,(pow-c 2) ,(some-pow 2))))
						(uses '(t) `(Lsyl (!! lzLtE t) ,(short-c 3))
							((shr-by nat-x nat-c nat-q (wider nat-q low-q) (λ (d) `(Lsyl lbsShrI (iand ,(near-c d) ,(div d))))) go 4 env (λ (env)
								((shr-by (lit half) nat-c pow-c (wider pow-c low-d) (λ (d) `(Lsyl lbsShrI (iand ,(near-c d) (Lsyl lzHalfDiv ,(sum-t d)))))) (after 1 go) 4 env (λ (env)
									((plus nat-q (lit big) nat-z low-z) (after 2 go) 4 env (λ (env)
										(uses '(s) `(Lsyl (!! lzMinus s) (iand ,(nat-z 4) (iand ,(pow-c 4) (Lsyl lzNoBorrow (iand ,(two 4) ,(low-d 4))))))
											((minus nat-z pow-c nat-s low-s (λ (d) `(mpbird (Lsyl skxRemC ,(is d)) ,((self nat-z (widened nat-z low-z)) d)))) (after 3 go) 5 env
												(λ (env) (to-result (after 4 go) 5 env nat-s low-s row)))))))))))))))
		(define at-count (at5-of "u1" "u2" "(Tb1 u1)" "u4" "(Tb1 u2)" "x" "c"))
		(define shift
			(let*
				((k (body-of 113))
					(side (λ (bit known go)
						((const 64 half) k 2 env5 (λ (env) ((const 64 (* 2 half)) (after 1 k) 2 env (λ (env) ((const 64 26) (after 2 k) 2 env (λ (env)
							((equal64 bit (nat-of known) (lit 26) (is-or-not 26 known bit)) (after 3 k) 2 env (λ (env) (branch (after 4 k) 2 env bit (go env)))))))))))))
				`(!! iald g (skr_sets ,(split (which-shift 1) (side 1 26 left) (side 0 27 right))))))
		(theorem F lzShift ((U I T P Y C L H M G W S K Z E class) (i A B x y c set) (hK #"xSet K") (hZ #"xSet Z") (hE #"xSet E") (hS #"xSet S"))
			(str (given-sums (count-facts "paLT c ")) " /\\ " at-count (goes 113)) shift)

		# -- `shift-far`: the count is 30 or more

		(theorem F lzFarNot ((X Q R class)) #"((pNat Q /\ pNat R) /\ pNat X) /\ (X = pAdd (pMul u20000000 Q) R /\ ~ paLT Q u2) -> ~ paLT X u40000000" (proof (by lia :cert ((0 -1) (1 536870912)))))
		(theorem F lzFarBit ((X Q R class)) #"((pNat Q /\ pNat R) /\ pNat X) /\ (X = pAdd (pMul u20000000 Q) R /\ paLT X u40000000) -> paLT Q u2"
			(split '(La1i em) 'anr `(sylc absurd (Lsyl lzFarNot (iand ,(pth 'anl 'anl) (iand ,(pth 'anl 'anr 'anl) anr))) ,(pth 'anl 'anr 'anr))))
		(define most (- (* 2 half) 1))
		(theorem F lzFarSum ((Q class)) (str "pNat Q /\\ paLT Q u2 -> paLT (pAdd Q " (number-text most) ")" short " /\\ pAdd (pAdd Q " (number-text most) ") u1 = pAdd Q u40000000") (proof (by lia :cert (((0 1)) #false))))
		# the last 30 bits of an integer that is known at the depth E
		(define (low-at e) (λ (d) (pth (at d e) 'anr 'anl)))
		(define (nat-at e) (λ (d) `(Lsyl indNatCv ,(fst (at d e)))))
		(define (less-by-low low) (λ (d) `(Lsyl lboLowLess ,(low d))))
		(define (last-bits e side) (xor64 side (lit half) (nat-at e) (wider (nat-at e) (less-by-low (low-at e))) (λ (d) (pth (at d e) 'anr 'anr))))
		# the shift by 1, which makes the word of a small integer
		(define (twice e low k d env go)
			(let*
				((nat (nat-at e)) (nat2 (λ (d) `(sylc pMulNat ,((lit 2) d) ,(nat d)))) (low2 (λ (d) `(Lsyl lzWide2 (iand ,(nat d) (Lsyl lboLowLess ,(low d)))))))
				((shl nat nat2 low2 (λ (d) `(Lsyl lzTimes2 ,(nat d)))) k d env (λ (env) (go (after 1 k) env nat2 low2)))))
		(theorem F lzLowNumber ((A P class) (bound n set)) "lz_low A P -> lz_number A (pMul u2 P)"
			(split-ex '(Lsyl anr (!! lboLowE n))
				`(!! opsUseNat n (Lsyl lboLowNat anl) (Lsyl (!! lzNumberI n) ,(ex '(n)
					`(iand (iand (Lsyl indNatCv ,(fst 'anr)) (mpbird (Lsyl word_ltCongL ,(snd 'anr)) ,(snd 'anlr)))
						(orld (iand (mEqTrd ,(fst 'anlr) (Lsyl lzNatC (opsSym ,(snd 'anr)))) (Lsyl Tmuleq2 (opsSym ,(snd 'anr)))))))))
				'(n) `(Lsyl (!! lzNumberI n) ,(ex '(n)
					`(iand (iand (Lsyl indNatCv ,(fst 'anr)) ,(pth 'anr 'anr 'anl 'anr))
						(orrd (iand ,(pth 'anr 'anr 'anl 'anl) (Lsyl lboMinusWord (iand (iand (Lsyl indNatCv ,(fst 'anr)) (Lsyl lboLowNat anl)) ,(pth 'anr 'anr 'anr))))))))))
		(theorem F lzCountBound ((D Y class)) #"((pNat D /\ pNat Y) /\ pAdd D u20000000 = Y) /\ paLT Y u40000000 -> ~ paLT u100000000 D" (proof (by lia :cert ((0 1) (1 1)))))
		(define far-left
			(let ((go (then (after 2 (body-of 114)))) (is-c (fact 'anr 'anl)) (diff-b (fact 'anl 'anl 'anr)))
				(λ (env)
					(uses '(p) `(Lsyl (!! lboLowSome p) (iand ,((fact 'anl 'anl 'anl) 2) ,(low-x 2)))
						((const 64 half) go 3 env (λ (env) ((last-bits 3 nat-x) (after 1 go) 3 env (λ (env)
							(twice 3 (low-at 3) (after 2 go) 3 env (λ (k env nat2 low2)
								(run-to 118 (map num (args k)) (looks env 3 (args k)) (list WORD (cons BV64 `(Lsyl abpD_natSet ,(nat2 3))) WORD (known 'hK) (known 'hZ)) (runtime 3)
									(all-of '(g) `(Lsyl (lz_shiftSmall hS hE hK hZ) (iand ,(ready 3) (iand ,(state 3) (iand
										(iand (iand (Lsyl (!! lzLowNumber n) ,((low-at 3) 3)) ,(nat2 3)) (iand ,(diff-b 3) (iand ,(is-c 3)
											(Lsyl lzCountBound (iand (iand (iand ,(nat-c 3) ,(nat-y 3)) ,(snd (is-c 3))) ,(low-y 3))))))
										,(at 3 2)))))))))))))))))
		(define far-right
			(let*
				((go (else-of (after 2 (body-of 114)))) (p (cut-parts 3 (lit half) (lit-below 0 half))) (p (λ (i) (list-ref p i))) (nat-q (p 0)) (nat-r (p 1)) (cut (p 2)) (low-q (p 4))
					(bit (λ (d) `(Lsyl lzFarBit (iand (iand (iand ,(nat-q d) ,(nat-r d)) ,(nat-x d)) (iand ,(fst (cut d)) ,(low-x d))))))
					(sums (λ (d) `(Lsyl lzFarSum (iand ,(nat-q d) ,(bit d))))) (nat-s (λ (d) `(sylc pAddNat ,(nat-q d) ,((lit most) d)))) (low-s (λ (d) (fst (sums d))))
					(row (λ (d) (bits-row d 2 `(Lsyl lz_shrFar (iand ,(row-ints d) (iand
						(iand ,(short-c d) (iand (iand ,(nat-q d) ,(nat-r d)) (iand ,(snd (cut d)) ,(fst (cut d)))))
						(iand (Lsyl abw_two (iand ,(nat-q d) ,(bit d))) (iand anr ,(snd (sums d)))))))))))
				(λ (env)
					(uses '(r q) `(Lsyl (!! lz_cutSome q r) (iand ,(nat-x 2) (iand ,((lit half) 2) ,((lit-below 0 half) 2))))
						((shr nat-x nat-q (wider nat-q low-q) (p 3)) go 3 env (λ (env) ((const 64 most) (after 1 go) 3 env (λ (env)
							((plus nat-q (lit most) nat-s low-s) (after 2 go) 3 env (λ (env)
								(to-result (after 3 go) 3 env nat-s low-s row)))))))))))
		(define shift-far
			(let*
				((k (body-of 114))
					(side (λ (bit known go)
						((const 64 26) k 2 env5 (λ (env) ((equal64 bit (nat-of known) (lit 26) (is-or-not 26 known bit)) (after 1 k) 2 env (λ (env) (branch (after 2 k) 2 env bit (go env)))))))))
				`(!! iald g (skr_sets ,(split (which-shift 1) (side 1 26 far-left) (side 0 27 far-right))))))
		(theorem F lzShiftFar ((U I T P Y C L H M G W S K Z E class) (i A B x y c set) (hK #"xSet K") (hZ #"xSet Z") (hE #"xSet E") (hS #"xSet S"))
			(str (given-sums (count-facts "~ paLT c ")) " /\\ " at-count (goes 114)) shift-far)

		# -- `bit-ops`

		(theorem F lzNotAfter ((I K M class)) #"(pNat I /\ pNat K) /\ (M = pAdd K u1 /\ paLT I M) -> ~ paLT K I" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F lzIsLast ((I K M class)) #"((pNat I /\ pNat K) /\ (M = pAdd K u1 /\ paLT I M)) /\ ~ paLT I K -> I = K"
			`(Lsyl lzEqual (iand ,(fst 'anl) (iand anr (Lsyl lzNotAfter anl)))))
		(theorem F lzNotThis ((I K M class)) #"((pNat I /\ pNat K) /\ (M = pAdd K u1 /\ ~ paLT I K)) /\ ~ I = K -> ~ paLT I M"
			`(mtd anr (exp (Lsyl lzEqual (iand ,(pth 'anl 'anl 'anl) (iand ,(pth 'anl 'anl 'anr 'anr)
				(Lsyl lzNotAfter (iand ,(pth 'anl 'anl 'anl) (iand ,(pth 'anl 'anl 'anr 'anl) anr)))))))))
		(define (next-is k) `(La1i (Teqcom ,(bkM-add k 1))))
		(define (with-nat k nat p) `(iand (iand ,nat (La1i ,(bkM-nat k))) (iand ,(next-is k) ,p)))
		(define (not-next k nat below is) `(Lsyl lzNotThis (iand ,(with-nat k nat below) ,is)))
		(define (is-last k nat less below) `(Lsyl lzIsLast (iand ,(with-nat k nat less) ,below)))
		(theorem F lzFirstShift ((i set)) (str "(pNat i /\\ ~ paLT i " (number-text 26) ") /\\ paLT i " (number-text 28) " -> " (is-number 26) " \\/ " (is-number 27))
			(let ((nat (pth (up 1) 'anl 'anl)))
				(split '(La1i em) '(orld anr) `(orrd ,(is-last 27 nat (snd (up 1)) (not-next 26 nat (pth (up 1) 'anl 'anr) 'anr))))))
		(define some-bits (str "(pNat i /\\ (~ paLT i " (number-text 26) " /\\ paLT i " (number-text 31) "))"))
		(define (some-shift d) `(Lsyl lzFirstShift (iand (iand ,(nat-i d) ,((fact 'anr 'anr 'anl) d)) ,(at d 2))))
		(define (shifting k d env)
			(let*
				((nat-c (λ (d) `(Lsyl indNatCv ,(fst (at d 4))))) (is (λ (d) (snd (at d 4)))) (known-c (λ (d) `(iand (iand ,(nat-c d) ,(nat-y d)) ,(is d))))
					(low-c (wider nat-c (λ (d) `(Lsyl lzTopLow (iand ,(known-c d) ,(low-y d))))))
					(facts (λ (d) `(iand ,((fact 'anl) d) (iand (iand ,(nat-c d) ,(is d)) (iand ,(at d 5) ,(some-shift d)))))))
				(split-at below k d env nat-y (lit half)
					(λ (k d env) (wrong k d env `(Lsyl (!! lzSumNeg v) (iand ,(some-shift d) (iand ,((fact 'anl 'anl 'anr) d) ,(at d 3))))))
					(λ (k d env)
						(uses '(c) `(Lsyl (!! lzMinus c) (iand ,(nat-y d) (iand ,((lit half) d) ,(at d 3))))
							((difference nat-y (lit half) nat-c low-c (λ (d) `(mpbird (Lsyl skxRemC ,(is d)) ,((self nat-y (wider nat-y low-y)) d)))) k 4 env (λ (env)
								((const 64 30) (after 1 k) 4 env (λ (env) (split-at below (after 2 k) 4 env nat-c (lit 30)
									(λ (k d env) (go-on '(lzShift) k d env (list WORD WORD WORD (known 'hK) (known 'hZ)) (facts d) n5))
									(λ (k d env) (go-on '(lzShiftFar) k d env (list WORD WORD WORD (known 'hK) (known 'hZ)) (facts d) n5))))))))))))
		# the row by RULE for the last 30 bits, which are at the depths 3 and 4, where IS says which primitive I is
		(define (each-bit op rule is)
			(λ (k d env)
				(let*
					((f (+ d 1)) (nat-r (nat-at f)) (low-v (λ (d) (pth (at d f) 'anr 'anl 'anl))))
					(uses '(v r) `(Lsyl (!! ,rule v r) (iand ,((low-at 3) d) ,((low-at 4) d)))
						((op (nat-at 3) (nat-at 4) nat-r (wider nat-r (less-by-low low-v)) (λ (d) (pth (at d f) 'anr 'anr))) k f env (λ (env)
							(twice f low-v (after 1 k) f env (λ (k env nat2 low2)
								(finish 'lz_toSmall k f env V (sums-in V (bits-by (is f) (pth (at f f) 'anr 'anl 'anr)))
									`(iand (Lsyl lboLowWord ,(low-v f)) (iand ,(nat2 f) ,(low2 f))))))))))))
		(define (is-xor d)
			(let ((nat (nat-i d)))
				(is-last 30 nat ((fact 'anr 'anr 'anr) d) (not-next 29 nat (not-next 28 nat (at d 2) (at d 5)) (at d 6)))))
		(define (each k d env)
			(uses '(p) `(Lsyl (!! lboLowSome p) (iand ,((fact 'anl 'anl 'anl) d) ,(low-x d)))
				(uses '(q) `(Lsyl (!! lboLowSome q) (iand ,((fact 'anl 'anl 'anr) 3) ,(low-y 3)))
					((last-bits 3 nat-x) k 4 env (λ (env) ((last-bits 4 nat-y) (after 1 k) 4 env (λ (env)
						(split-at equal64 (after 2 k) 4 env nat-i (lit 28)
							(each-bit and64 'lboAndLow (λ (d) (at d 5)))
							(λ (k d env) (dispatch (list (cons 29 (each-bit or64 'lboOrLow (λ (d) (at d 6))))) nat-i k d env (each-bit xor64 'lboXorLow is-xor)))))))))))
		(theorem F lzBitOps ((U I T P Y C L H M G W S K Z E class) (i A B x y set) (hK #"xSet K") (hZ #"xSet Z") (hE #"xSet E") (hS #"xSet S"))
			(str (given-sums (str two-ints " /\\ " some-bits)) " /\\ " at5 (goes 112))
			(let ((k (body-of 112)))
				`(!! iald g (skr_sets ,((const 64 half) k 1 env5 (λ (env) ((const 64 28) (after 1 k) 1 env (λ (env)
					(split-at below (after 2 k) 1 env nat-i (lit 28) shifting each)))))))))

		# -- `compute`, whose last 2 tests are for `quotient` and `remainder` and for the rest

		(define some-primitive (str "(pNat i /\\ (paLT (Tb1 u2) i /\\ (paLT i (Tb1 (Tb0 (Tb1 u1))) \\/ ~ paLT i " (number-text 26) " /\\ paLT i " (number-text 31) ")))"))
		(theorem F lzPast5 ((i set)) (str "pNat i /\\ paLT (Tb1 u2) i -> ~ paLT i " (number-text 6)) (proof (by lia :cert ((0 1)))))
		(define any-op #"((((i = lp_add \/ i = lp_sub) \/ i = lp_mul) \/ (i = lp_quotient \/ i = lp_remainder)) \/ ((i = lp_shl \/ i = lp_shr) \/ ((i = lp_band \/ i = lp_bior) \/ i = lp_bxor)))")
		(theorem F lzWhichOp ((i set)) (str some-primitive " -> " any-op #" \/ (i = lp_equal \/ i = lp_less)")
			(let*
				((nat-i (λ (d) (pth (up d) 'anl)))
					(sides '((6 orld orld orld orld orld) (7 orld orld orld orld orrd) (8 orld orld orld orrd) (9 orld orld orrd orld) (10 orld orld orrd orrd) (11 orrd orld) (12 orrd orrd)
						(26 orld orrd orld orld) (27 orld orrd orld orrd) (28 orld orrd orrd orld orld) (29 orld orrd orrd orld orrd) (30 orld orrd orrd orrd)))
					# the goal at depth D, where i isn't below K by PAST and is below END by the depth 1
					(among (λ (k end d past less)
						(let loop ((k k) (d d) (past past))
							(if (= k end) `(sylc absurd ,(past d) ,(less d))
								(split '(La1i em) (foldr (λ (side p) `(,side ,p)) 'anr (cdr (assq k sides)))
									(loop (+ k 1) (+ d 1) (λ (e) (not-next k (nat-i e) (past e) (at e (+ d 1)))))))))))
				(split (pth 'anr 'anr)
					(among 6 13 1 (λ (d) `(Lsyl lzPast5 (iand ,(nat-i d) ,(pth (up d) 'anr 'anl)))) (λ (d) (at d 1)))
					(among 26 31 1 (λ (d) (pth (at d 1) 'anl)) (λ (d) (pth (at d 1) 'anr))))))
		(define (in-table at) (str "(pNat I /\\ (paLT I " (number-text 13) " \\/ ~ paLT I " (number-text 26) " /\\ paLT I " (number-text 31) ")) /\\ " at " " (number-text 26)))
		(theorem F lzLowRange ((I class)) (str (in-table "paLT I") " -> paLT I " (number-text 13)) (split (pth 'anl 'anr) 'anr '(sylc absurd (Lsyl anl anr) (Lsyl anr anl))))
		(theorem F lzLowPast ((I class)) (str "pNat I /\\ paLT I " (number-text 13) " -> paLT I " (number-text 26)) (proof (by lia :cert ((0 1)))))
		(theorem F lzHighRange ((I class)) (str (in-table "~ paLT I") " -> paLT I " (number-text 31))
			(split (pth 'anl 'anr) `(sylc absurd (Lsyl anr anl) (Lsyl lzLowPast (iand ,(pth 'anl 'anl 'anl) anr))) '(Lsyl anr anr)))
		(define (by-range rule d) `(Lsyl ,rule (iand (iand ,(nat-i d) ,((fact 'anr 'anr 'anr) d)) ,(at d 7))))
		(define (last-two d) `(Lsyl lzLastTwo (iand (iand ,(nat-i d) (iand ,((fact 'anr 'anr 'anl) d) ,(by-range 'lzLowRange d))) ,(ands (map (λ (e) (at d e)) '(2 3 4 5 6))))))
		(define compute-rows (list (cons 6 add) (cons 7 subtract) (cons 11 (answer equal64 'lz_equalRow)) (cons 12 (answer below 'lz_lessRow)) (cons 8 multiply)))
		(define (dividing-by k d env)
			(dispatch
				(list (cons half (λ (k d env) (wrong k d env
					`(Lsyl (!! lzSumZero v) (iand ,(last-two d) (mpbid (Lsyl lzDiffFrom anr) ,((fact 'anl 'anl 'anr) d))))))))
				nat-y k d env
				(λ (k d env) (go-on '(lzDivide g a m r q z s v) k d env (list WORD WORD WORD (known 'hK) (known 'hZ)) `(iand ,((fact 'anl) d) (iand ,(at d d) ,(last-two d))) n5))))
		(define (with-bits k d env)
			(go-on '(lzBitOps) k d env (list WORD WORD WORD (known 'hK) (known 'hZ)) `(iand ,((fact 'anl) d) (iand ,(nat-i d) (iand ,(at d 7) ,(by-range 'lzHighRange d)))) n5))
		(theorem F lzCompute ((U I T P Y C L H M G W S K Z E class) (i A B x y set) (bound g v z s a m q r t set) (hK #"xSet K") (hZ #"xSet Z") (hE #"xSet E") (hS #"xSet S"))
			(str (given-sums (str two-ints " /\\ " some-primitive)) " /\\ " at5 (goes 21))
			`(!! iald g (skr_sets ,(dispatch compute-rows nat-i (body-of 21) 1 env5
				(λ (k d env) ((const 64 26) k d env (λ (env) (split-at below (after 1 k) d env nat-i (lit 26) dividing-by with-bits))))))))

		# -- `arithmetic`

		(theorem F lzRemLow ((X class)) #"pNat X /\ paLT X u40000000 -> paRem X u40000000 X" `(Lmpd anr (Lmpd anl (La1i (ax_mp ,(bkM-nat (* 2 half)) word_remSmall)))))
		(define (two-words a b) (str "((lz_rep Y C H x " a " /\\ lz_word H x V1) /\\ (lz_rep Y C H y " b " /\\ lz_word H y V2))"))
		(define left (operand-of 'anl 2 7))
		(define right (operand-of 'anr 3 8))
		# the `or` of both words, at depth 4, with its last bit at depth 5
		(define both
			(let*
				((v (car left)) (w (car right)) (nat-o (λ (d) `(Lsyl indNatCv ,(fst (at d 4))))) (is (λ (d) `(iand (iand ,(nat-o d) (iand ,(v d) ,(w d))) ,(snd (at d 4)))))
					(low (λ (side) (λ (d) `(Lsyl lz_wordBelow ,(snd ((fact 'anl side) d)))))) (nat-r (λ (d) `(Lsyl indNatCv ,(pth (at d 5) 'anl 'anr))))
					(cut (λ (d) (snd (at d 5)))) (parts (λ (d e) `(iand (iand (Lsyl indNatCv ,(pth (at d e) 'anl 'anl)) (Lsyl indNatCv ,(pth (at d e) 'anl 'anr))) ,(snd (at d e))))))
				(list nat-o (λ (d) `(mpbird (Lsyl lz_orWord ,(is d)) (iand ,((low 'anl) d) ,((low 'anr) d)))) (λ (d) `(Lsyl lz_orIs ,(snd (at d 4))))
					nat-r (λ (d) (snd (cut d))) (λ (d) `(Lsyl lz_cutRem (iand (iand ,((lit 2) d) (iand ,(pth (at d 5) 'anl 'anl) ,(nat-r d))) ,(cut d))))
					(λ (d) `(Lsyl lz_orEven (iand (iand ,(parts d 5) (iand ,(parts d 2) ,(parts d 3))) ,(snd (at d 4)))))
					(λ (d) `(mpbid (Lsyl lz_orSmall ,(is d)) ,(at d 6))) (λ (d) `(mpbid (noteqd (Lsyl lz_orSmall ,(is d))) ,(at d 6))))))
		# the integer and 2^29, of which depth E says that it is the half and 2^29 modulo 2^30
		(define (lifted-by w e less)
			(let*
				((w (part-of w)) (nat-q (w 1)) (nat (λ (d) `(Lsyl indNatCv ,(pth (at d e) 'anl 'anr)))) (low (λ (d) (pth (at d e) 'anr 'anr)))
					(rem (λ (d) `(Lsyl lz_cutRem (iand (iand ,((lit (* 2 half)) d) (iand ,(pth (at d e) 'anl 'anl) ,(nat d))) ,(snd (at d e))))))
					(shift (λ (d) `(Lsyl lz_numberShift (iand ,((w 7) d (less d)) (iand (iand ,(nat-q d) ,((w 8) d)) (iand ,(nat d) ,(rem d)))))))
					(low-q (λ (d) (fst (shift d)))))
				(list nat low rem shift low-q nat-q (w 0) (w 5))))
		(define (lifted-some w d q r)
			`(Lsyl (!! lz_cutSome ,q ,r)(iand (sylc pAddNat ,((cadr w) d) ,((lit half) d)) (La1i (iani ,(bkM-nat (* 2 half)) ,(bkM-lt 0 (* 2 half)))))))
		(define (lift w)
			(λ (k d env go)
				(let*
					((l (part-of w)) (nat (l 0)) (low (l 1)) (nat-q (l 5)) (low-q (l 4)))
					((shr (l 6) nat-q (wider nat-q low-q) (l 7)) k d env (λ (env)
						((trunc 64 nat-q nat-q low-q (λ (d) `(Lsyl lzRemLow (iand ,(nat-q d) ,(low-q d))))) (after 1 k) d env (λ (env)
							((sum 30 nat-q (lit half) nat low (λ (d) `(Lsyl (lzRemPow ,(pow 30)) ,((l 2) d)))) (after 2 k) d env (λ (env)
								((zext 30 nat (wider nat low)) (after 3 k) d env go))))))))))
		(define k20 (body-of 20))
		(define rows20 `((,W64 "i") ("yo_any" "x") ("yo_any" "y") (,W64 "V1") (,W64 "V2") ,@rest-rows))
		(define (word-at side d) (cons BV64 `(Lsyl abpD_natSet (Lsyl lz_wordNat ,(snd ((fact 'anl side) d))))))
		(define (vals20 d) (list WORD (cons ANY '(La1i xSetS)) (cons ANY '(La1i xSetS)) (word-at 'anl d) (word-at 'anr d) (known 'hK) (known 'hZ)))
		# the tests at depth D: EVEN is the bit for 2 integers, by IS, and SMALL the one for 2 small ones, by depth 6
		(define (tested even is small d go)
			(let ((w (part-of both)) (heap (expt 2 31)))
				((or64 (car left) (car right) (w 0) (w 1) (w 2)) k20 d (frame-env 7) (λ (env) ((const 1 0) (after 1 k20) d env (λ (env)
					((trunc 64 (w 0) (w 3) (w 4) (w 5)) (after 2 k20) d env (λ (env) ((equal 1 even (w 3) (lit 0) is) (after 3 k20) d env (λ (env)
						((const 64 heap) (after 4 k20) d env (λ (env) ((below small (w 0) (lit heap) (λ (d) (at d 6))) (after 5 k20) d env (λ (env)
							(let ((k (after 6 k20)))
								(branch k d env even (if (= even 0) (go (else-of k) env) (let ((k (then k))) (branch k d env small (go ((if (= small 1) then else-of) k) env))))))))))))))))))))
		# the operand W, on SIDE, is no integer
		(define (no-int w side d small)
			(tested 0 (λ (d) `(mpbird (noteqd ,((list-ref both 6) d)) (mtd ,(at d d) (exp (Lsyl ,side anr))))) small d
				(λ (k env) (wrong k d env `(Lsyl (!! lzSumInts v) (Lsyl (con3 ,side) ,((list-ref w 6) d)))))))
		(define (both-ints small go) (tested 1 (λ (d) `(mpbird ,((list-ref both 6) d) (iand ,(at d 7) ,(at d 8)))) small (if (= small 1) 10 8) go))
		(define (to-compute k env)
			(let* ((less (λ (side) (λ (d) `(Lsyl ,side ,((list-ref both 7) d))))) (l1 (lifted-by left 9 (less 'anl))) (l2 (lifted-by right 10 (less 'anr))))
				((const 30 half) k 10 env (λ (env) ((lift l1) (after 1 k) 10 env (λ (env) ((lift l2) (after 5 k) 10 env (λ (env)
					(go-on '(lzCompute g v z s t u q r p) (after 9 k) 10 env (list WORD WORD WORD (known 'hK) (known 'hZ))
						`(iand (iand (iand ,(snd ((list-ref l1 3) 10)) ,(snd ((list-ref l2 3) 10))) (iand ,((list-ref l1 1) 10) ,((list-ref l2 1) 10))) ,((fact 'anr) 10)) n5)))))))))
		(define (to-big k env)
			(let
				((by (λ (thm) `(Lsyl (,thm hS hE hK hZ) (iand ,(ready 9) (iand ,(state 9)
						(iand (iand ,((fact 'anl) 9) (iand (iand ,((list-ref left 10) 9) ,((list-ref right 10) 9)) ,((list-ref both 8) 9))) anr)))))))
				(run-to 76 (map num (args k)) (looks env 8 (args k)) (vals20 8) (runtime 8)
					(all-of '(g) (split `(Lsyl lzWhichOp ,((fact 'anr) 8)) (by 'lz_toBig) (by 'lz_bigCompare))))))
		(define (asked a b) (str (two-words a b) " /\\ " some-primitive))
		(theorem F lzArithmetic ((U I T P Y C L H M G W S K Z E V1 V2 class) (i x y A B set) (bound g q r p s c e k m v z t u o a b set) (hK #"xSet K") (hZ #"xSet Z") (hE #"xSet E") (hS #"xSet S"))
			(str (given-sums (asked "A" "B")) " /\\ (" (frame-text rows20) ")" (goes 20))
			`(!! iald g (skr_sets ,(uses '(r q) (halved left 1 'q 'r) (uses '(s p) (halved right 2 'p 's)
				(uses '(o) `(Lsyl (!! lz_orSome o) (iand ,((car left) 3) ,((car right) 3))) (uses '(b a) (halved both 4 'a 'b)
					(let
						((side (λ (small go)
							(split '(La1i em)
								(split '(La1i em) (go) (no-int right 'anr 8 small))
								(no-int left 'anl 7 small)))))
						(split '(La1i em)
							(side 1 (λ () (uses '(k c) (lifted-some left 8 'c 'k) (uses '(m e) (lifted-some right 9 'e 'm) (both-ints 1 to-compute)))))
							(side 0 (λ () (both-ints 0 to-big))))))))))))
		(define names7 (map (λ (i) (str "N" i)) (iota 1 1 8)))
		(define hyps7 '(h1 h2 h3 h4 h5 h6 h7))
		(define goal7 (str (given "(lz_sums i a b)" (asked "a" "b")) " /\\ (" (frame-of names7 rows20) ") -> lz_goes U I T P Y C L H M G (yb_jump (Tb0 (Tb0 (Tb1 u2))) (sxd_from1 "
			(foldr (λ (n s) (str "(sxd_cons " n " " s ")")) "mz" names7) ")) S"))
		(theorem F lzArith ((U I T P Y C L H M G W S K Z E V1 V2 N1 N2 N3 N4 N5 N6 N7 class) (i a b x y set) (bound g q r p s c e k m v z t u o d f set) (hS #"xSet S") (hK #"xSet K") (hZ #"xSet Z") (hE #"xSet E")
				(h1 #"xSet N1") (h2 #"xSet N2") (h3 #"xSet N3") (h4 #"xSet N4") (h5 #"xSet N5") (h6 #"xSet N6") (h7 #"xSet N7")) goal7
			`(!! iald g ,(run-to 20 hyps7 (map (λ (e) ((cadr e) 0)) (frame-env 7)) (vals20 0) (runtime 0)
				(let ((env (enter (vals20 0))))
					(all-of '(g) `(Lsyl (!! lzArithmetic g q r p s c e k m v z t u o d f hK hZ hE hS) (iand anl ,((framed 7) (λ (n) (cadr (assq n env)))))))))))
		(theorem F pub lz_arith ((U I T P Y C L H M G W S K Z E V1 V2 N1 N2 N3 N4 N5 N6 N7 class) (i a b x y set) (hS #"xSet S") (hK #"xSet K") (hZ #"xSet Z") (hE #"xSet E")
				(h1 #"xSet N1") (h2 #"xSet N2") (h3 #"xSet N3") (h4 #"xSet N4") (h5 #"xSet N5") (h6 #"xSet N6") (h7 #"xSet N7")) goal7
			(named `(lzArith hS hK hZ hE ,@hyps7)))
))
