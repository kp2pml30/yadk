# The octets of a character and the words of a number stand for 1 of each, and the reader has 1 rule for a token
(define-library (frontend lisp source unique)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (logic word lia) lia-add)
		(only (frontend lisp source primitives) flat)
		(prefix (only (frontend lisp source decide) F) frontend/lisp/source/decide:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/source/unique"))
		(import-unit F frontend/lisp/source/decide:F)

		# -- The octets of a character: X is A more than K, and how many octets there are is seen from the first
		(def F local luSum ((K A X class)) wff #"pNat A /\ X = pAdd K A")
		(theorem F luCancel ((K A B class)) #"pNat K -> pNat A -> pNat B -> pAdd K A = pAdd K B -> A = B" (proof (by lia :cert ((0 1)))))
		(theorem F luSumFun ((K A B X Y class)) #"(pNat K /\ X = Y) /\ (luSum K A X /\ luSum K B Y) -> A = B"
			`(Lmpd ,(tr2 (snd (fst 'anr)) (tr (snd 'anl) (snd (snd 'anr)))) (Lmpd ,(fst (snd 'anr)) (sylc luCancel ,(fst 'anl) ,(fst (fst 'anr))))))
		(theorem F luSumNat ((K A X class)) #"pNat K /\ luSum K A X -> pNat X"
			`(mpbird (Lsyl lgNatC ,(snd 'anr)) (sylc pAddNat anl ,(fst 'anr))))
		(def F local luRune ((C L M class) (dummy a b c d e f x y z w set)) wff
			(flat #"E. x ((sxt_from mz x (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1)))))) /\ pNat x) /\ (C = x /\ L = lp_c x M)) \/
				E. a E. b E. x E. y (((luSum (pAdd u80 u40) a x /\ luSum u80 b y) /\ sxt_from (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1))))))) x (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 u1)))))))) /\
					(C = pAdd (pMul a u40) b /\ L = lp_c2 x y M)) \/
				E. a E. b E. c E. e E. x E. y E. z (((luSum (pAdd u80 (pAdd u40 u20)) a x /\ (luSum u80 b y /\ luSum u80 c z)) /\
						sxt_from (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u1))))))) x (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 u1)))))))) /\
					((e = pAdd (pMul a u40) b /\ C = pAdd (pMul e u40) c) /\ L = lp_c3 x y z M)) \/
				E. a E. b E. c E. d E. e E. f E. x E. y E. z E. w (((luSum (pAdd (pAdd u80 u40) (pAdd u20 u10)) a x /\
							(luSum u80 b y /\ (luSum u80 c z /\ luSum u80 d w))) /\
						sxt_from (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 u1))))))) x (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 u1)))))))) /\
					((e = pAdd (pMul a u40) b /\ (f = pAdd (pMul e u40) c /\ C = pAdd (pMul f u40) d)) /\ L = lp_c2 x y (lp_c2 z w M)))"))
		(theorem F luRuneFun ((c d m k set) (L class)) #"luRune c L m /\ luRune d L k -> c = d /\ m = k" (proof (by decide luSumFun luSumNat)))
		(theorem F luBelow ((G wff) (A N B class) (nb #"pNat B") (e #"ms B = N") (ha #"xSet A") (h #"G -> paLT A N")) #"G -> pNat A"
			'(sxuBelow nb (La1i ha) (mpbird (La1i (ax_mp e ordLtCongR)) h)))
		(theorem F luPos ((A class)) #"pNat A -> paLT mz (ms A)" (proof (by lia)))
		(theorem F luLow ((K A class)) #"pNat K -> pNat A -> paLT K (ms (pAdd K A))" (proof (by lia)))
		(theorem F luHigh ((K A N class)) #"pNat K -> pNat N -> pNat A -> paLT A N -> paLT (pAdd K A) (pAdd K N)" (proof (by lia :cert ((0 1)))))
		(theorem F luFrom ((G wff) (K J A N S H X class) (nk #"pNat K") (nn #"pNat N") (k #"K = J") (j #"pAdd J N = S") (s #"ms H = S")
				(na #"G -> pNat A") (h #"G -> paLT A N") (x #"G -> X = pAdd K A"))
			#"G -> sxt_from J X H"
			`(iand (mpbid (La1i (ax_mp k word_ltCongL)) (mpbird (Lsyl ordLtCongR (Lsyl Tsuceq x)) (sylc luLow (La1i nk) na)))
				(mpbird (Lsyl word_ltCongL x) (mpbird (La1i (ax_mp (Teqtr s (Teqcom (Teqtr (Taddeq1 k) j))) ordLtCongR))
					(Lmpd h (Lmpd na (La1i (ax_mp nn (ax_mp nk luHigh)))))))))
		# K, 1 of the sums above, as (VALUE . PROOF)
		(define (sum k)
			(if (number? k) (cons k 'mEqId)
				(lets ((a (sum (car k))) (b (sum (cdr k)))) (cons (+ (car a) (car b)) `(Teqtr (ax_mp ,(cdr b) (ax_mp ,(cdr a) pAddEq)) ,(lia-add (car a) (car b)))))))
		(define (sum-nat k) (let ((s (sum k))) `(ax_mp ,(nat (car s)) (bi2i (ax_mp ,(cdr s) lgNatC)))))
		# a case of `lp_rune`: the names OLD of its numbers, NEW for sums with 1 of LEADS, `(NAME ADDEND LIMIT PROOF-OF-LIMIT)`, the first
		# octet with its range up to HIGH. REST proves what is behind them, from its place for a proof about the rune
		(theorem F luRuneOf ((c set) (L M class)) #"lp_rune c L M -> luRune c L M"
			(let ((case (λ (i names lead limit sums made rest)
						# SUMS: `(X . A)` for the octets, A of NAMES with the proof that it is below its limit
						(lets
							((n (length sums)) (d (+ n 1)) (at-rune (λ (e) (at e 1)))
								(nat-of (λ (s e) `(luBelow ,(nat (- (caddr s) 1)) ,(suc (- (caddr s) 1)) xSetS ,((cadddr s) (at e 1)))))
								(k-of (λ (s) (if (eq? s (car sums)) lead 128)))
								(facts
									(λ (j) (let ((s (list-ref sums j))) `(iand ,(nat-of s d) ,(at d (+ j 2))))))
								(top (car sums)) (k (sum lead)))
							(let loop ((ss sums) (e 1))
								(if (null? ss)
									(nth-or i 4 (ex (append names (map car sums))
										`(iand
											(iand ,(let conj ((j 0)) (if (= j (- n 1)) (facts j) `(iand ,(facts j) ,(conj (+ j 1)))))
												(luFrom ,(sum-nat lead) ,(nat limit) ,(cdr k) ,(lia-add (car k) limit) ,(suc (+ (car k) (- limit 1)))
													,(nat-of top d) ,((cadddr top) (at d 1)) ,(at d 2)))
											(iand ,(made (at d 1)) ,(rest (at d 1) (λ (j) (at d (+ j 2))))))))
									`(!! opsUse ,(caar ss) (Lsyl ws_natSet (sylc pAddNat (La1i ,(sum-nat (k-of (car ss)))) ,(nat-of (car ss) e)))
										,(loop (cdr ss) (+ e 1))))))))
					(c= (λ (x rest) `(sylc xPairEq ,refl (sylc xPairEq (sylc xPairEq ,refl ,x) ,rest)))))
				(with-dummies ,(map (λ (i) (string->symbol (str "n" i))) (iota 1 1 19)) (open 'Lid
					(list '()
						`(!! opsUse x (La1i (! xSetS c))
							,(lets ((n `(luBelow ,(nat 127) ,(suc 127) xSetS ,(fst (at 2 1)))) (x=c 'anr) (nx `(mpbird (Lsyl lgNatC ,x=c) ,n)))
								(nth-or 0 4 (ex '(x)
									`(iand (iand (iand (Lsyl luPos ,nx) (mpbird (Lsyl word_ltCongL ,x=c) (mpbird (La1i (ax_mp ,(suc 127) ordLtCongR)) ,(fst (at 2 1))))) ,nx)
										(iand ,(sym x=c) ,(tr (snd (at 2 1)) (c= (sym x=c) refl)))))))))
					(list '(a b)
						(case 1 '(a b) '(128 . 64) 32
							(list (list 'x 'a 32 (λ (r) (fst (fst (fst r))))) (list 'y 'b 64 (λ (r) (fst (snd (fst (fst r)))))))
							(λ (r) (snd (snd (fst (fst r)))))
							(λ (r x) (tr (snd r) (c= (sym (x 0)) (c= (sym (x 1)) refl))))))
					(list '(a b c1 e)
						(case 2 '(a b c1 e) '(128 64 . 32) 16
							(list (list 'x 'a 16 (λ (r) (fst (fst (fst r))))) (list 'y 'b 64 (λ (r) (fst (fst (snd (fst (fst r)))))))
								(list 'z 'c1 64 (λ (r) (fst (snd (snd (fst (fst r))))))))
							(λ (r) (let ((m (snd (fst (fst r))))) `(iand ,(snd (fst m)) ,(snd (snd m)))))
							(λ (r x) (tr (snd r) (c= (sym (x 0)) (c= (sym (x 1)) (c= (sym (x 2)) refl)))))))
					(list '(a b c1 d e f)
						(case 3 '(a b c1 d e f) '((128 . 64) 32 . 16) 8
							(list (list 'x 'a 8 (λ (r) (fst (fst (fst r))))) (list 'y 'b 64 (λ (r) (fst (fst (snd (fst (fst r)))))))
								(list 'z 'c1 64 (λ (r) (fst (fst (snd (snd (fst (fst r)))))))) (list 'w 'd 64 (λ (r) (fst (snd (snd (snd (fst (fst r)))))))))
							(λ (r) (let ((m (snd (fst (fst r))))) `(iand ,(snd (fst m)) (iand ,(snd (fst (snd m))) ,(snd (snd (snd m)))))))
							(λ (r x) (tr (snd r) (c= (sym (x 0)) (c= (sym (x 1)) (c= (sym (x 2)) (c= (sym (x 3)) refl))))))))))))
		(theorem F luRuneC ((C D L K M N class)) #"(C = D /\ L = K) /\ M = N -> (lp_rune C L M <-> lp_rune D K N)" (proof (by congr)))
		(theorem F luRuneTwo ((c d l k m n set)) #"l = k /\ (lp_rune c l m /\ lp_rune d k n) -> c = d /\ m = n"
			`(Lsyl luRuneFun (iand (Lsyl luRuneOf ,(fst 'anr)) (Lsyl luRuneOf (mpbird (Lsyl luRuneC (iand (iand ,refl anl) ,refl)) ,(snd 'anr))))))
		(theorem F luSumArg ((K A X class)) #"luSum K A X -> pNat A" 'anl)
		(theorem F luRuneNatOf ((c m set) (L class)) #"luRune c L m -> pNat c" (proof (by decide luSumArg)))
		(theorem F luRuneNat ((c l m set)) #"lp_rune c l m -> pNat c" '(Lsyl luRuneNatOf luRuneOf))
		(theorem F luRuneSome ((c m set) (L class)) #"L = lm_nil /\ luRune c L m -> mz = u1" (proof (by decide)))
		(theorem F luRuneNil ((c l m set)) #"l = lm_nil /\ lp_rune c l m -> mz = u1" '(Lsyl luRuneSome (iand anl (Lsyl luRuneOf anr))))

		# -- A step of the reader
		(theorem F luTake ((C M K N J O L class)) #"pNat C /\ (lr_take C M K N J /\ lr_take C M K O L) -> N = O /\ J = L"
			(proof (by decide ldDecimal ldHex ldDigitFun)))
		(theorem F luLe ((A B class)) #"(pNat A /\ pNat B) /\ ~ paLT B A -> A = B \/ paLT A B" (proof (by lia :cert ((0 1)))))
		(theorem F luTri ((A B class)) #"(pNat A /\ pNat B) /\ (~ paLT A B /\ ~ paLT B A) -> A = B"
			(cases* `(Lsyl luLe (iand anl ,(snd 'anr))) 'anr `(sylc absurd ,(fst (at 1 0)) anr)))
		(theorem F luRatioC ((Z P Q A B M class)) #"P = Q -> (lp_ratio Z P A B M <-> lp_ratio Z Q A B M)" (proof (by congr)))
		# 1 fraction is 1 number: its least denominator, then the numerator over it
		(define (parts-> s) (string-append #"((pNat A /\ pNat B) /\ (pNat C /\ pNat D)) /\ ((pNat N /\ pNat M) /\ pAdd A D = pAdd B C) -> " s))
		(theorem F luBothOver ((A B C D N M class)) (parts-> "A = pAdd B N -> C = pAdd D M -> N = M") (proof (by lia :cert ((2 1) (1 -1) (0 1)))))
		(theorem F luBothUnder ((A B C D N M class)) (parts-> "B = pAdd A (ms N) -> D = pAdd C (ms M) -> N = M") (proof (by lia :cert ((2 1) (1 -1) (0 -1)))))
		(theorem F luOverUnder ((A B C D N M class)) (parts-> "A = pAdd B N -> D = pAdd C (ms M) -> paLT mz mz") (proof (by lia :cert ((2 -1) (0 1) (1 -1)))))
		(theorem F luUnderOver ((A B C D N M class)) (parts-> "B = pAdd A (ms N) -> C = pAdd D M -> paLT mz mz") (proof (by lia :cert ((1 -1) (0 -1) (2 -1)))))
		(theorem F luDiffNat ((Z A B class)) #"lp_diff Z A B -> pNat A /\ pNat B" (with-dummies (n) 'anl))
		(theorem F luRatioNat ((Z Q A B M class)) #"lp_ratio Z Q A B M -> pNat Q" (with-dummies (a b) '(Lsyl anl anl)))
		(theorem F luDiffFun ((Z W A B C D class)) #"(lp_diff Z A B /\ lp_diff W C D) /\ pAdd A D = pAdd B C -> Z = W"
			(lets ((g (up 4)) (nats (λ (side) `(Lsyl luDiffNat (Lsyl ,side ,(fst g))))) (n (λ (i) `(Lsyl indNatCv ,(fst (at 4 i)))))
					(parts `(iand (iand ,(nats 'anl) ,(nats 'anr)) (iand (iand ,(n 1) ,(n 2)) ,(snd g))))
					(by (λ (l) `(Lmpd ,(snd 'anr) (Lmpd ,(snd (at 4 3)) (Lsyl ,l ,parts)))))
					(z (fst (at 4 3))) (w (fst 'anr))
					(same (λ (l) (tr z (to `(sylc xPairEq ,refl ,(by l)) w))))
					(none (λ (l) `(sylc absurd (La1i (ordIrrefl pZeroNat)) ,(by l)))))
				(open (snd (fst (fst 'Lid))) (list '(n1)
					(open (snd (snd (fst (up 1)))) (list '(n2)
						(cases* (snd (at 2 1)) (cases* (snd (at 3 2)) (same 'luBothOver) (none 'luOverUnder))
							(cases* (snd (at 3 2)) (none 'luUnderOver) (same 'luBothUnder)))))))))
		(theorem F luTimesFun ((H A B class) (bound d set)) #"((pNat H /\ ~ H = mz) /\ (pNat A /\ pNat B)) /\ pMul A H = pMul B H -> A = B"
			(lets ((h (fst (fst (up 1)))) (a (fst (snd (up 1)))) (b (snd (snd (up 1)))) (pos `(sylc ordNonzero ,h ,(snd (fst (up 1)))))
					(e (tr2 `(Dmulcom ,a ,h) (tr 'anr `(Dmulcom ,b ,h))))
					(low (λ (a b e)
						`(mtand (Lsyl ordIrrefl ,(list 'sylc 'pMulNat h b))
							(mpbid (Lsyl word_ltCongL ,(down e)) (!! lmnTimes d ,(down h) ,(down a) ,(down pos) anr))))))
				`(Lsyl luTri (iand (iand ,a ,b) (iand ,(low a b e) ,(low b a (sym e)))))))
		(theorem F luSwapSum ((A B C D E K class)) #"((pNat A /\ pNat B) /\ ((pNat C /\ pNat D) /\ (pNat E /\ pNat K))) /\ (pAdd A E = pAdd B K /\ pAdd C E = pAdd D K) -> pAdd A D = pAdd B C"
			(proof (by lia :cert ((1 -1) (0 1)))))
		(theorem F luRatioFun ((Z W Q A B M class)) #"((pNat A /\ pNat B) /\ (pNat M /\ ~ M = mz)) /\ (lp_ratio Z Q A B M /\ lp_ratio W Q A B M) -> Z = W"
			(lets ((g (up 2)) (nats (λ (i) `(Lsyl luDiffNat ,(fst (at 2 i)))))
					(a (fst (fst (fst g)))) (b (snd (fst (fst g)))) (m (fst (snd (fst g)))) (q `(Lsyl luRatioNat ,(fst (snd g))))
					(z (nats 1)) (w (nats 2)) (c (fst z)) (d (snd z)) (e (fst w)) (f (snd w))
					(mul (λ (a b) `(sylc pMulNat ,a ,b))))
				(open (snd (fst (snd 'Lid))) (list '(a1 b1)
					(open (snd (snd (snd (up 1)))) (list '(a2 b2)
						`(Lsyl luDiffFun (iand (iand ,(fst (at 2 1)) ,(fst (at 2 2)))
							(Lsyl (!! luTimesFun d) (iand (iand ,(snd (fst g)) (iand (sylc pAddNat ,c ,f) (sylc pAddNat ,d ,e)))
								,(tr `(Daddmul ,c ,f ,m)
									(tr `(Lsyl luSwapSum (iand (iand (iand ,(mul c m) ,(mul d m)) (iand (iand ,(mul e m) ,(mul f m)) (iand ,(mul b q) ,(mul a q))))
												(iand ,(snd (at 2 1)) ,(snd (at 2 2)))))
										(sym `(Daddmul ,d ,e ,m))))))))))))))
		(def F local luBest ((Z Q A B M class) (dummy y p set)) wff #"lp_ratio Z Q A B M /\ A. y A. p (lp_ratio y p A B M -> ~ paLT p Q)")
		(def F local luLowest ((V A B M class) (dummy z q set)) wff
			#"((pNat A /\ pNat B) /\ (pNat M /\ ~ M = mz)) /\ E. z E. q (luBest z q A B M /\ (q = u1 /\ V = z \/ ~ q = u1 /\ V = lp_rat z q))")
		(theorem F luLowestOf ((V A B M class)) #"lp_num V A B M -> luLowest V A B M" 'Lid)
		(theorem F luBestRatio ((Z Q A B M class)) #"luBest Z Q A B M -> lp_ratio Z Q A B M" (with-dummies (y p) 'anl))
		(theorem F luBestAt ((Z Q A B M class) (bound y p set)) #"luBest Z Q A B M /\ lp_ratio y p A B M -> ~ paLT p Q"
			'(Lmpd anr (Lsyl (!! eal p) (Lsyl (!! eal y) (Lsyl anr anl)))))
		(theorem F luBestFun ((bound z q y p set) (A B M class))
			#"((pNat A /\ pNat B) /\ (pNat M /\ ~ M = mz)) /\ (luBest z q A B M /\ luBest y p A B M) -> z = y /\ q = p"
			(lets ((r (λ (side) `(Lsyl luBestRatio (Lsyl ,side anr)))) (nq (λ (side) `(Lsyl luRatioNat ,(r side))))
					(q=p `(Lsyl luTri (iand (iand ,(nq 'anl) ,(nq 'anr))
								(iand (Lsyl luBestAt (iand ,(snd 'anr) ,(r 'anl))) (Lsyl luBestAt (iand ,(fst 'anr) ,(r 'anr))))))))
				`(iand (Lsyl luRatioFun (iand anl (iand ,(r 'anl) (mpbird (Lsyl luRatioC ,q=p) ,(r 'anr))))) ,q=p)))
		(theorem F luLowestFun ((V W A B M class)) #"luLowest V A B M /\ luLowest W A B M -> V = W" (proof (by decide luBestFun)))
		(theorem F luNumFun ((V W A B M class)) #"lp_num V A B M /\ lp_num W A B M -> V = W"
			'(Lsyl luLowestFun (iand (Lsyl luLowestOf anl) (Lsyl luLowestOf anr))))
		(theorem F luNumberFun ((S N M V W class)) #"lr_number S N M V /\ lr_number S N M W -> V = W" (proof (by decide luNumFun)))
		(theorem F luNumberC ((S N M T O K V class)) #"(S = T /\ N = O) /\ M = K -> (lr_number S N M V <-> lr_number T O K V)" (proof (by congr)))
		(theorem F luNumberTwo ((S N M T O K V W class)) #"((S = T /\ N = O) /\ M = K) /\ (lr_number S N M V /\ lr_number T O K W) -> V = W"
			`(Lsyl luNumberFun (iand ,(fst 'anr) (mpbird (Lsyl luNumberC anl) ,(snd 'anr)))))
		(theorem F luStay ((C M K N J O L class)) #"pNat C /\ (lr_stay C M K N J /\ lr_stay C M K O L) -> N = O /\ J = L"
			(proof (by decide luNumberTwo)))
		(theorem F luTakeStay ((C M K N J O L class)) #"pNat C /\ (lr_take C M K N J /\ lr_stay C M K O L) -> mz = u1"
			(proof (by decide ldDecimal ldHex)))
		(theorem F luAlone ((M K N J O L class)) #"lr_alone M K N J /\ lr_alone M K O L -> N = O /\ J = L" (proof (by decide)))
		(theorem F luTakeAlone ((C M K N J O L class)) #"lr_take C M K N J /\ lr_alone M K O L -> mz = u1" (proof (by decide)))
		(theorem F luStayAlone ((C M K N J O L class)) #"lr_stay C M K N J /\ lr_alone M K O L -> mz = u1" (proof (by decide)))
		(theorem F luGiven ((M K N J class) (d set)) #"(M = lr_give d /\ K = mz) /\ lr_alone M K N J -> mz = u1" (proof (by decide)))
		(theorem F luNoneAlone ((M K O L class)) #"M = lr_none /\ lr_alone M K O L -> mz = u1" (proof (by decide)))))
