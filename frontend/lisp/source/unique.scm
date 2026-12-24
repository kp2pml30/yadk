# The octets of a character stand for 1, and the reader has 1 rule for a token
(define-library (frontend lisp source unique)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (logic word lia) lia-add)
		(only (frontend lisp source machine) flat)
		(prefix (only (frontend lisp source one-made) F) frontend/lisp/source/one-made:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/source/unique"))
		(import-unit F frontend/lisp/source/one-made:F)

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
								(nat-of (λ (s e) `(lbBelow,(nat (- (caddr s) 1)) ,(suc (- (caddr s) 1)) xSetS ,((cadddr s) (at e 1)))))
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
							,(lets ((n `(lbBelow,(nat 127) ,(suc 127) xSetS ,(fst (at 2 1)))) (x=c 'anr) (nx `(mpbird (Lsyl lgNatC ,x=c) ,n)))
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
		(theorem F ldDecimal ((C V class)) #"pNat C /\ sxt_digit lr_ten C V -> sxt_decimal C" (proof (by decide)))
		(theorem F luTake ((C M K N J O L class)) #"pNat C /\ (lr_take C M K N J /\ lr_take C M K O L) -> N = O /\ J = L"
			(proof (by decide ldDecimal ldHex ldDigitFun)))
		(theorem F luStay ((C M K N J O L class)) #"pNat C /\ (lr_stay C M K N J /\ lr_stay C M K O L) -> N = O /\ J = L"
			(proof (by decide lbNumberTwo)))
		(theorem F luTakeStay ((C M K N J O L class)) #"pNat C /\ (lr_take C M K N J /\ lr_stay C M K O L) -> mz = u1"
			(proof (by decide ldDecimal ldHex)))
		(theorem F luOctetsC ((L K S T class)) #"L = K /\ S = T -> (lp_octets L S <-> lp_octets K T)" (proof (by congr)))
		(theorem F luOctetsTwo ((l k s t set)) #"l = k /\ (lp_octets l s /\ lp_octets k t) -> s = t"
			(let ((is (λ (l i p) `(mpbird (Lsyl luOctetsC (iand ,l ,(at 3 i))) ,(p (snd (up 3)))))))
				`(!! opsUse l1 (La1i xSetS) (!! opsUse s1 (La1i xSetS) (!! opsUse t1 (La1i xSetS)
							,(tr2 (at 3 2)
								(tr `(Lsyl (!! loBytesOnce l1 s1 t1) (iand ,(is (at 3 1) 2 fst) ,(is (tr (at 3 1) (fst (up 3))) 3 snd))) (at 3 3))))))))
		(theorem F luDecodesFun ((o p b set)) #"lp_decodes o b /\ lp_decodes p b -> o = p" '(Lsyl lbDecodesFun (iand (La1i xSetS) Lid)))
		(theorem F luMadeFun ((w b v u set)) #"lr_made w b v /\ lr_made w b u -> v = u" (proof (by decide lbHashedFun luOctetsTwo luDecodesFun)))
		(theorem F luMadeC ((W X B C V class)) #"W = X /\ B = C -> (lr_made W B V <-> lr_made X C V)" (proof (by congr)))
		(theorem F luMadeTwo ((w x b c v u set)) #"(w = x /\ b = c) /\ (lr_made w b v /\ lr_made x c u) -> v = u"
			`(Lsyl luMadeFun (iand ,(fst 'anr) (mpbird (Lsyl luMadeC anl) ,(snd 'anr)))))
		(theorem F luAlone((M K N J O L class)) #"lr_alone M K N J /\ lr_alone M K O L -> N = O /\ J = L" (proof (by decide luMadeTwo)))
		(theorem F luTakeAlone((C M K N J O L class)) #"lr_take C M K N J /\ lr_alone M K O L -> mz = u1" (proof (by decide)))
		(theorem F luStayAlone ((C M K N J O L class)) #"lr_stay C M K N J /\ lr_alone M K O L -> mz = u1" (proof (by decide)))
		(theorem F luGiven ((M K N J class) (d set)) #"(M = lr_give d /\ K = mz) /\ lr_alone M K N J -> mz = u1" (proof (by decide)))
		(theorem F luNoneAlone ((M K O L class)) #"M = lr_none /\ lr_alone M K O L -> mz = u1" (proof (by decide)))))
