# The number by which `tests3` and `octet-at` know octets: 16 times the word without its last 31 bits, and its last 4 bits
(define-library (frontend lisp lower proof codes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-mul)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) ANY BV64 look put-word run-let word-op)
		(only (frontend lisp lower proof answers) pow)
		(only (frontend lisp lower proof rows) lit)
		(only (frontend lisp lower proof tests) stores trunc-let)
		(prefix (only (frontend lisp lower proof tests) F) frontend/lisp/lower/proof/tests:))
	(export F any-of-set deeper lift by-iff names-in is-nat rem-of div-by shift tag-lets low-in known-v)
	(begin
		(define F (unit "frontend/lisp/lower/proof/codes"))
		(import-unit F frontend/lisp/lower/proof/tests:F)
		(define V 'xSetS)
		(define two31 (expt 2 31))
		(define (sym name n) (string->symbol (str name n)))

		# -- A word is below 2^64

		(theorem F lzTagPowC ((M N class)) #"M = N -> pow2 M = pow2 N" (proof (by congr)))
		(theorem F lzTagLoad ((D W class)) #"mem_raw_loadRel D mz u8 W -> paLT W word_mod64"
			`(mpbid (La1i (ordLtCongR (Teqtr (ax_mp ,(bkM-mul 8 8) lzTagPowC) abp_pow64))) (Lsyl (Lsyl anr anr) (Lsyl anl anr))))
		(theorem F lzTagWord ((H X W class) (bound o r b s d set)) #"lz_word H X W -> paLT W word_mod64"
			(foldr (λ (x p) `(!! eex ,x ,p)) '(Lsyl lzTagLoad anr) '(o r b s d)))
		(theorem F pub lz_wordBelow ((H X W class)) #"lz_word H X W -> paLT W word_mod64" (named 'lzTagWord))

		# -- The parts of a word and their number, by the high part: 0, 1 or 2 + K

		(define (half-of h) (str "(((pNat " h " /\\ pNat T) /\\ (pNat L /\\ paLT L u10)) /\\ ((paLT T u80000000 /\\ pNat W) /\\ pAdd (pMul " h " u80000000) T = W))"))
		(define (sum-of h) (str "pAdd (pMul " h " u10) L = " (lit 21)))
		(define heap #"((pNat N /\ paLT N u8000000) /\ (W = lz_isBytes N /\ L = Tb1 u2))")
		(define half (half-of "H"))
		(define sum (sum-of "H"))
		(define (fit h) (str "(paLT " h " word_mod64 /\\ (pNat (pMul " h " u10) /\\ paLT (pMul " h " u10) word_mod64)) /\\ "
			"(pNat (pAdd (pMul " h " u10) L) /\\ paLT (pAdd (pMul " h " u10) L) word_mod64)"))
		(define (fits h) (str (half-of h) " /\\ paLT W word_mod64 -> " (fit h)))
		(define (told h) (str (half-of h) " /\\ " (sum-of h) " -> ~ paLT W u80000000 /\\ L = Tb1 u2"))
		(define (back h) (str (half-of h) " /\\ " heap " -> " (sum-of h)))
		(define two "(pAdd u2 K)")
		(theorem F lzTagFits0 ((T L W class)) (fits "mz") (proof (by lia :cert (#false (#false ((1 1)))))))
		(theorem F lzTagFits1 ((T L W class)) (fits "u1") (proof (by lia :cert (#false (#false ((1 1)))))))
		(theorem F lzTagFits2 ((K T L W class)) (str "pNat K /\\ (" (half-of two) " /\\ paLT W word_mod64) -> " (fit two))
			(proof (by lia :cert ((((0 1) (3 1)) (#false ((0 1) (3 1)))) (#false ((1 1) (0 1) (3 1)))))))
		(theorem F lzTagNot0 ((L class)) (str "pNat L /\\ " (sum-of "mz") " -> ~ paLT L u10") (proof (by lia :cert ((0 -1)))))
		(theorem F lzTagNot2 ((K L class)) (str "(pNat K /\\ pNat L) /\\ " (sum-of two) " -> paLT L mz") (proof (by lia :cert ((0 1)))))
		(theorem F lzTagOf0 ((T L W class)) (told "mz") `(sylc absurd (Lsyl lzTagNot0 (iand ,(pth 'anl 'anl 'anr 'anl) anr)) ,(pth 'anl 'anl 'anr 'anr)))
		(theorem F lzTagOf1 ((T L W class)) (told "u1") (proof (by lia :cert (((0 1)) ((1 1))))))
		(theorem F lzTagOf2 ((K T L W class)) (str "pNat K /\\ (" (half-of two) " /\\ " (sum-of two) ") -> ~ paLT W u80000000 /\\ L = Tb1 u2")
			(let ((nl (pth 'anr 'anl 'anl 'anr 'anl))) `(sylc absurd (Lsyl ordZeroLeast ,nl) (Lsyl lzTagNot2 (iand (iand anl ,nl) ,(snd 'anr))))))
		(theorem F lzTagSmall0 ((T W N class)) #"(pNat T /\ pNat N) /\ (pAdd (pMul mz u80000000) T = W /\ W = lz_isBytes N) -> ~ paLT T u80000000" (proof (by lia :cert ((1 -1) (0 -1)))))
		(theorem F lzTagSmall2 ((K T W N class)) (str "((pNat K /\\ pNat T) /\\ (pNat N /\\ paLT N u8000000)) /\\ (pAdd (pMul " two " u80000000) T = W /\\ W = lz_isBytes N) -> ~ paLT N u8000000") (proof (by lia :cert ((0 1) (1 1) (2 15)))))
		(theorem F lzTagTo0 ((T L W N class)) (back "mz")
			`(sylc absurd (Lsyl lzTagSmall0 (iand (iand ,(pth 'anl 'anl 'anl 'anr) ,(pth 'anr 'anl 'anl)) (iand ,(pth 'anl 'anr 'anr) ,(pth 'anr 'anr 'anl)))) ,(pth 'anl 'anr 'anl 'anl)))
		(theorem F lzTagTo1 ((L class)) (str "L = Tb1 u2 -> " (sum-of "u1")) (proof (by lia :cert ((0 1)))))
		(theorem F lzTagTo2 ((K T L W N class)) (str "pNat K /\\ (" (half-of two) " /\\ " heap ") -> " (sum-of two))
			`(sylc absurd (Lsyl lzTagSmall2 (iand (iand (iand anl ,(pth 'anr 'anl 'anl 'anl 'anr)) ,(pth 'anr 'anr 'anl)) (iand ,(pth 'anr 'anl 'anr 'anr) ,(pth 'anr 'anr 'anr 'anl)))) ,(pth 'anr 'anr 'anl 'anr)))
		(theorem F lzTagFitsC ((H K T L W class)) (str "H = K -> ((" (fits "H") ") <-> (" (fits "K") "))") (proof (by congr)))
		(theorem F lzTagOfC ((H K T L W class)) (str "H = K -> ((" (told "H") ") <-> (" (told "K") "))") (proof (by congr)))
		(theorem F lzTagToC ((H K T L W N class)) (str "H = K -> ((" (back "H") ") <-> (" (back "K") "))") (proof (by congr)))
		(theorem F lzTagOne () #"ms mz = u1" (proof (by lia)))
		(theorem F lzTagIs0 ((H class)) #"pNat H /\ paLT H u1 -> H = mz" '(sylc ordLtOne anl (mpbird (La1i (ordLtCongR lzTagOne)) anr)))
		(theorem F lzTagNextLow ((K N J class)) #"(pNat K /\ pNat J) /\ (pAdd K J = N /\ paLT N (pAdd K u1)) -> paLT J u1" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F lzTagNextSame ((K N J class)) #"(pNat K /\ pNat N) /\ (J = mz /\ pAdd K J = N) -> N = K" (proof (by lia :cert ((1 -1) (0 1)))))
		(theorem F lzTagNextAt ((K N class) (bound j set)) #"(pNat K /\ pNat N) /\ (~ paLT N K /\ paLT N (pAdd K u1)) -> N = K"
			(uses '(j) '(Lsyl (!! skmGap j) (iand anl (Lsyl anl anr)))
				`(Lsyl lzTagNextSame (iand ,(fst (up 1)) (iand (Lsyl lzTagIs0 (iand (Lsyl indNatCv ,(fst 'anr)) (Lsyl lzTagNextLow
					(iand (iand ,(pth 'anl 'anl 'anl) (Lsyl indNatCv ,(fst 'anr))) (iand ,(snd 'anr) ,(pth 'anl 'anr 'anr)))))) ,(snd 'anr))))))
		(theorem F lzTagNext ((K N class)) #"(pNat K /\ pNat N) /\ (~ paLT N K /\ paLT N (pAdd K u1)) -> N = K" (named '(!! lzTagNextAt q1)))
		(theorem F lzTagTwo ((H class)) #"pNat H /\ paLT H u2 -> paLT H (pAdd u1 u1)" (proof (by lia :cert ((0 1)))))
		(theorem F lzTagIs1 ((H class)) #"(pNat H /\ ~ paLT H u1) /\ paLT H u2 -> H = u1"
			`(Lsyl lzTagNext (iand (iand (La1i ,(bkM-nat 1)) ,(pth 'anl 'anl)) (iand ,(pth 'anl 'anr) (Lsyl lzTagTwo (iand ,(pth 'anl 'anl) anr))))))
		(define (by-high name is0 is1)
			(let
				((at (λ (lemma eq d) `(Lmpd ,(up d) (mpbird (Lsyl ,(sym name "C") ,eq) ,lemma)))) (nh (λ (d) (pth (up d) 'anl 'anl 'anl 'anl))))
				(split '(La1i em)
					(at `(La1i ,is0) `(Lsyl lzTagIs0 (iand ,(nh 1) anr)) 1)
					(split '(La1i em)
						(at `(La1i ,is1) `(Lsyl lzTagIs1 (iand (iand ,(nh 2) anlr) anr)) 2)
						(uses '(j) `(Lsyl (!! skmGap j) (iand (iand (La1i ,(bkM-nat 2)) ,(nh 2)) anr))
							(at `(exp (Lsyl ,(sym name 2) (iand (Lsyl indNatCv ,(fst 'anlr)) anr))) `(opsSym ,(snd 'anr)) 3))))))
		(theorem F lzTagFitsAt ((H T L W class) (bound j set)) (fits "H") (by-high "lzTagFits" 'lzTagFits0 'lzTagFits1))
		(theorem F lzTagFits ((H T L W class)) (fits "H") (named '(!! lzTagFitsAt q1)))
		(theorem F lzTagOfAt ((H T L W class) (bound j set)) (told "H") (by-high "lzTagOf" 'lzTagOf0 'lzTagOf1))
		(theorem F lzTagOf ((H T L W class)) (told "H") (named '(!! lzTagOfAt q1)))
		(theorem F lzTagToAt ((H T L W N class) (bound j set)) (back "H") (by-high "lzTagTo" 'lzTagTo0 '(Lsyl lzTagTo1 (Lsyl anr (Lsyl anr anr)))))
		(theorem F lzTagTo ((H T L W N class)) (back "H") (named '(!! lzTagToAt q1)))

		# -- Octets

		(theorem F lzRepAt ((Y C H X V U class)) #"V = U -> (lz_rep Y C H X V <-> lz_rep Y C H X U)" (proof (by congr)))
		(theorem F lzTagOctets ((H X S N class)) #"lz_octets H X S N -> bytes_seq S N" (foldr (λ (x p) `(!! eex ,x ,p)) (fst 'anr) '(o r b s d)))
		(define object #"(lz_storeOnce H /\ (lz_rep Y C H x v /\ lz_word H x W))")
		(define octets #"((v = lp_bytes s /\ bytes_seq s n) /\ (paLT n u8000000 /\ W = lz_isBytes n))")
		(theorem F lzTagCount ((Y C H W class) (x v set) (bound s n set)) (str object " -> (E. s v = lp_bytes s) -> E. s E. n " octets)
			(im-ex '(s)
				(map-ex '(n) `(Lsyl (!! lz_bytesAt n) (mpbid (Lsyl lzRepAt anr) ,(pth 'anl 'anr 'anl)))
					`(iand (iand anlr (Lsyl lzTagOctets ,(snd 'anr))) (iand ,(pth 'anr 'anl 'anl)
						(Lsyl lz_wordOnce (iand ,(pth 'anl 'anl 'anl) (iand ,(pth 'anl 'anl 'anr 'anr) ,(pth 'anr 'anl 'anr)))))))))
		(theorem F lzTagOpen ((v set) (bound s set)) #"lzABytes v -> E. s v = lp_bytes s" 'Lid)
		(theorem F lzTagLast ((Y C H W R class) (x v set)) (str object #" /\ (pNat R /\ (~ paLT W u80000000 /\ paRem W u10 R)) -> (R = Tb1 u2 <-> lzABytes v)") (named '(!! lz_wordBytes q1)))
		(theorem F lzTagNever ((Y C H W class) (x v set)) (str object #" /\ paLT W u80000000 -> ~ lzABytes v") (named '(!! lz_lowBytes q1)))
		(define tagged (str "(lz_storeOnce G /\\ (lz_rep Y C G x v /\\ lz_word G x W)) /\\ (" half " /\\ paRem W u10 L) -> (" sum " <-> "))
		(theorem F lzTagBytes ((Y C G H T L W class) (x v set) (bound s n set)) (str tagged "lzABytes v)")
			(let* ((nl (λ (d) (pth (up d) 'anr 'anl 'anl 'anr 'anl))) (rem (λ (d) (snd (snd (up d)))))
					(five (λ (d high) `(Lsyl lzTagLast (iand ,(fst (up d)) (iand ,(nl d) (iand ,high ,(rem d))))))))
				`(ibid
					(exp ,(note `(Lsyl lzTagOf (iand ,(fst (snd 'anl)) anr)) `(mpbid ,(five 2 (fst 'anr)) ,(snd 'anr))))
					(exp ,(split '(La1i em)
						`(sylc absurd (Lsyl lzTagNever (iand ,(fst (up 2)) anr)) anlr)
						(uses '(s n) `(Lmpd (Lsyl (!! lzTagOpen s) anlr) (Lsyl (!! lzTagCount s n) ,(fst (up 2))))
							`(Lsyl lzTagTo (iand ,(fst (snd (up 3))) (iand (iand (Lsyl bytes_nat ,(pth 'anr 'anl 'anr)) ,(pth 'anr 'anr 'anl))
								(iand ,(pth 'anr 'anr 'anr) (mpbird ,(five 3 'anlr) ,(pth 'anl 'anl 'anr))))))))))))
		(theorem F lzTagIs ((Y C G H T L W class) (x v set)) (str tagged "lzABytes v)") (named '(!! lzTagBytes q1 q2)))
		(theorem F pub lz_tagBytes ((Y C G H T L W class) (x v set) (bound s set)) (str tagged "E. s v = lp_bytes s)") 'lzTagIs)

		(theorem F lzTagDivC ((X K A Q class)) #"K = A -> (word_div X K Q <-> word_div X A Q)" (proof (by congr)))
		(theorem F lzTagSmall ((L class)) #"pNat L /\ paLT L u10 -> paLT L word_mod64" (proof (by lia :cert ((0 1)))))
		(theorem F lzTagQuo ((Q R Z class)) #"((pNat Q /\ pNat R) /\ pAdd (pMul Q u10) R = Z) /\ paLT Z word_mod64 -> paLT Q word_mod64" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F lzTagLow ((N class)) #"pNat N /\ paLT N u8000000 -> paLT N u20000000" (proof (by lia :cert ((0 1)))))
		(theorem F lzTagNatOf ((Y V W class) (bound j m set)) #"(pNat j /\ paLT j u8000000) /\ ((V = lp_nat j /\ W = pMul u2 j) /\ paLT W u80000000) -> lz_small Y V W"
			`(Lsyl (!! lzSmallRow j m) (iand ,(snd 'anr) (orrd ,(ex '(j) `(iand ,(fst 'anl) (orrd (iand (Lsyl lzTagLow anl) (orld ,(fst 'anr))))))))))
		(theorem F lzTagNat ((Y class) (n set)) #"(pNat n /\ paLT n u8000000) /\ paLT (pMul u2 n) u80000000 -> lz_small Y (lp_nat n) (pMul u2 n)"
			(named (with-sets `((q1 (La1i ,V)))
				(λ (d lf rl eq) `(Lsyl (!! lzTagNatOf q1 q2) (iand ,(rl '(and (pNat q1) (paLT q1 u8000000)) (fst (up d))) (iand (iand ,(eq '(pr u8 q1)) ,(eq '(pMul u2 q1))) ,(snd (up d)))))))))

		# -- How many octets the word counts

		(define count #"(pAdd (pMul N u10) (Tb1 u2))")
		(theorem F lzTagLen ((N W class))
			(str #"(pNat N /\ paLT N u8000000) /\ W = lz_isBytes N -> ((pNat " count " /\\ paLT " count " word_mod64) /\\ pAdd " count " u80000000 = W) /\\ "
				#"(paLT N word_mod64 /\ (pNat (pMul u2 N) /\ (paLT (pMul u2 N) word_mod64 /\ paLT (pMul u2 N) u80000000)))")
			(proof (by lia :cert (((#false ((1 16))) ((0 -1))) (((1 1)) (#false (((1 2)) ((1 2)))))))))
		(theorem F lzTagWrap ((Z W class))
			(str "((pNat W /\\ paLT W u80000000) /\\ Z = pAdd W " (lit (- (expt 2 64) two31)) ") -> (pNat Z /\\ paLT Z word_mod64) /\\ pAdd (pMul u1 word_mod64) W = pAdd Z u80000000")
			(proof (by lia :cert ((#false ((0 1) (1 1))) ((0 -1))))))
		(theorem F lzTagLeft ((Z W class)) #"((pNat W /\ paLT W word_mod64) /\ pNat Z) /\ pAdd u80000000 Z = W -> paLT Z word_mod64 /\ pAdd Z u80000000 = W" (proof (by lia :cert (((0 1) (1 1)) ((0 1))))))
		(theorem F lzTagLess ((W class) (bound z set)) #"pNat W /\ paLT W word_mod64 -> E. z ((pNat z /\ paLT z word_mod64) /\ paRem (pAdd z u80000000) (pow2 u40) W)"
			(split '(La1i em)
				(map-ex '(z) `(Lsyl abpD_natSet (sylc pAddNat ,(fst 'anl) (La1i ,(bkM-nat (- (expt 2 64) two31)))))
					(note `(Lsyl lzTagWrap (iand (iand ,(fst (fst 'anl)) ,(snd 'anl)) anr))
						`(iand ,(fst 'anr) (mpbird (La1i (ax_mp abp_pow64 sklRemBitC))
							(lzRemOfQuo (La1i ,(bkM-nat 1)) ,(snd 'anr) ,(snd (up 3)))))))
				(map-ex '(z) `(Lsyl (!! skmGap z) (iand (iand (La1i ,(bkM-nat two31)) ,(fst 'anl)) anr))
					(note `(Lsyl lzTagLeft (iand (iand ,(fst 'anl) (Lsyl indNatCv ,(fst 'anr))) ,(snd 'anr)))
						`(iand (iand (Lsyl indNatCv ,(fst 'anlr)) ,(fst 'anr)) (mpbird (Lsyl skxRemC ,(snd 'anr)) (Lsyl skxRemSelf ,(fst (up 2)))))))))

		# -- The words of a pair and of a typed value, and what says that a word is that of a symbol

		(theorem F lzPairNum () #"Tb1 u40000000 = pAdd u80000000 (pAdd (pMul u10 mz) u1)" (proof (by lia)))
		(theorem F lzTypedNum () #"Tb1 (Tb1 (Tb1 u10000000)) = pAdd u80000000 (pAdd (pMul u10 mz) (Tb1 (Tb1 u1)))" (proof (by lia)))
		(define low-in #"(pNat r /\ (paLT w u80000000 /\ paRem w u8 r))")
		(define known-v #"(lz_storeOnce H /\ (lz_rep Y C H x v /\ lz_word H x w))")
		(theorem F lzSymLow ((Y C H class) (x v w r set)) (str known-v " /\\ " low-in " -> (r = u1 <-> lzASym v)") (named '(!! lz_wordSymbol q1)))
		(theorem F lzSymHigh ((Y C H class) (x v w set)) (str known-v " /\\ ~ paLT w u80000000 -> ~ lzASym v") (named '(!! lz_highSymbol q1)))

		# -- The runs of the ops

		(define any-of-set (cons ANY `(La1i ,V)))
		(define (deeper p) `(Lsyl ,p anl))
		(define (lift n p) (if (= n 0) p `(Lsyl ,p ,(up n))))
		# P or not, by IFF from the end of the context, which is a fact or its negation
		(define (by-iff yes? iff) (if yes? `(mpbid ,iff anr) `(mtd anr (exp (mpbird ,(deeper iff) anr)))))
		# the 5 names of an environment E
		(define (names-in e) `(iand (iand (iand ,(look e 1) ,(look e 2)) ,(look e 3)) (iand ,(look e 4) ,(look e 5))))
		(define (is-nat p) `(Lsyl indNatCv ,p))
		# E. T that is the remainder of X, a natural by NAT, by M
		(define (rem-of t nat m) `(Lsyl (ax_mp ,(bkM-lt 0 m) (ax_mp ,(bkM-nat m) (!! word_remTotal ,t))) ,nat))
		# X without its last N bits, by the parts of its division
		(define (div-by n eq lt nat) `(mpbird (La1i (ax_mp ,(pow n) lzTagDivC)) (Lmpd ,eq (Lmpd ,lt (Lsyl sklDiv ,nat)))))
		# the let K of the shift RULE by N of the word at A, to a word that is a natural by TO and below 2^64 by LT
		(define (shift rule n k d env a nat to lt fact go)
			(run-let k BV64 `(Lsyl (,rule ,(num n) ,(num 64)) (iand ,(stores d) (iand (iand ,(look (env d) a) ,(nat d)) (iand (Lsyl skxBits (iand ,(to d) ,(lt d))) ,(fact d)))))
				(go (cadddr k) (λ (d) (put-word (cadr k) (to d) (env d))))))
		# the 5 lets K of the number of the word at A, a natural by WORD and below 2^64 by BELOW, with the names t, h and l for its parts.
		# GO gets the rest, the name of the number, the environment, the depth, that it is a natural, and what lz_tagBytes takes of the parts
		(define (tag-lets k d0 env a word below go)
			(let*
				((dt (+ d0 1)) (dh (+ d0 2)) (dl (+ d0 3)) (df (+ d0 4)) (f (λ path (λ (e) (apply pth (cons (at e df) path)))))
					(nt (λ (e) (is-nat (fst (at e dt))))) (t-lt (λ (e) `(Lsyl lzRemLt ,(snd (at e dt))))) (nh (λ (e) (is-nat (fst (at e dh))))) (eq (λ (e) (snd (at e dh))))
					(nl (λ (e) (is-nat (fst (at e dl))))) (l-rem (λ (e) (snd (at e dl)))) (l-lt (λ (e) `(Lsyl lzRemLt ,(l-rem e))))
					(halves (λ (e) `(iand (iand (iand ,(nh e) ,(nt e)) (iand ,(nl e) ,(l-lt e))) (iand (iand ,(t-lt e) ,(word e)) ,(eq e)))))
					(n16 (f 'anl 'anr 'anl)) (lt16 (f 'anl 'anr 'anr)) (ng (f 'anr 'anl)) (g-lt (f 'anr 'anr)) (self (λ (nat lt) `(Lsyl skxRemSelf (iand ,nat ,lt)))))
				(uses '(t) (rem-of 't (word d0) two31)
					(uses '(h) (snd `(Lsyl (!! lzRemE h) ,(snd 'anr)))
						(uses '(l) (rem-of 'l (word dh) 16)
							(note `(Lsyl lzTagFits (iand ,(halves dl) ,(below dl)))
								(shift 'skv_opLshr 31 k df env a word nh (f 'anl 'anl) (λ (e) (div-by 31 (eq e) (t-lt e) (nt e)))
									(λ (k env)
										(shift 'skv_opShl 4 k df env (- (cadr k) 1) nh n16 lt16 (λ (e) `(mpbird (La1i (ax_mp (Tmuleq2 lzPow4) skxRemC)) ,(self (n16 e) (lt16 e))))
											(λ (k env)
												(trunc-let k 4 df a word nl l-rem env
													(λ (k env d)
														(run-let k BV64
															`(Lsyl (skv_opZext ,(num 64) ,(num 4)) (iand ,(stores d) (iand (iand ,(look (env d) (- (cadr k) 1)) (iand ,(nl d) (La1i (ax_mp lzWidth4 anr))))
																(Lsyl skxBits (iand ,(nl d) (Lsyl lzTagSmall (iand ,(nl d) ,(l-lt d))))))))
															(let ((env (λ (e) (put-word (cadr k) (nl e) (env e)))) (at-l (cadr k)) (k (cadddr k)))
																(run-let k BV64 (word-op 'skv_opAdd (stores d) (look (env d) (- at-l 2)) (look (env d) at-l) (n16 d) (nl d) (ng d) (g-lt d) (self (ng d) (g-lt d)))
																	(go (cadddr k) (cadr k) (λ (e) (put-word (cadr k) (ng e) (env e))) d ng (λ (e) `(iand ,(halves e) ,(l-rem e)))))))))))))))))))
))
