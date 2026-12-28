# The last 30 bits of a small integer: how the runtime gets them, and what the ops of each bit make of them
(define-library (frontend lisp lower proof low)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend lisp lower proof rows) lit)
		(only (frontend lisp lower proof answers) pow)
		(prefix (only (frontend lisp source bits) F) frontend/lisp/source/bits:)
		(prefix (only (frontend lisp lower proof codes) F) frontend/lisp/lower/proof/codes:)
		(prefix (only (frontend lisp lower proof sums) F) frontend/lisp/lower/proof/sums:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/low"))
		(import-unit F frontend/lisp/source/bits:F)
		(import-unit F frontend/lisp/lower/proof/codes:F)
		(import-unit F frontend/lisp/lower/proof/sums:F)
		(define V 'xSetS)
		(define (natv p) `(Lsyl indNatCv ,p))
		(define (nat n) `(La1i ,(bkM-nat n)))
		(define pow2n '(La1i word_powNat))
		(define (mul a b) `(sylc pMulNat ,a ,b))
		(define (add a b) `(sylc pAddNat ,a ,b))
		(define (mps f . args) (fold (λ (acc a) `(Lmpd ,a ,acc)) `(La1i ,f) args))
		(define (tr a b) `(mEqTrd ,a ,b))
		(define (sym p) `(opsSym ,p))
		(define d29 (lit 29))
		(define d30 (lit 30))
		(theorem F lboPow29 () (str "pow2 " d29 " = u20000000") (pow 29))
		(theorem F lboPow30 () (str "pow2 " d30 " = u40000000") (pow 30))

		# -- A quotient and a rest, and the bit between them

		(theorem F lboRemE ((X M R class) (bound q set)) #"paRem X M R -> paLT R M /\ E. q (finiteNat q /\ pAdd (pMul q M) R = X)" 'Lid)
		(theorem F lboCut ((X I class) (bound s q set)) #"pNat X /\ pNat I -> E. s E. q ((finiteNat s /\ finiteNat q) /\ (paLT s (pow2 I) /\ X = pAdd (pMul q (pow2 I)) s))"
			(map-ex '(s) '(!! lbiDiv s) (map-ex '(q) `(Lsyl anr (Lsyl (!! lboRemE q) ,(snd 'anr)))
				`(iand (iand ,(fst 'anlr) ,(fst 'anr)) (iand (Lsyl anl (Lsyl (!! lboRemE q) ,(snd 'anlr))) ,(sym (snd 'anr)))))))
		(define cut-s (natv (pth 'anr 'anl 'anl)))
		(define cut-q (natv (pth 'anr 'anl 'anr)))
		(define cut-less (pth 'anr 'anr 'anl))
		(define cut-is (pth 'anr 'anr 'anr))
		(define (down k p) (if (= k 0) p `(Lsyl ,p ,(up k))))
		(theorem F lboBitCut ((X I Q S class)) #"(pNat Q /\ pNat S) /\ (paLT S (pow2 I) /\ X = pAdd (pMul Q (pow2 I)) S) -> (yb_bit X I <-> paRem Q u2 u1)"
			`(Lsyl abw_bitAt (iand anl (iand ,(fst 'anr) ,(sym (snd 'anr))))))
		(theorem F lboEvenSum ((K A Q class)) #"(pNat K /\ pNat A) /\ Q = pMul u2 A -> pAdd (pMul K u2) Q = pMul u2 (pAdd K A)" (proof (by lia :cert ((0 1)))))
		(theorem F lboOddSum ((K A Q class)) #"(pNat K /\ pNat A) /\ Q = ms (pMul u2 A) -> pAdd (pMul K u2) Q = ms (pMul u2 (pAdd K A))" (proof (by lia :cert ((0 1)))))
		(define (even n is) `(Lsyl abw_evenNot (iand ,n ,is)))
		(define (odd n is) `(mpbird (Lsyl abw_remBy ,is) (Lsyl abw_oddRem ,n)))
		(theorem F lboOddMore ((K Q class)) #"pNat K /\ pNat Q -> (paRem (pAdd (pMul K u2) Q) u2 u1 <-> paRem Q u2 u1)"
			(let ((k (fst (up 2))) (a (fst 'anlr)))
				(uses '(a) '(Lsyl (!! abw_half a) anr) (split (snd 'anr)
					`(binthd ,(even (add k a) `(Lsyl lboEvenSum (iand (iand ,k ,a) anr))) ,(even a 'anr))
					`(bithd ,(odd (add k a) `(Lsyl lboOddSum (iand (iand ,k ,a) anr))) ,(odd a 'anr))))))

		# -- The bits of 2^N + T, for T below 2^N

		(theorem F lboPowSplit ((I D N class)) #"(pNat I /\ pNat D) /\ pAdd (ms I) D = N -> pow2 N = pMul (pMul (pow2 D) u2) (pow2 I)"
			(let ((i (fst 'anl)) (d (snd 'anl)) (two (nat 2)))
				(tr `(Lsyl word_powIdx ,(sym 'anr)) (tr (mps 'word_powAdd two `(Lsyl pSuccNat ,i) d)
					(tr `(Lsyl Tmuleq1 ,(tr (mps 'word_powSucc two i) `(Dmulcom ,pow2n ,two)))
						(tr `(Dmulcom ,(mul two pow2n) ,pow2n) (sym `(Dmulass ,pow2n ,two ,pow2n))))))))
		(theorem F lboSum ((P K E Q S T class)) #"((pNat K /\ pNat E) /\ (pNat Q /\ pNat S)) /\ (P = pMul K E /\ T = pAdd (pMul Q E) S) -> pAdd P T = pAdd (pMul (pAdd K Q) E) S"
			(let ((k (pth 'anl 'anl 'anl)) (e (pth 'anl 'anl 'anr)) (q (pth 'anl 'anr 'anl)) (s (pth 'anl 'anr 'anr)))
				(tr `(Lsyl Taddeq1 ,(fst 'anr)) (tr `(Lsyl Taddeq2 ,(snd 'anr)) (tr (sym `(Daddass ,(mul k e) ,(mul q e) ,s)) `(Lsyl Taddeq1 ,(sym `(Daddmul ,k ,q ,e))))))))
		(theorem F lboTopLow ((T N I class)) #"((pNat T /\ pNat N) /\ pNat I) /\ paLT I N -> (yb_bit (pAdd (pow2 N) T) I <-> yb_bit T I)"
			(uses '(d) '(Lsyl (!! lzLtE d) anr) (uses '(s q) `(Lsyl (!! lboCut s q) (iand ,(pth (up 1) 'anl 'anl 'anl) ,(pth (up 1) 'anl 'anr)))
				(let ((high (mul pow2n (nat 2))) (split `(Lsyl lboPowSplit (iand (iand ,(pth (up 2) 'anl 'anr) ,(natv (fst 'anlr))) ,(snd 'anlr)))))
					`(bitrd (Lsyl lboBitCut (iand (iand ,(add high cut-q) ,cut-s) (iand ,cut-less
							(Lsyl lboSum (iand (iand (iand ,high ,pow2n) (iand ,cut-q ,cut-s)) (iand ,split ,cut-is))))))
						(bitrd (Lsyl lboOddMore (iand ,pow2n ,cut-q)) (bicomd (Lsyl lboBitCut (iand (iand ,cut-q ,cut-s) (iand ,cut-less ,cut-is))))))))))
		(theorem F lboOnce ((P class)) #"pNat P -> pMul u1 P = P" (proof (by lia)))
		(theorem F lboTopOne ((T N class)) #"pNat T /\ paLT T (pow2 N) -> yb_bit (pAdd (pow2 N) T) N"
			`(mpbird (Lsyl lboBitCut (iand (iand ,(nat 1) anl) (iand anr (Lsyl Taddeq1 ,(sym `(Lsyl lboOnce ,pow2n))))))
				(La1i (ax_mp ,(bkM-lt 1 2) (ax_mp ,(bkM-nat 1) (ax_mp ,(bkM-nat 2) word_remSmall))))))
		(theorem F lboHigh ((X N I class)) #"((pNat X /\ pNat N) /\ pNat I) /\ (paLT X (pow2 N) /\ ~ paLT I N) -> ~ yb_bit X I"
			(split (mps 'word_compare (pth 'anl 'anr) (pth 'anl 'anl 'anr))
				(uses '(k) '(Lsyl (!! lzLeE k) anr)
					(let ((x (pth (up 2) 'anl 'anl 'anl)) (n (pth (up 2) 'anl 'anl 'anr)) (k (natv (fst 'anr))) (zero '(La1i pZeroNat)))
						`(Lsyl lbiHigh (iand (iand ,x ,(pth (up 2) 'anl 'anr))
							(mpbird (Lsyl ordLtCongR ,(tr `(Lsyl word_powIdx ,(sym (snd 'anr))) (tr (mps 'word_powAdd (nat 2) n k) `(Dmulcom ,pow2n ,pow2n))))
								(mpbid (Lsyl word_ltCongL ,(tr `(Lsyl Taddeq1 (Dmul01 ,pow2n)) `(Dadd01 ,x)))
									(Lsyl lbiRoom (iand (iand (iand ,zero ,pow2n) (iand ,pow2n ,x)) (iand (Lsyl abw_powPos ,k) ,(pth (up 2) 'anr 'anl))))))))))
				`(sylc absurd ,(pth (up 1) 'anr 'anr) anr)))

		# -- Truth: a formula and its proof from what is known of its parts, rows ((PART . TRUE?) PROOF) in 1 context

		(define (truth f known)
			(let loop ((f f))
				(let ((row (assq f known)))
					(if row (cdr row)
						(let ((h (car f)) (l (loop (cadr f))) (r (if (eq? (car f) 'not) #f (loop (caddr f)))))
							(cond
								((eq? h 'not) (cons (not (car l)) (if (car l) `(Lsyl notnot1 ,(cdr l)) (cdr l))))
								((eq? h 'and)
									(cond
										((and (car l) (car r)) (cons #true `(iand ,(cdr l) ,(cdr r))))
										((car l) (cons #false `(mtd ,(cdr r) (exp ,(snd 'anr)))))
										(else (cons #false `(mtd ,(cdr l) (exp ,(fst 'anr)))))))
								((eq? h 'or)
									(cond
										((car l) (cons #true `(orld ,(cdr l))))
										((car r) (cons #true `(orrd ,(cdr r))))
										(else (cons #false `(mtd ,(cdr r) (exp ,(split 'anr `(sylc absurd ,(down 2 (cdr l)) anr) 'anr)))))))
								((and (car l) (car r)) (cons #true `(bithd ,(cdr l) ,(cdr r))))
								((car l) (cons #false `(mtd ,(cdr r) (exp (mpbid anr ,(down 1 (cdr l)))))))
								((car r) (cons #false `(mtd ,(cdr l) (exp (mpbird anr ,(down 1 (cdr r)))))))
								(else (cons #true `(binthd ,(cdr l) ,(cdr r))))))))))
		(define (proved f known) (let ((r (truth f known))) (if (car r) (cdr r) (error "low: not true: " f))))

		(define xor-at #"(yb_bit (pAdd (pow2 N) T) I <-> ~ (yb_bit T I <-> yb_bit (pow2 N) I)) /\ (yb_bit T I <-> ~ (yb_bit (pAdd (pow2 N) T) I <-> yb_bit (pow2 N) I))")
		(define xor-form '(and (iff z (not (iff t p))) (iff t (not (iff z p)))))
		(theorem F lboTwoRoom ((P T R class)) #"((pNat P /\ pNat T) /\ paLT T P) /\ R = pMul P u2 -> paLT (pAdd P T) R" (proof (by lia :cert ((1 1) (0 -1)))))
		(theorem F lboTopAt ((T N I class)) (str #"((pNat T /\ pNat N) /\ paLT T (pow2 N)) /\ pNat I -> " xor-at)
			(lets
				((t (λ (d) (pth (up d) 'anl 'anl 'anl))) (n (λ (d) (pth (up d) 'anl 'anl 'anr))) (less (λ (d) (pth (up d) 'anl 'anr))) (i (λ (d) (pth (up d) 'anr)))
					(zero '(La1i pZeroNat)) (one (nat 1))
					# the power is itself and 0 more
					(power (λ (p) `(mpbid (Lsyl lbiBitC (iand (Dadd02 ,pow2n) ,refl)) ,p))) (no-power (λ (p) `(mpbid (noteqd (Lsyl lbiBitC (iand (Dadd02 ,pow2n) ,refl))) ,p)))
					(low-bit (λ (x d) `(Lsyl lboTopLow (iand (iand (iand ,x ,(n d)) ,(i d)) ,(down (- d 1) 'anr)))))
					(at-n (λ (p) `(mpbird (Lsyl lbiBitC (iand ,refl anr)) ,p)))
					(high (λ (x below) `(Lsyl lboHigh (iand (iand (iand ,x ,(n 2)) ,(i 2)) (iand ,below ,(at 2 1))))))
					(more (tr (mps 'word_powAdd (nat 2) (n 2) one) `(La1i (Tmuleq2 abp_pow1)))))
				`(casesda
					(casesda
						,(proved xor-form `((t #true . anr) (z #true . (mpbird ,(low-bit (t 2) 2) anr)) (p #false . ,(no-power `(mpbird (noteqd ,(low-bit zero 2)) (Lsyl lbiNoBit ,(i 2)))))))
						,(proved xor-form `((t #false . anr) (z #false . (mpbird (noteqd ,(low-bit (t 2) 2)) anr)) (p #false . ,(no-power `(mpbird (noteqd ,(low-bit zero 2)) (Lsyl lbiNoBit ,(i 2))))))))
					(casesda
						(Lmpd (Lsyl lzTagNext (iand (iand ,(n 2) ,(i 2)) (iand ,(at 2 1) anr))) (exp
							,(proved xor-form `((z #true . ,(at-n `(Lsyl lboTopOne (iand ,(t 3) ,(less 3))))) (p #true . ,(at-n (power `(Lsyl lboTopOne (iand ,zero (Lsyl abw_powPos ,(n 3)))))))
								(t #false . (mpbird (noteqd (Lsyl lbiBitC (iand ,refl anr))) (Lsyl lbiHigh (iand (iand ,(t 3) ,(n 3)) ,(less 3)))))))))
						,(let*
							((wide (λ (x) `(Lsyl lboHigh (iand (iand (iand ,x ,(add (n 2) one)) ,(i 2)) (iand (Lsyl lboTwoRoom (iand (iand (iand ,pow2n ,(t 2)) ,(less 2)) ,more)) anr))))))
							(proved xor-form `((z #false . ,(wide (add pow2n (t 2)))) (t #false . ,(high (t 2) (less 2)))
								(p #false . ,(no-power `(Lsyl lboHigh (iand (iand (iand ,(add pow2n zero) ,(add (n 2) one)) ,(i 2))
									(iand (Lsyl lboTwoRoom (iand (iand (iand ,pow2n ,zero) (Lsyl abw_powPos ,(n 2))) ,more)) anr))))))))))))
		(theorem F lboXorTop ((T N class)) #"(pNat T /\ pNat N) /\ paLT T (pow2 N) -> abp_isXor u40 T (pow2 N) (pAdd (pow2 N) T) /\ abp_isXor u40 (pAdd (pow2 N) T) (pow2 N) T"
			(let ((at-i (λ (side) `(!! ialda i (Lsyl ,side (Lsyl lboTopAt (iand anl ,(natv (fst 'anr)))))))))
				`(iand ,(at-i 'anl) ,(at-i 'anr))))

		# -- The bits of A and P where A + 1 + P = 2^N

		(theorem F lboNoRest ((A B X class)) #"((pNat A /\ pNat B) /\ pNat X) /\ A = B -> ~ pAdd A (ms X) = pAdd B mz" (proof (by lia :cert (gt ((0 -1))))))
		(theorem F lboFew ((A S B T M class)) #"((pNat A /\ pNat S) /\ (pNat B /\ (pNat T /\ pNat M))) /\ pAdd (ms (pAdd A S)) (pAdd B T) = M -> pAdd (pAdd A B) (ms (pAdd S T)) = pAdd M mz"
			(proof (by lia :cert ((0 1)))))
		(theorem F lboMany ((A S B T M E U class)) #"(((pNat A /\ pNat S) /\ (pNat B /\ (pNat T /\ pNat M))) /\ (pNat E /\ pNat U)) /\ (pAdd (ms (pAdd A S)) (pAdd B T) = M /\ pAdd E U = ms (pAdd S T)) -> pAdd (pAdd (pAdd A B) E) U = pAdd M mz"
			(proof (by lia :cert ((0 1) (1 1)))))
		(theorem F lboFewLeft ((S T E U class)) #"((pNat S /\ pNat T) /\ (pNat E /\ pNat U)) /\ ((paLT S E /\ paLT T E) /\ pAdd E U = ms (pAdd S T)) -> paLT U E" (proof (by lia :cert ((0 1) (1 1) (2 1)))))
		(theorem F lboPos ((E S class)) #"pNat E /\ (pNat S /\ paLT S E) -> paLT mz E" (proof (by lia :cert ((0 1)))))
		(theorem F lboFlipSum ((Q S R T E M class))
			#"(((pNat Q /\ pNat S) /\ (pNat R /\ pNat T)) /\ (pNat E /\ pNat M)) /\ ((paLT S E /\ paLT T E) /\ pAdd (ms (pAdd (pMul Q E) S)) (pAdd (pMul R E) T) = pMul M E) -> ms (pAdd Q R) = M"
			(lets
				((part (λ path (λ (d) (apply pth (cons (up d) path))))) (q (part 'anl 'anl 'anl 'anl)) (s (part 'anl 'anl 'anl 'anr)) (r (part 'anl 'anl 'anr 'anl)) (t (part 'anl 'anl 'anr 'anr))
					(e (part 'anl 'anr 'anl)) (m (part 'anl 'anr 'anr)) (less (part 'anr 'anl)) (is (part 'anr 'anr)) (zero '(La1i pZeroNat))
					(nats (λ (d) `(iand (iand ,(mul (q d) (e d)) ,(s d)) (iand ,(mul (r d) (e d)) (iand ,(t d) ,(mul (m d) (e d)))))))
					(pos (λ (d) `(Lsyl lboPos (iand ,(e d) (iand ,(s d) ,(fst (less d)))))))
					(once (λ (d a rest below sum) `(Lsyl lbiQuoOnce (iand (iand (iand (iand ,a ,(m d)) ,(e d)) (iand (iand ,rest ,below) (iand ,zero ,(pos d)))) ,sum)))) (rest (λ (d) `(Lsyl pSuccNat ,(add (s d) (t d))))))
				(split (mps 'word_compare (rest 0) (e 0))
					(uses '(u) '(Lsyl (!! lzLeE u) anr)
						(let ((u (natv (fst 'anr))) (sum (add (q 2) (r 2))))
							(once 2 `(Lsyl pSuccNat ,sum) u `(Lsyl lboFewLeft (iand (iand (iand ,(s 2) ,(t 2)) (iand ,(e 2) ,u)) (iand ,(less 2) ,(snd 'anr))))
								(tr `(Lsyl Taddeq1 ,(tr `(DmulS1 ,sum ,(e 2)) `(Lsyl Taddeq1 (Daddmul ,(q 2) ,(r 2) ,(e 2)))))
									`(Lsyl lboMany (iand (iand ,(nats 2) (iand ,(e 2) ,u)) (iand ,(is 2) ,(snd 'anr))))))))
					(let ((sum (tr `(Lsyl Taddeq1 (Daddmul ,(q 1) ,(r 1) ,(e 1))) `(Lsyl lboFew (iand ,(nats 1) ,(is 1))))))
						`(sylc absurd (Lsyl lboNoRest (iand (iand (iand ,(mul (add (q 1) (r 1)) (e 1)) ,(mul (m 1) (e 1))) ,(add (s 1) (t 1)))
							(Lsyl Tmuleq1 ,(once 1 (add (q 1) (r 1)) (rest 1) 'anr sum)))) ,sum)))))
		(theorem F lboEvenTurn ((D X class)) #"pNat D /\ X = pMul D u2 -> X = pMul u2 D" (proof (by lia :cert ((0 1)))))
		(theorem F lboClash ((K D X class) (Q wff)) #"(pNat K /\ pNat D) /\ (X = ms (pMul u2 K) /\ X = pMul D u2) -> Q"
			`(sylc absurd ,(even (snd 'anl) `(Lsyl lboEvenTurn (iand ,(snd 'anl) ,(snd 'anr)))) ,(odd (fst 'anl) (fst 'anr))))
		(theorem F lboEvens ((A B Q R class)) #"(pNat A /\ pNat B) /\ (Q = pMul u2 A /\ R = pMul u2 B) -> ms (pAdd Q R) = ms (pMul u2 (pAdd A B))" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F lboOdds ((A B Q R class)) #"(pNat A /\ pNat B) /\ (Q = ms (pMul u2 A) /\ R = ms (pMul u2 B)) -> ms (pAdd Q R) = ms (pMul u2 (ms (pAdd A B)))" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F lboParity ((Q R D class)) #"((pNat Q /\ pNat R) /\ pNat D) /\ ms (pAdd Q R) = pMul D u2 -> (paRem Q u2 u1 <-> ~ paRem R u2 u1)"
			(uses '(a) `(Lsyl (!! abw_half a) ,(pth 'anl 'anl 'anl)) (uses '(b) `(Lsyl (!! abw_half b) ,(pth (up 1) 'anl 'anl 'anr))
				(let*
					((a (fst (at 4 1))) (b (fst (at 4 2))) (qs (at 4 3)) (rs 'anr)
						(clash (λ (k by) `(Lsyl lboClash (iand (iand ,k ,(pth (up 4) 'anl 'anr)) (iand (Lsyl ,by (iand (iand ,a ,b) (iand ,qs ,rs))) ,(snd (up 4))))))))
					(split (snd 'anlr)
						(split (snd 'anlr) (clash (add a b) 'lboEvens) `(binthd ,(even a qs) (Lsyl notnot1 ,(odd b rs))))
						(split (snd 'anlr) `(bithd ,(odd a qs) ,(even b rs)) (clash `(Lsyl pSuccNat ,(add a b)) 'lboOdds)))))))
		(theorem F lboFlip ((A P I N class)) #"((pNat A /\ pNat P) /\ pNat I) /\ (paLT I N /\ pAdd (ms A) P = pow2 N) -> (yb_bit A I <-> ~ yb_bit P I)"
			(let ((g (λ path (λ (d) (apply pth (cons (up d) path))))))
				(uses '(d) `(Lsyl (!! lzLtE d) ,(fst 'anr)) (uses '(s q) `(Lsyl (!! lboCut s q) (iand ,((g 'anl 'anl 'anl) 1) ,((g 'anl 'anr) 1)))
					(uses '(t r) `(Lsyl (!! lboCut t r) (iand ,((g 'anl 'anl 'anr) 2) ,((g 'anl 'anr) 2)))
						(let*
							((c (λ (p) (down 1 p))) (d (natv (fst (at 3 1)))) (split `(Lsyl lboPowSplit (iand (iand ,((g 'anl 'anr) 3) ,d) ,(snd (at 3 1)))))
								(sum (tr (sym (tr `(Lsyl Taddeq1 (Lsyl Tsuceq ,(c cut-is))) `(Lsyl Taddeq2 ,cut-is))) (tr ((g 'anr 'anr) 3) split)))
								(odds `(Lsyl lboParity (iand (iand (iand ,(c cut-q) ,cut-q) ,pow2n)
									(Lsyl lboFlipSum (iand (iand (iand (iand ,(c cut-q) ,(c cut-s)) (iand ,cut-q ,cut-s)) (iand ,pow2n ,(mul pow2n (nat 2)))) (iand (iand ,(c cut-less) ,cut-less) ,sum)))))))
							`(bitrd (Lsyl lboBitCut (iand (iand ,(c cut-q) ,(c cut-s)) (iand ,(c cut-less) ,(c cut-is))))
								(bitrd ,odds (bicomd (noteqd (Lsyl lboBitCut (iand (iand ,cut-q ,cut-s) (iand ,cut-less ,cut-is)))))))))))))

		# -- The last 30 bits P of the integer A

		(define minus #"((A = lp_neg n /\ paLT n u20000000) /\ pAdd (ms n) P = u40000000)")
		(define low-text (str #"pNat P /\ (A = lp_nat P /\ paLT P u20000000 \/ E. n (finiteNat n /\ " minus "))"))
		(def F lz_low ((A P class) (dummy n set)) wff low-text)
		(theorem F lboLowE ((A P class) (bound n set)) (str "lz_low A P -> " low-text) 'Lid)
		(theorem F lboLowI ((A P class) (bound n set)) (str low-text " -> lz_low A P") 'Lid)
		(theorem F lboLowC ((A B P Q class)) #"A = B /\ P = Q -> (lz_low A P <-> lz_low B Q)" (proof (by congr)))
		# by its 2 cases, from P : G -> lz_low A P: PLUS behind G and its fact, MINUS behind G and the 1 of n
		(define (by-sign p plus minus) (split-ex `(Lsyl anr (Lsyl (!! lboLowE n) ,p)) plus '(n) minus))
		(theorem F lboLowNat ((A P class)) #"lz_low A P -> pNat P" (named '(Lsyl anl (!! lboLowE q1))))
		(define (low-nat p) `(Lsyl lboLowNat ,p))
		(theorem F lboNegWide ((N P class)) #"(pNat N /\ pNat P) /\ pAdd (ms N) P = u40000000 -> paLT P u40000000" (proof (by lia :cert ((0 1)))))
		(theorem F lboLowLess ((A P class)) #"lz_low A P -> paLT P u40000000"
			(by-sign 'Lid `(Lsyl lzWider (iand ,(low-nat 'anl) ,(snd 'anr))) `(Lsyl lboNegWide (iand (iand ,(natv (fst 'anr)) ,(low-nat 'anl)) ,(snd (snd 'anr))))))
		(define low-p (low-nat (pth (up 1) 'anl 'anl)))
		(define low-i (pth (up 1) 'anl 'anr))
		(define low-n (natv (fst 'anr)))
		(define low-is (fst (fst (snd 'anr))))
		(define (as-minus i) `(bitrd (Lsyl lbiIntC (iand ,low-is ,refl)) (Lsyl lbiNeg ,low-n)))
		(define (flipped i less)
			`(bicomd (Lsyl con2b (Lsyl lboFlip (iand (iand (iand ,low-n ,low-p) ,i) (iand ,less ,(tr (snd (snd 'anr)) '(La1i (Teqcom lboPow30)))))))))
		(define (below29 p) `(mpbird (La1i (ax_mp lboPow29 ordLtCongR)) ,p))
		(theorem F lboLowBit ((A P I class)) (str #"(lz_low A P /\ pNat I) /\ paLT I " d30 " -> (lp_bit A I <-> yb_bit P I)")
			(by-sign (fst 'anl)
				`(bitrd (Lsyl lbiIntC (iand ,(fst 'anr) ,refl)) (Lsyl lbiNat ,low-p))
				`(bitrd ,(as-minus low-i) ,(flipped low-i (snd (up 1))))))
		(theorem F lboLowHigh ((A P I class)) (str #"(lz_low A P /\ pNat I) /\ ~ paLT I " d29 " -> (lp_bit A I <-> yb_bit P " d29 ")")
			(let ((no (λ (x i below not) `(Lsyl lboHigh (iand (iand (iand ,x ,(nat 29)) ,i) (iand ,(below29 below) ,not))))) (last `(La1i (ordIrrefl ,(bkM-nat 29)))) (n< (snd (fst (snd 'anr)))))
				(by-sign (fst 'anl)
					`(binthd (mpbird (noteqd (bitrd (Lsyl lbiIntC (iand ,(fst 'anr) ,refl)) (Lsyl lbiNat ,low-p))) ,(no low-p low-i (snd 'anr) (snd (up 1)))) ,(no low-p (nat 29) (snd 'anr) last))
					`(bithd (mpbird ,(as-minus low-i) ,(no low-n low-i n< (snd (up 1)))) (mpbid ,(flipped (nat 29) `(La1i ,(bkM-lt 29 30))) ,(no low-n (nat 29) n< last))))))
		(theorem F lboLowInt ((A P class)) #"lz_low A P -> lp_isInt A"
			(by-sign 'Lid `(Lsyl lbiIntI (iand ,(low-nat 'anl) (orld ,(fst 'anr)))) `(Lsyl lbiIntI (iand ,low-n (orrd ,low-is)))))

		# -- An integer whose bits from 29 on are the same is a small one

		(def F local lboEnds ((X N class) (dummy i set)) wff #"A. i (finiteNat i -> ~ yb_bit X (pAdd i N))")
		(theorem F lboSize ((X N class)) #"(pNat X /\ pNat N) /\ lboEnds X N -> paLT X (pow2 N)"
			(uses '(s q) '(Lsyl (!! lboCut s q) anl) `(!! opsUseNat z (La1i pZeroNat)
				,(let*
					((c (λ (p) (down 1 p))) (i (natv 'anr)) (d (λ (p) (down 2 p)))
						(bit `(Lsyl lbiShift (iand (iand (iand ,(d cut-q) ,(pth (up 3) 'anl 'anr)) (iand ,i ,(d cut-s))) (iand ,(d cut-less) ,(d cut-is)))))
						(none `(Lsyl lbiNatSame (iand (iand ,(c (pth 'anr 'anl 'anr)) ,(fst 'anr)) (!! iald i (exp (binthd
							(mpbird (noteqd (Lsyl lbiNat ,(d cut-q))) (mpbid (noteqd ,bit) (Lmpd anr (Lsyl (!! eal i) ,(snd (up 3))))))
							(mpbird (noteqd (bitrd (Lsyl lbiNat ,(natv (fst 'anlr))) (Lsyl lbiBitC (iand ,(snd 'anlr) ,refl)))) (Lsyl lbiNoBit ,i)))))))))
					`(mpbird (Lsyl word_ltCongL ,(tr (c cut-is) (tr `(Lsyl Taddeq1 ,(tr `(Lsyl Tmuleq1 ,(tr none (snd 'anr))) `(Dmul01 ,pow2n))) `(Dadd01 ,(c cut-s))))) ,(c cut-less))))))
		(def F local lboStays ((V class) (B wff) (dummy i set)) wff (str "A. i (finiteNat i -> (lp_bit V (pAdd i " d29 ") <-> B))"))
		(theorem F lboLowOf ((V class) (B wff) (bound r set)) #"lp_isInt V /\ lboStays V B -> E. r (finiteNat r /\ lz_low V r)"
			(uses '(n) '(Lsyl lbiIntE anl)
				(let*
					((n (natv (fst 'anlr))) (n-fin (fst 'anlr)) (is 'anr) (all (snd (up 2)))
						(far `(Lsyl lbiHigh (iand (iand ,n ,(add n (nat 29))) (Lsyl anl (Lsyl lbiWide (iand ,n ,(nat 29)))))))
						# bit J of the integer by that of n
						(bit (λ (d of) `(bitrd (Lsyl lbiIntC (iand ,(down d is) ,refl)) (Lsyl ,of ,(down d n))))) (at-n `(Lmpd ,n-fin (Lsyl (!! eal n) ,all)))
						(size (λ (none) `(mpbid (La1i (ax_mp lboPow29 ordLtCongR)) (Lsyl lboSize (iand (iand ,n ,(nat 29)) (!! iald i (exp ,none))))))) (at-i `(Lmpd anr (Lsyl (!! eal i) ,(down 1 all)))))
					(split (snd 'anr)
						(note (size `(mpbid (noteqd ,(bit 1 'lbiNat)) (mpbird (noteqd ,at-i) ,(down 1 `(mpbid (noteqd ,at-n) (mpbird (noteqd ,(bit 0 'lbiNat)) ,far))))))
							(let ((n (down 1 n)))
								(put-as 'r V `(iand (Lsyl lit_fin (mpbird (Lsyl bNatCong anr) ,(down 1 n))) (mpbird (Lsyl lboLowC (iand ,refl anr))
									(Lsyl (!! lboLowI i) (iand ,(down 1 n) (orld (iand ,(at 4 2) ,(at 4 3))))))))))
						(note (size `(mpbid ,(bit 1 'lbiNeg) (mpbird ,at-i ,(down 1 `(mpbid ,at-n (mpbird ,(bit 0 'lbiNeg) ,far))))))
							(map-ex '(r) `(Lsyl (!! lzLtE r) (Lsyl lzWider (iand ,(down 1 n) anr)))
								`(iand ,(fst 'anr) (Lsyl (!! lboLowI n) (iand ,(natv (fst 'anr)) (orrd ,(ex '(n)
									`(iand ,(fst (at 4 1)) (iand (iand ,(at 4 2) ,(at 4 3)) ,(snd 'anr))))))))))))))

		# -- The ops of each bit: name, relation of words, number, a bit as text and as a formula, and its congruence

		(define ops
			(list
				(list "And" "abp_isAnd" "lp_band" (λ (x y) (str "(" x #" /\ " y ")")) 'and (λ (p q) `(aneqd ,p ,q)))
				(list "Or" "abp_isOr" "lp_bior" (λ (x y) (str "(" x #" \/ " y ")")) 'or (λ (p q) `(oreqd ,p ,q)))
				(list "Xor" "abp_isXor" "lp_bxor" (λ (x y) (str "(~ (" x " <-> " y "))")) 'xor (λ (p q) `(noteqd (bieqd ,p ,q))))))
		(define (op-name k . l) (string->symbol (apply str (cons (car (list-ref ops k)) l))))
		(theorem F lboNotUnder ((I class)) (str "pNat I -> ~ paLT (pAdd I " d29 ") " d29) (proof (by lia)))
		(theorem F lboOnlyBits ((P I class)) (str #"((pNat P /\ paLT P u40000000) /\ pNat I) /\ ~ paLT I " d30 " -> ~ yb_bit P I")
			`(Lsyl lboHigh (iand (iand (iand ,(pth 'anl 'anl 'anl) ,(nat 30)) ,(snd 'anl)) (iand (mpbird (La1i (ax_mp lboPow30 ordLtCongR)) ,(pth 'anl 'anl 'anr)) anr))))
		(define (add-op u k)
			(lets
				((op (λ (i) (list-ref (list-ref ops k) i))) (in-bits (λ (s) (string->symbol (str "lbi" (op 0) s)))) (own (λ (s) (string->symbol (str "lbo" (op 0) s)))) (cong (op 5))
					(u (add-theorem u (own "At") '((V X Y I class)) (str (in-bits "") #" V X Y /\ pNat I -> (lp_bit V I <-> " ((op 3) "lp_bit X I" "lp_bit Y I") ")")
							(let ((same `(Lsyl lbiIntC (iand ,refl ,(snd 'anr)))))
								`(!! opsUseNat j anr (bitrd (bicomd ,same) (bitrd (Lmpd ,(fst 'anr) (Lsyl (!! eal j) ,(fst 'anl))) ,(cong same same)))))))
					(la (λ (d) (fst (up d)))) (lb (λ (d) (snd (up d)))) (v-bits (λ (d) (snd (at d 1)))) (low-r (λ (d) (snd (at d 2))))
					(high-bits `(!! iald i (exp ,(let ((far (λ (p) `(Lsyl lboLowHigh (iand (iand ,p (sylc pAddNat ,(natv 'anr) ,(nat 29))) (Lsyl lboNotUnder ,(natv 'anr)))))))
						`(bitrd (Lsyl ,(own "At") (iand ,(v-bits 2) (sylc pAddNat ,(natv 'anr) ,(nat 29)))) ,(cong (far (la 2)) (far (lb 2))))))))
					(low-bits (let ((near (λ (p) `(Lsyl lboLowBit (iand (iand ,p ,(natv (fst 'anlr))) anr)))))
						`(bitrd (bicomd ,(near (low-r 4))) (bitrd (Lsyl ,(own "At") (iand ,(v-bits 4) ,(natv (fst 'anlr)))) ,(cong (near (la 4)) (near (lb 4)))))))
					(no-bits (let ((none (λ (p) `(Lsyl lboOnlyBits (iand (iand (iand (Lsyl lboLowNat ,p) (Lsyl lboLowLess ,p)) ,(natv (fst 'anlr))) anr)))))
						(proved (if (eq? (op 4) 'xor) '(iff r (not (iff p q))) `(iff r (,(op 4) p q)))
							`((r #false . ,(none (low-r 4))) (p #false . ,(none (la 4))) (q #false . ,(none (lb 4)))))))
					(row `(Lsyl (bi2i lbiRowsOf) (Lsyl ,(string->symbol (str "lbiRow" (+ k 2) "I")) (iand ,refl (iand (iand (iand (Lsyl lboLowInt ,(la 2)) (Lsyl lboLowInt ,(lb 2))) ,(fst (at 2 1))) ,(v-bits 2)))))))
				(add-theorem u (own "Low") '((a b p q set) (bound v r set))
					(str #"lz_low a p /\ lz_low b q -> E. v E. r (finiteNat r /\ ((lz_low v r /\ lp_bits " (op 2) #" a b v) /\ " (op 1) " u40 p q r))")
					(map-ex '(v) `(Lsyl (!! ,(in-bits "Some") v) (iand (Lsyl lboLowInt anl) (Lsyl lboLowInt anr)))
						(map-ex '(r) `(Lsyl (!! lboLowOf r) (iand ,(fst 'anr) ,high-bits))
							`(iand ,(fst 'anr) (iand (iand ,(snd 'anr) ,row) (!! ialda i (casesda ,low-bits ,no-bits)))))))))
		(define F (fold add-op F '(0 1 2)))

		# -- The last bits of X, which is the integer and 2^29, and the word

		(define near "(paLT X u40000000 /\\ ")
		(theorem F lboPlusLess ((N X class)) (str "(pNat N /\\ pNat X) /\\ " near "X = pAdd u20000000 N) -> paLT N u20000000") (proof (by lia :cert ((0 -1) (1 1)))))
		(theorem F lboMinusLess ((N X class)) #"(pNat N /\ pNat X) /\ u20000000 = pAdd X (ms N) -> paLT N u20000000 /\ paLT X u20000000" (proof (by lia :cert (((0 -1)) ((0 -1))))))
		(theorem F lboMinusSum ((N X P class)) #"((pNat N /\ pNat X) /\ u20000000 = pAdd X (ms N)) /\ P = pAdd u20000000 X -> pAdd (ms N) P = u40000000" (proof (by lia :cert ((1 1) (0 -1)))))
		(theorem F lboXorC ((X Y P Q Z W class)) #"X = Y /\ (P = Q /\ Z = W) -> (abp_isXor u40 X P Z <-> abp_isXor u40 Y Q W)" (proof (by congr)))
		(theorem F lboLowSome ((A X class) (bound p set)) #"lp_diff A X u20000000 /\ paLT X u40000000 -> E. p (finiteNat p /\ (lz_low A p /\ abp_isXor u40 X u20000000 p))"
			(uses '(n) '(Lsyl anr (Lsyl (!! lzDiffE n) anl))
				(let*
					((n (λ (d) (natv (fst (at d 1))))) (x (λ (d) `(Lsyl anl (Lsyl lzDiffNats ,(fst (up d)))))) (less (λ (d) (snd (up d)))) (half '(La1i (Teqcom lboPow29)))
						(top (λ (side t below) `(Lsyl ,side (Lsyl lboXorTop (iand (iand ,t ,(nat 29)) (mpbird (La1i (ax_mp lboPow29 ordLtCongR)) ,below)))))))
					(split (snd 'anr)
						(let ((n< `(Lsyl lboPlusLess (iand (iand ,(n 3) ,(x 3)) (iand ,(less 3) ,(snd (at 3 2)))))))
							(put-as 'p V `(iand (Lsyl lit_fin (mpbird (Lsyl bNatCong anr) ,(n 3))) (iand
								(mpbird (Lsyl lboLowC (iand ,refl anr)) (Lsyl (!! lboLowI m) (iand ,(n 3) (orld (iand ,(fst (at 3 2)) ,n<)))))
								(mpbird (Lsyl lboXorC (iand ,(tr (snd (at 3 2)) `(Lsyl Taddeq1 ,half)) (iand ,half anr))) ,(top 'anr (n 3) n<))))))
						(let ((less `(Lsyl lboMinusLess (iand (iand ,(n 4) ,(x 4)) ,(snd (at 4 2))))) (is (tr 'anr (snd 'anlr))) (nat-p `(mpbird (Lsyl bNatCong anr) ,(natv (fst 'anlr)))))
							`(!! opsUseNat m (sylc pAddNat ,(nat (expt 2 29)) ,(x 2)) ,(put-as 'p V `(iand (Lsyl lit_fin ,nat-p) (iand
								(Lsyl (!! lboLowI n) (iand ,nat-p (orrd ,(ex '(n)
									`(iand ,(fst (at 4 1)) (iand (iand ,(fst (at 4 2)) ,(fst less)) (Lsyl lboMinusSum (iand (iand (iand ,(n 4) ,(x 4)) ,(snd (at 4 2))) ,is))))))))
								(mpbird (Lsyl lboXorC (iand ,refl (iand ,half ,(tr is `(Lsyl Taddeq1 ,half))))) ,(top 'anl (x 4) (snd less))))))))))))
		(theorem F lboMinusWord ((N R class)) #"(pNat N /\ pNat R) /\ pAdd (ms N) R = u40000000 -> pAdd (pMul u2 R) (pMul u2 (ms N)) = u80000000" (proof (by lia :cert ((0 2)))))
		(theorem F lboLowWord ((Y V R class)) #"lz_low V R -> lz_small Y V (pMul u2 R)"
			(let ((word (λ (d) `(Lsyl lzTwiceBelow (iand (Lsyl lboLowNat ,(up d)) (Lsyl lboLowLess ,(up d)))))))
				(split-ex '(Lsyl anr (!! lboLowE n))
					`(!! opsUseNat n (Lsyl lboLowNat anl) (Lsyl (!! lzSmallRow n m) (iand ,(word 2) (orrd ,(ex '(n)
						`(iand ,(natv (fst 'anr)) (orrd (iand (mpbird (Lsyl word_ltCongL ,(snd 'anr)) ,(snd 'anlr))
							(orld (iand ,(tr (fst 'anlr) `(Lsyl lzNatC ,(sym (snd 'anr)))) (Lsyl lzTwiceC ,(sym (snd 'anr)))))))))))))
					'(n) `(Lsyl (!! lzSmallRow n m) (iand ,(word 1) (orrd ,(ex '(n)
						`(iand ,(natv (fst 'anr)) (orrd (iand ,(snd (fst (snd 'anr)))
							(orrd (iand ,(fst (fst (snd 'anr))) (Lsyl lboMinusWord (iand (iand ,(natv (fst 'anr)) (Lsyl lboLowNat anl)) ,(snd (snd 'anr))))))))))))))))
))
