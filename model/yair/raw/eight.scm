# The word of 8 octets, `b0 + 256 (b1 + 256 (.. b7))`: the octet at J is the remainder of the quotient by 256^J, which is `b_J + 256 (..)`.
# `backend/object/proof/leword` has the same, but no unit can import both that and `bodies`, as both trees declare `congr_seq_write` and others
(define-library (model yair raw eight)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-suc bkM-lt bkM-ne bkM-mul)
		(only (model yair raw bodies) stated)
		(only (model yair raw area) pow2-num)
		(prefix (only (model yair raw changes) F) model/yair/raw/changes:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/eight"))
		(import-unit F model/yair/raw/changes:F)
		(define cat string-append)
		(define (name s j) (string->symbol (cat s (number->string j))))
		(define (number n) (cond ((= n 0) "mz") ((= n 1) "u1") (else (cat "(" (if (even? n) "Tb0 " "Tb1 ") (number (quotient n 2)) ")"))))
		(define (b j) (cat "b" (number->string j)))
		(define (all f sep) (fold (λ (s j) (cat "(" s sep (f j) ")")) (f 0) (iota 1 1 8)))
		# b_J + 256 (b_J+1 + ..), and what is below it
		(define (high j) (if (= j 7) (b 7) (cat "pAdd (pMul (" (high (+ j 1)) ") word_mod8) " (b j))))
		(define (low j) (fold (λ (s k) (cat "pAdd (" s ") (pMul " (b k) " " (number (expt 256 k)) ")")) "mz" (iota 0 1 j)))
		(define octets (all (λ (j) (cat "(finiteNat " (b j) " ∧ paLT " (b j) " word_mod8)")) " ∧ "))
		(define nats (all (λ (j) (cat "pNat " (b j))) " ∧ "))
		(define bounds (all (λ (j) (cat "paLT " (b j) " word_mod8")) " ∧ "))
		(define places (all (λ (j) (cat "pr " (number j) " " (b j) " ∈ S")) " ∧ "))
		(define bs (map (λ (j) (name "b" j)) (iota 0 1 8)))

		# --Octets
		(theorem F ye_first ((i set) (bound e set)) #"i = mz → zEmpty i"
			'(!! opsUseZero e (mpbird (Lsyl emptyArg (Lsyl (bi1i mSetEq) (mEqTrd anl (opsSym (Lsyl mZeroBridge anr))))) anr)))
		(theorem F ye_rem ((D B Q M class) (bound d set)) #"pNat D ∧ (paLT B M ∧ pAdd (pMul D M) B = Q) → paRem Q M B"
			(proof
				(c #"d = D → (pAdd (pMul d M) B = Q ↔ pAdd (pMul D M) B = Q)" (by congr))
				(k0 #"(pNat D ∧ (paLT B M ∧ pAdd (pMul D M) B = Q)) ∧ (finiteNat d ∧ d = D) → finiteNat d ∧ pAdd (pMul d M) B = Q" (by taut c))
				(k1 #"(pNat D ∧ (paLT B M ∧ pAdd (pMul D M) B = Q)) ∧ (finiteNat d ∧ d = D) → ∃ q (finiteNat q ∧ pAdd (pMul q M) B = Q)" (by exi k0 d))
				(k2 #"pNat D ∧ (paLT B M ∧ pAdd (pMul D M) B = Q) → ∃ q (finiteNat q ∧ pAdd (pMul q M) B = Q)" (!! opsUseNat d anl k1))
				(k3 #"pNat D ∧ (paLT B M ∧ pAdd (pMul D M) B = Q) → paLT B M" anrl)
				(iand k3 k2)))
		(theorem F ye_octet_zero ((x i b set)) #"((finiteNat x ∧ finiteNat i) ∧ finiteNat b) ∧ (i = mz ∧ paRem x word_mod8 b) → word_octet x i b"
			(proof
				(z #"i = mz → zEmpty i" (!! ye_first e))
				(f #"((finiteNat x ∧ finiteNat i) ∧ finiteNat b) ∧ (i = mz ∧ paRem x word_mod8 b) → zEmpty i ∧ paRem x word_mod8 b ∨ (¬ zEmpty i ∧ ∃ u ∃ v (finiteNat u ∧ finiteNat v ∧ word_power word_mod8 i u ∧ word_div x u v ∧ paRem v word_mod8 b))"
					(orld (iand (Lsyl z anrl) anrr)))
				(o #"((finiteNat x ∧ finiteNat i) ∧ finiteNat b) ∧ (i = mz ∧ paRem x word_mod8 b) → word_octet x i b" (iand anl f))
				o))
		(theorem F ye_octet_more ((x b set) (N P Q T class) (bound i k q r set) (e #"word_pow word_mod8 N = P") (n #"pNat N") (h #"¬ N = mz"))
			#"((finiteNat x ∧ finiteNat b) ∧ (finiteNat i ∧ i = N)) ∧ ((pNat Q ∧ pNat T) ∧ ((paLT T P ∧ pAdd (pMul Q P) T = x) ∧ paRem Q word_mod8 b)) → word_octet x i b"
			(proof
				(m #"pNat word_mod8" word_mod8Nat)
				(t #"pNat word_mod8 → finiteNat i → ∃ k (finiteNat k ∧ word_power word_mod8 i k)" (!! word_powerFiniteTotal i k))
				(a #"pNat word_mod8 → pNat N → i = N → word_power word_mod8 i k → word_pow word_mod8 N = k" word_powAt)
				(a1 #"word_pow word_mod8 N = P ∧ word_pow word_mod8 N = k → P = k" (mEqTrd (opsSym anl) anr))
				(z #"i = N → (i = mz ↔ N = mz)" (by congr))
				(z1 #"zEmpty i → i = mz" mZeroBridge)
				(c1 #"P = k ∧ (q = Q ∧ r = T) → (paLT r k ↔ paLT T P)" (by congr))
				(c2 #"P = k ∧ (q = Q ∧ r = T) → (pAdd (pMul q k) r = x ↔ pAdd (pMul Q P) T = x)" (by congr))
				(c3 #"q = Q → (paRem q word_mod8 b ↔ paRem Q word_mod8 b)" (by congr))
				(d0 #"finiteNat r ∧ paLT r k ∧ pAdd (pMul q k) r = x → finiteNat r ∧ paLT r k ∧ pAdd (pMul q k) r = x" Lid)
				(d1 #"finiteNat r ∧ paLT r k ∧ pAdd (pMul q k) r = x → ∃ s (finiteNat s ∧ paLT s k ∧ pAdd (pMul q k) s = x)" (by exi d0 r))
				(d2 #"finiteNat r ∧ paLT r k ∧ pAdd (pMul q k) r = x → word_div x k q" d1)
				(k0 #"((((((finiteNat x ∧ finiteNat b) ∧ (finiteNat i ∧ i = N)) ∧ ((pNat Q ∧ pNat T) ∧ ((paLT T P ∧ pAdd (pMul Q P) T = x) ∧ paRem Q word_mod8 b))) ∧ (finiteNat k ∧ word_power word_mod8 i k)) ∧ (finiteNat q ∧ q = Q)) ∧ (finiteNat r ∧ r = T)) → finiteNat k ∧ finiteNat q ∧ word_power word_mod8 i k ∧ word_div x k q ∧ paRem q word_mod8 b"
					(by taut m a a1 e n c1 c2 c3 d2))
				(k1 #"((((((finiteNat x ∧ finiteNat b) ∧ (finiteNat i ∧ i = N)) ∧ ((pNat Q ∧ pNat T) ∧ ((paLT T P ∧ pAdd (pMul Q P) T = x) ∧ paRem Q word_mod8 b))) ∧ (finiteNat k ∧ word_power word_mod8 i k)) ∧ (finiteNat q ∧ q = Q)) ∧ (finiteNat r ∧ r = T)) → ∃ u ∃ v (finiteNat u ∧ finiteNat v ∧ word_power word_mod8 i u ∧ word_div x u v ∧ paRem v word_mod8 b)"
					(by exi k0 k q))
				(k2 #"((((finiteNat x ∧ finiteNat b) ∧ (finiteNat i ∧ i = N)) ∧ ((pNat Q ∧ pNat T) ∧ ((paLT T P ∧ pAdd (pMul Q P) T = x) ∧ paRem Q word_mod8 b))) ∧ (finiteNat k ∧ word_power word_mod8 i k)) ∧ (finiteNat q ∧ q = Q) → ∃ u ∃ v (finiteNat u ∧ finiteNat v ∧ word_power word_mod8 i u ∧ word_div x u v ∧ paRem v word_mod8 b)"
					(!! opsUseNat r (Lsyl anr (Lsyl anl (Lsyl anr (Lsyl anl anl)))) k1))
				(k3 #"(((finiteNat x ∧ finiteNat b) ∧ (finiteNat i ∧ i = N)) ∧ ((pNat Q ∧ pNat T) ∧ ((paLT T P ∧ pAdd (pMul Q P) T = x) ∧ paRem Q word_mod8 b))) ∧ (finiteNat k ∧ word_power word_mod8 i k) → ∃ u ∃ v (finiteNat u ∧ finiteNat v ∧ word_power word_mod8 i u ∧ word_div x u v ∧ paRem v word_mod8 b)"
					(!! opsUseNat q (Lsyl anl (Lsyl anl (Lsyl anr anl))) k2))
				(k4 #"((finiteNat x ∧ finiteNat b) ∧ (finiteNat i ∧ i = N)) ∧ ((pNat Q ∧ pNat T) ∧ ((paLT T P ∧ pAdd (pMul Q P) T = x) ∧ paRem Q word_mod8 b)) → (∃ k (finiteNat k ∧ word_power word_mod8 i k)) → ∃ u ∃ v (finiteNat u ∧ finiteNat v ∧ word_power word_mod8 i u ∧ word_div x u v ∧ paRem v word_mod8 b)"
					(!! opsElim k (exp k3)))
				(o #"((finiteNat x ∧ finiteNat i) ∧ finiteNat b) ∧ (¬ zEmpty i ∧ ∃ u ∃ v (finiteNat u ∧ finiteNat v ∧ word_power word_mod8 i u ∧ word_div x u v ∧ paRem v word_mod8 b)) → word_octet x i b" (iand anl (orrd anr)))
				(by taut m t k4 z z1 h o)))

		# --The word
		(theorem F ye_pow8 () #"pow2 u8 = word_mod8" (pow2-num 8))
		(define (power-at F j)
			(stated F 'local (name "ye_power" j) '() (cat "word_pow word_mod8 " (number j) " = " (number (expt 256 j)))
				(list
					(list 'a (cat "pNat " (number j) " → pow2 (pMul u8 " (number j) ") = word_pow word_mod8 " (number j)) 'yo_w_powK)
					(list 'n (cat "pNat " (number j)) (bkM-nat j))
					(list 'm (cat "pMul u8 " (number j) " = " (number (* 8 j))) (bkM-mul 8 j))
					(list 'c (cat "pMul u8 " (number j) " = " (number (* 8 j)) " → pow2 (pMul u8 " (number j) ") = pow2 " (number (* 8 j))) '(by congr))
					(list 'p (cat "pow2 " (number (* 8 j)) " = " (number (expt 256 j))) (pow2-num (* 8 j)))
					'(Teqtr (Teqcom (ax_mp n a)) (Teqtr (ax_mp m c) p)))))
		(define F (fold power-at F (iota 1 1 8)))
		# the certificate of a sum of the first J octets: the bound of octet k counts 256^k times
		(define (weights j) (map (λ (k) (list k (expt 256 k))) (reverse (iota 0 1 j))))
		# x is `high J` times 256^J, and `low J`, which is smaller
		(define (split-at F j)
			(define ctx (cat "(" nats " ∧ " bounds ")"))
			(define F1 (stated F 'local (name "ye_low" j) `((,@bs set)) (cat ctx " → paLT (" (low j) ") " (number (expt 256 j))) `((by lia :cert ,(weights j)))))
			(stated F1 'local (name "ye_high" j) `((,@bs set)) (cat nats " → pAdd (pMul (" (high j) ") " (number (expt 256 j)) ") (" (low j) ") = " (high 0)) '((by lia))))
		(define F (fold split-at F (iota 1 1 8)))
		(define F (stated F 'local 'ye_word_lt `((,@bs set)) (cat nats " ∧ " bounds " → paLT (" (high 0) ") word_mod64") `((by lia :cert ,(weights 8)))))

		# octet J of x is b_J
		(define context (cat "((" octets ") ∧ (finiteNat x ∧ x = " (high 0) "))"))
		(define (nat-steps j)
			(append
				(map (λ (k) (list (name "n" k) (cat "finiteNat " (b k) " → pNat " (b k)) 'indNatCv)) (iota 0 1 8))
				(list '(m #"pNat word_mod8" word_mod8Nat))
				# the numbers `high k` for k > J, from b7 on
				(map (λ (k) (list (name "h" k) (cat octets " → pNat (" (high k) ")")
						(if (= k 7) '(by taut n7) `(sylc pAddNat (sylc pMulNat ,(name "h" (+ k 1)) (La1i m)) (by taut ,(name "n" k))))))
					(reverse (iota (min j 7) 1 8)))))
		(define (low-nat j)
			(fold (λ (p k) `(sylc pAddNat ,p (sylc pMulNat (by taut ,(name "n" k)) (La1i ,(bkM-nat (expt 256 k)))))) '(La1i pZeroNat) (iota 0 1 j)))
		(theorem F ye_above ((I J K class)) #"(pNat I ∧ pNat J) ∧ K = ms J → paLT I K → ¬ paLT J I" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F ye_equal ((I J class)) #"pNat I ∧ pNat J → ¬ paLT J I → I = J ∨ paLT I J" (proof (by lia :cert ((0 1)))))
		(theorem F ye_step ((I J K class)) #"(pNat I ∧ pNat J) ∧ K = ms J → paLT I K → paLT I J ∨ I = J"
			(proof
				(a #"(pNat I ∧ pNat J) ∧ K = ms J → paLT I K → ¬ paLT J I" ye_above)
				(b #"pNat I ∧ pNat J → ¬ paLT J I → I = J ∨ paLT I J" ye_equal)
				(by taut a b)))
		(theorem F ye_none ((I class)) #"pNat I → ¬ paLT I mz" (proof (by lia)))
		(theorem F ye_only ((Q class)) #"pNat Q → pAdd (pMul mz word_mod8) Q = Q" (proof (by lia)))
		(define (octet-at F j)
			(define top (if (= j 7) "mz" (high (+ j 1))))
			(define eq-mod (cat "pAdd (pMul (" top ") word_mod8) " (b j) " = " (high j)))
			(define rem (list
					(list 'rm (cat "pNat (" top ") ∧ (paLT " (b j) " word_mod8 ∧ " eq-mod ") → paRem (" (high j) ") word_mod8 " (b j)) '(!! ye_rem d))
					(list 'e (cat octets " → " eq-mod) (if (= j 7) '(by taut n7 last) '(La1i mEqId)))
					(list 't (cat octets " → pNat (" top ")") (if (= j 7) '(La1i pZeroNat) (name "h" (+ j 1))))))
			(define last-one (if (= j 7) (list '(last #"pNat b7 → pAdd (pMul mz word_mod8) b7 = b7" ye_only)) '()))
			(stated F 'local (name "ye_octet" j) `((,@bs x set) (bound i set)) (cat context " → finiteNat i ∧ i = " (number j) " → word_octet x i " (b j))
				(append (nat-steps (if (= j 0) 0 j)) last-one rem
					(if (= j 0)
						(list
							(list 'c (cat "x = " (high 0) " → (paRem x word_mod8 b0 ↔ paRem (" (high 0) ") word_mod8 b0)") '(by congr))
							'(o #"((finiteNat x ∧ finiteNat i) ∧ finiteNat b0) ∧ (i = mz ∧ paRem x word_mod8 b0) → word_octet x i b0" ye_octet_zero)
							'(by taut rm e t c o))
						(list
							(list 'l (cat "(" nats " ∧ " bounds ") → paLT (" (low j) ") " (number (expt 256 j))) (name "ye_low" j))
							(list 's (cat nats " → pAdd (pMul (" (high j) ") " (number (expt 256 j)) ") (" (low j) ") = " (high 0)) (name "ye_high" j))
							(list 'w (cat octets " → pNat (" (low j) ")") (low-nat j))
							(list 'x1 (cat "pAdd (pMul (" (high j) ") " (number (expt 256 j)) ") (" (low j) ") = " (high 0) " ∧ x = " (high 0) " → pAdd (pMul (" (high j) ") " (number (expt 256 j)) ") (" (low j) ") = x") '(mEqTrd anl (opsSym anr)))
							(list 'o (cat "((finiteNat x ∧ finiteNat " (b j) ") ∧ (finiteNat i ∧ i = " (number j) ")) ∧ ((pNat (" (high j) ") ∧ pNat (" (low j) ")) ∧ ((paLT (" (low j) ") " (number (expt 256 j)) " ∧ pAdd (pMul (" (high j) ") " (number (expt 256 j)) ") (" (low j) ") = x) ∧ paRem (" (high j) ") word_mod8 " (b j) ")) → word_octet x i " (b j))
								`(!! ye_octet_more i k q r ,(name "ye_power" j) ,(bkM-nat j) ,(bkM-ne j 0)))
							(list 'done (cat octets " → " nats " ∧ " bounds) `(by taut ,@(map (λ (k) (name "n" k)) (iota 0 1 8))))
							`(by taut rm e t l s w x1 o done ,(name "h" j) ,@(map (λ (k) (name "n" k)) (iota 0 1 8))))))))
		(define F (fold octet-at F (iota 0 1 8)))

		# --8 octets
		(theorem F ye_has ((S N J class) (bound i b a set)) #"(bytes_seq S N ∧ pNat J) ∧ paLT J N → ∃ b ((finiteNat b ∧ paLT b word_mod8) ∧ pr J b ∈ S)"
			(proof
				(t #"bytes_seq S N → word_below N i → ∃ a bytes_at S i a" bytes_total)
				(o #"bytes_seq S N → bytes_at S i a → word_below N i ∧ word_below word_mod8 a" bytes_bound)
				(x #"bytes_at S i a ↔ pr i a ∈ S" xEdge)
				(c #"i = J → (pr i a ∈ S ↔ pr J a ∈ S)" (by congr))
				(l #"i = J → (paLT i N ↔ paLT J N)" (by congr))
				(w1 #"word_below N i ↔ finiteNat i ∧ paLT i N" biid)
				(w2 #"word_below word_mod8 a ↔ finiteNat a ∧ paLT a word_mod8" biid)
				(k0 #"(((bytes_seq S N ∧ pNat J) ∧ paLT J N) ∧ (finiteNat i ∧ i = J)) ∧ bytes_at S i a → (finiteNat a ∧ paLT a word_mod8) ∧ pr J a ∈ S" (by taut o x c w2))
				(k1 #"(((bytes_seq S N ∧ pNat J) ∧ paLT J N) ∧ (finiteNat i ∧ i = J)) ∧ bytes_at S i a → ∃ b ((finiteNat b ∧ paLT b word_mod8) ∧ pr J b ∈ S)" (by exi k0 a))
				(k2 #"((bytes_seq S N ∧ pNat J) ∧ paLT J N) ∧ (finiteNat i ∧ i = J) → (∃ a bytes_at S i a) → ∃ b ((finiteNat b ∧ paLT b word_mod8) ∧ pr J b ∈ S)" (!! opsElim a (exp k1)))
				(k3 #"((bytes_seq S N ∧ pNat J) ∧ paLT J N) ∧ (finiteNat i ∧ i = J) → ∃ b ((finiteNat b ∧ paLT b word_mod8) ∧ pr J b ∈ S)" (by taut t k2 l w1))
				(!! opsUseNat i anlr k3)))
		# the octet c at the place N of S is that of x
		(theorem F ye_case ((S N K class) (x set) (bound i b c set)) #"bytes_seq S K ∧ (i = N ∧ (pr N c ∈ S ∧ word_octet x i c)) → bytes_at S i b → bytes_at (mem_raw_le K x) i b"
			(proof
				(a #"bytes_seq S K → bytes_at S i b → bytes_at S i c → b =s c" bytes_unique)
				(o #"bytes_seq S K → bytes_at S i b → word_below K i ∧ word_below word_mod8 b" bytes_bound)
				(x1 #"bytes_at S i c ↔ pr i c ∈ S" xEdge)
				(c1 #"i = N → (pr i c ∈ S ↔ pr N c ∈ S)" (by congr))
				(w #"b =s c → (word_octet x i b ↔ word_octet x i c)" (word_octetCong (La1i eqid) (La1i eqid) Lid))
				(e #"x = x → (iterEdge i b (mem_raw_le K x) ↔ word_below K i ∧ word_octet x i b)" yo_w_leAt)
				(r1 #"x = x" mEqId)
				(d #"bytes_at (mem_raw_le K x) i b ↔ iterEdge i b (mem_raw_le K x)" biid)
				(by taut a o x1 c1 w e r1 d)))
		# 2 sequences of 1 length are the same if one has the octets of the other
		(theorem F ye_same ((A B N class) (bound j d i b c set))
			#"(∀ j ∀ d (bytes_at A j d → bytes_at B j d)) ∧ (bytes_seq A N ∧ bytes_seq B N) → A = B"
			(proof
				(u0 #"(∀ j ∀ d (bytes_at A j d → bytes_at B j d)) → ∀ j ∀ d (bytes_at A j d → bytes_at B j d)" Lid)
				(u1 #"(∀ j ∀ d (bytes_at A j d → bytes_at B j d)) → bytes_at A i b → bytes_at B i b" (by inst u0 i b))
				(u2 #"(∀ j ∀ d (bytes_at A j d → bytes_at B j d)) → bytes_at A i c → bytes_at B i c" (by inst u0 i c))
				(o #"bytes_seq B N → bytes_at B i b → word_below N i ∧ word_below word_mod8 b" bytes_bound)
				(t #"bytes_seq A N → word_below N i → ∃ c bytes_at A i c" bytes_total)
				(u #"bytes_seq B N → bytes_at B i b → bytes_at B i c → b =s c" bytes_unique)
				(e #"b =s c → (bytes_at A i b ↔ bytes_at A i c)" edgeR)
				(k0 #"((∀ j ∀ d (bytes_at A j d → bytes_at B j d)) ∧ (bytes_seq A N ∧ bytes_seq B N)) ∧ bytes_at B i b → bytes_at A i c → bytes_at A i b" (by taut u2 u e))
				(k1 #"((∀ j ∀ d (bytes_at A j d → bytes_at B j d)) ∧ (bytes_seq A N ∧ bytes_seq B N)) ∧ bytes_at B i b → (∃ c bytes_at A i c) → bytes_at A i b" (!! opsElim c k0))
				(k2 #"(∀ j ∀ d (bytes_at A j d → bytes_at B j d)) ∧ (bytes_seq A N ∧ bytes_seq B N) → (bytes_at A i b ↔ bytes_at B i b)" (by taut k1 t o u1))
				(k3 #"(∀ j ∀ d (bytes_at A j d → bytes_at B j d)) ∧ (bytes_seq A N ∧ bytes_seq B N) → ∀ i ∀ b (bytes_at A i b ↔ bytes_at B i b)" (!! iald i (!! iald b k2)))
				(f #"bytes_seq A N → bytes_seq B N → (∀ i ∀ b (bytes_at A i b ↔ bytes_at B i b)) → A = B" bytes_ext)
				(by taut k3 f)))

		(define (octet j) (cat "((finiteNat " (b j) " ∧ paLT " (b j) " word_mod8) ∧ pr " (number j) " " (b j) " ∈ S)"))
		# the sequence, and its first J octets
		(define (known j) (fold (λ (s k) (cat "(" s " ∧ " (octet k) ")")) "bytes_seq S u8" (iota 0 1 j)))
		(define all-octets (iota 0 1 8))
		(define (steps s) (map (λ (k) (name s k)) all-octets))
		(define F (stated F 'local 'ye_octets_of `((S class) (x set) (bound ,@bs i b set)) (cat (known 8) " → finiteNat x ∧ x = " (high 0) " → bytes_at S i b → bytes_at (mem_raw_le u8 x) i b")
			(append
				(map (λ (j) (list (name "o" j) (cat context " → finiteNat i ∧ i = " (number j) " → word_octet x i " (b j)) `(!! ,(name "ye_octet" j) i))) all-octets)
				(map (λ (j) (list (name "w" j) (cat "bytes_seq S u8 ∧ (i = " (number j) " ∧ (pr " (number j) " " (b j) " ∈ S ∧ word_octet x i " (b j) ")) → bytes_at S i b → bytes_at (mem_raw_le u8 x) i b") `(!! ye_case i b ,(name "b" j)))) all-octets)
				(map (λ (j) (list (name "n" j) (cat "pNat " (number j)) (bkM-nat j))) all-octets)
				(map (λ (j) (list (name "q" j) (cat (number (+ j 1)) " = ms " (if (= j 0) "mz" (number j))) `(Teqcom ,(bkM-suc j)))) all-octets)
				(map (λ (j) (list (name "s" j) (cat "(pNat i ∧ pNat " (number j) ") ∧ " (number (+ j 1)) " = ms " (number j) " → paLT i " (number (+ j 1)) " → paLT i " (number j) " ∨ i = " (number j)) 'ye_step)) all-octets)
				(list
					'(z #"pNat i → ¬ paLT i mz" ye_none)
					'(f #"finiteNat i → pNat i" indNatCv)
					'(a #"bytes_seq S u8 → bytes_at S i b → word_below u8 i ∧ word_below word_mod8 b" bytes_bound)
					(list 'd (cat "word_below u8 i ↔ finiteNat i ∧ paLT i " (number 8)) 'biid)
					(list 'l (cat "bytes_seq S u8 → bytes_at S i b → " (fold (λ (s j) (cat "(" s " ∨ i = " (number j) ")")) "i = mz" (iota 1 1 8)))
						`(by taut z f a d ,@(steps "n") ,@(steps "q") ,@(steps "s")))
					(list 'c (cat (known 8) " → " octets) '(by taut)))
				(map (λ (j) (list (name "k" j) (cat (known 8) " → finiteNat x ∧ x = " (high 0) " → i = " (number j) " → bytes_at S i b → bytes_at (mem_raw_le u8 x) i b")
						`(by taut c a d ,(name "o" j) ,(name "w" j)))) all-octets)
				(list `(by taut l ,@(steps "k"))))))
		(define goal "∃ x (yb_bits u40 x ∧ S = mem_raw_le u8 x)")
		(define F (stated F 'local 'ye_the_word `((S class) (bound ,@bs x y i b c d e set)) (cat (known 8) " → " goal)
			(append
				(map (λ (j) (list (name "n" j) (cat "finiteNat " (b j) " → pNat " (b j)) 'indNatCv)) all-octets)
				(list
					'(m #"pNat word_mod8" word_mod8Nat)
					(list 'h7 (cat (known 8) " → pNat b7") '(by taut n7)))
				(map (λ (j) (list (name "h" j) (cat (known 8) " → pNat (" (high j) ")") `(sylc pAddNat (sylc pMulNat ,(name "h" (+ j 1)) (La1i m)) (by taut ,(name "n" j))))) (reverse (iota 0 1 7)))
				(list
					(list 'g (cat (known 8) " → " nats " ∧ " bounds) `(by taut ,@(steps "n")))
					(list 'lt (cat nats " ∧ " bounds " → paLT (" (high 0) ") word_mod64") 'ye_word_lt)
					(list 'o (cat (known 8) " → finiteNat y ∧ y = " (high 0) " → bytes_at S i b → bytes_at (mem_raw_le u8 y) i b") `(!! ye_octets_of ,@bs i b))
					(list 'o1 (cat (known 8) " ∧ (finiteNat y ∧ y = " (high 0) ") → ∀ i ∀ b (bytes_at S i b → bytes_at (mem_raw_le u8 y) i b)") '(!! iald i (!! iald b (by taut o))))
					'(s #"(∀ i ∀ b (bytes_at S i b → bytes_at (mem_raw_le u8 y) i b)) ∧ (bytes_seq S u8 ∧ bytes_seq (mem_raw_le u8 y) u8) → S = mem_raw_le u8 y" (!! ye_same i b c d e))
					'(r #"pNat u8 ∧ pNat y → bytes_seq (mem_raw_le u8 y) u8" ya_le_octets)
					(list 'u8n "pNat u8" (bkM-nat 8))
					'(ny #"finiteNat y → pNat y" indNatCv)
					'(p #"pow2 u40 = word_mod64" ya_pow64)
					(list 'c0 (cat "y = " (high 0) " → (paLT y word_mod64 ↔ paLT (" (high 0) ") word_mod64)") '(by congr))
					'(c1 #"pow2 u40 = word_mod64 → (paLT y (pow2 u40) ↔ paLT y word_mod64)" (by congr))
					(list 'v1 "pNat u40" (bkM-nat 64))
					(list 'v2 "paLT mz u40" (bkM-lt 0 64))
					'(v3 #"¬ paLT u40 u40" (ordIrrefl v1))
					'(v #"(pNat u40 ∧ paLT mz u40 ∧ ¬ paLT u40 u40) ∧ (pNat y ∧ paLT y (pow2 u40)) → yb_bits u40 y" Lid)
					(list 'k0 (cat (known 8) " ∧ (finiteNat y ∧ y = " (high 0) ") → yb_bits u40 y ∧ S = mem_raw_le u8 y") '(by taut g lt o1 s r u8n ny p c0 c1 v1 v2 v3 v))
					(list 'k1 (cat (known 8) " ∧ (finiteNat y ∧ y = " (high 0) ") → " goal) '(by exi k0 y))
					'(!! opsUseNat y h0 k1)))))
		# the octets are taken from the last to the first
		(define (take-octet j)
			(define has (cat "∃ " (b j) " " (octet j)))
			(list
				(list (name "a" j) (cat "(bytes_seq S u8 ∧ pNat " (number j) ") ∧ paLT " (number j) " u8 → " has) `(!! ye_has i ,(name "b" j) c))
				(list (name "n" j) (cat "pNat " (number j)) (bkM-nat j))
				(list (name "l" j) (cat "paLT " (number j) " u8") (bkM-lt j 8))
				(list (name "e" j) (cat (known j) " → (" has ") → " goal) `(!! opsElim ,(name "b" j) (exp ,(name "k" (+ j 1)))))
				(list (name "k" j) (cat (known j) " → " goal) `(by taut ,(name "a" j) ,(name "n" j) ,(name "l" j) ,(name "e" j)))))
		(define F (stated F 'pub 'ya_word_of '((S class) (bound x set)) (cat "bytes_seq S u8 → " goal)
			(append
				(list (list 'k8 (cat (known 8) " → " goal) `(!! ye_the_word ,@bs x y i b c d e)))
				(apply append (map take-octet (reverse all-octets)))
				'(k0))))))

