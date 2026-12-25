# What the ops of 32 and 64 bits give, each as a relation of 1 result
(define-library (backend amd64-bootstrap proof sim wides)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) up at fst snd pth same)
		(only (logic nat peano logic cong) congr-lemmas)
		(prefix (only (backend amd64-bootstrap proof sim bits) F) backend/amd64-bootstrap/proof/sim/bits:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/sim/wides"))
		(import-unit F backend/amd64-bootstrap/proof/sim/bits:F)
		(define (st . xs) (apply string-append xs))
		(define (mps f . args) (fold (λ (acc a) `(Lmpd ,a ,acc)) `(Lsyl ,f ,(car args)) (cdr args)))
		(define (cases-ex p xs body) `(Lmpd ,p (Lcom12 ,(foldr (λ (x e) `(!! eex ,x ,e)) `(Lcom12 (exp ,body)) xs))))

		(def F abp_isAnd ((W X Y Z class) (dummy i set)) wff #"A. i (word_below W i -> (yb_bit Z i <-> yb_bit X i /\ yb_bit Y i))")
		(def F abp_isOr ((W X Y Z class) (dummy i set)) wff #"A. i (word_below W i -> (yb_bit Z i <-> yb_bit X i \/ yb_bit Y i))")
		(def F abp_isXor ((W X Y Z class) (dummy i set)) wff #"A. i (word_below W i -> (yb_bit Z i <-> ~ (yb_bit X i <-> yb_bit Y i)))")
		(def F abp_isShl ((W X Y Z class) (dummy k set)) wff #"E. k ((pNat k /\ paRem Y W k) /\ paRem (pMul X (pow2 k)) (pow2 W) Z)")
		(def F abp_isLshr ((W X Y Z class) (dummy k set)) wff #"E. k ((pNat k /\ paRem Y W k) /\ word_div X (pow2 k) Z)")
		(def F abp_isAshr ((W X Y Z class) (dummy k set)) wff #"E. k ((pNat k /\ paRem Y W k) /\ yb_sar W k X Z)")
		(def F abp_isLts ((W X Y Z class)) wff #"yb_below W X Y /\ Z = u1 \/ ~ yb_below W X Y /\ Z = mz")
		(def F abp_isDivs ((W X Y Z class)) wff #"~ yb_overflows W X Y /\ yb_quos W X Y Z")
		(def F abp_isRems ((W X Y Z class)) wff #"~ yb_overflows W X Y /\ yb_rests W X Y Z")
		(def F abp_isSext ((W K X Z class)) wff
			#"(W = u20 /\ K = u40) /\ (~ yb_neg W X /\ Z = X \/ yb_neg W X /\ pAdd Z (pow2 W) = pAdd X (pow2 K))")
		(define F
			(congr-lemmas F
				'((abp_isAnd 4 #t) (abp_isOr 4 #t) (abp_isXor 4 #t) (abp_isShl 4 #t) (abp_isLshr 4 #t) (abp_isAshr 4 #t) (abp_isLts 4 #t)
					(abp_isDivs 4 #t) (abp_isRems 4 #t) (yb_sar 4 #t) (abp_isSext 4 #t))))

		# the parts of `yb_bits W Z /\ yb_bits W U`: the width, then a word and its bound
		(define (width h) `(Lsyl ,(pth 'anl 'anl 'anl 'anl) ,h))
		(define (word side h) `(Lsyl ,(pth side 'anr 'anl) ,h))
		(define (bound-of side h) `(Lsyl ,(pth side 'anr 'anr) ,h))
		(define bits #"yb_bits W Z /\ yb_bits W U")

		(define bits-one
			`(exp (exp ,(mps 'abp_bitsEq
				(let ((h (up 2))) `(iand (iand ,(width h) (iand ,(word 'anl h) ,(word 'anr h))) (iand ,(bound-of 'anl h) ,(bound-of 'anr h))))
				`(!! ialda i (bitr4d (Lmpd anr (Lsyl (!! eal i) (Lsyl anlr anl))) (Lmpd anr (Lsyl (!! eal i) (Lsyl anr anl)))))))))
		(theorem F pub abp_andOne ((W X Y Z U class)) (st bits #" -> abp_isAnd W X Y Z -> abp_isAnd W X Y U -> Z = U") bits-one)
		(theorem F pub abp_orOne ((W X Y Z U class)) (st bits #" -> abp_isOr W X Y Z -> abp_isOr W X Y U -> Z = U") bits-one)
		(theorem F pub abp_xorOne ((W X Y Z U class)) (st bits #" -> abp_isXor W X Y Z -> abp_isXor W X Y U -> Z = U") bits-one)

		# -- The shifts: both counts are the rest of Y

		(theorem F abw_shlBy ((W X Z K L class)) #"K = L -> (paRem (pMul X (pow2 K)) (pow2 W) Z <-> paRem (pMul X (pow2 L)) (pow2 W) Z)" (proof (by congr)))
		(theorem F abw_lshrBy ((X Z K L class)) #"K = L -> (word_div X (pow2 K) Z <-> word_div X (pow2 L) Z)" (proof (by congr)))
		(theorem F abw_sarBy ((W X Z K L class)) #"K = L -> (yb_sar W K X Z <-> yb_sar W L X Z)" (proof (by congr)))
		# LAST from the bits and the 2 results by the count k, in the context ((H /\ A) /\ B) /\ M1) /\ M2; BITS their path in H
		(define (shift-one by bits-at last)
			(let* ((h `(Lsyl ,bits-at ,(up 4))) (r (λ (i . path) `(Lsyl ,(apply pth path) ,(at 4 i))))
					(kl (mps 'word_remUnique (width h) (r 3 'anl 'anl) (r 4 'anl 'anl) (r 3 'anl 'anr) (r 4 'anl 'anr))))
				`(exp (exp ,(cases-ex (at 2 1) '(k) (cases-ex (at 3 2) '(l) (last h (r 3 'anr) `(mpbird (Lsyl ,by ,kl) ,(r 4 'anr)))))))))
		(theorem F pub abp_shlOne ((W X Y Z U class)) (st bits #" -> abp_isShl W X Y Z -> abp_isShl W X Y U -> Z = U")
			(shift-one 'abw_shlBy 'Lid (λ (h a b) (mps 'word_remUnique '(La1i word_powNat) (word 'anl h) (word 'anr h) a b))))
		(theorem F pub abp_lshrOne ((W X Y Z U class)) (st bits #" -> abp_isLshr W X Y Z -> abp_isLshr W X Y U -> Z = U")
			(shift-one 'abw_lshrBy 'Lid
				(λ (h a b) `(Lsyl abw_divOne (iand (iand (La1i word_powNat) (iand ,(word 'anl h) ,(word 'anr h))) (iand ,a ,b))))))
		(theorem F abw_addOne ((A B C P class)) #"((pNat A /\ pNat B) /\ pNat C) /\ (pAdd C A = P /\ pAdd C B = P) -> A = B" (proof (by lia :cert ((1 -1) (0 1)))))
		(theorem F abw_sucAddOne ((A B C P class)) #"((pNat A /\ pNat B) /\ pNat C) /\ (pAdd (ms A) C = P /\ pAdd (ms B) C = P) -> A = B" (proof (by lia :cert ((1 -1) (0 1)))))
		(theorem F abw_quotBy ((U V K Q class)) #"U = V -> (word_div U K Q <-> word_div V K Q)" (proof (by congr)))
		(theorem F abw_sucSumBy ((Z U V P class)) #"U = V -> (pAdd (ms Z) U = P <-> pAdd (ms Z) V = P)" (proof (by congr)))
		(define (split p l r) `(Lmpd ,p (eorda ,l ,r)))
		(theorem F abw_sarNeg ((W K X Z U u v s t class))
			(st #"(pNat X /\ (" bits #")) /\ (((((pNat u /\ pNat v) /\ (pAdd (ms X) u = pow2 W /\ pAdd (ms Z) v = pow2 W)) /\ word_div u (pow2 K) v) /\ (((pNat s /\ pNat t) /\ (pAdd (ms X) s = pow2 W /\ pAdd (ms U) t = pow2 W)) /\ word_div s (pow2 K) t))) -> Z = U")
			(let* ((a (λ path (apply pth (append '(anr anl) path)))) (b (λ path (apply pth (append '(anr anr) path)))) (h '(Lsyl anr anl))
					(us `(Lsyl abw_addOne (iand (iand (iand ,(a 'anl 'anl 'anl) ,(b 'anl 'anl 'anl)) (Lsyl pSuccNat ,(pth 'anl 'anl))) (iand ,(a 'anl 'anr 'anl) ,(b 'anl 'anr 'anl)))))
					(vt `(Lsyl abw_divOne (iand (iand (La1i word_powNat) (iand ,(a 'anl 'anl 'anr) ,(b 'anl 'anl 'anr)))
						(iand ,(a 'anr) (mpbird (Lsyl abw_quotBy ,us) ,(b 'anr)))))))
				`(Lsyl abw_sucAddOne (iand (iand (iand ,(word 'anl h) ,(word 'anr h)) ,(a 'anl 'anl 'anr))
					(iand ,(a 'anl 'anr 'anr) (mpbird (Lsyl abw_sucSumBy ,vt) ,(b 'anl 'anr 'anr)))))))
		(def F local abw_sarDown ((W K X Z class) (dummy u v set)) wff
			#"E. u E. v (((pNat u /\ pNat v) /\ (pAdd (ms X) u = pow2 W /\ pAdd (ms Z) v = pow2 W)) /\ word_div u (pow2 K) v)")
		(theorem F abw_sarCases ((W K X Z class)) #"yb_sar W K X Z -> ~ yb_neg W X /\ word_div X (pow2 K) Z \/ yb_neg W X /\ abw_sarDown W K X Z" 'Lid)
		(theorem F pub abp_sarOne ((W K X Z U class)) (st "pNat X /\\ (" bits #") -> yb_sar W K X Z -> yb_sar W K X U -> Z = U")
			`(exp (exp ,(split '(Lsyl abw_sarCases anlr)
				(split '(Lsyl abw_sarCases anlr)
					`(Lsyl abw_divOne (iand (iand (La1i word_powNat) (iand ,(word 'anl `(Lsyl anr ,(up 4))) ,(word 'anr `(Lsyl anr ,(up 4))))) (iand (Lsyl anr anlr) (Lsyl anr anr))))
					'(sylc absurd (Lsyl anl anlr) (Lsyl anl anr)))
				(split '(Lsyl abw_sarCases anlr)
					'(sylc absurd (Lsyl anl anr) (Lsyl anl anlr))
					(cases-ex '(Lsyl anr anlr) '(u v) (cases-ex '(Lsyl anr anlr) '(s t)
						`(Lsyl abw_sarNeg (iand ,(up 6) (iand anlr anr))))))))))
		(theorem F pub abp_ashrOne ((W X Y Z U class)) (st "pNat X /\\ (" bits #") -> abp_isAshr W X Y Z -> abp_isAshr W X Y U -> Z = U")
			(shift-one 'abw_sarBy 'anr (λ (h a b) (mps 'abp_sarOne (up 4) a b))))

		# -- The ops with a sign

		(define both-ones '(mEqTrd (Lsyl anr anlr) (opsSym (Lsyl anr anr))))
		(theorem F pub abp_ltsOne ((W X Y Z U class)) #"abp_isLts W X Y Z -> abp_isLts W X Y U -> Z = U"
			`(exp ,(split 'anl
				(split 'anlr both-ones '(sylc absurd (Lsyl anl anr) (Lsyl anl anlr)))
				(split 'anlr '(sylc absurd (Lsyl anl anlr) (Lsyl anl anr)) both-ones))))
		(theorem F pub abp_absOne ((W X A B class)) #"pNat X -> yb_abs W X A -> yb_abs W X B -> A = B"
			`(exp (exp ,(split '(Lsyl anr anlr)
				(split '(Lsyl anr anlr) both-ones '(sylc absurd (Lsyl anl anlr) (Lsyl anl anr)))
				(split '(Lsyl anr anlr) '(sylc absurd (Lsyl anl anr) (Lsyl anl anlr))
					`(Lsyl abw_addOne (iand (iand (iand (Lsyl anl (Lsyl anr ,(up 3))) (Lsyl anl (Lsyl anr ,(up 2)))) ,(up 4)) (iand (Lsyl anr anlr) (Lsyl anr anr)))))))))
		(theorem F abw_signedOne ((W V Z U class) (P wff)) (st "pNat V /\\ (" bits #") -> yb_signed W P V Z -> yb_signed W P V U -> Z = U")
			(let* ((h `(Lsyl anr ,(up 4))) (nV `(Lsyl anl ,(up 4))) (rem (λ (side p) `(mpbid (Lsyl abw_remBy (Daddcom ,nV ,(word side h))) (Lsyl anr ,p)))))
				`(exp (exp ,(split 'anlr
					(split 'anlr both-ones '(sylc absurd (Lsyl anl anlr) (Lsyl anl anr)))
					(split 'anlr '(sylc absurd (Lsyl anl anr) (Lsyl anl anlr))
						`(word_subUniqueD (La1i word_powNat) (La1i pZeroNat) ,(word 'anl h) ,(word 'anr h) ,nV ,(bound-of 'anl h) ,(bound-of 'anr h)
							,(rem 'anl 'anlr) ,(rem 'anr 'anr))))))))
		(theorem F abw_signedBy ((W V T Z class) (P wff)) #"V = T -> (yb_signed W P V Z <-> yb_signed W P T Z)" (proof (by congr)))
		(theorem F abw_quoBy ((A B C D Q class)) #"A = C /\ B = D -> (word_div A B Q <-> word_div C D Q)" (proof (by congr)))
		(theorem F abw_remsBy ((A B C D Q class)) #"A = C /\ B = D -> (paRem A B Q <-> paRem C D Q)" (proof (by congr)))
		(define numbers (st "(pNat X /\\ pNat Y) /\\ (" bits ")"))
		# both have the same numbers without a sign, so the same number V, by ONE from pNat of the divisor and of both
		(define (signed-one by one)
			(let* ((r (λ (i . path) `(Lsyl ,(apply pth path) ,(at 4 i))))
					(abs-one (λ (side) (mps 'abp_absOne `(Lsyl ,(pth 'anl side) ,(up 4)) (r 3 'anl 'anl side) (r 4 'anl 'anl side))))
					(v (one (r 3 'anl 'anl 'anr 'anl) (r 3 'anl 'anr) (r 4 'anl 'anr) (r 3 'anr 'anl)
						`(mpbird (Lsyl ,by (iand ,(abs-one 'anl) ,(abs-one 'anr))) ,(r 4 'anr 'anl)))))
				`(exp (exp ,(cases-ex '(Lsyl anr anlr) '(c d v) (cases-ex '(Lsyl anr anlr) '(s t r)
					(mps 'abw_signedOne `(iand ,(r 3 'anl 'anr) (Lsyl anr ,(up 4))) (r 3 'anr 'anr) `(mpbird (Lsyl abw_signedBy ,v) ,(r 4 'anr 'anr)))))))))
		(theorem F pub abp_divsOne ((W X Y Z U class)) (st numbers #" -> abp_isDivs W X Y Z -> abp_isDivs W X Y U -> Z = U")
			(signed-one 'abw_quoBy (λ (nd nv nr a b) `(Lsyl abw_divOne (iand (iand ,nd (iand ,nv ,nr)) (iand ,a ,b))))))
		(theorem F pub abp_remsOne ((W X Y Z U class)) (st numbers #" -> abp_isRems W X Y Z -> abp_isRems W X Y U -> Z = U")
			(signed-one 'abw_remsBy (λ (nd nv nr a b) (mps 'word_remUnique nd nv nr a b))))
		(theorem F abw_sumOne ((A B C P class)) #"((pNat A /\ pNat B) /\ pNat C) /\ (pAdd A C = P /\ pAdd B C = P) -> A = B" (proof (by lia :cert ((1 -1) (0 1)))))
		(theorem F pub abp_sextOne ((W K X Z U class)) #"yb_bits K Z /\ yb_bits K U -> abp_isSext W K X Z -> abp_isSext W K X U -> Z = U"
			(let ((h (up 4)))
				`(exp (exp ,(split '(Lsyl anr anlr)
					(split '(Lsyl anr anlr) both-ones '(sylc absurd (Lsyl anl anlr) (Lsyl anl anr)))
					(split '(Lsyl anr anlr) '(sylc absurd (Lsyl anl anr) (Lsyl anl anlr))
						`(Lsyl abw_sumOne (iand (iand (iand ,(word 'anl h) ,(word 'anr h)) (La1i word_powNat)) (iand (Lsyl anr anlr) (Lsyl anr anr))))))))))))
