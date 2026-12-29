# Naturals: multiples keep the order, and a factor that isn't 0 can be cancelled
(define-library (logic word multiple)
	(import (owl toplevel)
		(core file)
		(prefix (only (logic word polynomial) F) logic/word/polynomial:))
	(export F)
	(begin
		(define F (unit "logic/word/multiple"))
		(import-unit F logic/word/polynomial:F)
		(theorem F sum_zero ((G wff) (M D class) (m #"G → pNat M") (d #"G → pNat D") (e #"G → pAdd M D = mz")) #"G → M = mz"
			(proof
				(pos #"G ∧ ¬ M = mz → paLT mz mz"
					(!! opsUse k (sylc ordNonzero (anwl m) anr)
						(word_ltI (sylc pAddNat (Lsyl indNatCv anrl) (anwll d))
							(mEqTrd (opsSym (Daddass (La1i (ax_mp pZeroNat pSuccNat)) (Lsyl indNatCv anrl) (anwll d)))
								(mEqTrd (Lsyl Taddeq1 anrr) (anwll e))))))
				(Lmpd (La1i (ax_mp pZeroNat ordIrrefl)) (con1d (exp pos)))))
		(theorem F zero_of_mul ((G wff) (K M class) (k #"G → pNat K") (m #"G → pNat M") (n #"G → ¬ M = mz") (e #"G → pMul K M = mz")) #"G → K = mz"
			(proof
				(hm #"G ∧ (finiteNat j ∧ K = ms j) → pNat M" (anwl m))
				(out #"G ∧ (finiteNat j ∧ K = ms j) → pMul (ms j) M = pAdd M (pMul j M)" (by poly))
				(no #"G ∧ (finiteNat j ∧ K = ms j) → K = mz"
					(sylc absurd (anwl n) (sum_zero hm (sylc pMulNat (Lsyl indNatCv anrl) hm)
						(mEqTrd (opsSym out) (mEqTrd (Lsyl Tmuleq1 (opsSym anrr)) (anwl e))))))
				(Lmpd (Lsyl word_splitNat k) (eord idd (Lcom12 (!! eex j (expcom no)))))))
		(theorem F mul_cancel_le ((G wff) (X Y M class) (y #"G → pNat Y") (m #"G → pNat M") (n #"G → ¬ M = mz")
				(e #"G → pMul X M = pMul Y M") (l #"G → word_le Y X")) #"G → X = Y"
			(proof
				(hy #"G ∧ (finiteNat k ∧ pAdd Y k = X) → pNat Y" (anwl y))
				(hm #"G ∧ (finiteNat k ∧ pAdd Y k = X) → pNat M" (anwl m))
				(out #"G ∧ (finiteNat k ∧ pAdd Y k = X) → pMul (pAdd Y k) M = pAdd (pMul Y M) (pMul k M)" (by poly))
				(add0 #"G ∧ (finiteNat k ∧ pAdd Y k = X) → pAdd (pMul Y M) mz = pMul Y M" (by poly))
				(s #"G ∧ (finiteNat k ∧ pAdd Y k = X) → pAdd (pMul Y M) (pMul k M) = pAdd (pMul Y M) mz"
					(mEqTrd (opsSym out) (mEqTrd (Lsyl Tmuleq1 anrr) (mEqTrd (anwl e) (opsSym add0)))))
				(kz #"G ∧ (finiteNat k ∧ pAdd Y k = X) → k = mz"
					(zero_of_mul (Lsyl indNatCv anrl) hm (anwl n)
						(Lmpd s (Lmpd (sylc pMulNat hy hm) (sylc word_cancel (sylc pMulNat (Lsyl indNatCv anrl) hm) (La1i pZeroNat))))))
				(!! opsUse k l (mEqTrd (opsSym anrr) (mEqTrd (Lsyl Taddeq2 kz) (Dadd02 hy))))))
		(theorem F mul_cancel ((G wff) (X Y M class) (x #"G → pNat X") (y #"G → pNat Y") (m #"G → pNat M") (n #"G → ¬ M = mz")
				(e #"G → pMul X M = pMul Y M")) #"G → X = Y"
			'(Lmpd (sylc word_cmpLe x y) (eord (exp (mul_cancel_le (anwl y) (anwl m) (anwl n) (anwl e) anr))
				(exp (opsSym (mul_cancel_le (anwl x) (anwl m) (anwl n) (opsSym (anwl e)) anr))))))
		(theorem F eq_of_le ((G wff) (X Y class) (y #"G → pNat Y") (l #"G → word_le Y X") (n #"G → ¬ paLT Y X")) #"G → X = Y"
			(proof
				(z #"(G ∧ (finiteNat k ∧ pAdd Y k = X)) ∧ k = mz → X = Y"
					(mEqTrd (opsSym (anwl anrr)) (mEqTrd (Lsyl Taddeq2 anr) (Dadd02 (anwll y)))))
				(s #"(G ∧ (finiteNat k ∧ pAdd Y k = X)) ∧ (finiteNat j ∧ k = ms j) → X = Y"
					(sylc absurd (anwll n) (word_ltI (Lsyl indNatCv anrl)
						(mEqTrd (DaddSass (anwll y) (Lsyl indNatCv anrl)) (mEqTrd (Lsyl Taddeq2 (opsSym anrr)) (anwl anrr))))))
				(!! opsUse k l (Lmpd (Lsyl word_splitNat (Lsyl indNatCv anrl)) (eord (exp z) (Lcom12 (!! eex j (expcom s))))))))
		(theorem F eq_of_not_lt ((G wff) (X Y class) (x #"G → pNat X") (y #"G → pNat Y") (a #"G → ¬ paLT X Y") (b #"G → ¬ paLT Y X")) #"G → X = Y"
			'(Lmpd (sylc word_cmpLe x y) (eord (exp (eq_of_le (anwl y) anr (anwl b))) (exp (opsSym (eq_of_le (anwl x) anr (anwl a)))))))
		(theorem F lt_step ((G wff) (X Y Z class) (x #"G → pNat X") (y #"G → pNat Y") (z #"G → pNat Z") (a #"G → paLT X Y") (b #"G → paLT Y (ms Z)"))
			#"G → paLT X Z"
			'(mpbid (sylc ordSucc x z) (Lmpd (sylc ordSuccBound x a)
				(eord (exp (mpbird (Lsyl word_ltCongL anr) (anwl b))) (exp (Lmpd (anwl b) (sylc ordTrans (Lsyl pSuccNat (anwl x)) anr)))))))
		(theorem F one_nat () #"pNat (ms mz)" '(ax_mp pZeroNat pSuccNat))
		(theorem F one_ne () #"¬ ms mz = mz" '(ax_mp pZeroNat pPeano1))
		(theorem F mul_ne ((G wff) (B D class) (b #"G → pNat B") (nb #"G → ¬ B = mz") (d #"G → pNat D") (nd #"G → ¬ D = mz")) #"G → ¬ pMul B D = mz"
			'(Lmpd nb (con3d (exp (zero_of_mul (anwl b) (anwl d) (anwl nd) anr)))))
		(theorem F lt_eq ((G wff) (A B C D class) (a #"G → A = C") (b #"G → B = D")) #"G → (paLT A B ↔ paLT C D)"
			'(bitrd (Lsyl word_ltCongL a) (Lsyl ordLtCongR b)))
		(theorem F lt_mul ((G wff) (X Y M class) (x #"G → pNat X") (m #"G → pNat M") (n #"G → ¬ M = mz") (l #"G → paLT X Y")) #"G → paLT (pMul X M) (pMul Y M)"
			(proof
				(hx #"(G ∧ (finiteNat d ∧ pAdd (ms X) d = Y)) ∧ (finiteNat j ∧ M = ms j) → pNat X" (anwll x))
				(hm #"(G ∧ (finiteNat d ∧ pAdd (ms X) d = Y)) ∧ (finiteNat j ∧ M = ms j) → pNat M" (anwll m))
				(hd #"(G ∧ (finiteNat d ∧ pAdd (ms X) d = Y)) ∧ (finiteNat j ∧ M = ms j) → pNat d" (Lsyl indNatCv (Lsyl anrl anl)))
				(hj #"(G ∧ (finiteNat d ∧ pAdd (ms X) d = Y)) ∧ (finiteNat j ∧ M = ms j) → pNat j" (Lsyl indNatCv anrl))
				(s1 #"(G ∧ (finiteNat d ∧ pAdd (ms X) d = Y)) ∧ (finiteNat j ∧ M = ms j) → pAdd (ms (pMul X M)) (pAdd j (pMul d M)) = pAdd (pMul X M) (pAdd (ms j) (pMul d M))" (by poly))
				(s2 #"(G ∧ (finiteNat d ∧ pAdd (ms X) d = Y)) ∧ (finiteNat j ∧ M = ms j) → pAdd (pMul X M) (pAdd M (pMul d M)) = pMul (pAdd (ms X) d) M" (by poly))
				(s #"(G ∧ (finiteNat d ∧ pAdd (ms X) d = Y)) ∧ (finiteNat j ∧ M = ms j) → paLT (pMul X M) (pMul Y M)"
					(word_ltI (sylc pAddNat hj (sylc pMulNat hd hm))
						(mEqTrd s1 (mEqTrd (Lsyl Taddeq2 (Lsyl Taddeq1 (opsSym anrr))) (mEqTrd s2 (Lsyl Tmuleq1 (Lsyl anrr anl)))))))
				(!! opsUse d l (Lmpd (Lsyl word_splitNat (anwl m)) (eord (exp (sylc absurd (anwll n) anr)) (Lcom12 (!! eex j (expcom s))))))))
		(theorem F not_lt_add ((G wff) (X K class) (x #"G → pNat X") (k #"G → pNat K")) #"G → ¬ paLT (pAdd X K) X" (proof (by lia)))
		(theorem F lt_cancel ((G wff) (X Y M class) (x #"G → pNat X") (y #"G → pNat Y") (m #"G → pNat M") (l #"G → paLT (pMul X M) (pMul Y M)")) #"G → paLT X Y"
			(proof
				(hy #"(G ∧ word_le Y X) ∧ (finiteNat k ∧ pAdd Y k = X) → pNat Y" (anwll y))
				(hm #"(G ∧ word_le Y X) ∧ (finiteNat k ∧ pAdd Y k = X) → pNat M" (anwll m))
				(o #"(G ∧ word_le Y X) ∧ (finiteNat k ∧ pAdd Y k = X) → pMul (pAdd Y k) M = pAdd (pMul Y M) (pMul k M)" (by poly))
				(b #"(G ∧ word_le Y X) ∧ (finiteNat k ∧ pAdd Y k = X) → paLT (pAdd (pMul Y M) (pMul k M)) (pMul Y M)"
					(mpbid (Lsyl word_ltCongL (mEqTrd (Lsyl Tmuleq1 (opsSym anrr)) o)) (anwll l)))
				(s #"(G ∧ word_le Y X) ∧ (finiteNat k ∧ pAdd Y k = X) → paLT X Y"
					(sylc absurd (not_lt_add (sylc pMulNat hy hm) (sylc pMulNat (Lsyl indNatCv anrl) hm)) b))
				(Lmpd (sylc word_compare x y) (eord (exp (!! opsUse k anr s)) idd))))
		(theorem F lt_mul_iff ((G wff) (X Y M class) (x #"G → pNat X") (y #"G → pNat Y") (m #"G → pNat M") (n #"G → ¬ M = mz")) #"G → (paLT X Y ↔ paLT (pMul X M) (pMul Y M))"
			'(ibid (exp (lt_mul (anwl x) (anwl m) (anwl n) anr)) (exp (lt_cancel (anwl x) (anwl y) (anwl m) anr))))
		(theorem F lt_add_nat ((G wff) (X K class) (x #"G → pNat X") (k #"G → pNat K") (n #"G → ¬ K = mz")) #"G → paLT X (pAdd X K)"
			(proof
				(s #"G ∧ (finiteNat j ∧ K = ms j) → paLT X (pAdd X K)"
					(word_ltI (Lsyl indNatCv anrl) (mEqTrd (DaddSass (anwl x) (Lsyl indNatCv anrl)) (Lsyl Taddeq2 (opsSym anrr)))))
				(Lmpd (Lsyl word_splitNat k) (eord (exp (sylc absurd (anwl n) anr)) (Lcom12 (!! eex j (expcom s)))))))))
