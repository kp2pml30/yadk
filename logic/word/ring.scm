(define-library (logic word ring)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (logic word arith laws) F) logic/word/arith/laws:)
		(prefix (only (logic nat algebra) F) logic/nat/algebra:))
	(export F)
	(begin
		(define F (unit "logic/word/ring"))
		(import-unit F logic/word/arith/laws:F)
		(import-unit F logic/nat/algebra:F)
		(def F words ((M class) (dummy x set)) class #"{x | word_below M x}")
		(def F mod ((T M class) (dummy r z set)) class #"{z | ∃ r (finiteNat r ∧ paRem T M r ∧ z ∈_set r)}")
		(def F add_word ((M class) (dummy x y set)) class #"operation x y (words M) (mod (pAdd x y) M)")
		(def F mul_word ((M class) (dummy x y set)) class #"operation x y (words M) (mod (pMul x y) M)")
		(theorem F words_at ((M class) (a set)) #"a ∈_class words M ↔ finiteNat a ∧ paLT a M"
			'(!! mBeta x (aneqd bFin (Lsyl word_ltCongL (bi2i mSetEq)))))
		(theorem F pub in_words ((M A class)) #"A ∈ words M ↔ pNat A ∧ paLT A M"
			'(ibii
				(!! eex x (iand (Lsyl (!! iex x) (iand (Lsyl anl (Lsyl (bi1i words_at) anr)) anl))
					(mpbid (Lsyl word_ltCongL anl) (Lsyl anr (Lsyl (bi1i words_at) anr)))))
				(imp (!! eex x (exp (Lsyl (!! iex x) (iand (Lsyl anr anl) (Lsyl (bi2i words_at)
					(iand (Lsyl anl anl) (mpbird (Lsyl word_ltCongL (Lsyl anr anl)) anr))))))))))
		(theorem F lt_nat ((G wff) (A M class) (a #"G → pNat A") (l #"G → paLT A M")) #"G → pNat M"
			'(!! opsUse d l (mpbid (Lsyl bNatCong anrr) (sylc pAddNat (anwl (Lsyl pSuccNat a)) (Lsyl indNatCv anrl)))))
		(theorem F mod_eq ((T U M class)) #"T = U → mod T M = mod U M"
			'(!! mAbsCond z (!! exeqd r (aneq1d (aneq2d word_remCongT)))))
		(theorem F mod_at ((G wff) (T M class) (r set) (m #"G → pNat M") (f #"G → finiteNat r") (e #"G → paRem T M r")) #"G → mod T M = r"
			'(mEqTrd (!! mAbsCond z (!! exeqd c (aneq1d (ibid
					(exp (word_uniqueD (anwl m) (Lsyl indNatCv (Lsyl anl anr)) (anwl (Lsyl indNatCv f)) (Lsyl anr anr) (anwl e)))
					(exp (iand (mpbird (Lsyl bFin (Lsyl (bi1i mSetEq) anr)) (anwl f)) (mpbird (Lsyl word_remCongR anr) (anwl e))))))))
				(La1i (ax_mp set_is_set (!! the_set c z)))))
		# X is the word of the natural T
		(def F local rep ((M X T class)) wff #"X ∈ words M ∧ pNat T ∧ word_modEq M X T")
		(theorem F mod_both ((G wff) (T M class) (l #"G → paLT mz M") (t #"G → pNat T")) #"G → paRem T M (mod T M) ∧ rep M (mod T M) T"
			(proof
				(m #"G → pNat M" (lt_nat (La1i pZeroNat) l))
				(is #"G ∧ (finiteNat r ∧ paRem T M r) → mod T M = r" (mod_at (anwl m) anrl anrr))
				(!! opsUse r (Lmpd t (sylc word_remTotal m l))
					(iand (mpbird (Lsyl word_remCongR is) anrr)
						(iand (iand (mpbird (Lsyl mem_congr is) (Lsyl (bi2i in_words) (iand (Lsyl indNatCv anrl) (Lsyl anl anrr)))) (anwl t))
							(mpbird (word_modCongD is (La1i mEqId)) (word_modRem (anwl m) (anwl t) anrr)))))))
		(theorem F pub mod_rem ((T M class)) #"paLT mz M → pNat T → paRem T M (mod T M)" '(exp (Lsyl anl (mod_both anl anr))))
		(theorem F mod_rep ((G wff) (T M class) (l #"G → paLT mz M") (t #"G → pNat T")) #"G → rep M (mod T M) T" '(Lsyl anr (mod_both l t)))
		(theorem F mem_nat ((G wff) (M A class) (a #"G → A ∈ words M")) #"G → pNat A" '(Lsyl anl (Lsyl (bi1i in_words) a)))
		(theorem F mem_lt ((G wff) (M A class) (a #"G → A ∈ words M")) #"G → paLT A M" '(Lsyl anr (Lsyl (bi1i in_words) a)))
		(theorem F mem_mod ((G wff) (M A class) (a #"G → A ∈ words M")) #"G → pNat M" '(lt_nat (mem_nat a) (mem_lt a)))
		(theorem F mem_pos ((G wff) (M A class) (a #"G → A ∈ words M")) #"G → paLT mz M" '(word_posFromBound (mem_nat a) (mem_lt a)))
		(theorem F pub op_add_word ((M A B class)) #"A ∈ words M ∧ B ∈ words M → op (add_word M) A B = mod (pAdd A B) M"
			'(!! op_operation x y (Lsyl anll (mod_rep (mem_pos anl) (sylc pAddNat (mem_nat anl) (mem_nat anr)))) (Lsyl mod_eq (imp pAddEq))))
		(theorem F pub op_mul_word ((M A B class)) #"A ∈ words M ∧ B ∈ words M → op (mul_word M) A B = mod (pMul A B) M"
			'(!! op_operation x y (Lsyl anll (mod_rep (mem_pos anl) (sylc pMulNat (mem_nat anl) (mem_nat anr)))) (Lsyl mod_eq (imp pMulEq))))
		(define (rep-word x) `(Lsyl anll ,x))
		(define (rep-nat x) `(Lsyl anlr ,x))
		(define (rep-mod x) `(Lsyl anr ,x))
		(theorem F rep_self ((G wff) (M A class) (a #"G → A ∈ words M")) #"G → rep M A A"
			'(iand (iand a (mem_nat a)) (word_modRefl (La1i mEqId))))
		(theorem F rep_same ((G wff) (M A B S T class) (a #"G → rep M A S") (b #"G → rep M B T") (e #"G → S = T")) #"G → A = B"
			(proof
				(m #"G → pNat M" (mem_mod (Lsyl anll a)))
				(na #"G → pNat A" (mem_nat (Lsyl anll a)))
				(nb #"G → pNat B" (mem_nat (Lsyl anll b)))
				(st #"G → word_modEq M A T" (word_modTr m na (Lsyl anlr a) (Lsyl anlr b) (Lsyl anr a) (word_modRefl e)))
				(word_canon m na nb (mem_lt (Lsyl anll a)) (mem_lt (Lsyl anll b))
					(word_modTr m na (Lsyl anlr b) nb st (word_modSym (Lsyl anr b))))))
		(theorem F mod_mul ((G wff) (M A B C class) (m #"G → pNat M") (a #"G → pNat A") (b #"G → pNat B") (c #"G → pNat C")
				(e #"G → word_modEq M A B")) #"G → word_modEq M (pMul A C) (pMul B C)"
			(let ((side (λ (k x) `(mEqTrd (Lsyl Taddeq1 (Dmulrass ,k (anwl c) (anwl m)))
							(opsSym (Daddmul (sylc pMulNat ,k (anwl m)) (anwl ,x) (anwl c)))))))
				`(!! word_modElim k l e (word_modI (sylc pMulNat (Lsyl indNatCv (Lsyl anll anr)) (anwl c)) (sylc pMulNat (Lsyl indNatCv (Lsyl anlr anr)) (anwl c))
					(mEqTrd ,(side '(Lsyl indNatCv (Lsyl anll anr)) 'a) (mEqTrd (Lsyl Tmuleq1 anrr)
						(opsSym ,(side '(Lsyl indNatCv (Lsyl anlr anr)) 'b))))))))
		# Both sides of A op B move from words to naturals: A op B to S op B, to B op S, to T op S, to S op T
		(define (both op shift nat com)
			`(:steps
				(m #"G → pNat M" (mem_mod (Lsyl anll a)))
				(na #"G → pNat A" (mem_nat (Lsyl anll a)))
				(nb #"G → pNat B" (mem_nat (Lsyl anll b)))
				(ns #"G → pNat S" (Lsyl anlr a))
				(nt #"G → pNat T" (Lsyl anlr b))
				(ab (sylc ,nat na nb))
				(r (mod_rep (mem_pos (Lsyl anll a)) ab))
				(one (word_modTr m ab (sylc ,nat ns nb) (sylc ,nat nb ns) (,shift m na ns nb (Lsyl anr a)) (word_modRefl (,com ns nb))))
				(two (word_modTr m (sylc ,nat nb ns) (sylc ,nat nt ns) (sylc ,nat ns nt) (,shift m nb nt ns (Lsyl anr b)) (word_modRefl (,com nt ns))))
				(all (word_modTr m ab (sylc ,nat nb ns) (sylc ,nat ns nt) one two))
				(is (Lsyl ,op (iand (Lsyl anll a) (Lsyl anll b))))
				(iand (iand (mpbird (Lsyl mem_congr is) (Lsyl anll r)) (sylc ,nat ns nt))
					(mpbird (word_modCongD is (La1i mEqId)) (word_modTr m (Lsyl anl (Lsyl (bi1i in_words) (Lsyl anll r))) ab (sylc ,nat ns nt) (Lsyl anr r) all)))))
		(theorem F rep_add ((G wff) (M A B S T class) (a #"G → rep M A S") (b #"G → rep M B T")) #"G → rep M (op (add_word M) A B) (pAdd S T)"
			(both 'op_add_word 'word_modShift 'pAddNat 'Daddcom))
		(theorem F rep_mul ((G wff) (M A B S T class) (a #"G → rep M A S") (b #"G → rep M B T")) #"G → rep M (op (mul_word M) A B) (pMul S T)"
			(both 'op_mul_word 'mod_mul 'pMulNat 'Dmulcom))
		(define x '(Lsyl anll anr))
		(define y '(Lsyl anlr anr))
		(define z '(Lsyl anr anr))
		(define (self a) `(rep_self ,a))
		(define (add a b) `(rep_add ,a ,b))
		(define (mul a b) `(rep_mul ,a ,b))
		(define nat3 (map (λ (a) `(mem_nat ,a)) (list x y z)))
		(define (closed3 rep defined) `(iand (Lsyl ,defined (iand ,x ,y)) (Lsyl anll ,rep)))
		(theorem F word_add_defined ((M A B class)) #"A ∈ words M ∧ B ∈ words M → op_defined (add_word M) A B"
			'(!! operation_defined x y (Lsyl anll (mod_rep (mem_pos anl) (sylc pAddNat (mem_nat anl) (mem_nat anr)))) (Lsyl mod_eq (imp pAddEq))))
		(theorem F word_mul_defined ((M A B class)) #"A ∈ words M ∧ B ∈ words M → op_defined (mul_word M) A B"
			'(!! operation_defined x y (Lsyl anll (mod_rep (mem_pos anl) (sylc pMulNat (mem_nat anl) (mem_nat anr)))) (Lsyl mod_eq (imp pMulEq))))
		(theorem F word_add_comm ((M A B class)) #"A ∈ words M ∧ B ∈ words M → op (add_word M) A B = op (add_word M) B A"
			`(rep_same ,(add (self 'anl) (self 'anr)) ,(add (self 'anr) (self 'anl)) (Daddcom (mem_nat anl) (mem_nat anr))))
		(theorem F word_mul_comm ((M A B class)) #"A ∈ words M ∧ B ∈ words M → op (mul_word M) A B = op (mul_word M) B A"
			`(rep_same ,(mul (self 'anl) (self 'anr)) ,(mul (self 'anr) (self 'anl)) (Dmulcom (mem_nat anl) (mem_nat anr))))
		(theorem F pub commutative_add_word ((M class)) #"commutative (words M) (add_word M)" (with-dummies (i j) '(ax_gen (ax_gen word_add_comm))))
		(theorem F pub commutative_mul_word ((M class)) #"commutative (words M) (mul_word M)" (with-dummies (i j) '(ax_gen (ax_gen word_mul_comm))))
		(theorem F zero_word ((G wff) (M class) (l #"G → paLT mz M")) #"G → mz ∈ words M" '(Lsyl (bi2i in_words) (iand (La1i pZeroNat) l)))
		(theorem F one_word ((G wff) (M class) (l #"G → paLT (ms mz) M")) #"G → ms mz ∈ words M"
			'(Lsyl (bi2i in_words) (iand (La1i (ax_mp pZeroNat pSuccNat)) l)))
		(define (all3 p) `(!! iald x (!! iald y (!! iald z (exp ,p)))))
		(theorem F pub monoid_add_word ((M class)) #"paLT mz M → monoid (words M) (add_word M) mz"
			`(iand (iand
					,(all3 `(iand ,(closed3 (add (self x) (self y)) 'word_add_defined)
						(rep_same ,(add (add (self x) (self y)) (self z)) ,(add (self x) (add (self y) (self z))) (Daddass . ,nat3))))
					(zero_word Lid))
				(!! iald x (exp (iand
					(rep_same ,(add (self '(zero_word anl)) (self 'anr)) ,(self 'anr) (Dadd01 (mem_nat anr)))
					(rep_same ,(add (self 'anr) (self '(zero_word anl))) ,(self 'anr) (Dadd02 (mem_nat anr))))))))
		(theorem F pub monoid_mul_word ((M class)) #"paLT (ms mz) M → monoid (words M) (mul_word M) (ms mz)"
			`(iand (iand
					,(all3 `(iand ,(closed3 (mul (self x) (self y)) 'word_mul_defined)
						(rep_same ,(mul (mul (self x) (self y)) (self z)) ,(mul (self x) (mul (self y) (self z))) (Dmulass . ,nat3))))
					(one_word Lid))
				(!! iald x (exp (iand
					(rep_same ,(mul (self '(one_word anl)) (self 'anr)) ,(self 'anr) (Dmul11 (mem_nat anr)))
					(rep_same ,(mul (self 'anr) (self '(one_word anl))) ,(self 'anr) (Dmul12 (mem_nat anr))))))))
		(theorem F pos ((M class)) #"paLT (ms mz) M → paLT mz M" '(word_posFromBound (La1i (ax_mp pZeroNat pSuccNat)) Lid))
		# M is 0, so the word of ms D is the opposite of A where ms A + D = M
		(theorem F rep_mod ((G wff) (M class) (m #"G → pNat M") (l #"G → paLT mz M")) #"G → rep M mz M"
			'(iand (iand (zero_word l) m) (word_modI (La1i (ax_mp pZeroNat pSuccNat)) (La1i pZeroNat)
				(mEqTrd (Dadd02 (sylc pMulNat (La1i (ax_mp pZeroNat pSuccNat)) m)) (mEqTrd (Dmul11 m)
					(opsSym (mEqTrd (Lsyl Taddeq1 (Dmul01 m)) (Dadd01 m))))))))
		(theorem F opposite ((G wff) (M A class) (bound y set) (a #"G → A ∈ words M"))
			#"G → ∃ y (y ∈ words M ∧ op (add_word M) A y = mz ∧ op (add_word M) y A = mz)"
			(proof
				(v #"G ∧ (finiteNat d ∧ pAdd (ms A) d = M) → rep M (mod (ms d) M) (ms d)" (mod_rep (anwl (mem_pos a)) (Lsyl pSuccNat (Lsyl indNatCv anrl))))
				(sum #"G ∧ (finiteNat d ∧ pAdd (ms A) d = M) → pAdd A (ms d) = M"
					(mEqTrd (opsSym (DaddSass (anwl (mem_nat a)) (Lsyl indNatCv anrl))) anrr))
				(is #"G ∧ (finiteNat d ∧ pAdd (ms A) d = M) → op (add_word M) A (mod (ms d) M) = mz"
					(rep_same (rep_add (rep_self (anwl a)) v) (rep_mod (anwl (mem_mod a)) (anwl (mem_pos a))) sum))
				(si #"G ∧ (finiteNat d ∧ pAdd (ms A) d = M) → op (add_word M) (mod (ms d) M) A = mz"
					(mEqTrd (Lsyl word_add_comm (iand (Lsyl anll v) (anwl a))) is))
				(!! opsUse d (mem_lt a) (Lmpd (Lsyl mem_is_set (Lsyl anll v)) (!! eximd y (exp
					(iand (iand (mpbird (Lsyl mem_congr anr) (anwl (Lsyl anll v)))
							(mEqTrd (sylc op_eq (La1i mEqId) anr) (anwl is)))
						(mEqTrd (sylc op_eq anr (La1i mEqId)) (anwl si)))))))))
		(theorem F pub ring_word ((M class)) #"paLT (ms mz) M → ring (words M) (add_word M) mz (mul_word M) (ms mz)"
			(let ((zero '(zero_word (Lsyl pos anl))) (plus '(Lsyl monoid_add_word pos)))
				`(iand
					(iand (iand (iand (iand ,plus (La1i commutative_add_word)) monoid_mul_word)
							,(all3 `(iand
								(rep_same ,(mul (self x) (add (self y) (self z))) ,(add (mul (self x) (self y)) (mul (self x) (self z))) (Dmuladd . ,nat3))
								(rep_same ,(mul (add (self x) (self y)) (self z)) ,(add (mul (self x) (self z)) (mul (self y) (self z))) (Daddmul . ,nat3)))))
						(!! iald x (exp (iand
							(rep_same ,(mul (self zero) (self 'anr)) ,(self zero) (Dmul01 (mem_nat anr)))
							(rep_same ,(mul (self 'anr) (self zero)) ,(self zero) (Dmul02 (mem_nat anr)))))))
					(iand ,plus (!! iald x (exp (!! opposite y anr)))))))))
