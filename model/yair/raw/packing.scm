(define-library (model yair raw packing)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic word lia) lia-nat lia-mul)
		(prefix (only (model yair raw digits) F) model/yair/raw/digits:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/packing"))
		(import-unit F model/yair/raw/digits:F)
		# Group the powers of two by eights
		(define (suc n)
			(cond ((= n 0) '(Teqcom Tb10))
				((even? n) (list 'Tsucb0 (lia-nat (quotient n 2))))
				(else (list 'Teqtr (list 'Tsucb1 (lia-nat (quotient n 2))) (list 'Tb0eq (suc (quotient n 2)))))))
		(define (pow2-num n)
			(if (= n 0) '(Teqtr (ax_mp tu2 word_powZero) (Teqcom Tb10))
				`(Teqtr
					(Teqtr (Teqtr (ax_mp (Teqcom ,(suc (- n 1))) word_powIdx) (ax_mp ,(lia-nat (- n 1)) (ax_mp tu2 word_powSucc)))
						(Tmuleq1 ,(pow2-num (- n 1))))
					,(lia-mul (expt 2 (- n 1)) 2))))
		(theorem F yp_pow_two ((N class)) #"pow2 N = word_pow u2 N" 'mEqId)
		(theorem F yp_pow_eight () #"word_pow u2 u8 = word_mod8" (pow2-num 8))
		(theorem F pub yp_pow ((K class)) #"pNat K → pow2 (pMul u8 K) = word_pow word_mod8 K"
			'(mEqTrd (La1i yp_pow_two) @ mEqTrd (ax_mp tu8 (ax_mp tu2 word_powMul)) (ax_mp yp_pow_eight (ax_mp word_powNat word_powBase))))
		# The first octet has the word itself as quotient
		(theorem F yp_div_one ((x set)) #"finiteNat x → word_div x (ms mz) x"
			(let ((nx '(Lsyl indNatCv anl)))
				`(!! opsUse e (La1i emptySet) @ Lsyl (!! iex e) @ iand
					(iand (Lsyl finiteZero anr) (mpbird (Lsyl word_ltCongL (Lsyl mZeroBridge anr)) (La1i (ax_mp pZeroNat ordLtSuccSelf))))
					(mEqTrd (Lsyl Taddeq2 (Lsyl mZeroBridge anr)) @ mEqTrd
						(Dadd02 (sylc pMulNat ,nx (La1i (ax_mp pZeroNat pSuccNat)))) (Dmul12 ,nx)))))
		(theorem F yp_octet_zero ((x i b set))
			#"finiteNat x ∧ finiteNat b → zEmpty i ∧ paRem x word_mod8 b → yp_digit word_mod8 x i b"
			(proof
				(z #"zEmpty i → word_pow word_mod8 i = ms mz" (mEqTrd (Lsyl word_powIdx mZeroBridge) (La1i (ax_mp word_mod8Nat word_powZero))))
				(d #"finiteNat x ∧ zEmpty i → word_div x (word_pow word_mod8 i) x" (mpbird (Lsyl xDivK (Lsyl z anr)) (Lsyl yp_div_one anl)))
				(n #"finiteNat x → pNat x" indNatCv)
				(m #"finiteNat b → pNat b" indNatCv)
				(a #"pNat b → pNat x → word_div x (word_pow word_mod8 i) x → paRem x word_mod8 b → yp_digit word_mod8 x i b" yp_digit_of)
				(by taut d n m a)))
		(theorem F yp_octet_other ((x b set) (bound i k q set))
			#"finiteNat i ∧ finiteNat b → finiteNat k ∧ finiteNat q ∧ word_power word_mod8 i k ∧ word_div x k q ∧ paRem q word_mod8 b → yp_digit word_mod8 x i b"
			(proof
				(h #"pNat i → j = i → word_power word_mod8 j k → word_pow word_mod8 i = k" (ax_mp word_mod8Nat (!! word_powAt k j)))
				(c #"j = i → (word_power word_mod8 j k ↔ word_power word_mod8 i k)" (Lsyl word_powerIndex (bi1i mSetEq)))
				(f #"pNat i ∧ word_power word_mod8 i k ∧ (finiteNat j ∧ j = i) → word_pow word_mod8 i = k" (by taut h c))
				(e #"pNat i ∧ word_power word_mod8 i k → word_pow word_mod8 i = k" (!! opsUseNat j anl f))
				(v #"word_pow word_mod8 i = k → (word_div x (word_pow word_mod8 i) q ↔ word_div x k q)" xDivK)
				(n #"finiteNat i → pNat i" indNatCv)
				(m #"finiteNat b → pNat b" indNatCv)
				(r #"finiteNat q → pNat q" indNatCv)
				(a #"pNat b → pNat q → word_div x (word_pow word_mod8 i) q → paRem q word_mod8 b → yp_digit word_mod8 x i b" yp_digit_of)
				(by taut e v n m r a)))
		(theorem F yp_octet_digit_at ((x b set) (bound i set)) #"word_octet x i b → yp_digit word_mod8 x i b"
			(proof
				(z #"finiteNat x ∧ finiteNat b → zEmpty i ∧ paRem x word_mod8 b → yp_digit word_mod8 x i b" yp_octet_zero)
				(a #"finiteNat i ∧ finiteNat b → ∃ k ∃ q (finiteNat k ∧ finiteNat q ∧ word_power word_mod8 i k ∧ word_div x k q ∧ paRem q word_mod8 b) → yp_digit word_mod8 x i b" (!! opsElim k (!! opsElim q (!! yp_octet_other i k q))))
				(w #"word_octet x i b → finiteNat x ∧ finiteNat i ∧ finiteNat b ∧ ((zEmpty i ∧ paRem x word_mod8 b) ∨ (¬ zEmpty i ∧ ∃ k ∃ q (finiteNat k ∧ finiteNat q ∧ word_power word_mod8 i k ∧ word_div x k q ∧ paRem q word_mod8 b)))" Lid)
				(by taut z a w)))
		(theorem F yp_octet_digit ((x i b set)) #"word_octet x i b → yp_digit word_mod8 x i b"
			(proof
				(h #"T. → ∀ j (word_octet x j b → yp_digit word_mod8 x j b)" (La1i (!! ax_gen j (!! yp_octet_digit_at j))))
				(r #"T. → word_octet x i b → yp_digit word_mod8 x i b" (by inst h i))
				(ax_mp tru r)))
		(theorem F yp_octet_some ((x set) (bound i b set)) #"pNat x ∧ pNat i → ∃ b word_octet x i b"
			'(Lsyl (!! xOctet i b) (iand (Lsyl lit_fin anl) (Lsyl lit_fin anr))))
		(theorem F yp_digit_octet ((x d set) (bound i set)) #"pNat x ∧ pNat i → yp_digit word_mod8 x i d → word_octet x i d"
			(proof
				(a #"word_octet x i b → yp_digit word_mod8 x i b" yp_octet_digit)
				(u #"yp_digit word_mod8 x i d → yp_digit word_mod8 x i b → d = b" (ax_mp word_mod8Nat yp_digit_one))
				(c #"d = b → (word_octet x i d ↔ word_octet x i b)" (by subst))
				(f #"word_octet x i b → yp_digit word_mod8 x i d → word_octet x i d" (by taut a u c))
				(Lsyl (!! eex b f) (!! yp_octet_some i b))))
		(theorem F yp_bytes_source ((K Z class) (bound i d set)) #"bytes_seq Z K → ∀ i (word_below K i → ∃ d (word_below word_mod8 d ∧ bytes_at Z i d))"
			(proof
				(s #"bytes_seq Z K ↔ seq_of Z K seq_octets" seq_bytes)
				(a #"seq_of Z K seq_octets → bytes_at Z i d → word_below K i ∧ d ∈_class seq_octets" seq_bound)
				(b #"d ∈_class seq_octets ↔ word_below word_mod8 d" seq_octetsAt)
				(f #"bytes_seq Z K → bytes_at Z i d → word_below word_mod8 d ∧ bytes_at Z i d" (by taut s a b))
				(g #"bytes_seq Z K → ∃ d bytes_at Z i d → ∃ d (word_below word_mod8 d ∧ bytes_at Z i d)" (!! eximd d f))
				(v #"seq_of Z K seq_octets → word_below K i → ∃ d bytes_at Z i d" (!! seq_total d))
				(h #"bytes_seq Z K → word_below K i → ∃ d (word_below word_mod8 d ∧ bytes_at Z i d)" (by taut s v g))
				(!! iald i h)))
		# At every index, the chosen digit is the only octet in either sequence
		(theorem F yp_same_at ((M N K class) (i b set) (bound d set))
			#"seq_of M K seq_octets ∧ seq_of N K seq_octets → (word_below K i → ∃ d (bytes_at M i d ∧ bytes_at N i d)) → (bytes_at M i b ↔ bytes_at N i b)"
			(proof
				(a #"seq_of M K seq_octets → bytes_at M i b → word_below K i ∧ b ∈_class seq_octets" seq_bound)
				(c #"seq_of N K seq_octets → bytes_at N i b → word_below K i ∧ b ∈_class seq_octets" seq_bound)
				(u #"seq_of M K seq_octets → bytes_at M i b → bytes_at M i d → b =s d" seq_unique)
				(v #"seq_of N K seq_octets → bytes_at N i b → bytes_at N i d → b =s d" seq_unique)
				(e #"b = d ↔ b =s d" mSetEq)
				(l #"b = d → (bytes_at M i b ↔ bytes_at M i d)" (by subst))
				(r #"b = d → (bytes_at N i b ↔ bytes_at N i d)" (by subst))
				(f #"seq_of M K seq_octets ∧ seq_of N K seq_octets → bytes_at M i d ∧ bytes_at N i d → (bytes_at M i b ↔ bytes_at N i b)" (by taut u v e l r))
				(g #"seq_of M K seq_octets ∧ seq_of N K seq_octets → ∃ d (bytes_at M i d ∧ bytes_at N i d) → (bytes_at M i b ↔ bytes_at N i b)" (!! opsElim d f))
				(by taut a c g)))
		(theorem F yp_packed ((Z K class) (x set)) #"pNat K ∧ bytes_seq Z K → word_below (word_pow word_mod8 K) x ∧ yp_part word_mod8 K Z x → mem_raw_le K x = Z"
			(proof
				(n #"word_below (word_pow word_mod8 K) x → pNat x" (word_belowNat Lid))
				(m #"word_below K i → pNat i" (word_belowNat Lid))
				(d1 #"pNat x ∧ pNat i → yp_digit word_mod8 x i d → word_octet x i d" (!! yp_digit_octet i))
				(a #"bytes_at (mem_raw_le K x) i d ↔ word_below K i ∧ word_octet x i d" yq_word_at)
				(f #"pNat x ∧ word_below K i → bytes_at Z i d ∧ yp_digit word_mod8 x i d → bytes_at (mem_raw_le K x) i d ∧ bytes_at Z i d" (by taut m d1 a))
				(g #"pNat x ∧ word_below K i → ∃ d (bytes_at Z i d ∧ yp_digit word_mod8 x i d) → ∃ d (bytes_at (mem_raw_le K x) i d ∧ bytes_at Z i d)" (!! eximd d f))
				(p #"yp_part word_mod8 K Z x → word_below K i → ∃ d (bytes_at Z i d ∧ yp_digit word_mod8 x i d)" (!! yp_part_at d))
				(s #"bytes_seq Z K ↔ seq_of Z K seq_octets" seq_bytes)
				(w #"pNat K ∧ pNat x → seq_of (mem_raw_le K x) K seq_octets" (Lsyl (bi1i seq_bytes) yq_word_seq))
				(u #"seq_of (mem_raw_le K x) K seq_octets ∧ seq_of Z K seq_octets → (word_below K i → ∃ d (bytes_at (mem_raw_le K x) i d ∧ bytes_at Z i d)) → (bytes_at (mem_raw_le K x) i b ↔ bytes_at Z i b)" (!! yp_same_at d))
				(h #"pNat K ∧ bytes_seq Z K ∧ (word_below (word_pow word_mod8 K) x ∧ yp_part word_mod8 K Z x) → (bytes_at (mem_raw_le K x) i b ↔ bytes_at Z i b)" (by taut n g p s w u))
				(t #"pNat K ∧ bytes_seq Z K ∧ (word_below (word_pow word_mod8 K) x ∧ yp_part word_mod8 K Z x) → ∀ i ∀ b (bytes_at (mem_raw_le K x) i b ↔ bytes_at Z i b)" (!! iald i (!! iald b h)))
				(r #"seq_of (mem_raw_le K x) K seq_octets → seq_of Z K seq_octets → (∀ i ∀ b (bytes_at (mem_raw_le K x) i b ↔ bytes_at Z i b)) → mem_raw_le K x = Z" (!! seq_ext i b))
				(by taut n s w t r)))
		(theorem F pub yp_pack ((K Z class) (bound x set)) #"pNat K → bytes_seq Z K → ∃ x (word_below (word_pow word_mod8 K) x ∧ mem_raw_le K x = Z)"
			(proof
				(s #"bytes_seq Z K → yp_source word_mod8 K Z" (!! yp_bytes_source i d))
				(d1 #"pNat K → yp_source word_mod8 K Z → ∃ x (word_below (word_pow word_mod8 K) x ∧ yp_part word_mod8 K Z x)" (ax_mp word_mod8Nat (!! yp_digits i d x j e)))
				(f #"pNat K ∧ bytes_seq Z K → word_below (word_pow word_mod8 K) x ∧ yp_part word_mod8 K Z x → mem_raw_le K x = Z" yp_packed)
				(h #"pNat K ∧ bytes_seq Z K → word_below (word_pow word_mod8 K) x ∧ yp_part word_mod8 K Z x → word_below (word_pow word_mod8 K) x ∧ mem_raw_le K x = Z" (by taut f))
				(g #"pNat K ∧ bytes_seq Z K → ∃ x (word_below (word_pow word_mod8 K) x ∧ yp_part word_mod8 K Z x) → ∃ x (word_below (word_pow word_mod8 K) x ∧ mem_raw_le K x = Z)" (!! eximd x h))
				(by taut s d1 g)))
	))
