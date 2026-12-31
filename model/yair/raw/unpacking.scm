(define-library (model yair raw unpacking)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw packing) F) model/yair/raw/packing:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/unpacking"))
		(import-unit F model/yair/raw/packing:F)
		# If X = Q K + r and Q = A B + D, then X = A (K B) + (D K + r)
		(theorem F yp_expand ((G wff) (X Q K B R A D class) (nk #"G → pNat K") (nb #"G → pNat B") (nr #"G → pNat R") (na #"G → pNat A") (nd #"G → pNat D")
				(e #"G → pAdd (pMul Q K) R = X") (q #"G → pAdd (pMul A B) D = Q"))
			#"G → X = pAdd (pMul A (pMul K B)) (pAdd (pMul D K) R)"
			'(mEqTrd (opsSym e) @ mEqTrd (Lsyl Taddeq1 (Lsyl Tmuleq1 (opsSym q))) @ mEqTrd
				(word_mulSum nk nr (sylc pMulNat na nb) nd)
				(Lsyl Taddeq1 @ mEqTrd (Dmulass na nb nk) (Tmuleq2d (Dmulcom nb nk)))))
		# Equal remainders mod K and equal next digits give equality mod K B
		(theorem F yp_digit_mod
			((G wff) (X Y K Q R B D class) (nx #"G → pNat X") (ny #"G → pNat Y") (nk #"G → pNat K") (nq #"G → pNat Q")
				(nr #"G → pNat R") (nb #"G → pNat B") (nd #"G → pNat D") (dx #"G → word_div X K Q") (dy #"G → word_div Y K R")
				(rx #"G → paRem Q B D") (ry #"G → paRem R B D") (m #"G → word_modEq K X Y"))
			#"G → word_modEq (pMul K B) X Y"
			(proof
				(h #"G ∧ (finiteNat r ∧ paLT r K ∧ pAdd (pMul Q K) r = X) ∧ (finiteNat s ∧ paLT s K ∧ pAdd (pMul R K) s = Y) → r = s"
					(word_canon (anwll nk) (Lsyl indNatCv (Lsyl anll anlr)) (Lsyl indNatCv (Lsyl anll anr)) (Lsyl anlr anlr) (Lsyl anlr anr)
						(word_modTr (anwll nk) (Lsyl indNatCv (Lsyl anll anlr)) (anwll nx) (Lsyl indNatCv (Lsyl anll anr))
							(word_modRem (anwll nk) (anwll nx) (iand (Lsyl anlr anlr) (word_quoI (anwll nq) (Lsyl anr anlr))))
							(word_modTr (anwll nk) (anwll nx) (anwll ny) (Lsyl indNatCv (Lsyl anll anr)) (anwll m)
								(word_modSym (word_modRem (anwll nk) (anwll ny) (iand (Lsyl anlr anr) (word_quoI (anwll nr) anrr))))))))
				(f #"G ∧ (finiteNat r ∧ paLT r K ∧ pAdd (pMul Q K) r = X) ∧ (finiteNat s ∧ paLT s K ∧ pAdd (pMul R K) s = Y) ∧ (finiteNat a ∧ pAdd (pMul a B) D = Q) ∧ (finiteNat c ∧ pAdd (pMul c B) D = R) → word_modEq (pMul K B) X Y"
					(word_modI (Lsyl indNatCv anrl) (Lsyl indNatCv (Lsyl anl anlr)) (mEqTrd
						(Lsyl Taddeq2 (yp_expand (anw4l nk) (anw4l nb) (Lsyl indNatCv (Lsyl anll an3lr)) (Lsyl indNatCv (Lsyl anl anlr)) (anw4l nd) (Lsyl anr an3lr) (Lsyl anr anlr)))
						(mEqTrd (Daddlass (sylc pMulNat (Lsyl indNatCv anrl) (sylc pMulNat (anw4l nk) (anw4l nb)))
							(sylc pMulNat (Lsyl indNatCv (Lsyl anl anlr)) (sylc pMulNat (anw4l nk) (anw4l nb)))
							(sylc pAddNat (sylc pMulNat (anw4l nd) (anw4l nk)) (Lsyl indNatCv (Lsyl anll an3lr))))
							(Lsyl Taddeq2 (mEqTrd (Lsyl Taddeq2 (Lsyl Taddeq2 (anwll h))) (opsSym (yp_expand (anw4l nk) (anw4l nb) (Lsyl indNatCv (Lsyl anll anllr)) (Lsyl indNatCv anrl) (anw4l nd) (Lsyl anr anllr) anrr))))))))
				(!! opsUse r dx (!! opsUse s (anwl dy) (!! opsUse a (Lsyl anr (anwll rx)) (!! opsUse c (Lsyl anr (anw3l ry)) f))))))
		(def F local yp_common ((B K X Y class) (dummy i d set)) wff
			#"∀ i (word_below K i → ∃ d (yp_digit B X i d ∧ yp_digit B Y i d))")
		(theorem F yp_common_at ((B K X Y class) (i set) (bound d set))
			#"yp_common B K X Y → word_below K i → ∃ d (yp_digit B X i d ∧ yp_digit B Y i d)"
			(proof (h #"yp_common B K X Y → ∀ j (word_below K j → ∃ d (yp_digit B X j d ∧ yp_digit B Y j d))" Lid) (by inst h i)))
		(theorem F yp_common_before ((B K X Y class)) #"pNat K → yp_common B (ms K) X Y → yp_common B K X Y"
			(proof
				(a #"yp_common B (ms K) X Y → word_below (ms K) i → ∃ d (yp_digit B X i d ∧ yp_digit B Y i d)" (!! yp_common_at d))
				(n #"word_below K i → pNat i" (word_belowNat Lid))
				(l #"pNat K → paLT K (ms K)" ordLtSuccSelf)
				(t #"pNat i → paLT i K → paLT K (ms K) → paLT i (ms K)" ordTrans)
				(f #"pNat K ∧ yp_common B (ms K) X Y → word_below K i → ∃ d (yp_digit B X i d ∧ yp_digit B Y i d)" (by taut a n l t (word_below K i) (word_below (ms K) i)))
				(exp (!! iald i f))))
		(theorem F yp_common_step ((B K X Y D class))
			#"pNat B ∧ pNat X ∧ pNat Y ∧ pNat K ∧ word_modEq (word_pow B K) X Y → yp_digit B X K D ∧ yp_digit B Y K D → word_modEq (word_pow B (ms K)) X Y"
			(proof
				(x1 #"yp_digit B X K D → pNat D ∧ paLT D B ∧ ∃ q (pNat q ∧ word_div X (word_pow B K) q ∧ paRem q B D)" Lid)
				(y1 #"yp_digit B Y K D → pNat D ∧ paLT D B ∧ ∃ r (pNat r ∧ word_div Y (word_pow B K) r ∧ paRem r B D)" Lid)
				(f #"pNat B ∧ pNat X ∧ pNat Y ∧ pNat D ∧ word_modEq (word_pow B K) X Y ∧ (pNat q ∧ word_div X (word_pow B K) q ∧ paRem q B D) ∧ (pNat r ∧ word_div Y (word_pow B K) r ∧ paRem r B D) → word_modEq (pMul (word_pow B K) B) X Y"
					(yp_digit_mod (anwll an3lr) (anwll anllr) (La1i word_powNat) (Lsyl anll anlr) (Lsyl anll anr) (anwll an4l) (anwll anlr) (Lsyl anlr anlr) (Lsyl anlr anr) (Lsyl anr anlr) anrr anllr))
				(g #"pNat B ∧ pNat X ∧ pNat Y ∧ pNat D ∧ word_modEq (word_pow B K) X Y → ∃ q (pNat q ∧ word_div X (word_pow B K) q ∧ paRem q B D) → ∃ r (pNat r ∧ word_div Y (word_pow B K) r ∧ paRem r B D) → word_modEq (pMul (word_pow B K) B) X Y" (!! opsElim q (exp (!! opsElim r (exp f)))))
				(s #"pNat B → pNat K → word_pow B (ms K) = pMul (word_pow B K) B" word_powSucc)
				(c #"word_pow B (ms K) = pMul (word_pow B K) B → (word_modEq (word_pow B (ms K)) X Y ↔ word_modEq (pMul (word_pow B K) B) X Y)" (by congr))
				(by taut x1 y1 g s c)))
		(theorem F yp_common_zero ((B X Y class)) #"pNat B ∧ pNat X ∧ pNat Y → yp_common B mz X Y → word_modEq (word_pow B mz) X Y"
			(proof
				(h #"pNat B ∧ pNat X ∧ pNat Y → pMul Y (word_pow B mz) = Y" (mEqTrd (Tmuleq2d (Lsyl word_powZero anll)) (Dmul12 anr)))
				(j #"pNat B ∧ pNat X ∧ pNat Y → pMul X (word_pow B mz) = X" (mEqTrd (Tmuleq2d (Lsyl word_powZero anll)) (Dmul12 anlr)))
				(m #"pNat B ∧ pNat X ∧ pNat Y → word_modEq (word_pow B mz) X Y" (word_modI anr anlr (mEqTrd (Lsyl Taddeq1 h) (mEqTrd (Daddcom anr anlr) (opsSym (Lsyl Taddeq1 j))))))
				(by taut m)))
		(theorem F yp_common_succ ((B X Y class) (k set)) #"pNat B ∧ pNat X ∧ pNat Y ∧ pNat k → (yp_common B k X Y → word_modEq (word_pow B k) X Y) → yp_common B (ms k) X Y → word_modEq (word_pow B (ms k)) X Y"
			(proof
				(a #"yp_common B (ms k) X Y → word_below (ms k) k → ∃ d (yp_digit B X k d ∧ yp_digit B Y k d)" (!! yp_common_at d))
				(l #"pNat k → word_below (ms k) k" (iand lit_fin ordLtSuccSelf))
				(b #"pNat k → yp_common B (ms k) X Y → yp_common B k X Y" yp_common_before)
				(s #"pNat B ∧ pNat X ∧ pNat Y ∧ pNat k ∧ word_modEq (word_pow B k) X Y → ∃ d (yp_digit B X k d ∧ yp_digit B Y k d) → word_modEq (word_pow B (ms k)) X Y" (!! opsElim d yp_common_step))
				(by taut a l b s)))
		(theorem F yp_common_congr ((B X Y K J class))
			#"K = J → ((yp_common B K X Y → word_modEq (word_pow B K) X Y) ↔ (yp_common B J X Y → word_modEq (word_pow B J) X Y))" (proof (by congr)))
		(theorem F yp_common_mod ((B K X Y class)) #"pNat B ∧ pNat X ∧ pNat Y → pNat K → yp_common B K X Y → word_modEq (word_pow B K) X Y"
			'(!! interpIndD u v yp_common_congr yp_common_congr yp_common_congr yp_common_congr yp_common_zero yp_common_succ))
		(theorem F yp_common_eq ((B K X Y class))
			#"pNat B ∧ pNat K → pNat X ∧ paLT X (word_pow B K) → pNat Y ∧ paLT Y (word_pow B K) → yp_common B K X Y → X = Y"
			(proof
				(m #"pNat B ∧ pNat X ∧ pNat Y → pNat K → yp_common B K X Y → word_modEq (word_pow B K) X Y" yp_common_mod)
				(e #"(pNat X ∧ paLT X (word_pow B K)) ∧ (pNat Y ∧ paLT Y (word_pow B K)) ∧ word_modEq (word_pow B K) X Y → X = Y" (word_canon (La1i word_powNat) (Lsyl anl anll) (Lsyl anl anlr) (Lsyl anr anll) (Lsyl anr anlr) anr))
				(by taut m e)))
		# Equal representations have a common digit at each place
		(theorem F yp_le_common ((K class) (x y set)) #"pNat K ∧ pNat x → mem_raw_le K x = mem_raw_le K y → yp_common word_mod8 K x y"
			(proof
				(s #"pNat K ∧ pNat x → seq_of (mem_raw_le K x) K seq_octets" (Lsyl (bi1i seq_bytes) yq_word_seq))
				(t #"seq_of (mem_raw_le K x) K seq_octets → word_below K i → ∃ d bytes_at (mem_raw_le K x) i d" (!! seq_total d))
				(c #"mem_raw_le K x = mem_raw_le K y → (bytes_at (mem_raw_le K x) i d ↔ bytes_at (mem_raw_le K y) i d)" seq_edgeCong)
				(a #"bytes_at (mem_raw_le K x) i d ↔ word_below K i ∧ word_octet x i d" yq_word_at)
				(b #"bytes_at (mem_raw_le K y) i d ↔ word_below K i ∧ word_octet y i d" yq_word_at)
				(l #"word_octet x i d → yp_digit word_mod8 x i d" yp_octet_digit)
				(r #"word_octet y i d → yp_digit word_mod8 y i d" yp_octet_digit)
				(f #"mem_raw_le K x = mem_raw_le K y → bytes_at (mem_raw_le K x) i d → yp_digit word_mod8 x i d ∧ yp_digit word_mod8 y i d" (by taut c a b l r))
				(g #"mem_raw_le K x = mem_raw_le K y → ∃ d bytes_at (mem_raw_le K x) i d → ∃ d (yp_digit word_mod8 x i d ∧ yp_digit word_mod8 y i d)" (!! eximd d f))
				(h #"pNat K ∧ pNat x ∧ mem_raw_le K x = mem_raw_le K y → word_below K i → ∃ d (yp_digit word_mod8 x i d ∧ yp_digit word_mod8 y i d)" (by taut s t g))
				(exp (!! iald i h))))
		(theorem F yp_le_equal ((K class) (x y set))
			#"pNat K → pNat x ∧ paLT x (word_pow word_mod8 K) → pNat y ∧ paLT y (word_pow word_mod8 K) → mem_raw_le K x = mem_raw_le K y → x = y"
			(proof
				(b #"pNat word_mod8" word_mod8Nat)
				(a #"pNat K ∧ pNat x → mem_raw_le K x = mem_raw_le K y → yp_common word_mod8 K x y" yp_le_common)
				(e #"pNat word_mod8 ∧ pNat K → pNat x ∧ paLT x (word_pow word_mod8 K) → pNat y ∧ paLT y (word_pow word_mod8 K) → yp_common word_mod8 K x y → x = y" yp_common_eq)
				(by taut b a e)))
		(theorem F yp_bits_bound ((K X class)) #"pNat K → yb_bits (pMul u8 K) X → pNat X ∧ paLT X (word_pow word_mod8 K)"
			'(exp (iand (Lsyl yq_bits_nat anr) (mpbid (Lsyl ordLtCongR (Lsyl yp_pow anl)) (Lsyl anrr anr)))))
		(theorem F yp_inj_set ((K X Y class) (x y set))
			#"pNat K ∧ yb_bits (pMul u8 K) X ∧ yb_bits (pMul u8 K) Y ∧ mem_raw_le K X = mem_raw_le K Y ∧ (finiteNat x ∧ x = X) ∧ (finiteNat y ∧ y = Y) → X = Y"
			(proof
				(a #"pNat K → yb_bits (pMul u8 K) X → pNat X ∧ paLT X (word_pow word_mod8 K)" yp_bits_bound)
				(b #"pNat K → yb_bits (pMul u8 K) Y → pNat Y ∧ paLT Y (word_pow word_mod8 K)" yp_bits_bound)
				(e #"pNat K → pNat x ∧ paLT x (word_pow word_mod8 K) → pNat y ∧ paLT y (word_pow word_mod8 K) → mem_raw_le K x = mem_raw_le K y → x = y" yp_le_equal)
				(c #"x = X ∧ y = Y → ((pNat K → pNat x ∧ paLT x (word_pow word_mod8 K) → pNat y ∧ paLT y (word_pow word_mod8 K) → mem_raw_le K x = mem_raw_le K y → x = y) ↔ (pNat K → pNat X ∧ paLT X (word_pow word_mod8 K) → pNat Y ∧ paLT Y (word_pow word_mod8 K) → mem_raw_le K X = mem_raw_le K Y → X = Y))" (by congr))
				(by taut a b e c)))
		(theorem F pub yp_inj ((K X Y class)) #"pNat K → yb_bits (pMul u8 K) X → yb_bits (pMul u8 K) Y → mem_raw_le K X = mem_raw_le K Y → X = Y"
			'(exp (exp (exp (!! opsUseNat x (Lsyl yq_bits_nat anllr) (!! opsUseNat y (Lsyl yq_bits_nat anllr) yp_inj_set))))))
	))
