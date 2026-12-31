(define-library (model yair raw combine)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw bitpack) F) model/yair/raw/bitpack:)
		(prefix (only (logic nat peano ops addend) F) logic/nat/peano/ops/addend:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/combine"))
		(import-unit F model/yair/raw/bitpack:F)
		(import-unit F logic/nat/peano/ops/addend:F)
		(theorem F yp_combine_iff ((T N X B Z class) (bound i set))
			#"ym_combine T N X B Z ↔ yb_bits N Z ∧ ((T = mz ∧ Z = B) ∨ (T = u1 ∧ paRem (pAdd X B) (pow2 N) Z) ∨ (T = u2 ∧ ∀ i (word_below N i → (yb_bit Z i ↔ yb_bit X i ∧ yb_bit B i))) ∨ (T = Tb1 u1 ∧ ∀ i (word_below N i → (yb_bit Z i ↔ yb_bit X i ∨ yb_bit B i))))" 'Lbiid)
		(theorem F yp_exchange ((T N B Z X class) (bound w set)) #"T = mz ∧ Z = B ∧ yb_bits N Z → ∃ w ym_combine T N X B w"
			(proof
				(h #"ym_combine T N X B w ↔ yb_bits N w ∧ ((T = mz ∧ w = B) ∨ (T = u1 ∧ paRem (pAdd X B) (pow2 N) w) ∨ (T = u2 ∧ ∀ i (word_below N i → (yb_bit w i ↔ yb_bit X i ∧ yb_bit B i))) ∨ (T = Tb1 u1 ∧ ∀ i (word_below N i → (yb_bit w i ↔ yb_bit X i ∨ yb_bit B i))))" (!! yp_combine_iff i))
				(c #"w = Z → (w = B ∧ yb_bits N w ↔ Z = B ∧ yb_bits N Z)" (by congr))
				(f #"T = mz ∧ Z = B ∧ yb_bits N Z → finiteNat w ∧ w = Z → ym_combine T N X B w" (by taut h c))
				(g #"T = mz ∧ Z = B ∧ yb_bits N Z → pNat Z → ∃ w ym_combine T N X B w" (!! eximd w f))
				(n #"yb_bits N Z → pNat Z" yq_bits_nat)
				(by taut g n)))
		# The second operand need not be a number, but the sum always is
		(theorem F yp_sum_nat ((X B class)) #"pNat X → pNat (pAdd X B)"
			(proof
				(a #"¬ pAdd X B = mz → pNat B" pAddNatR)
				(s #"pNat X → pNat B → pNat (pAdd X B)" pAddNat)
				(c #"pAdd X B = mz → (pNat (pAdd X B) ↔ pNat mz)" bNatCong)
				(z #"pNat mz" pZeroNat)
				(by taut a s c z)))
		(theorem F yp_sum ((T N X B class) (bound w set)) #"T = u1 ∧ yb_bits N X → ∃ w ym_combine T N X B w"
			(proof
				(h #"ym_combine T N X B w ↔ yb_bits N w ∧ ((T = mz ∧ w = B) ∨ (T = u1 ∧ paRem (pAdd X B) (pow2 N) w) ∨ (T = u2 ∧ ∀ i (word_below N i → (yb_bit w i ↔ yb_bit X i ∧ yb_bit B i))) ∨ (T = Tb1 u1 ∧ ∀ i (word_below N i → (yb_bit w i ↔ yb_bit X i ∨ yb_bit B i))))" (!! yp_combine_iff i))
				(n #"yb_bits N X → pNat (pAdd X B)" (Lsyl yp_sum_nat yq_bits_nat))
				(l #"yb_bits N X → paLT mz (pow2 N)" (word_posFromBound yq_bits_nat anrr))
				(r #"paLT mz (pow2 N) → pNat (pAdd X B) → ∃ w (finiteNat w ∧ paRem (pAdd X B) (pow2 N) w)" (ax_mp word_powNat (!! word_remTotal w)))
				(b #"yb_bits N X → finiteNat w ∧ paRem (pAdd X B) (pow2 N) w → yb_bits N w" (exp (sylc yp_bits_of anl (iand anrl (Lsyl anl anrr)))))
				(f #"T = u1 ∧ yb_bits N X → finiteNat w ∧ paRem (pAdd X B) (pow2 N) w → ym_combine T N X B w" (by taut b h))
				(g #"T = u1 ∧ yb_bits N X → ∃ w (finiteNat w ∧ paRem (pAdd X B) (pow2 N) w) → ∃ w ym_combine T N X B w" (!! eximd w f))
				(by taut n l r g)))
		# Use the indices at which the requested bitwise operation gives 1
		(theorem F yp_bitwise ((N X S class) (bound w i set) (P (wff i)) (p #"i ∈ S ↔ P"))
			#"yb_bits N X → ∃ w (yb_bits N w ∧ ∀ i (word_below N i → (yb_bit w i ↔ P)))"
			'(Lsyl (bi1i (!! exeqi w (aneq2i (!! aleqi i (imeq2i (ax_mp p bieq2)))))) (!! yp_bitpack w i)))
		(theorem F yp_and ((T N X B class) (bound w set)) #"T = u2 ∧ yb_bits N X → ∃ w ym_combine T N X B w"
			(proof
				(h #"ym_combine T N X B w ↔ yb_bits N w ∧ ((T = mz ∧ w = B) ∨ (T = u1 ∧ paRem (pAdd X B) (pow2 N) w) ∨ (T = u2 ∧ ∀ i (word_below N i → (yb_bit w i ↔ yb_bit X i ∧ yb_bit B i))) ∨ (T = Tb1 u1 ∧ ∀ i (word_below N i → (yb_bit w i ↔ yb_bit X i ∨ yb_bit B i))))" (!! yp_combine_iff i))
				(c #"j = i → (yb_bit X j ∧ yb_bit B j ↔ yb_bit X i ∧ yb_bit B i)" (by congr))
				(p #"i ∈ {j | yb_bit X j ∧ yb_bit B j} ↔ yb_bit X i ∧ yb_bit B i" (!! in_abs j c))
				(a #"yb_bits N X → ∃ w (yb_bits N w ∧ ∀ i (word_below N i → (yb_bit w i ↔ yb_bit X i ∧ yb_bit B i)))" (!! yp_bitwise w i p))
				(f #"T = u2 → yb_bits N w ∧ ∀ i (word_below N i → (yb_bit w i ↔ yb_bit X i ∧ yb_bit B i)) → ym_combine T N X B w" (by taut h))
				(sylc (!! eximd w f) anl (Lsyl a anr))))
		(theorem F yp_or ((T N X B class) (bound w set)) #"T = Tb1 u1 ∧ yb_bits N X → ∃ w ym_combine T N X B w"
			(proof
				(h #"ym_combine T N X B w ↔ yb_bits N w ∧ ((T = mz ∧ w = B) ∨ (T = u1 ∧ paRem (pAdd X B) (pow2 N) w) ∨ (T = u2 ∧ ∀ i (word_below N i → (yb_bit w i ↔ yb_bit X i ∧ yb_bit B i))) ∨ (T = Tb1 u1 ∧ ∀ i (word_below N i → (yb_bit w i ↔ yb_bit X i ∨ yb_bit B i))))" (!! yp_combine_iff i))
				(c #"j = i → (yb_bit X j ∨ yb_bit B j ↔ yb_bit X i ∨ yb_bit B i)" (by congr))
				(p #"i ∈ {j | yb_bit X j ∨ yb_bit B j} ↔ yb_bit X i ∨ yb_bit B i" (!! in_abs j c))
				(a #"yb_bits N X → ∃ w (yb_bits N w ∧ ∀ i (word_below N i → (yb_bit w i ↔ yb_bit X i ∨ yb_bit B i)))" (!! yp_bitwise w i p))
				(f #"T = Tb1 u1 → yb_bits N w ∧ ∀ i (word_below N i → (yb_bit w i ↔ yb_bit X i ∨ yb_bit B i)) → ym_combine T N X B w" (by taut h))
				(sylc (!! eximd w f) anl (Lsyl a anr))))
		(theorem F pub yp_recombine ((T N Y B Z X class) (bound w set)) #"ym_combine T N Y B Z → yb_bits N X → ∃ w ym_combine T N X B w"
			(proof
				(h #"ym_combine T N Y B Z ↔ yb_bits N Z ∧ ((T = mz ∧ Z = B) ∨ (T = u1 ∧ paRem (pAdd Y B) (pow2 N) Z) ∨ (T = u2 ∧ ∀ i (word_below N i → (yb_bit Z i ↔ yb_bit Y i ∧ yb_bit B i))) ∨ (T = Tb1 u1 ∧ ∀ i (word_below N i → (yb_bit Z i ↔ yb_bit Y i ∨ yb_bit B i))))" (!! yp_combine_iff i))
				(e #"T = mz ∧ Z = B ∧ yb_bits N Z → ∃ w ym_combine T N X B w" (!! yp_exchange w))
				(s #"T = u1 ∧ yb_bits N X → ∃ w ym_combine T N X B w" (!! yp_sum w))
				(a #"T = u2 ∧ yb_bits N X → ∃ w ym_combine T N X B w" (!! yp_and w))
				(o #"T = Tb1 u1 ∧ yb_bits N X → ∃ w ym_combine T N X B w" (!! yp_or w))
				(by taut h e s a o)))
	))
