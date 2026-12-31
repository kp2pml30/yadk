(define-library (model yair raw bitpack)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw packing) F) model/yair/raw/packing:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/bitpack"))
		(import-unit F model/yair/raw/packing:F)
		# A set bit is a base-two digit of 1
		(theorem F yp_bit_one ((X I class)) #"yb_bit X I ↔ yp_digit u2 X I u1"
			(proof
				(h #"pNat q ∧ (word_div X (word_pow u2 I) q ∧ paRem q u2 u1) ↔ pNat q ∧ word_div X (word_pow u2 I) q ∧ paRem q u2 u1" (by taut))
				(v #"yb_bit X I ↔ ∃ q (pNat q ∧ word_div X (word_pow u2 I) q ∧ paRem q u2 u1)" (!! exeqi q h))
				(w #"yp_digit u2 X I u1 ↔ pNat u1 ∧ paLT u1 u2 ∧ ∃ q (pNat q ∧ word_div X (word_pow u2 I) q ∧ paRem q u2 u1)" Lbiid)
				(n #"pNat u1" tu1)
				(l #"paLT u1 u2" (by lia))
				(by taut v w n l)))
		(theorem F yp_bit_digit ((X I D class)) #"yp_digit u2 X I D → (yb_bit X I ↔ D = u1)"
			(proof
				(o #"yb_bit X I ↔ yp_digit u2 X I u1" yp_bit_one)
				(u #"yp_digit u2 X I D → yp_digit u2 X I u1 → D = u1" (ax_mp tu2 yp_digit_one))
				(c #"D = u1 → (yp_digit u2 X I D ↔ yp_digit u2 X I u1)" (by congr))
				(by taut o u c)))
		(def F local yp_choices ((S class) (dummy i d set)) class #"relationClass i d (d = u1 ↔ i ∈ S)")
		(theorem F yp_choice_at ((S class) (i d set)) #"bytes_at (yp_choices S) i d ↔ (d = u1 ↔ i ∈ S)"
			(proof
				(c #"j = i ∧ b = d → ((b = u1 ↔ j ∈ S) ↔ (d = u1 ↔ i ∈ S))" (by subst))
				(r #"pair i d ∈ yp_choices S ↔ (d = u1 ↔ i ∈ S)" (!! ym_rel_class j b c))
				(bitr yq_pair_at r)))
		(theorem F yp_choice ((S class) (i set) (bound d set)) #"∃ d (word_below u2 d ∧ bytes_at (yp_choices S) i d)"
			(proof
				(c #"bytes_at (yp_choices S) i d ↔ (d = u1 ↔ i ∈ S)" yp_choice_at)
				(b #"word_below u2 d ↔ d = mz ∨ d = u1" ym_two_below)
				(l #"¬ mz = u1" (by lia :cert (lt ())))
				(t #"d = mz → d = u1 → mz = u1" Teqtr3)
				(a #"i ∈ S → d = u1 → word_below u2 d ∧ bytes_at (yp_choices S) i d" (by taut c b))
				(f #"¬ i ∈ S → d = mz → word_below u2 d ∧ bytes_at (yp_choices S) i d" (by taut c b l t))
				(o #"is_set u1" (xSetN tu1))
				(u #"i ∈ S → ∃ d (word_below u2 d ∧ bytes_at (yp_choices S) i d)" (Lmpd (La1i o) (!! eximd d a)))
				(z #"¬ i ∈ S → ∃ d (word_below u2 d ∧ bytes_at (yp_choices S) i d)" (Lmpd (La1i ym_no_set) (!! eximd d f)))
				(by taut u z)))
		(theorem F yp_choice_bits ((N S W class) (bound i set)) #"yp_part u2 N (yp_choices S) W → ∀ i (word_below N i → (yb_bit W i ↔ i ∈ S))"
			(proof
				(c #"bytes_at (yp_choices S) i d ↔ (d = u1 ↔ i ∈ S)" yp_choice_at)
				(b #"yp_digit u2 W i d → (yb_bit W i ↔ d = u1)" yp_bit_digit)
				(f #"bytes_at (yp_choices S) i d ∧ yp_digit u2 W i d → (yb_bit W i ↔ i ∈ S)" (by taut c b))
				(g #"∃ d (bytes_at (yp_choices S) i d ∧ yp_digit u2 W i d) → (yb_bit W i ↔ i ∈ S)" (!! eex d f))
				(a #"yp_part u2 N (yp_choices S) W → word_below N i → ∃ d (bytes_at (yp_choices S) i d ∧ yp_digit u2 W i d)" (!! yp_part_at d))
				(h #"yp_part u2 N (yp_choices S) W → word_below N i → (yb_bit W i ↔ i ∈ S)" (by taut a g))
				(!! iald i h)))
		(theorem F yp_bits_of ((N X class) (w set)) #"yb_bits N X → word_below (word_pow u2 N) w → yb_bits N w"
			'(exp (iand (Lsyl anl anl) (iand (word_belowNat anr) anrr))))
		(theorem F yp_bitpack ((N X S class) (bound w i set)) #"yb_bits N X → ∃ w (yb_bits N w ∧ ∀ i (word_below N i → (yb_bit w i ↔ i ∈ S)))"
			(proof
				(n #"yb_bits N X → pNat N" an3l)
				(c #"word_below N j → ∃ d (word_below u2 d ∧ bytes_at (yp_choices S) j d)" (La1i (!! yp_choice d)))
				(s #"yp_source u2 N (yp_choices S)" (!! ax_gen j c))
				(p #"pNat N → yp_source u2 N (yp_choices S) → ∃ w (word_below (word_pow u2 N) w ∧ yp_part u2 N (yp_choices S) w)" (ax_mp tu2 (!! yp_digits j d w k e)))
				(b #"yb_bits N X → word_below (word_pow u2 N) w → yb_bits N w" yp_bits_of)
				(a #"yp_part u2 N (yp_choices S) w → ∀ i (word_below N i → (yb_bit w i ↔ i ∈ S))" (!! yp_choice_bits i))
				(f #"yb_bits N X → word_below (word_pow u2 N) w ∧ yp_part u2 N (yp_choices S) w → yb_bits N w ∧ ∀ i (word_below N i → (yb_bit w i ↔ i ∈ S))" (by taut b a))
				(g #"yb_bits N X → ∃ w (word_below (word_pow u2 N) w ∧ yp_part u2 N (yp_choices S) w) → ∃ w (yb_bits N w ∧ ∀ i (word_below N i → (yb_bit w i ↔ i ∈ S)))" (!! eximd w f))
				(by taut n s p g)))
	))
