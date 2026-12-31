(define-library (model yair raw shapecat)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw shape) F) model/yair/raw/shape:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/shapecat"))
		(import-unit F model/yair/raw/shape:F)
		# In a part starting at K the action at j has index K + j
		(theorem F yc_part_value ((S M K W N class) (j set))
			#"seq_of S M seq_univ ∧ pNat K ∧ yq_part S K W → seq_of W N seq_univ → word_below N j → value W j = value S (pAdd K j)"
			(proof
				(u #"seq_of W N seq_univ → word_below N j → ∃ a bytes_at W j a" (!! seq_total a))
				(n #"word_below N j → pNat j" (word_belowNat Lid))
				(v #"seq_of W N seq_univ → bytes_at W j a → value W j = a" yc_value_at)
				(p #"yq_part S K W → pNat j ∧ bytes_at W j a ∧ pAdd K j = i → bytes_at S i a" yq_part_at)
				(s #"seq_of S M seq_univ → bytes_at S i a → value S i = a" yc_value_at)
				(e #"i = pAdd K j → pAdd K j = i" Teqcom)
				(c #"i = pAdd K j → (value S i = a ↔ value S (pAdd K j) = a)" (by congr))
				(d #"value W j = a → value S (pAdd K j) = a → value W j = value S (pAdd K j)" Teqtr4)
				(f #"seq_of S M seq_univ ∧ pNat K ∧ yq_part S K W ∧ seq_of W N seq_univ ∧ word_below N j ∧ (finiteNat i ∧ i = pAdd K j) → bytes_at W j a → value W j = value S (pAdd K j)" (by taut n v p s e c d))
				(g #"seq_of S M seq_univ ∧ pNat K ∧ yq_part S K W ∧ seq_of W N seq_univ ∧ word_below N j ∧ (finiteNat i ∧ i = pAdd K j) → ∃ a bytes_at W j a → value W j = value S (pAdd K j)" (!! opsElim a f))
				(h #"seq_of S M seq_univ ∧ pNat K ∧ yq_part S K W ∧ seq_of W N seq_univ ∧ word_below N j ∧ (finiteNat i ∧ i = pAdd K j) → value W j = value S (pAdd K j)" (by taut g u))
				(exp (exp (!! opsUseNat i (sylc pAddNat an3lr (word_belowNat anr)) h)))))
		(theorem F yc_pred_bound ((N class) (i j set)) #"pNat N → word_below N i → pNat j ∧ ms j = i → word_below N j"
			(proof
				(l #"pNat N ∧ pNat j → paLT (ms j) N → paLT j N" (by lia :cert ((0 1))))
				(c #"ms j = i → (paLT (ms j) N ↔ paLT i N)" (by congr))
				(f #"pNat j → finiteNat j" lit_fin)
				(by taut (word_below N i) (word_below N j) l c f)))
		# Both halves of the update shift by the same amount
		(theorem F yc_part_adj ((S M K W N I A class) (i set))
			#"seq_of S M seq_univ ∧ pNat K ∧ yq_part S K W → seq_of W N seq_univ → word_below N i ∧ pAdd K i = I → yc_adj W i A → yc_adj S I A"
			(proof
				(n #"seq_of W N seq_univ → pNat N" seq_nat)
				(b #"pNat N → word_below N i → pNat j ∧ ms j = i → word_below N j" yc_pred_bound)
				(v #"seq_of S M seq_univ ∧ pNat K ∧ yq_part S K W → seq_of W N seq_univ → word_below N j → value W j = value S (pAdd K j)" yc_part_value)
				(c #"value W j = value S (pAdd K j) → (yc_rex (value W j) ∧ yc_loc (value W j) = yc_loc A ↔ yc_rex (value S (pAdd K j)) ∧ yc_loc (value S (pAdd K j)) = yc_loc A)" (by congr))
				(t #"pNat K → pNat j → pNat (pAdd K j)" pAddNat)
				(d #"pNat K ∧ pNat j ∧ ms j = i ∧ pAdd K i = I → ms (pAdd K j) = I" (mEqTrd (opsSym (sylc pAddS an3l anllr)) (mEqTrd (Lsyl Taddeq2 anlr) anr)))
				(a #"pNat (pAdd K j) → ms (pAdd K j) = I → yc_rex (value S (pAdd K j)) ∧ yc_loc (value S (pAdd K j)) = yc_loc A → yc_adj S I A" yc_adj_of)
				(f #"seq_of S M seq_univ ∧ pNat K ∧ yq_part S K W ∧ seq_of W N seq_univ ∧ (word_below N i ∧ pAdd K i = I) → pNat j ∧ ms j = i ∧ (yc_rex (value W j) ∧ yc_loc (value W j) = yc_loc A) → yc_adj S I A" (by taut n b v c t d a))
				(g #"seq_of S M seq_univ ∧ pNat K ∧ yq_part S K W ∧ seq_of W N seq_univ ∧ (word_below N i ∧ pAdd K i = I) → ∃ j (pNat j ∧ ms j = i ∧ (yc_rex (value W j) ∧ yc_loc (value W j) = yc_loc A)) → yc_adj S I A" (!! opsElim j f))
				(w #"yc_adj W i A → yc_wex A → ∃ j (pNat j ∧ ms j = i ∧ (yc_rex (value W j) ∧ yc_loc (value W j) = yc_loc A))" (!! yc_adj_use j))
				(q #"¬ yc_wex A → yc_adj S I A" yc_adj_plain)
				(by taut g w q)))
		(theorem F yc_part_shape ((S M K W N I class) (i a set))
			#"seq_of S M seq_univ ∧ pNat K ∧ yq_part S K W → yc_shape W N → bytes_at W i a ∧ pAdd K i = I → yc_valid a ∧ yc_adj S I a"
			(proof
				(s #"yc_shape W N → seq_of W N seq_univ" yc_shape_seq)
				(b #"seq_of W N seq_univ → bytes_at W i a → word_below N i" (syl6 anl seq_bound))
				(h #"yc_shape W N → bytes_at W i a → yc_valid a ∧ yc_adj W i a" yc_shape_at)
				(p #"seq_of S M seq_univ ∧ pNat K ∧ yq_part S K W → seq_of W N seq_univ → word_below N i ∧ pAdd K i = I → yc_adj W i a → yc_adj S I a" yc_part_adj)
				(by taut s b h p)))
		(theorem F yc_part_zero ((A K B class)) #"yq_part (bytes_cat A K B) mz A"
			(proof
				(z #"pNat j → pAdd mz j = j" (Dadd01 Lid))
				(e #"pAdd mz j = j → pAdd mz j = t → j = t" Teqtr3)
				(c #"j = t → (bytes_at A j a ↔ bytes_at A t a)" (by subst))
				(l #"bytes_at A t a → bytes_at (bytes_cat A K B) t a" bytes_catL)
				(h #"pNat j ∧ bytes_at A j a ∧ pAdd mz j = t → bytes_at (bytes_cat A K B) t a" (by taut z e c l))
				(!! ax_gen j (!! ax_gen a (!! ax_gen t h)))))
		(theorem F yc_shape_cat ((A K B N class)) #"yc_shape A K → yc_shape B N → yc_shape (bytes_cat A K B) (pAdd K N)"
			(proof
				(l #"yc_shape A K → seq_of A K seq_univ" yc_shape_seq)
				(r #"yc_shape B N → seq_of B N seq_univ" yc_shape_seq)
				(s #"yc_shape A K ∧ yc_shape B N → seq_of (bytes_cat A K B) (pAdd K N) seq_univ" (sylc seq_catSeq (anwl l) (anwr r)))
				(p #"yc_shape A K ∧ yc_shape B N → seq_of (bytes_cat A K B) (pAdd K N) seq_univ ∧ pNat mz ∧ yq_part (bytes_cat A K B) mz A" (iand (iand s (La1i pZeroNat)) (La1i yc_part_zero)))
				(q #"yc_shape A K ∧ yc_shape B N → seq_of (bytes_cat A K B) (pAdd K N) seq_univ ∧ pNat K ∧ yq_part (bytes_cat A K B) K B" (iand (iand s (Lsyl seq_nat (anwl l))) (La1i yq_part_cat)))
				(z #"yc_shape A K → bytes_at A i a → pAdd mz i = i" (exp (Dadd01 (word_belowNat (imp (Lsyl (syl6 anl seq_bound) l))))))
				(x #"yc_shape A K ∧ yc_shape B N → bytes_at A i a ∧ pAdd mz i = i → yc_valid a ∧ yc_adj (bytes_cat A K B) i a" (sylc yc_part_shape p anl))
				(y #"yc_shape A K ∧ yc_shape B N → bytes_at B j a ∧ pAdd K j = i → yc_valid a ∧ yc_adj (bytes_cat A K B) i a" (sylc yc_part_shape q anr))
				(w #"yc_shape A K ∧ yc_shape B N → ∃ j (bytes_at B j a ∧ pAdd K j = i) → yc_valid a ∧ yc_adj (bytes_cat A K B) i a" (!! opsElim j y))
				(c #"bytes_at (bytes_cat A K B) i a ↔ bytes_at A i a ∨ ∃ j (bytes_at B j a ∧ pAdd K j = i)" (!! bytes_catAt j))
				(h #"yc_shape A K ∧ yc_shape B N → bytes_at (bytes_cat A K B) i a → yc_valid a ∧ yc_adj (bytes_cat A K B) i a" (by taut z x w c))
				(exp (!! yc_shape_of i a s h))))
	))
