(define-library (model yair raw parts)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw paths) F) model/yair/raw/paths:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/parts"))
		(import-unit F model/yair/raw/paths:F)
		(theorem F yq_add_one ((I class)) #"pNat I → pAdd I u1 = ms I" (proof (by lia)))
		(theorem F yq_add_two ((I class)) #"pNat I → pAdd I u2 = ms (ms I)" (proof (by lia)))
		(theorem F yq_add_assoc ((I K J class)) #"pNat I ∧ pNat K ∧ pNat J → pAdd (pAdd I K) J = pAdd I (pAdd K J)"
			'(Daddass anll anlr anr))
		(theorem F yq_included_eq ((S W class)) #"S = W → yq_included S W"
			(proof
				(e #"S = W → (bytes_at S i a ↔ bytes_at W i a)" (by congr))
				(h #"S = W → bytes_at S i a → bytes_at W i a" (by taut e))
				(!! iald i (!! iald a h))))
		(theorem F yq_part_cat ((T I B class)) #"yq_part (bytes_cat T I B) I B"
			(proof
				(r #"bytes_at B j v → pAdd I j = t → bytes_at (bytes_cat T I B) t v" bytes_catAtR)
				(h #"pNat j ∧ bytes_at B j v ∧ pAdd I j = t → bytes_at (bytes_cat T I B) t v" (by taut r))
				(!! ax_gen j (!! ax_gen v (!! ax_gen t h)))))
		(theorem F yq_part_included ((S I B W class)) #"yq_part S I B → yq_included S W → yq_part W I B"
			(proof
				(p #"yq_part S I B → pNat j ∧ bytes_at B j v ∧ pAdd I j = t → bytes_at S t v" yq_part_at)
				(i #"yq_included S W → bytes_at S t v → bytes_at W t v" yq_included_at)
				(h #"yq_part S I B ∧ yq_included S W → pNat j ∧ bytes_at B j v ∧ pAdd I j = t → bytes_at W t v" (by taut p i))
				(exp (!! iald j (!! iald v (!! iald t h))))))
		# In the second list the action at j has number K + j in the concatenation
		(theorem F yq_part_left ((S I A K B class)) #"yq_part S I (bytes_cat A K B) → yq_part S I A"
			(proof
				(c #"bytes_at (bytes_cat A K B) j v ↔ bytes_at A j v ∨ ∃ u (bytes_at B u v ∧ pAdd K u = j)" (!! bytes_catAt u))
				(p #"yq_part S I (bytes_cat A K B) → pNat j ∧ bytes_at (bytes_cat A K B) j v ∧ pAdd I j = t → bytes_at S t v" yq_part_at)
				(h #"yq_part S I (bytes_cat A K B) → pNat j ∧ bytes_at A j v ∧ pAdd I j = t → bytes_at S t v" (by taut c p))
				(!! iald j (!! iald v (!! iald t h)))))
		(theorem F yq_part_right ((S I A K B class)) #"pNat I ∧ pNat K → yq_part S I (bytes_cat A K B) → yq_part S (pAdd I K) B"
			(proof
				(n #"pNat K → pNat j → pNat (pAdd K j)" pAddNat)
				(f #"finiteNat u → pNat u" indNatCv)
				(e #"u = pAdd K j → pAdd K j = u" Teqcom)
				(c #"bytes_at B j v → pAdd K j = u → bytes_at (bytes_cat A K B) u v" bytes_catAtR)
				(a #"pNat I ∧ pNat K ∧ pNat j → pAdd (pAdd I K) j = pAdd I (pAdd K j)" yq_add_assoc)
				(b #"pAdd (pAdd I K) j = pAdd I (pAdd K j) → pAdd (pAdd I K) j = t → pAdd I (pAdd K j) = t" Teqtr3)
				(d #"u = pAdd K j → (pAdd I u = t ↔ pAdd I (pAdd K j) = t)" (by congr))
				(p #"yq_part S I (bytes_cat A K B) → pNat u ∧ bytes_at (bytes_cat A K B) u v ∧ pAdd I u = t → bytes_at S t v" yq_part_at)
				(g #"finiteNat u ∧ u = pAdd K j → pNat I ∧ pNat K ∧ yq_part S I (bytes_cat A K B) → pNat j ∧ bytes_at B j v ∧ pAdd (pAdd I K) j = t → bytes_at S t v" (by taut f e c a b d p))
				(k #"pNat (pAdd K j) → pNat I ∧ pNat K ∧ yq_part S I (bytes_cat A K B) → pNat j ∧ bytes_at B j v ∧ pAdd (pAdd I K) j = t → bytes_at S t v" (!! eex u g))
				(h #"pNat I ∧ pNat K ∧ yq_part S I (bytes_cat A K B) → pNat j ∧ bytes_at B j v ∧ pAdd (pAdd I K) j = t → bytes_at S t v" (by taut n k))
				(exp (!! iald j (!! iald v (!! iald t h))))))
		# A pair names the position and the action without extra set variables
		(theorem F yq_part_pair ((S I B class) (j v set)) #"pNat I ∧ pNat j → yq_part S I B → bytes_at B j v → pair (pAdd I j) v ∈ S"
			(proof
				(s #"pNat I → is_set I" (!! eximi i anr))
				(a #"is_set I → pNat j → is_set (pAdd I j)" yq_add_set)
				(p #"yq_part S I B → pNat j ∧ bytes_at B j v ∧ pAdd I j = t → bytes_at S t v" yq_part_at)
				(b #"bytes_at S t v ↔ pair t v ∈ S" yq_pair_at)
				(e #"t = pAdd I j → pAdd I j = t" Teqcom)
				(c #"t = pAdd I j → (pair t v ∈ S ↔ pair (pAdd I j) v ∈ S)" (by congr))
				(g #"t = pAdd I j → pNat j → yq_part S I B → bytes_at B j v → pair (pAdd I j) v ∈ S" (by taut p b e c))
				(k #"is_set (pAdd I j) → pNat j → yq_part S I B → bytes_at B j v → pair (pAdd I j) v ∈ S" (!! eex t g))
				(by taut s a k)))
		(theorem F yq_part_entry ((bound j v set) (S I B J A class) (h #"j = J ∧ v = A → bytes_at B j v"))
			#"pNat I ∧ pNat J → is_set A → yq_part S I B → pair (pAdd I J) A ∈ S"
			(proof
				(n #"finiteNat j → pNat j" indNatCv)
				(p #"pNat I ∧ pNat j → yq_part S I B → bytes_at B j v → pair (pAdd I j) v ∈ S" yq_part_pair)
				(c #"j = J ∧ v = A → (pair (pAdd I j) v ∈ S ↔ pair (pAdd I J) A ∈ S)" (by congr))
				(g #"finiteNat j ∧ j = J → v = A → pNat I → yq_part S I B → pair (pAdd I J) A ∈ S" (by taut h n p c))
				(k #"pNat J → is_set A → pNat I → yq_part S I B → pair (pAdd I J) A ∈ S" (!! eex j (!! opsElim v g)))
				(by taut k)))
		(theorem F yq_part_one ((S I A class)) #"pNat I → is_set A → yq_part S I (bytes_one A) → pair I A ∈ S"
			(proof
				(b #"bytes_at (bytes_one A) j v ↔ j = mz ∧ v = A" bytes_oneAt)
				(a #"pNat I ∧ pNat mz → is_set A → yq_part S I (bytes_one A) → pair (pAdd I mz) A ∈ S" (!! yq_part_entry j v (bi2i b)))
				(z #"pNat mz" pZeroNat)
				(e #"pNat I → pAdd I mz = I" (Dadd02 Lid))
				(c #"pAdd I mz = I → (pair (pAdd I mz) A ∈ S ↔ pair I A ∈ S)" (by congr))
				(by taut a z e c)))
		(theorem F yq_part_two ((S I A B class)) #"pNat I → is_set A ∧ is_set B → yq_part S I (ym_two A B) → pair I A ∈ S ∧ pair (ms I) B ∈ S"
			(proof
				(b #"bytes_at (ym_two A B) j v ↔ (j = mz ∧ v = A) ∨ (j = u1 ∧ v = B)" ym_two_at)
				(l #"j = mz ∧ v = A → bytes_at (ym_two A B) j v" (by taut b))
				(r #"j = u1 ∧ v = B → bytes_at (ym_two A B) j v" (by taut b))
				(a #"pNat I ∧ pNat mz → is_set A → yq_part S I (ym_two A B) → pair (pAdd I mz) A ∈ S" (!! yq_part_entry j v l))
				(d #"pNat I ∧ pNat u1 → is_set B → yq_part S I (ym_two A B) → pair (pAdd I u1) B ∈ S" (!! yq_part_entry j v r))
				(z #"pNat mz" pZeroNat)
				(o #"pNat u1" tu1)
				(e #"pNat I → pAdd I mz = I" (Dadd02 Lid))
				(f #"pNat I → pAdd I u1 = ms I" yq_add_one)
				(c #"pAdd I mz = I → (pair (pAdd I mz) A ∈ S ↔ pair I A ∈ S)" (by congr))
				(g #"pAdd I u1 = ms I → (pair (pAdd I u1) B ∈ S ↔ pair (ms I) B ∈ S)" (by congr))
				(by taut a d z o e f c g)))
	))
