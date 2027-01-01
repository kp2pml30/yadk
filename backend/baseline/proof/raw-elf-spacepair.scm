(define-library (backend baseline proof raw-elf-spacepair)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-segment) F) backend/baseline/proof/raw-elf-segment:)
		(prefix (only (backend baseline proof raw-elf-remap) F) backend/baseline/proof/raw-elf-remap:)
		(prefix (only (model yair raw parts) F) model/yair/raw/parts:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-spacepair"))
		(import-unit F backend/baseline/proof/raw-elf-segment:F)
		(import-unit F backend/baseline/proof/raw-elf-remap:F)
		(import-unit F model/yair/raw/parts:F)

		(theorem F rbe_spaceReadCovered ((Y A C M class))
			#"rbe_Clean M → rbe_Covered (ym_space_load Y A C) M"
			(let* ((label '(anld (Lsyl (pair_inj ym_pair_set ym_pair_set ym_pair_set ym_pair_set) anr)))
					(kind `(anld (Lsyl (pair_inj ym_read_set ym_pair_set ym_write_set ym_pair_set) ,label))))
				`(!! iald o @ !! iald v @ !! iald e @ !! iald d @ !! iald a @ !! iald c @ exp @ sylc absurd (La1i (ax_mp kinds_differ anll)) ,kind)))
		(theorem F rbe_spaceWriteCovered ((A C M class) (z set))
			#"rbe_Clean M → rbe_Covered (ym_space_store z A C) (yq_remap M z)"
			(let* ((label '(anld (Lsyl (pair_inj ym_pair_set ym_pair_set ym_pair_set ym_pair_set) anr)))
					(loc `(anrd (Lsyl (pair_inj ym_write_set ym_pair_set ym_write_set ym_pair_set) ,label)))
					(ord `(anrd (Lsyl (pair_inj ym_space_set ym_pair_set ym_space_set ym_pair_set) ,loc)))
					(val `(anrd (Lsyl (pair_inj ym_rel_set ym_pair_set set_is_set ym_pair_set) ,ord)))
					(eq `(anld (Lsyl (pair_inj set_is_set ym_yes_set set_is_set set_is_set) ,val))))
				`(!! iald o @ !! iald v @ !! iald e @ !! iald d @ !! iald a @ !! iald c @ exp
					@ Lsyl sub_of_eq (opsSym (mEqTrd (Lsyl rbe_remapDomain anl) ,eq)))))
		(theorem F rbe_spaceSet ((W N I X V class) (m h i x b set))
			#"(((seq_of W N seq_univ ∧ pair I X ∈ W) ∧ yq_act X m h V h) ∧ (ym_domain m ⊆ ym_domain V ∧ (rbe_Clean V ∧ rbe_Covered X V))) ∧ (i = I ∧ x = X ∧ b = V) → rbe_Segment W I m h (ms I) V h"
			(proof
				(p #"i = I ∧ x = X → (pair i x ∈ W ↔ pair I X ∈ W)" (by congr))
				(e #"bytes_at W i x ↔ pair i x ∈ W" yq_pair_at)
				(a #"x = X ∧ b = V → (yq_act x m h b h ↔ yq_act X m h V h)" (by congr))
				(d #"x = X ∧ b = V → ((ym_domain m ⊆ ym_domain b ∧ (rbe_Clean b ∧ rbe_Covered x b)) ↔ (ym_domain m ⊆ ym_domain V ∧ (rbe_Clean V ∧ rbe_Covered X V)))" (by congr))
				(s #"i = I ∧ b = V → (rbe_Segment W i m h (ms i) b h ↔ rbe_Segment W I m h (ms I) V h)" (by congr))
				(o #"((seq_of W N seq_univ ∧ bytes_at W i x) ∧ yq_act x m h b h) ∧ (ym_domain m ⊆ ym_domain b ∧ (rbe_Clean b ∧ rbe_Covered x b)) → rbe_Segment W i m h (ms i) b h" rbe_segmentOne)
				(by taut p e a d s o)))
		(theorem F rbe_spaceOne ((W N I X V class) (m h set) (hx #"is_set X") (hv #"is_set V"))
			#"pNat I → ((seq_of W N seq_univ ∧ pair I X ∈ W) ∧ yq_act X m h V h) ∧ (ym_domain m ⊆ ym_domain V ∧ (rbe_Clean V ∧ rbe_Covered X V)) → rbe_Segment W I m h (ms I) V h"
			'(exp @ !! opsUse i (Lsyl (!! eximi i anr) anl) @ !! opsUse x (La1i hx) @ !! opsUse b (La1i hv)
				@ Lsyl rbe_spaceSet (iand (anw3l anr) (iand (iand anllr anlr) anr))))
		(theorem F pub rbe_spacePair ((W N I A C P K class) (m h y z set))
			#"(((seq_of W N seq_univ ∧ pNat I) ∧ rbe_Clean m) ∧ (y = ym_domain m ∧ z = union_class y (ym_window P K))) ∧ ((pNat P ∧ pNat K ∧ ¬ paLT u800000000000 (pAdd P K)) ∧ yq_part W I (ym_two (ym_space_load y A C) (ym_space_store z A C))) → rbe_Segment W I m h (pAdd I u2) (yq_remap m z) h"
			(proof
				(p #"pNat I → yq_part W I (ym_two (ym_space_load y A C) (ym_space_store z A C)) → pair I (ym_space_load y A C) ∈ W ∧ pair (ms I) (ym_space_store z A C) ∈ W" (ax_mp (iani ym_action_set ym_action_set) (Lcom12 yq_part_two)))
				(u #"y = ym_domain m → union_class y (ym_window P K) = union_class (ym_domain m) (ym_window P K)" (by congr))
				(v #"is_set (yq_remap m z)" (yq_remap_set set_is_set set_is_set))
				(e #"pAdd I u2 = ms (ms I) → (rbe_Segment W I m h (pAdd I u2) (yq_remap m z) h ↔ rbe_Segment W I m h (ms (ms I)) (yq_remap m z) h)" (by congr))
				(mpbird (Lsyl e (Lsyl yq_add_two (Lsyl anlr anll))) @ Lsyl rbe_segmentChain
					@ iand (sylc (rbe_spaceOne ym_action_set set_is_set) (Lsyl anlr anll)
						(iand (iand (iand (Lsyl anll anll) (anld (sylc p (Lsyl anlr anll) anrr))) (Lsyl yq_space_read_set (anld anlr)))
							(iand (La1i sub_refl) (iand anllr (Lsyl rbe_spaceReadCovered anllr)))))
					(sylc (rbe_spaceOne ym_action_set v) (Lsyl pSuccNat (Lsyl anlr anll))
						(iand (iand (iand (Lsyl anll anll) (anrd (sylc p (Lsyl anlr anll) anrr))) (La1i (ax_mp mEqId yq_space_write_set)))
							(iand (Lsyl rbe_remapGrow (iand anllr (mEqTrd (anrd anlr) (Lsyl u (anld anlr)))))
								(iand (Lsyl rbe_remapClean (iand (iand anllr (mEqTrd (anrd anlr) (Lsyl u (anld anlr)))) anrl)) (Lsyl rbe_spaceWriteCovered anllr))))))))
	))
