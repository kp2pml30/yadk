(define-library (backend baseline proof raw-elf-emit)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-segment) F) backend/baseline/proof/raw-elf-segment:)
		(prefix (only (model yair raw labels) F) model/yair/raw/labels:)
		(prefix (only (model yair raw locations) F) model/yair/raw/locations:)
		(prefix (only (model yair raw parts) F) model/yair/raw/parts:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-emit"))
		(import-unit F backend/baseline/proof/raw-elf-segment:F)
		(import-unit F model/yair/raw/labels:F)
		(import-unit F model/yair/raw/locations:F)
		(import-unit F model/yair/raw/parts:F)

		(theorem F rbe_ioCovered ((T X D A C M class) (z set) (ht #"is_set T"))
			#"z = ym_action (ym_label_ex T ym_io ord_rlx X) D A C → rbe_Covered z M"
			(let* ((eq '(mEqTrd (opsSym anr) anl))
					(label `(anld (Lsyl (pair_inj ym_pair_set ym_pair_set ym_pair_set ym_pair_set) ,eq)))
					(body `(anrd (Lsyl (pair_inj ym_write_set ym_pair_set ht ym_pair_set) ,label)))
					(loc `(anld (Lsyl (pair_inj ym_space_set ym_pair_set ym_io_set ym_pair_set) ,body))))
				`(!! iald o @ !! iald v @ !! iald e @ !! iald d @ !! iald a @ !! iald c @ exp @ sylc absurd (La1i yq_space_no_io) ,loc)))
		(theorem F rbe_ioSet ((W N I Z R class) (m h i z r set))
			#"((seq_of W N seq_univ ∧ rbe_Clean m) ∧ (pair I Z ∈ W ∧ yq_act Z m h m R)) ∧ ((i = I ∧ z = Z ∧ r = R) ∧ rbe_Covered z m) → rbe_Segment W I m h (ms I) m R"
			(proof
				(b #"i = I ∧ z = Z → (pair i z ∈ W ↔ pair I Z ∈ W)" (by congr))
				(e #"bytes_at W i z ↔ pair i z ∈ W" yq_pair_at)
				(a #"z = Z ∧ r = R → (yq_act z m h m r ↔ yq_act Z m h m R)" (by congr))
				(s #"i = I ∧ r = R → (rbe_Segment W i m h (ms i) m r ↔ rbe_Segment W I m h (ms I) m R)" (by congr))
				(g #"ym_domain m ⊆ ym_domain m" sub_refl)
				(o #"((seq_of W N seq_univ ∧ bytes_at W i z) ∧ yq_act z m h m r) ∧ (ym_domain m ⊆ ym_domain m ∧ (rbe_Clean m ∧ rbe_Covered z m)) → rbe_Segment W i m h (ms i) m r" rbe_segmentOne)
				(by taut b e a s g o)))
		(theorem F rbe_ioOne ((W N I T X D A C R class) (m h set) (ht #"is_set T") (hr #"is_set R")
				(act #"yq_act (ym_action (ym_label_ex T ym_io ord_rlx X) D A C) m h m R"))
			#"((seq_of W N seq_univ ∧ pNat I) ∧ rbe_Clean m) ∧ pair I (ym_action (ym_label_ex T ym_io ord_rlx X) D A C) ∈ W → rbe_Segment W I m h (ms I) m R"
			(let ((input '(iand (iand an3l anlr) (iand anr (La1i act)))))
				`(!! opsUse i (Lsyl (!! eximi i anr) anllr) @ !! opsUse z (La1i ym_action_set) @ !! opsUse r (La1i hr)
					@ Lsyl rbe_ioSet (iand (anw3l ,input) (iand (iand (iand anllr anlr) anr) (Lsyl (rbe_ioCovered ht) anlr))))))
		(theorem F pub rbe_emitSegment ((W N I E D C class) (m h set))
			#"((seq_of W N seq_univ ∧ pNat I) ∧ rbe_Clean m) ∧ yq_part W I (ym_emit h E D C) → rbe_Segment W I m h (pAdd I u2) m (pr E h)"
			(proof
				(p #"pNat I → yq_part W I (ym_emit h E D C) → pair I (ym_action (ym_label_ex kind_read ym_io ord_rlx h) empty_class empty_class C) ∈ W ∧ pair (ms I) (ym_action (ym_label_ex kind_write ym_io ord_rlx (pr E h)) D empty_class C) ∈ W" (ax_mp (iani ym_action_set ym_action_set) (Lcom12 yq_part_two)))
				(v #"is_set (pr E h)" ym_pair_set)
				(e #"pAdd I u2 = ms (ms I) → (rbe_Segment W I m h (pAdd I u2) m (pr E h) ↔ rbe_Segment W I m h (ms (ms I)) m (pr E h))" (by congr))
				(mpbird (Lsyl e (Lsyl yq_add_two anllr)) @ Lsyl rbe_segmentChain
					@ iand (Lsyl (rbe_ioOne ym_read_set set_is_set (ax_mp mEqId yq_io_read_set)) (iand anl (anld (sylc p anllr anr))))
					(Lsyl (rbe_ioOne ym_write_set v (yq_io_write v)) (iand (iand (iand an3l (Lsyl pSuccNat anllr)) anlr) (anrd (sylc p anllr anr)))))))
	))
