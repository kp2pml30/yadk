(define-library (backend baseline proof raw-elf-single)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-segment) F) backend/baseline/proof/raw-elf-segment:)
		(prefix (only (backend baseline proof raw-elf-write) F) backend/baseline/proof/raw-elf-write:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-single"))
		(import-unit F backend/baseline/proof/raw-elf-segment:F)
		(import-unit F backend/baseline/proof/raw-elf-write:F)

		(theorem F pub rbe_accessCovered ((T L O X D A C V class) (z set)
				(ht #"is_set T") (hl #"is_set L") (hn #"¬ L = ym_space"))
			#"z = ym_action (ym_label T L O X) D A C → rbe_Covered z V"
			(let* ((eq '(mEqTrd (opsSym anl) anr))
					(label `(anld (Lsyl (pair_inj ym_pair_set ym_pair_set ym_pair_set ym_pair_set) ,eq)))
					(body `(anrd (Lsyl (pair_inj ht ym_pair_set ym_write_set ym_pair_set) ,label)))
					(loc `(anld (Lsyl (pair_inj hl ym_pair_set ym_space_set ym_pair_set) ,body))))
				`(!! iald o @ !! iald v @ !! iald e @ !! iald d @ !! iald a @ !! iald c @ exp @ sylc absurd (La1i hn) ,loc)))
		(theorem F rbe_accessSet ((W N V class) (i z m h set))
			#"((seq_of W N seq_univ ∧ bytes_at W i z) ∧ yq_act z m h V h) ∧ (ym_domain m ⊆ ym_domain V ∧ (rbe_Clean V ∧ rbe_Covered z V)) → is_set V → rbe_Segment W i m h (ms i) V h"
			(proof
				(p #"v = V → ((yq_act z m h v h ∧ (ym_domain m ⊆ ym_domain v ∧ (rbe_Clean v ∧ rbe_Covered z v))) ↔ (yq_act z m h V h ∧ (ym_domain m ⊆ ym_domain V ∧ (rbe_Clean V ∧ rbe_Covered z V))))" (by congr))
				(s #"v = V → (rbe_Segment W i m h (ms i) v h ↔ rbe_Segment W i m h (ms i) V h)" (by congr))
				(!! opsElim v @ exp @ mpbid (Lsyl s anr) @ Lsyl rbe_segmentOne
					@ Lsyl (iand (iand anl anrl) anrr) (iand (anwl anll) (mpbird (Lsyl p anr) (anwl (iand anlr anr)))))))
		(theorem F pub rbe_accessOne ((G wff) (W N T L O X D A C V class) (i z m h set)
				(ht #"is_set T") (hl #"is_set L") (hn #"¬ L = ym_space")
				(hw #"G → seq_of W N seq_univ ∧ bytes_at W i z")
				(hz #"G → z = ym_action (ym_label T L O X) D A C")
				(ha #"G → yq_act (ym_action (ym_label T L O X) D A C) m h V h")
				(hv #"G → is_set V") (hm #"G → rbe_Clean V") (hd #"G → ym_domain m ⊆ ym_domain V"))
			#"G → rbe_Segment W i m h (ms i) V h"
			(proof
				(c #"z = ym_action (ym_label T L O X) D A C → (yq_act z m h V h ↔ yq_act (ym_action (ym_label T L O X) D A C) m h V h)" (by congr))
				(sylc rbe_accessSet (iand (iand hw (mpbird (Lsyl c hz) ha)) (iand hd (iand hm (Lsyl (rbe_accessCovered ht hl hn) hz)))) hv)))
	))
