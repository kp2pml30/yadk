(define-library (backend baseline proof raw-elf-zerofill)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-spacepair) F) backend/baseline/proof/raw-elf-spacepair:)
		(prefix (only (backend baseline proof raw-elf-fill) F) backend/baseline/proof/raw-elf-fill:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-zerofill"))
		(import-unit F backend/baseline/proof/raw-elf-spacepair:F)
		(import-unit F backend/baseline/proof/raw-elf-fill:F)

		(theorem F rbe_zeroTail ((W N I S P K Z A C M class) (h set) (hm #"is_set M"))
			#"((seq_of W N seq_univ ∧ (yq_part W I S ∧ ym_fill P K Z A C S)) ∧ (pNat I ∧ pNat P)) ∧ (rbe_Clean M ∧ ym_mapped M P K) → rbe_Segment W I M h (pAdd I K) (seq_write M P Z K) h"
			(proof
				(d #"b = M → ((rbe_Clean b ∧ ym_mapped b P K) ↔ (rbe_Clean M ∧ ym_mapped M P K))" (by congr))
				(s #"b = M → (rbe_Segment W I b h (pAdd I K) (seq_write b P Z K) h ↔ rbe_Segment W I M h (pAdd I K) (seq_write M P Z K) h)" (by congr))
				(!! opsUse b (La1i hm) @ mpbid (Lsyl s anr) @ Lsyl rbe_fillSegment (iand anll (mpbird (Lsyl d anr) anlr)))))
		(theorem F rbe_zeroUnion ((M Y Z P K class))
			#"Y = ym_domain M ∧ Z = union_class Y (ym_window P K) → Z = union_class (ym_domain M) (ym_window P K)"
			(proof
				(u #"Y = ym_domain M → union_class Y (ym_window P K) = union_class (ym_domain M) (ym_window P K)" (by congr))
				(mEqTrd anr (Lsyl u anl))))
		(theorem F rbe_zeroEnd ((W I M H Z class) (r k set))
			#"(pNat I ∧ pNat k) ∧ (rbe_Clean M ∧ Z = union_class (ym_domain M) (ym_window r k)) → (rbe_Segment W I M H (pAdd (pAdd I u2) k) (seq_write (yq_remap M Z) r (seq_rep mz k) k) H ↔ rbe_Segment W I M H (pAdd I (pAdd u2 k)) (seq_write M r (seq_rep mz k) k) H)"
			(proof
				(c #"pAdd (pAdd I u2) k = pAdd I (pAdd u2 k) ∧ seq_write (yq_remap M Z) r (seq_rep mz k) k = seq_write M r (seq_rep mz k) k → (rbe_Segment W I M H (pAdd (pAdd I u2) k) (seq_write (yq_remap M Z) r (seq_rep mz k) k) H ↔ rbe_Segment W I M H (pAdd I (pAdd u2 k)) (seq_write M r (seq_rep mz k) k) H)" (by congr))
				(Lsyl c (iand (Lsyl yq_add_assoc (iand (iand anll (La1i tu2)) anlr)) (sylc yi_remap_zeros (anrd (Lsyl rbe_cleanMemory anrl)) anrr)))))
		(theorem F pub rbe_zeroFill ((W N I A C S class) (m h y z r k set))
			#"(((seq_of W N seq_univ ∧ pNat I) ∧ rbe_Clean m) ∧ (y = ym_domain m ∧ z = union_class y (ym_window r k))) ∧ ((pNat r ∧ pNat k ∧ ¬ paLT u800000000000 (pAdd r k)) ∧ (yq_part W I (bytes_cat (ym_two (ym_space_load y A C) (ym_space_store z A C)) u2 S) ∧ ym_fill r k (seq_rep mz k) (ym_new I u1) C S)) → rbe_Segment W I m h (pAdd I (pAdd u2 k)) (seq_write m r (seq_rep mz k) k) h"
			(let* ((i '(Lsyl anlr anll)) (r '(Lsyl anll anrl)) (k '(Lsyl anlr anrl))
					(union '(iand anllr (Lsyl rbe_zeroUnion anlr)))
					(mem `(iand (Lsyl rbe_remapClean (iand ,union anrl)) (Lsyl rbe_remapMapped (iand ,union ,r))))
					(pair '(Lsyl rbe_spacePair (iand anl (iand anrl (Lsyl yq_part_left (anld anrr))))))
					(part `(sylc yq_part_right (iand ,i (La1i tu2)) (anld anrr)))
					(log `(iand (Lsyl anll anll) (iand ,part (anrd anrr))))
					(nat `(iand (sylc pAddNat ,i (La1i tu2)) ,r))
					(fill `(Lsyl (rbe_zeroTail (yq_remap_set set_is_set set_is_set)) (iand (iand ,log ,nat) ,mem))))
				`(mpbid (Lsyl rbe_zeroEnd (iand (iand ,i ,k) ,union)) (Lsyl rbe_segmentChain (iand ,pair ,fill)))))
	))
