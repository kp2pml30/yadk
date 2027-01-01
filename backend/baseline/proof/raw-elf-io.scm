(define-library (backend baseline proof raw-elf-io)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-emit) F) backend/baseline/proof/raw-elf-emit:)
		(prefix (only (backend baseline proof raw-elf-fill) F) backend/baseline/proof/raw-elf-fill:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-io"))
		(import-unit F backend/baseline/proof/raw-elf-emit:F)
		(import-unit F backend/baseline/proof/raw-elf-fill:F)

		(theorem F rbe_ioEnd ((W I K J M H V R class))
			#"pNat I ∧ pNat K ∧ pNat J → rbe_Segment W I M H (pAdd (pAdd I K) J) V R → rbe_Segment W I M H (pAdd I (pAdd K J)) V R"
			(proof
				(c #"pAdd (pAdd I K) J = pAdd I (pAdd K J) → (rbe_Segment W I M H (pAdd (pAdd I K) J) V R ↔ rbe_Segment W I M H (pAdd I (pAdd K J)) V R)" (by congr))
				(bi1d (Lsyl c yq_add_assoc))))
		(theorem F rbe_fillHistory ((W N I S P K Z A C H class) (m set) (hh #"is_set H"))
			#"((seq_of W N seq_univ ∧ (yq_part W I S ∧ ym_fill P K Z A C S)) ∧ (pNat I ∧ pNat P)) ∧ (rbe_Clean m ∧ ym_mapped m P K) → rbe_Segment W I m H (pAdd I K) (seq_write m P Z K) H"
			(proof
				(c #"h = H → (rbe_Segment W I m h (pAdd I K) (seq_write m P Z K) h ↔ rbe_Segment W I m H (pAdd I K) (seq_write m P Z K) H)" (by congr))
				(!! opsUse h (La1i hh) @ mpbid (Lsyl c anr) (Lsyl rbe_fillSegment anl))))
		(theorem F pub rbe_emitFill ((W N I E D C S P K Z A class) (m h set))
			#"((seq_of W N seq_univ ∧ (pNat I ∧ pNat P)) ∧ (rbe_Clean m ∧ ym_mapped m P K)) ∧ (yq_part W I (bytes_cat (ym_emit h E D C) u2 S) ∧ ym_fill P K Z A C S) → rbe_Segment W I m h (pAdd I (pAdd u2 K)) (seq_write m P Z K) (pr E h)"
			(let* ((i '(Lsyl anrl anll)) (k '(Lsyl bytes_nat (anld (Lsyl (bi1i yi_fill_is) anrr))))
					(emit `(Lsyl rbe_emitSegment (iand (iand (iand an3l ,i) (anld anlr)) (Lsyl yq_part_left anrl))))
					(part `(sylc yq_part_right (iand ,i (La1i tu2)) anrl))
					(nat `(iand (sylc pAddNat ,i (La1i tu2)) (Lsyl anrr anll)))
					(fill `(Lsyl (rbe_fillHistory ym_pair_set) (iand (iand (iand an3l (iand ,part anrr)) ,nat) anlr))))
				`(sylc rbe_ioEnd (iand (iand ,i (La1i tu2)) ,k) (Lsyl rbe_segmentChain (iand ,emit ,fill)))))
		(theorem F pub rbe_takeEmit ((W N I E D C S P K Z A class) (m h set))
			#"((seq_of W N seq_univ ∧ (pNat I ∧ pNat P)) ∧ (rbe_Clean m ∧ Z = bytes_slice m P K)) ∧ (yq_part W I (bytes_cat S K (ym_emit h E D C)) ∧ ym_take P K Z A C S) → rbe_Segment W I m h (pAdd I (pAdd K u2)) m (pr E h)"
			(let* ((i '(Lsyl anrl anll)) (k '(Lsyl bytes_nat (anld (Lsyl (bi1i yi_take_is) anrr))))
					(take '(Lsyl rbe_takeSegment (iand (iand (iand an3l (iand (Lsyl yq_part_left anrl) anrr)) (anrd anll)) anlr)))
					(part `(sylc yq_part_right (iand ,i ,k) anrl))
					(emit `(Lsyl rbe_emitSegment (iand (iand (iand an3l (sylc pAddNat ,i ,k)) (anld anlr)) ,part))))
				`(sylc rbe_ioEnd (iand (iand ,i ,k) (La1i tu2)) (Lsyl rbe_segmentChain (iand ,take ,emit)))))
	))
