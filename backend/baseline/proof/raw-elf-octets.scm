(define-library (backend baseline proof raw-elf-octets)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-octet) F) backend/baseline/proof/raw-elf-octet:)
		(prefix (only (model yair raw covered) F) model/yair/raw/covered:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-octets"))
		(import-unit F backend/baseline/proof/raw-elf-octet:F)
		(import-unit F model/yair/raw/covered:F)

		(def F rbe_Octets ((T W I P K Z D A C class) (dummy r t z b set)) wff
			#"seq_of Z K seq_octets ∧ ∀ r ∀ t (word_below K r ∧ pAdd I r = t → ∃ z ∃ b (bytes_at W t z ∧ (bytes_at Z r b ∧ z = ym_action (ym_label T (ym_octet (pAdd P r)) ord_na b) D A C)))")
		(theorem F pub rbe_octetsSeq ((T W I P K Z D A C class))
			#"rbe_Octets T W I P K Z D A C → seq_of Z K seq_octets" (with-dummies (r t z b) 'anl))
		(theorem F pub rbe_octetsAt ((T W I P K Z D A C class) (r t set) (bound z b set))
			#"rbe_Octets T W I P K Z D A C → word_below K r ∧ pAdd I r = t → ∃ z ∃ b (bytes_at W t z ∧ (bytes_at Z r b ∧ z = ym_action (ym_label T (ym_octet (pAdd P r)) ord_na b) D A C))"
			(proof
				(h #"rbe_Octets T W I P K Z D A C → ∀ j ∀ u (word_below K j ∧ pAdd I j = u → ∃ z ∃ b (bytes_at W u z ∧ (bytes_at Z j b ∧ z = ym_action (ym_label T (ym_octet (pAdd P j)) ord_na b) D A C)))" anr)
				(by inst h r t)))
		(theorem F rbe_octetsPart ((T W I S P K Z D A C class))
			#"yq_part W I S ∧ ((seq_of S K seq_univ ∧ seq_of Z K seq_octets) ∧ yi_accesses T P Z S D A C) → rbe_Octets T W I P K Z D A C"
			(let* ((some '(sylc (!! seq_total z) (Lsyl anll anlr) anrl))
					(label '(sylc (!! yi_accesses_at b) (anwl (anwl anrr)) anr))
					(full '(sylc yq_part_at an3l (iand (iand (word_belowNat (anwl anrl)) anr) (anwl anrr)))))
				`(iand (anrd anrl) @ !! iald r @ !! iald t @ exp @ Lmpd ,some @ !! eximd z @ exp
					@ Lmpd ,label @ !! eximd b @ exp @ iand (anwl ,full) anr)))
		(theorem F pub rbe_takeOctets ((W I S P K Z A C class))
			#"yq_part W I S ∧ ym_take P K Z A C S → rbe_Octets kind_read W I P K Z empty_class A C"
			'(Lsyl rbe_octetsPart (iand anl (Lsyl yi_filled_by (Lsyl (bi1i yi_take_is) anr)))))
		(theorem F pub rbe_fillOctets ((W I S P K Z A C class))
			#"yq_part W I S ∧ ym_fill P K Z A C S → rbe_Octets kind_write W I P K Z empty_class A C"
			'(Lsyl rbe_octetsPart (iand anl (Lsyl yi_filled_by (Lsyl (bi1i yi_fill_is) anr)))))
		(theorem F pub rbe_naOctets ((T W I P K D A C class) (x s n set))
			#"yq_part W I s ∧ ((pNat K ∧ pNat x) ∧ ym_actions T P K ord_na x D A C s n) → n = K ∧ rbe_Octets T W I P K (mem_raw_le K x) D A C"
			(let ((na '(Lsyl yi_na_does anr)) (seq '(Lsyl (bi1i seq_bytes) (Lsyl yq_word_seq anrl))))
				`(iand (anld ,na) @ Lsyl rbe_octetsPart (iand anl (iand (iand (Lsyl anll (anrd ,na)) ,seq) (Lsyl anrr ,na))))))
	))
