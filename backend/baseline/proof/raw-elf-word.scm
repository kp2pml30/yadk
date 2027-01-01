(define-library (backend baseline proof raw-elf-word)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-single) F) backend/baseline/proof/raw-elf-single:)
		(prefix (only (model yair raw locations) F) model/yair/raw/locations:)
		(prefix (only (model yair raw labels) F) model/yair/raw/labels:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-word"))
		(import-unit F backend/baseline/proof/raw-elf-single:F)
		(import-unit F model/yair/raw/locations:F)
		(import-unit F model/yair/raw/labels:F)

		(theorem F pub rbe_wordRead ((W N O D A C class) (i z p k x m h set) (ho #"is_set O"))
			#"((seq_of W N seq_univ ∧ bytes_at W i z) ∧ z = ym_action (ym_label kind_read (ym_word p k) O x) D A C) ∧ (rbe_Clean m ∧ (ym_mapped m p k ∧ bytes_slice m p k = mem_raw_le k x)) → rbe_Segment W i m h (ms i) m h"
			'(rbe_accessOne ym_read_set ym_word_set yq_word_no_space anll anlr
				(Lsyl (yq_word_read_set ho ym_no_set) anrr) (La1i set_is_set) anrl (La1i sub_refl)))
		(theorem F pub rbe_wordWrite ((W N O D A C class) (i z p k x m h set) (ho #"is_set O"))
			#"((seq_of W N seq_univ ∧ bytes_at W i z) ∧ z = ym_action (ym_label kind_write (ym_word p k) O x) D A C) ∧ ((rbe_Clean m ∧ ym_mapped m p k) ∧ (pNat p ∧ pNat k ∧ pNat x ∧ ¬ paLT word_mod64 (pAdd p k))) → rbe_Segment W i m h (ms i) (seq_write m p (mem_raw_le k x) k) h"
			(let* ((nat '(anld anrr))
					(octets `(Lsyl yq_word_seq (Lsyl (iand anlr anr) ,nat)))
					(memory `(Lsyl rbe_cleanWrite (iand (iand (anld anrl) (Lsyl anll ,nat)) (iand ,octets (anrd anrr))))))
				`(rbe_accessOne ym_write_set ym_word_set yq_word_no_space anll anlr
					(Lsyl (yq_word_write_set ho ym_no_set) (anrd anrl)) (sylc yq_word_set (La1i set_is_set) ,nat)
					(anld ,memory) (anrd ,memory))))
	))
