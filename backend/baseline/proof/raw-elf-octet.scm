(define-library (backend baseline proof raw-elf-octet)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-single) F) backend/baseline/proof/raw-elf-single:)
		(prefix (only (model yair raw locations) F) model/yair/raw/locations:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-octet"))
		(import-unit F backend/baseline/proof/raw-elf-single:F)
		(import-unit F model/yair/raw/locations:F)

		(theorem F pub rbe_octetRead ((W N O D A C class) (i z p x m h set) (ho #"is_set O"))
			#"((seq_of W N seq_univ ∧ bytes_at W i z) ∧ z = ym_action (ym_label kind_read (ym_octet p) O x) D A C) ∧ (rbe_Clean m ∧ bytes_at m p x) → rbe_Segment W i m h (ms i) m h"
			(let* ((mapped '(sylc yi_defined (anrd (Lsyl rbe_cleanMemory anrl)) anrr))
					(effect `(Lsyl yq_octet_of (iand ,mapped (orld (iand (La1i mEqId) (iand anrr (La1i mEqId))))))))
				`(rbe_accessOne ym_read_set ym_octet_set yq_octet_no_space anll anlr
					(Lsyl (yq_act_of ym_read_set ym_octet_set ho ym_no_set ym_pair_set) ,effect)
					(La1i set_is_set) anrl (La1i sub_refl))))
		# The old byte bounds the address even when it is the last one
		(theorem F rbe_octetBound ((M class) (p set))
			#"rbe_Clean M ∧ value_defined M p → pNat p ∧ ¬ paLT word_mod64 (pAdd p u1)"
			(proof
				(b #"rbe_Clean M ∧ value_defined M p → word_below word_mod64 p"
					(Lmpd (Lsyl (!! yq_defined_some v) anr) (!! opsElim v (Lsyl (syl6 anl rbe_cleanAt) anl))))
				(l #"pNat p ∧ paLT p word_mod64 → ¬ paLT word_mod64 (pAdd p u1)" (by lia :cert ((0 1))))
				(iand (word_belowNat b) (Lsyl l (iand (word_belowNat b) (anrd b))))))
		(theorem F rbe_octetSeq ((x set)) #"word_below word_mod8 x → bytes_seq (bytes_one x) u1"
			(proof
				(o #"ms mz = u1" (by lia))
				(c #"ms mz = u1 → (seq_of (bytes_one x) (ms mz) seq_octets ↔ seq_of (bytes_one x) u1 seq_octets)" (by congr))
				(Lsyl (bi2i seq_bytes) (mpbid (La1i (ax_mp o c)) (Lsyl seq_oneSeq (bi2i seq_octetsAt))))))
		(theorem F pub rbe_octetWrite ((W N O D A C class) (i z p x m h set) (ho #"is_set O"))
			#"((seq_of W N seq_univ ∧ bytes_at W i z) ∧ z = ym_action (ym_label kind_write (ym_octet p) O x) D A C) ∧ (rbe_Clean m ∧ value_defined m p ∧ word_below word_mod8 x) → rbe_Segment W i m h (ms i) (seq_write m p (bytes_one x) u1) h"
			(let* ((bound '(Lsyl rbe_octetBound anrl))
					(one '(Lsyl rbe_octetSeq anrr))
					(memory `(Lsyl rbe_cleanWrite (iand (iand (anld anrl) (anld ,bound)) (iand ,one (anrd ,bound)))))
					(effect '(Lsyl yq_octet_of (iand (anrd anrl) (orrd (iand (La1i mEqId) (La1i mEqId)))))))
				`(rbe_accessOne ym_write_set ym_octet_set yq_octet_no_space anll anlr
					(Lsyl (yq_act_of ym_write_set ym_octet_set ho ym_no_set ym_pair_set) ,effect)
					(Lsyl yq_octet_set (La1i set_is_set)) (anld ,memory) (anrd ,memory))))
	))
