(define-library (model yair raw syncone)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw syncacts) F) model/yair/raw/syncacts:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/syncone"))
		(import-unit F model/yair/raw/syncacts:F)
		(theorem F yc_one_value ((A class) (i set) (ha #"is_set A")) #"i = mz → value (bytes_one A) i = A"
			(proof
				(t #"i = mz ∧ a = A → bytes_at (bytes_one A) i a" (bi2i bytes_oneAt))
				(v #"bytes_at (bytes_one A) i a → value (bytes_one A) i = a" (ax_mp (ym_one_seq ha) yc_value_at))
				(!! opsUse a (La1i ha) (mEqTrd (Lsyl v t) anr))))
		(theorem F yc_sync_heads ((M W N S T A B class) (bound i set)
				(a #"i = mz → value S i = A") (b #"i = mz → value T i = B"))
			#"yc_sync M W N A B → yc_all_sync M W N S T u1"
			(proof
				(z #"word_below u1 i → i = mz" ym_below_one)
				(c #"value S i = A ∧ value T i = B → (yc_sync M W N (value S i) (value T i) ↔ yc_sync M W N A B)" (by congr))
				(h #"yc_sync M W N A B → word_below u1 i → yc_sync M W N (value S i) (value T i)" (by taut z a b c))
				(!! yc_all_sync_of i h)))
		(theorem F yc_block_one_one ((M W N A B class) (ha #"is_set A") (hb #"is_set B"))
			#"yc_sync M W N A B → yc_block M W N (bytes_one A) u1 (bytes_one B) u1 u1"
			(proof
				(s #"yc_sync M W N A B → yc_all_sync M W N (bytes_one A) (bytes_one B) u1" (!! yc_sync_heads i (yc_one_value ha) (yc_one_value hb)))
				(Lsyl (ax_mp (ym_one_seq hb) (ax_mp (ym_one_seq ha) yc_block_reads)) s)))
		(theorem F yc_tail_one_none ((A class) (ha #"is_set A")) #"¬ yc_kind A = kind_read → yc_tail (bytes_one A) u1 mz"
			(proof
				(v #"word_below u1 i → value (bytes_one A) i = A" (Lsyl (yc_one_value ha) ym_below_one))
				(c #"value (bytes_one A) i = A → (yc_kind (value (bytes_one A) i) = kind_read ↔ yc_kind A = kind_read)" (by congr))
				(h #"¬ yc_kind A = kind_read → word_below u1 i ∧ ¬ paLT i mz → ¬ yc_kind (value (bytes_one A) i) = kind_read" (by taut v c))
				(!! yc_tail_intro i h)))
		(theorem F yc_block_one_none ((M W N A B class) (ha #"is_set A") (hb #"is_set B"))
			#"¬ yc_kind A = kind_read → ¬ yc_kind B = kind_read → yc_block M W N (bytes_one A) u1 (bytes_one B) u1 mz"
			'(syl5 (yc_tail_one_none hb) (Lsyl (ax_mp (ym_one_seq hb) (ax_mp (ym_one_seq ha) yc_block_none)) (yc_tail_one_none ha))))
		(theorem F yc_block_fence ((M W N O C class))
			#"yc_block M W N (bytes_one (ym_action (ym_label_fence O) empty_class empty_class C)) u1 (bytes_one (ym_action (ym_label_fence O) empty_class empty_class C)) u1 mz"
			'(ax_mp yc_fence_not_read (ax_mp yc_fence_not_read (yc_block_one_none ym_action_set ym_action_set))))
	))
