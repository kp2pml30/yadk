(define-library (model yair raw syncpair)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw syncone) F) model/yair/raw/syncone:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/syncpair"))
		(import-unit F model/yair/raw/syncone:F)
		(theorem F yc_two_head ((A C class) (i set) (ha #"is_set A") (hc #"is_set C")) #"i = mz → value (ym_two A C) i = A"
			(proof
				(t #"i = mz ∧ a = A → bytes_at (ym_two A C) i a" (Lsyl (bi2i ym_two_at) orl))
				(v #"bytes_at (ym_two A C) i a → value (ym_two A C) i = a" (ax_mp (ym_two_seq ha hc) yc_value_at))
				(!! opsUse a (La1i ha) (mEqTrd (Lsyl v t) anr))))
		(theorem F yc_two_second ((A C class) (i set) (ha #"is_set A") (hc #"is_set C")) #"i = u1 → value (ym_two A C) i = C"
			(proof
				(t #"i = u1 ∧ c = C → bytes_at (ym_two A C) i c" (Lsyl (bi2i ym_two_at) orr))
				(v #"bytes_at (ym_two A C) i c → value (ym_two A C) i = c" (ax_mp (ym_two_seq ha hc) yc_value_at))
				(!! opsUse c (La1i hc) (mEqTrd (Lsyl v t) anr))))
		(theorem F yc_tail_two ((A C class) (ha #"is_set A") (hc #"is_set C")) #"¬ yc_kind C = kind_read → yc_tail (ym_two A C) u2 u1"
			(proof
				(b #"word_below u2 i → i = mz ∨ i = u1" (bi1i ym_two_below))
				(z #"paLT mz u1" (by lia))
				(l #"i = mz → (paLT i u1 ↔ paLT mz u1)" (by congr))
				(v #"i = u1 → value (ym_two A C) i = C" (yc_two_second ha hc))
				(c #"value (ym_two A C) i = C → (yc_kind (value (ym_two A C) i) = kind_read ↔ yc_kind C = kind_read)" (by congr))
				(h #"¬ yc_kind C = kind_read → word_below u2 i ∧ ¬ paLT i u1 → ¬ yc_kind (value (ym_two A C) i) = kind_read" (by taut b z l v c))
				(!! yc_tail_intro i h)))
		# The updates agree on the first location, not necessarily on whether they store
		(theorem F yc_block_heads ((M W N S K T J A B class) (bound i set)
				(s #"seq_of S K seq_univ") (t #"seq_of T J seq_univ") (k #"¬ paLT K u1") (j #"¬ paLT J u1")
				(a #"i = mz → value S i = A") (b #"i = mz → value T i = B"))
			#"yc_sync M W N A B → yc_tail S K u1 → yc_tail T J u1 → yc_block M W N S K T J u1"
			'(Lsyl (ax_mp (iani (iani tu1 k) j) (ax_mp t (ax_mp s yc_block_of))) (!! yc_sync_heads i a b)))
		(theorem F yc_block_one_two ((M W N A B D class) (ha #"is_set A") (hb #"is_set B") (hd #"is_set D"))
			#"yc_sync M W N A B → ¬ yc_kind D = kind_read → yc_block M W N (bytes_one A) u1 (ym_two B D) u2 u1"
			(proof
				(k #"¬ paLT u1 u1" (by lia))
				(j #"¬ paLT u2 u1" (by lia))
				(syl5 (yc_tail_two hb hd) (mpi yc_tail_end (!! yc_block_heads i (ym_one_seq ha) (ym_two_seq hb hd) k j (yc_one_value ha) (yc_two_head hb hd))))))
		(theorem F yc_block_two_one ((M W N A C B class) (ha #"is_set A") (hc #"is_set C") (hb #"is_set B"))
			#"yc_sync M W N A B → ¬ yc_kind C = kind_read → yc_block M W N (ym_two A C) u2 (bytes_one B) u1 u1"
			(proof
				(k #"¬ paLT u2 u1" (by lia))
				(j #"¬ paLT u1 u1" (by lia))
				(syl5 (yc_tail_two ha hc) (syl6 (ax_mp yc_tail_end Lmpcom) (!! yc_block_heads i (ym_two_seq ha hc) (ym_one_seq hb) k j (yc_two_head ha hc) (yc_one_value hb))))))
		(theorem F yc_block_two_two ((M W N A C B D class) (ha #"is_set A") (hc #"is_set C") (hb #"is_set B") (hd #"is_set D"))
			#"yc_sync M W N A B → ¬ yc_kind C = kind_read → ¬ yc_kind D = kind_read → yc_block M W N (ym_two A C) u2 (ym_two B D) u2 u1"
			(proof
				(k #"¬ paLT u2 u1" (by lia))
				(syl5 (yc_tail_two ha hc) (syl6 (imim1i (yc_tail_two hb hd)) (!! yc_block_heads i (ym_two_seq ha hc) (ym_two_seq hb hd) k k (yc_two_head ha hc) (yc_two_head hb hd))))))
	))
