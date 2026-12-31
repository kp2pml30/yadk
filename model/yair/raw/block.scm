(define-library (model yair raw block)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(prefix (only (model yair raw last) F) model/yair/raw/last:)
		(prefix (only (model yair raw shapecat) F) model/yair/raw/shapecat:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/block"))
		(import-unit F model/yair/raw/last:F)
		(import-unit F model/yair/raw/shapecat:F)
		# The other read takes the last value, or keeps that of IO or space
		(def F local yc_sync ((M W N A B class)) wff
			#"(yc_kind A = kind_read ∧ yc_kind B = kind_read ∧ yc_loc A = yc_loc B) ∧ (yc_last M W N (yc_loc B) (yc_val B) ∨ ((yc_loc A = ym_io ∨ yc_loc A = ym_space) ∧ yc_val A = yc_val B))")
		(theorem F yc_sync_of ((M W N A B class))
			#"yc_kind A = kind_read ∧ yc_kind B = kind_read ∧ yc_loc A = yc_loc B → yc_last M W N (yc_loc B) (yc_val B) ∨ ((yc_loc A = ym_io ∨ yc_loc A = ym_space) ∧ yc_val A = yc_val B) → yc_sync M W N A B" '(exp Lid))
		(theorem F yc_sync_reads ((M W N A B class))
			#"yc_sync M W N A B → yc_kind A = kind_read ∧ yc_kind B = kind_read ∧ yc_loc A = yc_loc B" 'anl)
		(theorem F yc_sync_values ((M W N A B class))
			#"yc_sync M W N A B → yc_last M W N (yc_loc B) (yc_val B) ∨ ((yc_loc A = ym_io ∨ yc_loc A = ym_space) ∧ yc_val A = yc_val B)" 'anr)
		(def F local yc_all_sync ((M W N A B R class) (dummy i set)) wff
			#"∀ i (word_below R i → yc_sync M W N (value A i) (value B i))")
		(theorem F yc_all_sync_of ((bound i set) (H wff) (M W N A B R class)
				(h #"H → word_below R i → yc_sync M W N (value A i) (value B i)"))
			#"H → yc_all_sync M W N A B R" '(!! iald i h))
		(theorem F yc_all_sync_at ((M W N A B R class) (i set))
			#"yc_all_sync M W N A B R → word_below R i → yc_sync M W N (value A i) (value B i)"
			(proof
				(h #"yc_all_sync M W N A B R → ∀ j (word_below R j → yc_sync M W N (value A j) (value B j))" Lid)
				(by inst h i)))
		(def F local yc_tail ((A K R class) (dummy i set)) wff
			#"∀ i (word_below K i ∧ ¬ paLT i R → ¬ yc_kind (value A i) = kind_read)")
		(theorem F yc_tail_intro ((bound i set) (H wff) (A K R class)
				(h #"H → word_below K i ∧ ¬ paLT i R → ¬ yc_kind (value A i) = kind_read"))
			#"H → yc_tail A K R" '(!! iald i h))
		(theorem F yc_tail_at ((A K R class) (i set))
			#"yc_tail A K R → word_below K i ∧ ¬ paLT i R → ¬ yc_kind (value A i) = kind_read"
			(proof
				(h #"yc_tail A K R → ∀ j (word_below K j ∧ ¬ paLT j R → ¬ yc_kind (value A j) = kind_read)" Lid)
				(by inst h i)))
		# After R reads the two lists may have different lengths
		(def F local yc_block ((M W N A K B J R class)) wff
			#"((seq_of A K seq_univ ∧ seq_of B J seq_univ) ∧ (pNat R ∧ ¬ paLT K R ∧ ¬ paLT J R)) ∧ (yc_all_sync M W N A B R ∧ (yc_tail A K R ∧ yc_tail B J R))")
		(define F (congr-lemmas F '((yc_sync 5 #true) (yc_all_sync 6 #true) (yc_tail 3 #true) (yc_block 8 #true))))
		(theorem F yc_block_of ((M W N A K B J R class))
			#"seq_of A K seq_univ → seq_of B J seq_univ → pNat R ∧ ¬ paLT K R ∧ ¬ paLT J R → yc_all_sync M W N A B R → yc_tail A K R → yc_tail B J R → yc_block M W N A K B J R"
			(proof (by taut (yc_block M W N A K B J R))))
		(theorem F yc_block_seq_l ((M W N A K B J R class)) #"yc_block M W N A K B J R → seq_of A K seq_univ" '(Lsyl anl anll))
		(theorem F yc_block_seq_r ((M W N A K B J R class)) #"yc_block M W N A K B J R → seq_of B J seq_univ" 'anllr)
		(theorem F yc_block_bounds ((M W N A K B J R class)) #"yc_block M W N A K B J R → pNat R ∧ ¬ paLT K R ∧ ¬ paLT J R" 'anlr)
		(theorem F yc_block_sync ((M W N A K B J R class)) #"yc_block M W N A K B J R → yc_all_sync M W N A B R" 'anrl)
		(theorem F yc_block_tail_l ((M W N A K B J R class)) #"yc_block M W N A K B J R → yc_tail A K R" '(Lsyl anl anrr))
		(theorem F yc_block_tail_r ((M W N A K B J R class)) #"yc_block M W N A K B J R → yc_tail B J R" '(Lsyl anr anrr))
		(theorem F yc_tail_end ((A K class)) #"yc_tail A K K"
			(proof
				(h #"word_below K i ∧ ¬ paLT i K → ¬ yc_kind (value A i) = kind_read" (by taut (word_below K i)))
				(!! ax_gen i h)))
		(theorem F yc_block_reads ((M W N A K B class))
			#"seq_of A K seq_univ → seq_of B K seq_univ → yc_all_sync M W N A B K → yc_block M W N A K B K K"
			(proof
				(n #"seq_of A K seq_univ → pNat K" seq_nat)
				(l #"pNat K → ¬ paLT K K" ordIrrefl)
				(a #"yc_tail A K K" yc_tail_end)
				(b #"yc_tail B K K" yc_tail_end)
				(by taut n l a b (yc_block M W N A K B K K))))
		(theorem F yc_all_sync_zero ((M W N A B class)) #"yc_all_sync M W N A B mz" '(!! ax_gen i (absurd bytes_noZeroIndex)))
		(theorem F yc_block_none ((M W N A K B J class))
			#"seq_of A K seq_univ → seq_of B J seq_univ → yc_tail A K mz → yc_tail B J mz → yc_block M W N A K B J mz"
			(proof
				(k #"seq_of A K seq_univ → ¬ paLT K mz" (Lsyl ordZeroLeast seq_nat))
				(j #"seq_of B J seq_univ → ¬ paLT J mz" (Lsyl ordZeroLeast seq_nat))
				(z #"pNat mz" pZeroNat)
				(a #"yc_all_sync M W N A B mz" yc_all_sync_zero)
				(by taut k j z a (yc_block M W N A K B J mz))))
		(theorem F yc_block_empty ((M W N class)) #"yc_block M W N empty_class mz empty_class mz mz"
			(proof
				(s #"seq_of empty_class mz seq_univ" (ax_mp yc_shape_empty yc_shape_seq))
				(ax_mp yc_all_sync_zero (ax_mp s (ax_mp s yc_block_reads)))))
	))
