(define-library (model yair raw blockcat)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw block) F) model/yair/raw/block:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/blockcat"))
		(import-unit F model/yair/raw/block:F)
		(theorem F yc_cat_below ((P R class) (j set))
			#"pNat P → pNat R ∧ ¬ paLT P R → word_below R j → word_below P j"
			(proof
				(n #"word_below R j → pNat j" (word_belowNat Lid))
				(b #"pNat R ∧ pNat P ∧ ¬ paLT P R → pNat j ∧ paLT j R → paLT j P" yc_lt_bound)
				(by taut n b (word_below R j) (word_below P j))))
		(theorem F yc_cat_value_l ((A K C P R class) (i set))
			#"seq_of A K seq_univ ∧ seq_of C P seq_univ → pNat R ∧ ¬ paLT K R → word_below R i → value A i = value (bytes_cat A K C) i"
			(proof
				(s #"seq_of A K seq_univ ∧ seq_of C P seq_univ → seq_of (bytes_cat A K C) (pAdd K P) seq_univ" (imp seq_catSeq))
				(p #"yq_included A (bytes_cat A K C)" (!! ax_gen j (!! ax_gen z bytes_catL)))
				(v #"seq_of A K seq_univ → seq_of (bytes_cat A K C) (pAdd K P) seq_univ → yq_included A (bytes_cat A K C) → pNat R ∧ ¬ paLT K R → word_below R i → value A i = value (bytes_cat A K C) i" yc_included_at)
				(by taut s p v)))
		(theorem F yc_cat_value_r ((A K C P R class) (i j set))
			#"seq_of A K seq_univ ∧ seq_of C P seq_univ → pNat R ∧ ¬ paLT P R → word_below R j ∧ pAdd K j = i → value C j = value (bytes_cat A K C) i"
			(proof
				(s #"seq_of A K seq_univ ∧ seq_of C P seq_univ → seq_of (bytes_cat A K C) (pAdd K P) seq_univ ∧ pNat K ∧ yq_part (bytes_cat A K C) K C" (iand (iand (imp seq_catSeq) (Lsyl seq_nat anl)) (La1i yq_part_cat)))
				(b #"seq_of C P seq_univ → pNat R ∧ ¬ paLT P R → word_below R j → word_below P j" (Lsyl yc_cat_below seq_nat))
				(v #"seq_of (bytes_cat A K C) (pAdd K P) seq_univ ∧ pNat K ∧ yq_part (bytes_cat A K C) K C → seq_of C P seq_univ → word_below P j → value C j = value (bytes_cat A K C) (pAdd K j)" yc_part_value)
				(c #"pAdd K j = i → (value C j = value (bytes_cat A K C) (pAdd K j) ↔ value C j = value (bytes_cat A K C) i)" (by congr))
				(by taut s b v c)))
		# The leading reads of the first block keep their indices
		(theorem F yc_cat_sync_l ((M W N A K B J R C P D Q class) (i set))
			#"yc_block M W N A K B J R → seq_of C P seq_univ ∧ seq_of D Q seq_univ → word_below R i → yc_sync M W N (value (bytes_cat A K C) i) (value (bytes_cat B J D) i)"
			(proof
				(a #"yc_block M W N A K B J R → seq_of A K seq_univ" yc_block_seq_l)
				(b #"yc_block M W N A K B J R → seq_of B J seq_univ" yc_block_seq_r)
				(n #"yc_block M W N A K B J R → pNat R ∧ ¬ paLT K R ∧ ¬ paLT J R" yc_block_bounds)
				(s #"yc_block M W N A K B J R → word_below R i → yc_sync M W N (value A i) (value B i)" (Lsyl yc_all_sync_at yc_block_sync))
				(x #"seq_of A K seq_univ ∧ seq_of C P seq_univ → pNat R ∧ ¬ paLT K R → word_below R i → value A i = value (bytes_cat A K C) i" yc_cat_value_l)
				(y #"seq_of B J seq_univ ∧ seq_of D Q seq_univ → pNat R ∧ ¬ paLT J R → word_below R i → value B i = value (bytes_cat B J D) i" yc_cat_value_l)
				(c #"value A i = value (bytes_cat A K C) i ∧ value B i = value (bytes_cat B J D) i → (yc_sync M W N (value A i) (value B i) ↔ yc_sync M W N (value (bytes_cat A K C) i) (value (bytes_cat B J D) i))" (by congr))
				(by taut a b n s x y c)))
		(theorem F yc_cat_sync_r ((M W N A K B C P D Q R class) (i j set))
			#"seq_of A K seq_univ ∧ seq_of B K seq_univ → yc_block M W N C P D Q R → word_below R j ∧ pAdd K j = i → yc_sync M W N (value (bytes_cat A K C) i) (value (bytes_cat B K D) i)"
			(proof
				(a #"yc_block M W N C P D Q R → seq_of C P seq_univ" yc_block_seq_l)
				(b #"yc_block M W N C P D Q R → seq_of D Q seq_univ" yc_block_seq_r)
				(n #"yc_block M W N C P D Q R → pNat R ∧ ¬ paLT P R ∧ ¬ paLT Q R" yc_block_bounds)
				(s #"yc_block M W N C P D Q R → word_below R j → yc_sync M W N (value C j) (value D j)" (Lsyl yc_all_sync_at yc_block_sync))
				(x #"seq_of A K seq_univ ∧ seq_of C P seq_univ → pNat R ∧ ¬ paLT P R → word_below R j ∧ pAdd K j = i → value C j = value (bytes_cat A K C) i" yc_cat_value_r)
				(y #"seq_of B K seq_univ ∧ seq_of D Q seq_univ → pNat R ∧ ¬ paLT Q R → word_below R j ∧ pAdd K j = i → value D j = value (bytes_cat B K D) i" yc_cat_value_r)
				(c #"value C j = value (bytes_cat A K C) i ∧ value D j = value (bytes_cat B K D) i → (yc_sync M W N (value C j) (value D j) ↔ yc_sync M W N (value (bytes_cat A K C) i) (value (bytes_cat B K D) i))" (by congr))
				(by taut a b n s x y c)))
		(theorem F yc_cat_sync ((M W N A K B C P D Q R class))
			#"yc_block M W N A K B K K ∧ yc_block M W N C P D Q R → yc_all_sync M W N (bytes_cat A K C) (bytes_cat B K D) (pAdd K R)"
			(proof
				(a #"yc_block M W N A K B K K → seq_of A K seq_univ ∧ seq_of B K seq_univ" (iand yc_block_seq_l yc_block_seq_r))
				(b #"yc_block M W N C P D Q R → seq_of C P seq_univ ∧ seq_of D Q seq_univ" (iand yc_block_seq_l yc_block_seq_r))
				(k #"yc_block M W N A K B K K → pNat K" (anld (anld yc_block_bounds)))
				(r #"yc_block M W N C P D Q R → pNat R" (anld (anld yc_block_bounds)))
				(n #"word_below (pAdd K R) i → pNat i" (word_belowNat Lid))
				(p #"pNat K ∧ pNat R ∧ pNat i → ¬ paLT i K ∧ paLT i (pAdd K R) → ∃ j (word_below R j ∧ pAdd K j = i)" (!! yq_part_index j))
				(l #"yc_block M W N A K B K K → seq_of C P seq_univ ∧ seq_of D Q seq_univ → word_below K i → yc_sync M W N (value (bytes_cat A K C) i) (value (bytes_cat B K D) i)" yc_cat_sync_l)
				(d #"yc_block M W N A K B K K ∧ yc_block M W N C P D Q R → word_below R j ∧ pAdd K j = i → yc_sync M W N (value (bytes_cat A K C) i) (value (bytes_cat B K D) i)" (sylc yc_cat_sync_r (anwl a) anr))
				(e #"yc_block M W N A K B K K ∧ yc_block M W N C P D Q R → ∃ j (word_below R j ∧ pAdd K j = i) → yc_sync M W N (value (bytes_cat A K C) i) (value (bytes_cat B K D) i)" (!! opsElim j d))
				(h #"yc_block M W N A K B K K ∧ yc_block M W N C P D Q R → word_below (pAdd K R) i → yc_sync M W N (value (bytes_cat A K C) i) (value (bytes_cat B K D) i)" (by taut b k r n p l e (word_below K i) (word_below (pAdd K R) i)))
				(!! yc_all_sync_of i h)))
	))
