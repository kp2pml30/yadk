(define-library (model yair raw blockshift)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw blockcat) F) model/yair/raw/blockcat:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/blockshift"))
		(import-unit F model/yair/raw/blockcat:F)
		(theorem F yc_cat_history ((W N A K class))
			#"seq_of W N seq_univ ∧ seq_of A K seq_univ → yc_history W (bytes_cat W N A) N"
			(proof
				(n #"seq_of W N seq_univ → pNat N" seq_nat)
				(l #"pNat N → ¬ paLT N N" ordIrrefl)
				(v #"seq_of W N seq_univ ∧ seq_of A K seq_univ → pNat N ∧ ¬ paLT N N → word_below N i → value W i = value (bytes_cat W N A) i" yc_cat_value_l)
				(h #"seq_of W N seq_univ ∧ seq_of A K seq_univ → word_below N i → value W i = value (bytes_cat W N A) i" (by taut n l v))
				(!! yc_history_of i h)))
		(theorem F yc_shift_bound ((W N A K R class))
			#"seq_of W N seq_univ ∧ seq_of A K seq_univ → pNat R ∧ ¬ paLT K R → pNat (pAdd N K) ∧ pNat (pAdd N R) ∧ ¬ paLT (pAdd N K) (pAdd N R)"
			(proof
				(n #"seq_of W N seq_univ → pNat N" seq_nat)
				(k #"seq_of A K seq_univ → pNat K" seq_nat)
				(p #"pNat N → pNat K → pNat (pAdd N K)" pAddNat)
				(q #"pNat N → pNat R → pNat (pAdd N R)" pAddNat)
				(l #"pNat N ∧ pNat K ∧ pNat R → ¬ paLT K R → ¬ paLT (pAdd N K) (pAdd N R)" yc_cat_bound_r)
				(by taut n k p q l)))
		# The paired reads occupy the interval from N up to T in both lists
		(def F local yc_band ((M W N V Z T class) (dummy i set)) wff
			#"∀ i (word_below T i ∧ ¬ paLT i N → yc_sync M W N (value V i) (value Z i))")
		(theorem F yc_band_of ((bound i set) (G wff) (M W N V Z T class)
				(h #"G → word_below T i ∧ ¬ paLT i N → yc_sync M W N (value V i) (value Z i)"))
			#"G → yc_band M W N V Z T" '(!! iald i h))
		(theorem F yc_band_at ((M W N V Z T class) (i set))
			#"yc_band M W N V Z T → word_below T i ∧ ¬ paLT i N → yc_sync M W N (value V i) (value Z i)"
			(proof
				(h #"yc_band M W N V Z T → ∀ j (word_below T j ∧ ¬ paLT j N → yc_sync M W N (value V j) (value Z j))" Lid)
				(by inst h i)))
		(theorem F yc_block_band ((M W N A K B J R class))
			#"seq_of W N seq_univ ∧ yc_block M W N A K B J R → yc_band M W N (bytes_cat W N A) (bytes_cat W N B) (pAdd N R)"
			(proof
				(n #"seq_of W N seq_univ → pNat N" seq_nat)
				(r #"yc_block M W N A K B J R → pNat R" (anld (anld yc_block_bounds)))
				(t #"word_below (pAdd N R) i → pNat i" (word_belowNat Lid))
				(p #"pNat N ∧ pNat R ∧ pNat i → ¬ paLT i N ∧ paLT i (pAdd N R) → ∃ j (word_below R j ∧ pAdd N j = i)" (!! yq_part_index j))
				(a #"seq_of W N seq_univ ∧ yc_block M W N A K B J R → word_below R j ∧ pAdd N j = i → yc_sync M W N (value (bytes_cat W N A) i) (value (bytes_cat W N B) i)" (sylc yc_cat_sync_r (iand anl anl) anr))
				(e #"seq_of W N seq_univ ∧ yc_block M W N A K B J R → ∃ j (word_below R j ∧ pAdd N j = i) → yc_sync M W N (value (bytes_cat W N A) i) (value (bytes_cat W N B) i)" (!! opsElim j a))
				(h #"seq_of W N seq_univ ∧ yc_block M W N A K B J R → word_below (pAdd N R) i ∧ ¬ paLT i N → yc_sync M W N (value (bytes_cat W N A) i) (value (bytes_cat W N B) i)" (by taut n r t p e (word_below (pAdd N R) i)))
				(!! yc_band_of i h)))
	))
