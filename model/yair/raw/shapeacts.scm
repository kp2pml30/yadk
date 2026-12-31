(define-library (model yair raw shapeacts)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw shapetwo) F) model/yair/raw/shapetwo:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/shapeacts"))
		(import-unit F model/yair/raw/shapetwo:F)
		(def F local yc_access_order ((O class)) wff #"is_order O ∧ ¬ O = ord_sc")
		(theorem F yc_access_order_of ((O class))
			#"O = ord_na ∨ O = ord_rlx ∨ O = ord_acq ∨ O = ord_rel → yc_access_order O"
			(proof
				(d #"¬ ord_na = ord_rlx ∧ ¬ ord_na = ord_acq ∧ ¬ ord_na = ord_rel ∧ ¬ ord_na = ord_acqrel ∧ ¬ ord_na = ord_sc ∧ ¬ ord_rlx = ord_acq ∧ ¬ ord_rlx = ord_rel ∧ ¬ ord_rlx = ord_acqrel ∧ ¬ ord_rlx = ord_sc ∧ ¬ ord_acq = ord_rel ∧ ¬ ord_acq = ord_acqrel ∧ ¬ ord_acq = ord_sc ∧ ¬ ord_rel = ord_acqrel ∧ ¬ ord_rel = ord_sc ∧ ¬ ord_acqrel = ord_sc" orders_differ)
				(n #"O = ord_na → O = ord_sc → ord_na = ord_sc" Teqtr3)
				(r #"O = ord_rlx → O = ord_sc → ord_rlx = ord_sc" Teqtr3)
				(a #"O = ord_acq → O = ord_sc → ord_acq = ord_sc" Teqtr3)
				(w #"O = ord_rel → O = ord_sc → ord_rel = ord_sc" Teqtr3)
				(by taut d n r a w (yc_access_order O) (is_order O))))
		(theorem F yc_load_order ((O class)) #"ym_load_order O → yc_access_order O"
			'(Lsyl yc_access_order_of orl))
		(theorem F yc_store_order ((O class)) #"ym_store_order O → yc_access_order O"
			(proof
				(h #"ym_store_order O → O = ord_na ∨ O = ord_rlx ∨ O = ord_acq ∨ O = ord_rel" (by taut (ym_store_order O)))
				(Lsyl yc_access_order_of h)))
		(theorem F yc_plain_label ((T L O X D Q C class) (ht #"is_set T") (hl #"is_set L") (ho #"is_set O") (hx #"is_set X"))
			#"yc_valid_label T L O X excl_no → yc_valid (ym_action (ym_label T L O X) D Q C) ∧ ¬ yc_wex (ym_action (ym_label T L O X) D Q C)"
			(proof
				(v #"yc_valid_label T L O X excl_no → yc_valid (ym_action (pair T (pair L (pair O (pair X excl_no)))) D Q C)" (yc_valid_of ht hl ho hx ym_no_set))
				(e #"yc_excl (ym_action (pair T (pair L (pair O (pair X excl_no)))) D Q C) = excl_no" (yc_excl_of ht hl ho hx ym_no_set))
				(t #"yc_excl (ym_action (pair T (pair L (pair O (pair X excl_no)))) D Q C) = excl_yes → excl_no = excl_yes" (ax_mp e Teqtr3))
				(d #"¬ excl_no = excl_yes" excl_differ)
				(n #"¬ yc_wex (ym_action (pair T (pair L (pair O (pair X excl_no)))) D Q C)" (by taut t d (yc_wex (ym_action (pair T (pair L (pair O (pair X excl_no)))) D Q C))))
				(iand v (La1i n))))
		(theorem F yc_access_not_fence ((T class)) #"yc_access_kind T → ¬ T = kind_fence"
			(proof
				(d #"¬ kind_read = kind_write ∧ ¬ kind_read = kind_fence ∧ ¬ kind_write = kind_fence" kinds_differ)
				(r #"T = kind_read → T = kind_fence → kind_read = kind_fence" Teqtr3)
				(w #"T = kind_write → T = kind_fence → kind_write = kind_fence" Teqtr3)
				(by taut d r w (yc_access_kind T))))
		(theorem F yc_plain_access ((T L O X D Q C class) (ht #"is_set T") (hl #"is_set L") (ho #"is_set O") (hx #"is_set X") (hk #"yc_access_kind T"))
			#"yc_access_order O → yc_typed L X → yc_valid (ym_action (ym_label T L O X) D Q C) ∧ ¬ yc_wex (ym_action (ym_label T L O X) D Q C)"
			(proof
				(e #"excl_no = excl_no" mEqId)
				(n #"¬ T = kind_fence" (ax_mp hk yc_access_not_fence))
				(v #"yc_access_order O ∧ yc_typed L X → yc_valid_label T L O X excl_no" (by taut e n (yc_access_order O) (yc_valid_label T L O X excl_no)))
				(exp (Lsyl (yc_plain_label ht hl ho hx) v))))
		# The base of a buffer need not be a number
		(theorem F yc_plain_octet ((W T K O D Q C class) (p i b a set) (ht #"is_set T") (ho #"is_set O") (hk #"yc_access_kind T"))
			#"yc_access_order O ∧ word_below K i → word_below word_mod8 b ∧ a = ym_action (ym_label T (ym_octet (pAdd p i)) O b) D Q C → yc_valid a ∧ yc_adj W i a"
			(proof
				(s #"word_below K i → is_set (pAdd p i)" (Lsyl (ax_mp set_is_set yq_add_set) (word_belowNat Lid)))
				(t #"is_set (pAdd p i) → pNat b ∧ paLT b word_mod8 → yc_typed (ym_octet (pAdd p i)) b" yc_typed_octet_at)
				(n #"word_below word_mod8 b → pNat b ∧ paLT b word_mod8" (iand (word_belowNat Lid) anr))
				(v #"yc_access_order O → yc_typed (ym_octet (pAdd p i)) b → yc_valid (ym_action (ym_label T (ym_octet (pAdd p i)) O b) D Q C) ∧ ¬ yc_wex (ym_action (ym_label T (ym_octet (pAdd p i)) O b) D Q C)" (yc_plain_access ht ym_octet_set ho set_is_set hk))
				(c #"a = ym_action (ym_label T (ym_octet (pAdd p i)) O b) D Q C → (yc_valid a ∧ ¬ yc_wex a ↔ yc_valid (ym_action (ym_label T (ym_octet (pAdd p i)) O b) D Q C) ∧ ¬ yc_wex (ym_action (ym_label T (ym_octet (pAdd p i)) O b) D Q C))" (by congr))
				(j #"¬ yc_wex a → yc_adj W i a" yc_adj_plain)
				(by taut s t n v c j)))
		(theorem F yc_shape_octets ((T K D Q C class) (p o y set) (ht #"is_set T") (hk #"yc_access_kind T"))
			#"yc_access_order o ∧ (pNat K ∧ pNat y) → yc_shape (ym_octets T p K o y D Q C) K"
			(proof
				(s #"yc_access_order o ∧ (pNat K ∧ pNat y) → seq_of (ym_octets T p K o y D Q C) K seq_univ" (Lsyl ym_octets_seq anr))
				(a #"bytes_at (ym_octets T p K o y D Q C) i z ↔ word_below K i ∧ ∃ b (word_octet y i b ∧ z = ym_action (ym_label T (ym_octet (pAdd p i)) o b) D Q C)" (!! ym_octets_at b))
				(t #"word_octet y i b → word_below word_mod8 b" (!! xOctetBelow i))
				(v #"yc_access_order o ∧ word_below K i → word_below word_mod8 b ∧ z = ym_action (ym_label T (ym_octet (pAdd p i)) o b) D Q C → yc_valid z ∧ yc_adj (ym_octets T p K o y D Q C) i z" (yc_plain_octet ht set_is_set hk))
				(h #"yc_access_order o ∧ word_below K i → word_octet y i b ∧ z = ym_action (ym_label T (ym_octet (pAdd p i)) o b) D Q C → yc_valid z ∧ yc_adj (ym_octets T p K o y D Q C) i z" (by taut t v))
				(g #"yc_access_order o ∧ word_below K i → ∃ b (word_octet y i b ∧ z = ym_action (ym_label T (ym_octet (pAdd p i)) o b) D Q C) → yc_valid z ∧ yc_adj (ym_octets T p K o y D Q C) i z" (!! opsElim b h))
				(f #"yc_access_order o ∧ (pNat K ∧ pNat y) → bytes_at (ym_octets T p K o y D Q C) i z → yc_valid z ∧ yc_adj (ym_octets T p K o y D Q C) i z" (by taut a g))
				(!! yc_shape_of i z s f)))
		(theorem F yc_access_typed ((P K L O Y class)) #"ym_access P K L O → yb_bits (pMul u8 K) Y → yc_typed (ym_word P K) Y"
			'(Lsyl yc_typed_word (iand yq_access_base ym_access_nat)))
		(theorem F yc_shape_actions ((T K L D Q C W N class) (p o y set) (ht #"is_set T") (hk #"yc_access_kind T"))
			#"ym_access p K L o ∧ yc_access_order o ∧ yb_bits (pMul u8 K) y → ym_actions T p K o y D Q C W N → yc_shape W N"
			(proof
				(a #"ym_actions T p K o y D Q C W N → (N = K ∧ W = ym_octets T p K o y D Q C) ∨ (N = u1 ∧ W = bytes_one (ym_action (ym_label T (ym_word p K) o y) D Q C))" ym_actions_way)
				(l #"N = K ∧ W = ym_octets T p K o y D Q C → (yc_shape W N ↔ yc_shape (ym_octets T p K o y D Q C) K)" (by congr))
				(r #"N = u1 ∧ W = bytes_one (ym_action (ym_label T (ym_word p K) o y) D Q C) → (yc_shape W N ↔ yc_shape (bytes_one (ym_action (ym_label T (ym_word p K) o y) D Q C)) u1)" (by congr))
				(k #"ym_access p K L o → pNat K" ym_access_nat)
				(n #"yb_bits (pMul u8 K) y → pNat y" yq_bits_nat)
				(oct #"yc_access_order o ∧ (pNat K ∧ pNat y) → yc_shape (ym_octets T p K o y D Q C) K" (yc_shape_octets ht hk))
				(t #"ym_access p K L o → yb_bits (pMul u8 K) y → yc_typed (ym_word p K) y" yc_access_typed)
				(v #"yc_access_order o → yc_typed (ym_word p K) y → yc_valid (ym_action (ym_label T (ym_word p K) o y) D Q C) ∧ ¬ yc_wex (ym_action (ym_label T (ym_word p K) o y) D Q C)" (yc_plain_access ht ym_word_set set_is_set set_is_set hk))
				(s #"yc_valid (ym_action (ym_label T (ym_word p K) o y) D Q C) ∧ ¬ yc_wex (ym_action (ym_label T (ym_word p K) o y) D Q C) → yc_shape (bytes_one (ym_action (ym_label T (ym_word p K) o y) D Q C)) u1" (ax_mp ym_action_set yc_shape_one))
				(by taut a l r k n oct t v s)))
		(theorem F yc_shape_load ((K L D Q C W N class) (p o y set))
			#"ym_access p K L o ∧ ym_load_order o ∧ yb_bits (pMul u8 K) y → ym_actions kind_read p K o y D Q C W N → yc_shape W N"
			'(Lsyl (yc_shape_actions ym_read_set (ax_mp mEqId orl)) (anim (anim Lid yc_load_order) Lid)))
		(theorem F yc_shape_store ((K L D Q C W N class) (p o y set))
			#"ym_access p K L o ∧ ym_store_order o ∧ yb_bits (pMul u8 K) y → ym_actions kind_write p K o y D Q C W N → yc_shape W N"
			'(Lsyl (yc_shape_actions ym_write_set (ax_mp mEqId orr)) (anim (anim Lid yc_store_order) Lid)))
	))
