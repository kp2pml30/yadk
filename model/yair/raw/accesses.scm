(define-library (model yair raw accesses)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw octets) F) model/yair/raw/octets:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/accesses"))
		(import-unit F model/yair/raw/octets:F)
		(theorem F yq_word_action ((G M W N F S I T E D A C L O class) (m h p k o y set) (he #"is_set E"))
			#"yq_ready G M W N F S I m h → pair I (ym_action (pair T (pair (ym_word p k) (pair o (pair y E)))) D A C) ∈ S → T = kind_read ∨ T = kind_write → ym_access p k L O → yb_bits (pMul u8 k) y → ym_mapped m p k ∧ yq_same G F S I m h (ms I)"
			(proof
				(a #"ym_access p k L O → pNat p" yq_access_base)
				(b #"ym_access p k L O → pNat k" ym_access_nat)
				(c #"yb_bits (pMul u8 k) y → pNat y" yq_bits_nat)
				(w #"yq_ready G M W N F S I m h → pair I (ym_action (pair T (pair (ym_word p k) (pair o (pair y E)))) D A C) ∈ S → T = kind_read ∨ T = kind_write → pNat p ∧ pNat k ∧ pNat y → ym_mapped m p k ∧ yq_same G F S I m h (ms I)" (yq_perform_word he))
				(by taut a b c w)))
		(theorem F yq_word_alone ((G M W N F S I T E D A C L O class) (m h p k o y set) (he #"is_set E"))
			#"yq_ready G M W N F S I m h → yq_part S I (bytes_one (ym_action (pair T (pair (ym_word p k) (pair o (pair y E)))) D A C)) → T = kind_read ∨ T = kind_write → ym_access p k L O → yb_bits (pMul u8 k) y → ym_mapped m p k ∧ yq_same G F S I m h (pAdd I u1)"
			(proof
				(i #"yq_ready G M W N F S I m h → pNat I" yq_ready_nat)
				(p1 #"pNat I → yq_part S I (bytes_one (ym_action (pair T (pair (ym_word p k) (pair o (pair y E)))) D A C)) → pair I (ym_action (pair T (pair (ym_word p k) (pair o (pair y E)))) D A C) ∈ S" (ax_mp ym_action_set (Lcom12 yq_part_one)))
				(w #"yq_ready G M W N F S I m h → pair I (ym_action (pair T (pair (ym_word p k) (pair o (pair y E)))) D A C) ∈ S → T = kind_read ∨ T = kind_write → ym_access p k L O → yb_bits (pMul u8 k) y → ym_mapped m p k ∧ yq_same G F S I m h (ms I)" (yq_word_action he))
				(e #"pNat I → pAdd I u1 = ms I" yq_add_one)
				(c #"pAdd I u1 = ms I → (yq_same G F S I m h (pAdd I u1) ↔ yq_same G F S I m h (ms I))" (by congr))
				(by taut i p1 w e c)))
		# Only a non-atomic access has a list of octets
		(theorem F yq_accesses ((G M W N F S I T D A C class) (m h p k l o y w n set))
			#"yq_ready G M W N F S I m h → yq_part S I w → ym_actions T p k o y D A C w n → T = kind_read ∨ T = kind_write → ym_access p k l o → yb_bits (pMul u8 k) y → ym_mapped m p k ∧ yq_same G F S I m h (pAdd I n)"
			(proof
				(a #"ym_actions T p k o y D A C w n → (o = ord_na ∧ n = k ∧ w = ym_octets T p k o y D A C) ∨ (¬ o = ord_na ∧ n = u1 ∧ w = bytes_one (ym_action (ym_label T (ym_word p k) o y) D A C))" Lid)
				(b #"ym_access p k l o → pNat k" ym_access_nat)
				(d #"yb_bits (pMul u8 k) y → pNat y" yq_bits_nat)
				(e #"o = ord_na → (w = ym_octets T p k o y D A C ↔ w = ym_octets T p k ord_na y D A C)" (by congr))
				(r #"yq_ready G M W N F S I m h → yq_part S I w → w = ym_octets T p k ord_na y D A C → T = kind_read ∨ T = kind_write → pNat k ∧ pNat y → ym_mapped m p k ∧ yq_same G F S I m h (pAdd I k)" yq_perform_octets)
				(s #"w = bytes_one (ym_action (ym_label T (ym_word p k) o y) D A C) → (yq_part S I w ↔ yq_part S I (bytes_one (ym_action (ym_label T (ym_word p k) o y) D A C)))" (by congr))
				(t #"yq_ready G M W N F S I m h → yq_part S I (bytes_one (ym_action (ym_label T (ym_word p k) o y) D A C)) → T = kind_read ∨ T = kind_write → ym_access p k l o → yb_bits (pMul u8 k) y → ym_mapped m p k ∧ yq_same G F S I m h (pAdd I u1)" (yq_word_alone ym_no_set))
				(c #"n = k → (yq_same G F S I m h (pAdd I n) ↔ yq_same G F S I m h (pAdd I k))" (by congr))
				(f #"n = u1 → (yq_same G F S I m h (pAdd I n) ↔ yq_same G F S I m h (pAdd I u1))" (by congr))
				(by taut a b d e r s t c f)))
		# A failed compare has only the exclusive load
		(theorem F yq_update_one ((G M W N F S I D A C class) (m h p k o y set))
			#"yq_ready G M W N F S I m h → yq_part S I (bytes_one (ym_action (ym_label_ex kind_read (ym_word p k) o y) D A C)) → ym_access p k k ord_rlx → yb_bits (pMul u8 k) y → ym_mapped m p k ∧ yq_same G F S I m h (pAdd I u1)"
			(proof
				(t #"kind_read = kind_read" mEqId)
				(r #"yq_ready G M W N F S I m h → yq_part S I (bytes_one (ym_action (ym_label_ex kind_read (ym_word p k) o y) D A C)) → kind_read = kind_read ∨ kind_read = kind_write → ym_access p k k ord_rlx → yb_bits (pMul u8 k) y → ym_mapped m p k ∧ yq_same G F S I m h (pAdd I u1)" (yq_word_alone ym_yes_set))
				(by taut t r)))
		(theorem F yq_update_two ((G M W N F S I D Q A C class) (m h p k o y r z set))
			#"yq_ready G M W N F S I m h → yq_part S I (ym_two (ym_action (ym_label_ex kind_read (ym_word p k) o y) D A C) (ym_action (ym_label_ex kind_write (ym_word p k) r z) Q A C)) → ym_access p k k ord_rlx → yb_bits (pMul u8 k) y → yb_bits (pMul u8 k) z → ym_mapped m p k ∧ yq_same G F S I m h (pAdd I u2)"
			(proof
				(i #"yq_ready G M W N F S I m h → pNat I" yq_ready_nat)
				(j #"pNat I → pNat (ms I)" pSuccNat)
				(a #"pNat I → yq_part S I (ym_two (ym_action (ym_label_ex kind_read (ym_word p k) o y) D A C) (ym_action (ym_label_ex kind_write (ym_word p k) r z) Q A C)) → pair I (ym_action (ym_label_ex kind_read (ym_word p k) o y) D A C) ∈ S ∧ pair (ms I) (ym_action (ym_label_ex kind_write (ym_word p k) r z) Q A C) ∈ S" (ax_mp (iani ym_action_set ym_action_set) (Lcom12 yq_part_two)))
				(t #"kind_read = kind_read" mEqId)
				(l #"yq_ready G M W N F S I m h → pair I (ym_action (ym_label_ex kind_read (ym_word p k) o y) D A C) ∈ S → kind_read = kind_read ∨ kind_read = kind_write → ym_access p k k ord_rlx → yb_bits (pMul u8 k) y → ym_mapped m p k ∧ yq_same G F S I m h (ms I)" (yq_word_action ym_yes_set))
				(d #"yq_ready G M W N F S I m h → yq_path G F S I m h (ms I) v u → pNat (ms I) → yq_ready G M W N F S (ms I) v u" yq_path_ready)
				(f #"kind_write = kind_write" mEqId)
				(w #"yq_ready G M W N F S (ms I) v u → pair (ms I) (ym_action (ym_label_ex kind_write (ym_word p k) r z) Q A C) ∈ S → kind_write = kind_read ∨ kind_write = kind_write → ym_access p k k ord_rlx → yb_bits (pMul u8 k) z → ym_mapped v p k ∧ yq_same G F S (ms I) v u (ms (ms I))" (yq_word_action ym_yes_set))
				(b #"yq_ready G M W N F S I m h ∧ pair (ms I) (ym_action (ym_label_ex kind_write (ym_word p k) r z) Q A C) ∈ S ∧ ym_access p k k ord_rlx ∧ yb_bits (pMul u8 k) z → yq_path G F S I m h (ms I) v u ∧ ym_domain v = ym_domain m → yq_same G F S (ms I) v u (ms (ms I))" (by taut i j d f w))
				(s #"yq_ready G M W N F S I m h ∧ pair (ms I) (ym_action (ym_label_ex kind_write (ym_word p k) r z) Q A C) ∈ S ∧ ym_access p k k ord_rlx ∧ yb_bits (pMul u8 k) z → yq_same G F S I m h (ms I) → yq_same G F S I m h (ms (ms I))" (!! yq_same_chain v u b))
				(e #"pNat I → pAdd I u2 = ms (ms I)" yq_add_two)
				(c #"pAdd I u2 = ms (ms I) → (yq_same G F S I m h (pAdd I u2) ↔ yq_same G F S I m h (ms (ms I)))" (by congr))
				(by taut i a t l s e c)))
	))
