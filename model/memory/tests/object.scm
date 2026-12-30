(define-library (model memory tests object)
	(import (owl toplevel)
		(core file)
		(prefix (only (model memory object step) F) model/memory/object/step:))
	(export F)
	(begin
		(define F (unit "model/memory/tests/object"))
		(import-unit F model/memory/object/step:F)
		(theorem F pub sw_is_hb ((G class) (a b set)) #"related (object_sw G) a b → related (object_hb G) a b"
			(proof
				(s #"object_sw G ⊆ object_hb G" object_sw_sub_hb)
				(r #"object_sw G ⊆ object_hb G → related (object_sw G) a b → related (object_hb G) a b" related_sub)
				(by taut s r)))
		(theorem F pub rpo_is_po ((G class) (a b set)) #"ex_wf G → related (object_rpo G) a b → related (ex_po G) a b"
			(proof
				(s #"ex_wf G → object_rpo G ⊆ ex_po G" object_rpo_sub_po)
				(r #"object_rpo G ⊆ ex_po G → related (object_rpo G) a b → related (ex_po G) a b" related_sub)
				(by taut s r)))
		(theorem F pub rhb_irreflexive ((G class) (a set)) #"object_consistent G → ¬ related (object_rhb G) a a"
			(proof
				(c #"object_consistent G → object_coherent G ∧ object_atomic G" consistent_c20)
				(k #"object_coherent G → related (object_rhb G) a a → ¬ a = a ∧ ¬ related (ex_eco G) a a" coherent_at)
				(e #"a = a" mEqId)
				(by taut c k e)))
		(theorem F pub new_is_no_write ((G class) (a set)) #"a ∈ ex_N G → ¬ a ∈ ex_W G"
			(proof
				(n #"a ∈ ex_N G → ¬ a ∈ ex_access G" ex_N_not_access)
				(m #"a ∈ ex_access G ↔ a ∈ ex_R G ∨ a ∈ ex_W G" in_ex_access)
				(by taut n m)))
		(theorem F pub reach_wf ((P G class)) #"object_reach P G → ex_wf G"
			(proof
				(c #"object_reach P G → object_consistent G ∧ runs P G" object_reach_consistent)
				(w #"object_consistent G → ex_wf G" consistent_wf)
				(by taut c w)))
		(theorem F pub reach_no_init ((P G class) (a set)) #"object_reach P G → ¬ a ∈ ex_init G"
			(proof
				(c #"object_reach P G → object_consistent G ∧ runs P G" object_reach_consistent)
				(n #"object_consistent G → ¬ a ∈ ex_init G" object_no_init)
				(by taut c n)))
		(theorem F pub reach_write_located ((P G class) (a set) (bound o set)) #"object_reach P G → a ∈ ex_W G → ∃ o loc_of o (ex_loc G a)"
			(proof
				(c #"object_reach P G → object_consistent G ∧ runs P G" object_reach_consistent)
				(t #"object_consistent G → wf_new G ∧ typed G ∧ fresh G" consistent_object)
				(m #"a ∈ ex_access G ↔ a ∈ ex_R G ∨ a ∈ ex_W G" in_ex_access)
				(l #"typed G → a ∈ ex_access G → ∃ o loc_of o (ex_loc G a)" typed_located)
				(by taut c t m l)))
		(theorem F pub fresh_of_porf ((G class) (bound x o n set))
			#"∀ x ∀ o (mentions G o x → ∃ n (makes G o n ∧ related (ex_porf G) n x ∧ ¬ related (ex_porf G) x n)) → fresh G"
			(proof
				(u #"related (union_class (ex_po G) (ex_rf G)) x n ↔ related (ex_po G) x n ∨ related (ex_rf G) x n" related_union)
				(b #"related (union_class (ex_po G) (ex_rf G)) x n → related (ex_porf G) x n" related_closure_base)
				(k1 #"makes G o n ∧ related (ex_porf G) n x ∧ ¬ related (ex_porf G) x n → makes G o n ∧ related (ex_porf G) n x ∧ ¬ related (ex_po G) x n" (by taut u b))
				(k2 #"makes G o n ∧ related (ex_porf G) n x ∧ ¬ related (ex_porf G) x n → ∃ m (makes G o m ∧ related (ex_porf G) m x ∧ ¬ related (ex_po G) x m)" (by exi k1 n))
				(k3 #"∃ n (makes G o n ∧ related (ex_porf G) n x ∧ ¬ related (ex_porf G) x n) → ∃ m (makes G o m ∧ related (ex_porf G) m x ∧ ¬ related (ex_po G) x m)" (!! eex n k2))
				(k4 #"(mentions G o x → ∃ n (makes G o n ∧ related (ex_porf G) n x ∧ ¬ related (ex_porf G) x n)) → (mentions G o x → ∃ m (makes G o m ∧ related (ex_porf G) m x ∧ ¬ related (ex_po G) x m))" (by taut k3))
				(g #"∀ x ∀ o (mentions G o x → ∃ n (makes G o n ∧ related (ex_porf G) n x ∧ ¬ related (ex_porf G) x n)) → ∀ x ∀ o (mentions G o x → ∃ m (makes G o m ∧ related (ex_porf G) m x ∧ ¬ related (ex_po G) x m))" (!! alimi x (!! alimi o k4)))
				(d #"fresh G ↔ ∀ x ∀ o (mentions G o x → ∃ m (makes G o m ∧ related (ex_porf G) m x ∧ ¬ related (ex_po G) x m))" Lbiid)
				(by taut g d)))
		(theorem F pub range_has_octet ((o a n b set)) #"(a = b ∨ paLT a b) ∧ paLT b (pAdd a n) → overlap (loc_range o a n) (loc_octet o b)"
			(proof
				(v #"(a = b ∨ paLT a b) ∧ paLT b (pAdd a n) → overlap (loc_octet o b) (loc_range o a n)" overlap_octet_range)
				(s #"overlap (loc_octet o b) (loc_range o a n) → overlap (loc_range o a n) (loc_octet o b)" overlap_symmetric)
				(by taut v s)))
		(theorem F pub range_of_one ((o a n set)) #"pNat a ∧ n = ms mz → overlap (loc_octet o a) (loc_range o a n)"
			(proof
				(z #"pNat mz" pZeroNat)
				(s #"pNat a → pNat mz → pAdd a (ms mz) = ms (pAdd a mz)" pAddS)
				(p #"pNat a → pAdd a mz = a" pAdd0)
				(l #"pNat a → paLT a (ms a)" ordLtSuccSelf)
				(c1 #"n = ms mz → (paLT a (pAdd a n) ↔ paLT a (pAdd a (ms mz)))" (by congr))
				(c2 #"pAdd a (ms mz) = ms (pAdd a mz) → (paLT a (pAdd a (ms mz)) ↔ paLT a (ms (pAdd a mz)))" (by congr))
				(c3 #"pAdd a mz = a → (paLT a (ms (pAdd a mz)) ↔ paLT a (ms a))" (by congr))
				(e #"a = a" mEqId)
				(v #"(a = a ∨ paLT a a) ∧ paLT a (pAdd a n) → overlap (loc_octet o a) (loc_range o a n)" overlap_octet_range)
				(by taut z s p l c1 c2 c3 e v)))
		(theorem F pub mixed_is_ub ((P class) (g a b set))
			#"object_reach P g ∧ (a ∈ ex_access g ∧ b ∈ ex_access g) ∧ (ex_loc g a = ex_loc g b ∧ (ex_ord g a = ord_na ∧ ¬ ex_ord g b = ord_na)) → object_ub P"
			(proof
				(m #"(a ∈ ex_access g ∧ b ∈ ex_access g) ∧ ((ex_loc g a = ex_loc g b ∧ (ex_ord g a = ord_na ∧ ¬ ex_ord g b = ord_na)) ∨ overlap (ex_loc g a) (ex_loc g b)) → mixed g" mixed_at)
				(u #"object_reach P g ∧ (racy g (object_hb g) ∨ mixed g) → object_ub P" object_ub_at)
				(by taut m u)))
		(theorem F pub empty_object ((P class))
			#"object_consistent empty_class ∧ (object_reach P empty_class ∧ (¬ racy empty_class (object_hb empty_class) ∧ ¬ mixed empty_class))"
			(proof
				(c #"object_consistent empty_class" object_consistent_empty)
				(r #"object_reach P empty_class" object_reach_empty)
				(u #"ex_race empty_class (object_hb empty_class) x y ↔ (x ∈ ex_access empty_class ∧ y ∈ ex_access empty_class) ∧ ¬ x = y ∧ ex_loc empty_class x = ex_loc empty_class y ∧ (x ∈ ex_W empty_class ∨ y ∈ ex_W empty_class) ∧ (ex_ord empty_class x = ord_na ∨ ex_ord empty_class y = ord_na) ∧ ¬ related (object_hb empty_class) x y ∧ ¬ related (object_hb empty_class) y x" Lbiid)
				(n #"¬ x ∈ ex_access empty_class" access_none)
				(k1 #"ex_race empty_class (object_hb empty_class) x y → ¬ racy empty_class (object_hb empty_class)" (by taut u n))
				(k2 #"∃ x ∃ y ex_race empty_class (object_hb empty_class) x y → ¬ racy empty_class (object_hb empty_class)" (!! eex x (!! eex y k1)))
				(d #"racy empty_class (object_hb empty_class) ↔ ∃ x ∃ y ex_race empty_class (object_hb empty_class) x y" Lbiid)
				(m #"¬ mixed empty_class" mixed_empty)
				(by taut c r k2 d m)))))
