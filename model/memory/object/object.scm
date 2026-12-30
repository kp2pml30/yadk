(define-library (model memory object object)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(prefix (only (model memory exec derived) F) model/memory/exec/derived:))
	(export F)
	(begin
		(define F (unit "model/memory/object/object"))
		(import-unit F model/memory/exec/derived:F)
		# Congruences of what is below: a proof by `congr` that goes through all the values has more dummies than mm0-c takes
		(define F
			(congr-lemmas F
				'((union_class 2 #false) (inter_class 2 #false) (single_class 1 #false) (adjoin_class 2 #false) (sub_class 2 #true)
					(related 3 #true) (relation_on 2 #true) (inverse 1 #false) (compose 2 #false) (restrict 2 #false)
					(irreflexive 1 #true) (transitive 1 #true) (total_on 2 #true) (closure 1 #false) (strict_order 2 #true)
					(down_closed 3 #true) (finite 1 #true)
					(value 2 #false) (value_defined 2 #true) (function_on 2 #true) (domain_in 2 #true) (identity_on 1 #false)
					(cross_class 2 #false) (minus_class 2 #false) (optional 1 #false) (star 1 #false) (immediate 1 #false)
					(field 2 #false) (ex_E 1 #false) (ex_tids 1 #false) (ex_kinds 1 #false) (ex_locs 1 #false) (ex_ords 1 #false)
					(ex_vals 1 #false) (ex_po 1 #false) (ex_rf 1 #false) (ex_mo 1 #false) (ex_rmw 1 #false) (ex_excls 1 #false)
					(ex_tid 2 #false) (ex_kind 2 #false) (ex_loc 2 #false) (ex_ord 2 #false) (ex_val 2 #false) (ex_excl 2 #false)
					(ex_label 2 #false) (at_least_acq 1 #true) (at_least_rel 1 #true)
					(ex_R 1 #false) (ex_W 1 #false) (ex_F 1 #false) (ex_access 1 #false) (ex_Rex 1 #false) (ex_Wex 1 #false)
					(ex_thread 2 #false) (ex_init 1 #false) (label_on 2 #true) (wf_labels 1 #true) (wf_po 1 #true) (wf_init 1 #true)
					(wf_rf 1 #true) (wf_mo 1 #true) (wf_rmw 1 #true) (wf_orders 1 #true) (ex_wf 1 #true) (ex_complete 1 #true)
					(ex_same_loc 1 #false) (ex_same_tid 1 #false) (ex_other_tid 1 #false) (internal 2 #false) (external 2 #false)
					(ex_po_loc 1 #false) (ex_fr 1 #false) (ex_eco 1 #false) (racy 2 #true))))
		(def F loc_slot ((O I class)) class #"pair mz (pair O I)")
		(def F loc_octet ((O A class)) class #"pair (ms mz) (pair O A)")
		(def F is_slot ((L class) (dummy o i set)) wff #"∃ o ∃ i L = loc_slot o i")
		(def F is_octet ((L class) (dummy o a set)) wff #"∃ o ∃ a L = loc_octet o a")
		(def F loc_of ((O L class) (dummy i set)) wff #"∃ i (L = loc_slot O i ∨ L = loc_octet O i)")
		(def F val_word ((W class)) class #"pair mz W")
		(def F val_ref ((O class)) class #"pair (ms mz) O")
		(def F kind_new () class #"ms (ms (ms mz))")
		(def F ex_N ((G class) (dummy x set)) class #"{x | x ∈ ex_E G ∧ ex_kind G x = kind_new}")
		(def F makes ((G O N class)) wff #"N ∈ ex_N G ∧ ex_loc G N = O")
		(def F wf_new ((G class) (dummy x y o set)) wff
			#"∀ x ∀ y (x ∈ ex_N G ∧ y ∈ ex_N G ∧ ex_loc G x = ex_loc G y → x = y) ∧ ∀ x ∀ o (x ∈ ex_init G → ¬ loc_of o (ex_loc G x))")
		(def F typed ((G class) (dummy x set)) wff
			#"∀ x (x ∈ ex_access G → (is_slot (ex_loc G x) → ¬ ex_ord G x = ord_na) ∧ (is_octet (ex_loc G x) → ex_ord G x = ord_na))")
		(def F ex_porf ((G class)) class #"closure (union_class (ex_po G) (ex_rf G))")
		(def F mentions ((G O A class)) wff #"A ∈ ex_access G ∧ (loc_of O (ex_loc G A) ∨ ex_val G A = val_ref O)")
		(def F fresh ((G class) (dummy x o n set)) wff
			#"∀ x ∀ o (mentions G o x → ∃ n (makes G o n ∧ related (ex_porf G) n x ∧ ¬ related (ex_porf G) x n))")
		(theorem F pub in_ex_N ((G class) (a set)) #"a ∈ ex_N G ↔ a ∈ ex_E G ∧ ex_kind G a = kind_new"
			(proof (c #"x = a → (x ∈ ex_E G ∧ ex_kind G x = kind_new ↔ a ∈ ex_E G ∧ ex_kind G a = kind_new)" (by congr)) (!! in_abs x c)))
		(theorem F pub ex_N_sub ((G class)) #"ex_N G ⊆ ex_E G"
			(proof
				(m #"x ∈ ex_N G ↔ x ∈ ex_E G ∧ ex_kind G x = kind_new" in_ex_N)
				(k #"x ∈ ex_N G → x ∈ ex_E G" (by taut m))
				(!! ax_gen x k)))
		(theorem F pub kind_new_differs () #"¬ kind_read = kind_new ∧ ¬ kind_write = kind_new ∧ ¬ kind_fence = kind_new"
			(proof
				(nd #"¬ mz = ms mz ∧ ¬ mz = ms (ms mz) ∧ ¬ kind_read = kind_new ∧ ¬ mz = ms (ms (ms (ms mz))) ∧ ¬ mz = ms (ms (ms (ms (ms mz)))) ∧ ¬ ms mz = ms (ms mz) ∧ ¬ kind_write = kind_new ∧ ¬ ms mz = ms (ms (ms (ms mz))) ∧ ¬ ms mz = ms (ms (ms (ms (ms mz)))) ∧ ¬ kind_fence = kind_new ∧ ¬ ms (ms mz) = ms (ms (ms (ms mz))) ∧ ¬ ms (ms mz) = ms (ms (ms (ms (ms mz)))) ∧ ¬ ms (ms (ms mz)) = ms (ms (ms (ms mz))) ∧ ¬ ms (ms (ms mz)) = ms (ms (ms (ms (ms mz)))) ∧ ¬ ms (ms (ms (ms mz))) = ms (ms (ms (ms (ms mz))))"
					numerals_differ)
				(by taut nd)))
		(theorem F pub ex_N_not_access ((G class) (a set)) #"a ∈ ex_N G → ¬ a ∈ ex_access G"
			(proof
				(n #"a ∈ ex_N G ↔ a ∈ ex_E G ∧ ex_kind G a = kind_new" in_ex_N)
				(m #"a ∈ ex_access G ↔ a ∈ ex_R G ∨ a ∈ ex_W G" in_ex_access)
				(r #"a ∈ ex_R G ↔ a ∈ ex_E G ∧ ex_kind G a = kind_read" in_ex_R)
				(w #"a ∈ ex_W G ↔ a ∈ ex_E G ∧ ex_kind G a = kind_write" in_ex_W)
				(t1 #"ex_kind G a = kind_read → ex_kind G a = kind_new → kind_read = kind_new" Teqtr3)
				(t2 #"ex_kind G a = kind_write → ex_kind G a = kind_new → kind_write = kind_new" Teqtr3)
				(kd #"¬ kind_read = kind_new ∧ ¬ kind_write = kind_new ∧ ¬ kind_fence = kind_new" kind_new_differs)
				(by taut n m r w t1 t2 kd)))
		(theorem F pub ex_N_not_init ((G class) (a set)) #"ex_wf G → a ∈ ex_N G → ¬ a ∈ ex_init G"
			(proof
				(i #"ex_wf G → ex_init G ⊆ ex_W G" ex_init_write)
				(s #"ex_init G ⊆ ex_W G → a ∈ ex_init G → a ∈ ex_W G" sub_mem)
				(n #"a ∈ ex_N G → ¬ a ∈ ex_access G" ex_N_not_access)
				(m #"a ∈ ex_access G ↔ a ∈ ex_R G ∨ a ∈ ex_W G" in_ex_access)
				(by taut i s n m)))
		(theorem F pub new_unique ((G class) (a b set)) #"wf_new G → a ∈ ex_N G ∧ b ∈ ex_N G ∧ ex_loc G a = ex_loc G b → a = b"
			(proof
				(v #"wf_new G ↔ ∀ x ∀ y (x ∈ ex_N G ∧ y ∈ ex_N G ∧ ex_loc G x = ex_loc G y → x = y) ∧ ∀ x ∀ o (x ∈ ex_init G → ¬ loc_of o (ex_loc G x))" Lbiid)
				(h #"wf_new G → ∀ x ∀ y (x ∈ ex_N G ∧ y ∈ ex_N G ∧ ex_loc G x = ex_loc G y → x = y)" (by taut v))
				(by inst h a b)))
		(theorem F pub makes_unique ((G class) (o a b set)) #"wf_new G → makes G o a ∧ makes G o b → a = b"
			(proof
				(u #"wf_new G → a ∈ ex_N G ∧ b ∈ ex_N G ∧ ex_loc G a = ex_loc G b → a = b" new_unique)
				(m1 #"makes G o a ↔ a ∈ ex_N G ∧ ex_loc G a = o" Lbiid)
				(m2 #"makes G o b ↔ b ∈ ex_N G ∧ ex_loc G b = o" Lbiid)
				(e #"ex_loc G b = o → (ex_loc G a = ex_loc G b ↔ ex_loc G a = o)" (by congr))
				(by taut u m1 m2 e)))
		(theorem F pub init_not_object ((G class) (a o set)) #"wf_new G → a ∈ ex_init G → ¬ loc_of o (ex_loc G a)"
			(proof
				(v #"wf_new G ↔ ∀ x ∀ y (x ∈ ex_N G ∧ y ∈ ex_N G ∧ ex_loc G x = ex_loc G y → x = y) ∧ ∀ x ∀ p (x ∈ ex_init G → ¬ loc_of p (ex_loc G x))" Lbiid)
				(h #"wf_new G → ∀ x ∀ p (x ∈ ex_init G → ¬ loc_of p (ex_loc G x))" (by taut v))
				(by inst h a o)))
		(theorem F pub typed_slot ((G class) (a set)) #"typed G → a ∈ ex_access G ∧ is_slot (ex_loc G a) → ¬ ex_ord G a = ord_na"
			(proof
				(h #"typed G → ∀ x (x ∈ ex_access G → (is_slot (ex_loc G x) → ¬ ex_ord G x = ord_na) ∧ (is_octet (ex_loc G x) → ex_ord G x = ord_na))" Lid)
				(i #"typed G → (a ∈ ex_access G → (is_slot (ex_loc G a) → ¬ ex_ord G a = ord_na) ∧ (is_octet (ex_loc G a) → ex_ord G a = ord_na))" (by inst h a))
				(by taut i)))
		(theorem F pub typed_octet ((G class) (a set)) #"typed G → a ∈ ex_access G ∧ is_octet (ex_loc G a) → ex_ord G a = ord_na"
			(proof
				(h #"typed G → ∀ x (x ∈ ex_access G → (is_slot (ex_loc G x) → ¬ ex_ord G x = ord_na) ∧ (is_octet (ex_loc G x) → ex_ord G x = ord_na))" Lid)
				(i #"typed G → (a ∈ ex_access G → (is_slot (ex_loc G a) → ¬ ex_ord G a = ord_na) ∧ (is_octet (ex_loc G a) → ex_ord G a = ord_na))" (by inst h a))
				(by taut i)))
		(theorem F pub fresh_at ((G class) (o a set) (bound n set))
			#"fresh G → mentions G o a → ∃ n (makes G o n ∧ related (ex_porf G) n a ∧ ¬ related (ex_porf G) a n)"
			(proof
				(h #"fresh G → ∀ x ∀ p (mentions G p x → ∃ n (makes G p n ∧ related (ex_porf G) n x ∧ ¬ related (ex_porf G) x n))" Lid)
				(by inst h a o)))
		# The graph with no events has no accesses and makes no object
		(theorem F new_none ((a set)) #"¬ a ∈ ex_N empty_class"
			(proof
				(m #"a ∈ ex_N empty_class ↔ a ∈ ex_E empty_class ∧ ex_kind empty_class a = kind_new" in_ex_N)
				(n #"¬ a ∈ ex_E empty_class" event_none)
				(by taut m n)))
		(theorem F access_none ((a set)) #"¬ a ∈ ex_access empty_class"
			(proof
				(m #"a ∈ ex_access empty_class ↔ a ∈ ex_R empty_class ∨ a ∈ ex_W empty_class" in_ex_access)
				(r #"¬ a ∈ ex_R empty_class" read_none)
				(w #"¬ a ∈ ex_W empty_class" write_none)
				(by taut m r w)))
		(theorem F pub wf_new_empty () #"wf_new empty_class"
			(proof
				(n #"¬ x ∈ ex_N empty_class" new_none)
				(p1 #"x ∈ ex_N empty_class ∧ y ∈ ex_N empty_class ∧ ex_loc empty_class x = ex_loc empty_class y → x = y" (by taut n))
				(a1 #"∀ x ∀ y (x ∈ ex_N empty_class ∧ y ∈ ex_N empty_class ∧ ex_loc empty_class x = ex_loc empty_class y → x = y)" (!! ax_gen x (!! ax_gen y p1)))
				(ni #"¬ x ∈ ex_init empty_class" thread_none)
				(p2 #"x ∈ ex_init empty_class → ¬ loc_of p (ex_loc empty_class x)" (by taut ni))
				(a2 #"∀ x ∀ p (x ∈ ex_init empty_class → ¬ loc_of p (ex_loc empty_class x))" (!! ax_gen x (!! ax_gen p p2)))
				(v #"wf_new empty_class ↔ ∀ x ∀ y (x ∈ ex_N empty_class ∧ y ∈ ex_N empty_class ∧ ex_loc empty_class x = ex_loc empty_class y → x = y) ∧ ∀ x ∀ p (x ∈ ex_init empty_class → ¬ loc_of p (ex_loc empty_class x))" Lbiid)
				(by taut v a1 a2)))
		(theorem F pub typed_empty () #"typed empty_class"
			(proof
				(n #"¬ x ∈ ex_access empty_class" access_none)
				(k #"x ∈ ex_access empty_class → (is_slot (ex_loc empty_class x) → ¬ ex_ord empty_class x = ord_na) ∧ (is_octet (ex_loc empty_class x) → ex_ord empty_class x = ord_na)" (by taut n))
				(!! ax_gen x k)))
		(theorem F pub fresh_empty () #"fresh empty_class"
			(proof
				(m #"mentions empty_class p x ↔ x ∈ ex_access empty_class ∧ (loc_of p (ex_loc empty_class x) ∨ ex_val empty_class x = val_ref p)" Lbiid)
				(na #"¬ x ∈ ex_access empty_class" access_none)
				(k #"mentions empty_class p x → ∃ n (makes empty_class p n ∧ related (ex_porf empty_class) n x ∧ ¬ related (ex_porf empty_class) x n)" (by taut m na))
				(!! ax_gen x (!! ax_gen p k))))))
