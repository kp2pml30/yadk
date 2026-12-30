(define-library (model memory exec exec)
	(import (owl toplevel)
		(core file)
		(only (logic nat peano logic cong) congr-lemmas)
		(core mm1)
		(prefix (only (model memory exec operator) F) model/memory/exec/operator:))
	(export F)
	(begin
		(define F (unit "model/memory/exec/exec"))
		(import-unit F model/memory/exec/operator:F)
		(def F field ((G N class) (dummy x set)) class #"{x | pair N x ∈ G}")
		(def F ex_E ((G class)) class #"field G mz")
		(def F ex_tids ((G class)) class #"field G (ms mz)")
		(def F ex_kinds ((G class)) class #"field G (ms (ms mz))")
		(def F ex_locs ((G class)) class #"field G (ms (ms (ms mz)))")
		(def F ex_ords ((G class)) class #"field G (ms (ms (ms (ms mz))))")
		(def F ex_vals ((G class)) class #"field G (ms (ms (ms (ms (ms mz)))))")
		(def F ex_po ((G class)) class #"field G (ms (ms (ms (ms (ms (ms mz))))))")
		(def F ex_rf ((G class)) class #"field G (ms (ms (ms (ms (ms (ms (ms mz)))))))")
		(def F ex_mo ((G class)) class #"field G (ms (ms (ms (ms (ms (ms (ms (ms mz))))))))")
		(def F ex_rmw ((G class)) class #"field G (ms (ms (ms (ms (ms (ms (ms (ms (ms mz)))))))))")
		(def F ex_excls ((G class)) class #"field G (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms mz))))))))))")
		(def F ex_tid ((G A class)) class #"value (ex_tids G) A")
		(def F ex_kind ((G A class)) class #"value (ex_kinds G) A")
		(def F ex_loc ((G A class)) class #"value (ex_locs G) A")
		(def F ex_ord ((G A class)) class #"value (ex_ords G) A")
		(def F ex_val ((G A class)) class #"value (ex_vals G) A")
		(def F ex_excl ((G A class)) class #"value (ex_excls G) A")
		(def F ex_label ((G A class)) class #"pair (ex_kind G A) (pair (ex_loc G A) (pair (ex_ord G A) (pair (ex_val G A) (ex_excl G A))))")
		(def F kind_read () class #"mz")
		(def F kind_write () class #"ms mz")
		(def F kind_fence () class #"ms (ms mz)")
		(def F ord_na () class #"mz")
		(def F ord_rlx () class #"ms mz")
		(def F ord_acq () class #"ms (ms mz)")
		(def F ord_rel () class #"ms (ms (ms mz))")
		(def F ord_acqrel () class #"ms (ms (ms (ms mz)))")
		(def F ord_sc () class #"ms (ms (ms (ms (ms mz))))")
		(def F at_least_acq ((O class)) wff #"O = ord_acq ∨ O = ord_acqrel ∨ O = ord_sc")
		(def F at_least_rel ((O class)) wff #"O = ord_rel ∨ O = ord_acqrel ∨ O = ord_sc")
		(def F tid_init () class #"mz")
		(def F excl_no () class #"mz")
		(def F excl_yes () class #"ms mz")
		(def F ex_R ((G class) (dummy x set)) class #"{x | x ∈ ex_E G ∧ ex_kind G x = kind_read}")
		(def F ex_W ((G class) (dummy x set)) class #"{x | x ∈ ex_E G ∧ ex_kind G x = kind_write}")
		(def F ex_F ((G class) (dummy x set)) class #"{x | x ∈ ex_E G ∧ ex_kind G x = kind_fence}")
		(def F ex_access ((G class)) class #"union_class (ex_R G) (ex_W G)")
		(def F ex_Rex ((G class) (dummy x set)) class #"{x | x ∈ ex_R G ∧ ex_excl G x = excl_yes}")
		(def F ex_Wex ((G class) (dummy x set)) class #"{x | x ∈ ex_W G ∧ ex_excl G x = excl_yes}")
		(def F ex_thread ((G T class) (dummy x set)) class #"{x | x ∈ ex_E G ∧ ex_tid G x = T}")
		(def F ex_init ((G class)) class #"ex_thread G tid_init")
		(def F label_on ((G F class)) wff #"function_on (ex_E G) F ∧ domain_in (ex_E G) F")
		(def F wf_labels ((G class)) wff
			#"label_on G (ex_tids G) ∧ label_on G (ex_kinds G) ∧ label_on G (ex_locs G) ∧ label_on G (ex_ords G) ∧ label_on G (ex_vals G) ∧ label_on G (ex_excls G)")
		(def F wf_po ((G class) (dummy x y t set)) wff
			#"strict_order (ex_E G) (ex_po G) ∧ ∀ t (¬ t = tid_init → total_on (ex_thread G t) (ex_po G)) ∧ ∀ x ∀ y (x ∈ ex_init G ∧ y ∈ ex_E G ∧ ¬ y ∈ ex_init G → related (ex_po G) x y) ∧ ∀ x ∀ y (related (ex_po G) x y → (x ∈ ex_init G ∧ ¬ y ∈ ex_init G) ∨ ex_tid G x = ex_tid G y)")
		(def F wf_init ((G class) (dummy x y set)) wff
			#"ex_init G ⊆ ex_W G ∧ ∀ x ∀ y (x ∈ ex_init G ∧ y ∈ ex_init G ∧ ex_loc G x = ex_loc G y → x = y)")
		(def F wf_rf ((G class) (dummy x y z set)) wff
			#"relation_on (ex_E G) (ex_rf G) ∧ ∀ x ∀ y (related (ex_rf G) x y → (x ∈ ex_W G ∧ y ∈ ex_R G) ∧ (ex_loc G x = ex_loc G y ∧ ex_val G x = ex_val G y)) ∧ ∀ x ∀ y ∀ z (related (ex_rf G) x z ∧ related (ex_rf G) y z → x = y) ∧ ∀ x ∀ y (related (ex_rf G) x y ∧ ex_tid G x = ex_tid G y → related (ex_po G) x y)")
		(def F wf_mo ((G class) (dummy x y set)) wff
			#"strict_order (ex_W G) (ex_mo G) ∧ ∀ x ∀ y (related (ex_mo G) x y → ex_loc G x = ex_loc G y) ∧ ∀ x ∀ y (x ∈ ex_W G ∧ y ∈ ex_W G ∧ ex_loc G x = ex_loc G y ∧ ¬ x = y → related (ex_mo G) x y ∨ related (ex_mo G) y x)")
		(def F wf_rmw ((G class) (dummy x y set)) wff
			#"relation_on (ex_E G) (ex_rmw G) ∧ ∀ x ∀ y (related (ex_rmw G) x y → (x ∈ ex_Rex G ∧ y ∈ ex_Wex G) ∧ (related (immediate (ex_po G)) x y ∧ ex_loc G x = ex_loc G y)) ∧ ∀ y (y ∈ ex_Wex G → ∃ x related (ex_rmw G) x y) ∧ ∀ x (x ∈ ex_E G → ex_excl G x = excl_no ∨ (ex_excl G x = excl_yes ∧ x ∈ ex_access G))")
		(def F is_order ((O class)) wff #"O = ord_na ∨ O = ord_rlx ∨ O = ord_acq ∨ O = ord_rel ∨ O = ord_acqrel ∨ O = ord_sc")
		(def F wf_orders ((G class) (dummy x set)) wff
			#"∀ x (x ∈ ex_E G → is_order (ex_ord G x) ∧ (x ∈ ex_access G → ¬ ex_ord G x = ord_sc))")
		(def F ex_wf ((G class)) wff #"finite (ex_E G) ∧ wf_labels G ∧ wf_po G ∧ wf_init G ∧ wf_rf G ∧ wf_mo G ∧ wf_rmw G ∧ wf_orders G")
		(def F ex_complete ((G class) (dummy x y set)) wff #"∀ x (x ∈ ex_R G → ∃ y related (ex_rf G) y x)")
		(define F
			(congr-lemmas F
				'((field 2 #false) (ex_E 1 #false) (ex_tids 1 #false) (ex_kinds 1 #false) (ex_locs 1 #false) (ex_ords 1 #false) (ex_vals 1 #false)
					(ex_excls 1 #false) (ex_po 1 #false) (ex_rf 1 #false) (ex_mo 1 #false) (ex_rmw 1 #false)
					(ex_tid 2 #false) (ex_kind 2 #false) (ex_loc 2 #false) (ex_ord 2 #false) (ex_val 2 #false) (ex_excl 2 #false) (ex_label 2 #false)
					(at_least_acq 1 #true) (at_least_rel 1 #true) (is_order 1 #true) (ex_R 1 #false) (ex_W 1 #false) (ex_F 1 #false) (ex_access 1 #false)
					(ex_Rex 1 #false) (ex_Wex 1 #false) (ex_thread 2 #false) (ex_init 1 #false) (label_on 2 #true) (wf_labels 1 #true) (wf_po 1 #true)
					(wf_init 1 #true) (wf_rf 1 #true) (wf_mo 1 #true) (wf_rmw 1 #true) (wf_orders 1 #true) (ex_wf 1 #true) (ex_complete 1 #true))))
		(theorem F pub in_field ((G N class) (a set)) #"a ∈ field G N ↔ pair N a ∈ G"
			(proof (c #"x = a → (pair N x ∈ G ↔ pair N a ∈ G)" (by congr)) (!! in_abs x c)))
		(theorem F not_in_empty ((A class)) #"¬ A ∈ empty_class"
			(proof
				(ne #"¬ q ∈ empty_class" in_empty)
				(c #"q = A → (q ∈ empty_class ↔ A ∈ empty_class)" (by congr))
				(k #"q = A → ¬ A ∈ empty_class" (by taut ne c))
				(kk #"is_set A → ¬ A ∈ empty_class" (!! eex q k))
				(ms #"A ∈ empty_class → is_set A" mem_is_set)
				(by taut kk ms)))
		(theorem F pub field_empty ((N class)) #"field empty_class N = empty_class"
			(proof
				(f #"x ∈ field empty_class N ↔ pair N x ∈ empty_class" in_field)
				(n1 #"¬ pair N x ∈ empty_class" not_in_empty)
				(n2 #"¬ x ∈ empty_class" in_empty)
				(h #"T. → (x ∈ field empty_class N ↔ x ∈ empty_class)" (by taut f n1 n2))
				(ax_mp tru (!! eq_of_mem x h))))
		# The numbers up to 5 are different
		(theorem F numerals_differ ()
			#"¬ mz = ms mz ∧ ¬ mz = ms (ms mz) ∧ ¬ mz = ms (ms (ms mz)) ∧ ¬ mz = ms (ms (ms (ms mz))) ∧ ¬ mz = ms (ms (ms (ms (ms mz)))) ∧ ¬ ms mz = ms (ms mz) ∧ ¬ ms mz = ms (ms (ms mz)) ∧ ¬ ms mz = ms (ms (ms (ms mz))) ∧ ¬ ms mz = ms (ms (ms (ms (ms mz)))) ∧ ¬ ms (ms mz) = ms (ms (ms mz)) ∧ ¬ ms (ms mz) = ms (ms (ms (ms mz))) ∧ ¬ ms (ms mz) = ms (ms (ms (ms (ms mz)))) ∧ ¬ ms (ms (ms mz)) = ms (ms (ms (ms mz))) ∧ ¬ ms (ms (ms mz)) = ms (ms (ms (ms (ms mz)))) ∧ ¬ ms (ms (ms (ms mz))) = ms (ms (ms (ms (ms mz))))"
			(proof
				(nt0 #"pNat mz" pZeroNat)
				(nt1 #"pNat (ms mz)" (ax_mp nt0 pSuccNat))
				(nt2 #"pNat (ms (ms mz))" (ax_mp nt1 pSuccNat))
				(nt3 #"pNat (ms (ms (ms mz)))" (ax_mp nt2 pSuccNat))
				(nt4 #"pNat (ms (ms (ms (ms mz))))" (ax_mp nt3 pSuccNat))
				(sz1 #"¬ ms mz = mz" (ax_mp nt0 pPeano1))
				(sz2 #"¬ ms (ms mz) = mz" (ax_mp nt1 pPeano1))
				(sz3 #"¬ ms (ms (ms mz)) = mz" (ax_mp nt2 pPeano1))
				(sz4 #"¬ ms (ms (ms (ms mz))) = mz" (ax_mp nt3 pPeano1))
				(sz5 #"¬ ms (ms (ms (ms (ms mz)))) = mz" (ax_mp nt4 pPeano1))
				(fl1 #"mz = ms mz → ms mz = mz" Teqcom)
				(fl2 #"mz = ms (ms mz) → ms (ms mz) = mz" Teqcom)
				(fl3 #"mz = ms (ms (ms mz)) → ms (ms (ms mz)) = mz" Teqcom)
				(fl4 #"mz = ms (ms (ms (ms mz))) → ms (ms (ms (ms mz))) = mz" Teqcom)
				(fl5 #"mz = ms (ms (ms (ms (ms mz)))) → ms (ms (ms (ms (ms mz)))) = mz" Teqcom)
				(df01 #"¬ mz = ms mz" (by taut sz1 fl1))
				(df02 #"¬ mz = ms (ms mz)" (by taut sz2 fl2))
				(df03 #"¬ mz = ms (ms (ms mz))" (by taut sz3 fl3))
				(df04 #"¬ mz = ms (ms (ms (ms mz)))" (by taut sz4 fl4))
				(df05 #"¬ mz = ms (ms (ms (ms (ms mz))))" (by taut sz5 fl5))
				(pe12 #"ms mz = ms (ms mz) ↔ mz = ms mz" (ax_mp nt1 (ax_mp nt0 pPeano2)))
				(pe13 #"ms mz = ms (ms (ms mz)) ↔ mz = ms (ms mz)" (ax_mp nt2 (ax_mp nt0 pPeano2)))
				(pe14 #"ms mz = ms (ms (ms (ms mz))) ↔ mz = ms (ms (ms mz))" (ax_mp nt3 (ax_mp nt0 pPeano2)))
				(pe15 #"ms mz = ms (ms (ms (ms (ms mz)))) ↔ mz = ms (ms (ms (ms mz)))" (ax_mp nt4 (ax_mp nt0 pPeano2)))
				(pe23 #"ms (ms mz) = ms (ms (ms mz)) ↔ ms mz = ms (ms mz)" (ax_mp nt2 (ax_mp nt1 pPeano2)))
				(pe24 #"ms (ms mz) = ms (ms (ms (ms mz))) ↔ ms mz = ms (ms (ms mz))" (ax_mp nt3 (ax_mp nt1 pPeano2)))
				(pe25 #"ms (ms mz) = ms (ms (ms (ms (ms mz)))) ↔ ms mz = ms (ms (ms (ms mz)))" (ax_mp nt4 (ax_mp nt1 pPeano2)))
				(pe34 #"ms (ms (ms mz)) = ms (ms (ms (ms mz))) ↔ ms (ms mz) = ms (ms (ms mz))" (ax_mp nt3 (ax_mp nt2 pPeano2)))
				(pe35 #"ms (ms (ms mz)) = ms (ms (ms (ms (ms mz)))) ↔ ms (ms mz) = ms (ms (ms (ms mz)))" (ax_mp nt4 (ax_mp nt2 pPeano2)))
				(pe45 #"ms (ms (ms (ms mz))) = ms (ms (ms (ms (ms mz)))) ↔ ms (ms (ms mz)) = ms (ms (ms (ms mz)))" (ax_mp nt4 (ax_mp nt3 pPeano2)))
				(by taut df01 df02 df03 df04 df05 pe12 pe13 pe14 pe15 pe23 pe24 pe25 pe34 pe35 pe45)))
		(theorem F pub kinds_differ () #"¬ kind_read = kind_write ∧ ¬ kind_read = kind_fence ∧ ¬ kind_write = kind_fence"
			(proof
				(nd #"¬ kind_read = kind_write ∧ ¬ kind_read = kind_fence ∧ ¬ mz = ms (ms (ms mz)) ∧ ¬ mz = ms (ms (ms (ms mz))) ∧ ¬ mz = ms (ms (ms (ms (ms mz)))) ∧ ¬ kind_write = kind_fence ∧ ¬ ms mz = ms (ms (ms mz)) ∧ ¬ ms mz = ms (ms (ms (ms mz))) ∧ ¬ ms mz = ms (ms (ms (ms (ms mz)))) ∧ ¬ ms (ms mz) = ms (ms (ms mz)) ∧ ¬ ms (ms mz) = ms (ms (ms (ms mz))) ∧ ¬ ms (ms mz) = ms (ms (ms (ms (ms mz)))) ∧ ¬ ms (ms (ms mz)) = ms (ms (ms (ms mz))) ∧ ¬ ms (ms (ms mz)) = ms (ms (ms (ms (ms mz)))) ∧ ¬ ms (ms (ms (ms mz))) = ms (ms (ms (ms (ms mz))))"
					numerals_differ)
				(by taut nd)))
		(theorem F pub orders_differ ()
			#"¬ ord_na = ord_rlx ∧ ¬ ord_na = ord_acq ∧ ¬ ord_na = ord_rel ∧ ¬ ord_na = ord_acqrel ∧ ¬ ord_na = ord_sc ∧ ¬ ord_rlx = ord_acq ∧ ¬ ord_rlx = ord_rel ∧ ¬ ord_rlx = ord_acqrel ∧ ¬ ord_rlx = ord_sc ∧ ¬ ord_acq = ord_rel ∧ ¬ ord_acq = ord_acqrel ∧ ¬ ord_acq = ord_sc ∧ ¬ ord_rel = ord_acqrel ∧ ¬ ord_rel = ord_sc ∧ ¬ ord_acqrel = ord_sc"
			'numerals_differ)
		(theorem F pub excl_differ () #"¬ excl_no = excl_yes"
			(proof
				(kd #"¬ excl_no = excl_yes ∧ ¬ kind_read = kind_fence ∧ ¬ kind_write = kind_fence" kinds_differ)
				(by taut kd)))
		(theorem F pub in_ex_R((G class) (a set)) #"a ∈ ex_R G ↔ a ∈ ex_E G ∧ ex_kind G a = kind_read"
			(proof (c #"x = a → (x ∈ ex_E G ∧ ex_kind G x = kind_read ↔ a ∈ ex_E G ∧ ex_kind G a = kind_read)" (by congr)) (!! in_abs x c)))
		(theorem F pub in_ex_W ((G class) (a set)) #"a ∈ ex_W G ↔ a ∈ ex_E G ∧ ex_kind G a = kind_write"
			(proof (c #"x = a → (x ∈ ex_E G ∧ ex_kind G x = kind_write ↔ a ∈ ex_E G ∧ ex_kind G a = kind_write)" (by congr)) (!! in_abs x c)))
		(theorem F pub in_ex_F ((G class) (a set)) #"a ∈ ex_F G ↔ a ∈ ex_E G ∧ ex_kind G a = kind_fence"
			(proof (c #"x = a → (x ∈ ex_E G ∧ ex_kind G x = kind_fence ↔ a ∈ ex_E G ∧ ex_kind G a = kind_fence)" (by congr)) (!! in_abs x c)))
		(theorem F pub in_ex_access ((G class) (a set)) #"a ∈ ex_access G ↔ a ∈ ex_R G ∨ a ∈ ex_W G" 'in_union)
		(theorem F pub in_ex_Rex ((G class) (a set)) #"a ∈ ex_Rex G ↔ a ∈ ex_R G ∧ ex_excl G a = excl_yes"
			(proof (c #"x = a → (x ∈ ex_R G ∧ ex_excl G x = excl_yes ↔ a ∈ ex_R G ∧ ex_excl G a = excl_yes)" (by congr)) (!! in_abs x c)))
		(theorem F pub in_ex_Wex ((G class) (a set)) #"a ∈ ex_Wex G ↔ a ∈ ex_W G ∧ ex_excl G a = excl_yes"
			(proof (c #"x = a → (x ∈ ex_W G ∧ ex_excl G x = excl_yes ↔ a ∈ ex_W G ∧ ex_excl G a = excl_yes)" (by congr)) (!! in_abs x c)))
		(theorem F pub in_ex_thread ((G T class) (a set)) #"a ∈ ex_thread G T ↔ a ∈ ex_E G ∧ ex_tid G a = T"
			(proof (c #"x = a → (x ∈ ex_E G ∧ ex_tid G x = T ↔ a ∈ ex_E G ∧ ex_tid G a = T)" (by congr)) (!! in_abs x c)))
		(theorem F pub in_ex_init ((G class) (a set)) #"a ∈ ex_init G ↔ a ∈ ex_E G ∧ ex_tid G a = tid_init" 'in_ex_thread)
		(theorem F pub ex_R_sub ((G class)) #"ex_R G ⊆ ex_E G"
			(proof
				(m #"x ∈ ex_R G ↔ x ∈ ex_E G ∧ ex_kind G x = kind_read" in_ex_R)
				(k #"x ∈ ex_R G → x ∈ ex_E G" (by taut m))
				(!! ax_gen x k)))
		(theorem F pub ex_W_sub ((G class)) #"ex_W G ⊆ ex_E G"
			(proof
				(m #"x ∈ ex_W G ↔ x ∈ ex_E G ∧ ex_kind G x = kind_write" in_ex_W)
				(k #"x ∈ ex_W G → x ∈ ex_E G" (by taut m))
				(!! ax_gen x k)))
		(theorem F pub ex_F_sub ((G class)) #"ex_F G ⊆ ex_E G"
			(proof
				(m #"x ∈ ex_F G ↔ x ∈ ex_E G ∧ ex_kind G x = kind_fence" in_ex_F)
				(k #"x ∈ ex_F G → x ∈ ex_E G" (by taut m))
				(!! ax_gen x k)))
		(theorem F pub ex_access_sub ((G class)) #"ex_access G ⊆ ex_E G"
			(proof
				(us #"ex_R G ⊆ ex_E G ∧ ex_W G ⊆ ex_E G → ex_access G ⊆ ex_E G" union_sub)
				(r #"ex_R G ⊆ ex_E G" ex_R_sub)
				(w #"ex_W G ⊆ ex_E G" ex_W_sub)
				(by taut us r w)))
		(theorem F pub ex_thread_sub ((G T class)) #"ex_thread G T ⊆ ex_E G"
			(proof
				(m #"x ∈ ex_thread G T ↔ x ∈ ex_E G ∧ ex_tid G x = T" in_ex_thread)
				(k #"x ∈ ex_thread G T → x ∈ ex_E G" (by taut m))
				(!! ax_gen x k)))
		(theorem F pub ex_Rex_sub ((G class)) #"ex_Rex G ⊆ ex_R G"
			(proof
				(m #"x ∈ ex_Rex G ↔ x ∈ ex_R G ∧ ex_excl G x = excl_yes" in_ex_Rex)
				(k #"x ∈ ex_Rex G → x ∈ ex_R G" (by taut m))
				(!! ax_gen x k)))
		(theorem F pub ex_Wex_sub ((G class)) #"ex_Wex G ⊆ ex_W G"
			(proof
				(m #"x ∈ ex_Wex G ↔ x ∈ ex_W G ∧ ex_excl G x = excl_yes" in_ex_Wex)
				(k #"x ∈ ex_Wex G → x ∈ ex_W G" (by taut m))
				(!! ax_gen x k)))
		(theorem F pub ex_R_not_W ((G class) (a set)) #"a ∈ ex_R G → ¬ a ∈ ex_W G"
			(proof
				(r #"a ∈ ex_R G ↔ a ∈ ex_E G ∧ ex_kind G a = kind_read" in_ex_R)
				(w #"a ∈ ex_W G ↔ a ∈ ex_E G ∧ ex_kind G a = kind_write" in_ex_W)
				(t #"ex_kind G a = kind_read → ex_kind G a = kind_write → kind_read = kind_write" Teqtr3)
				(kd #"¬ kind_read = kind_write ∧ ¬ kind_read = kind_fence ∧ ¬ kind_write = kind_fence" kinds_differ)
				(by taut r w t kd)))
		(theorem F pub ex_R_not_F ((G class) (a set)) #"a ∈ ex_R G → ¬ a ∈ ex_F G"
			(proof
				(r #"a ∈ ex_R G ↔ a ∈ ex_E G ∧ ex_kind G a = kind_read" in_ex_R)
				(w #"a ∈ ex_F G ↔ a ∈ ex_E G ∧ ex_kind G a = kind_fence" in_ex_F)
				(t #"ex_kind G a = kind_read → ex_kind G a = kind_fence → kind_read = kind_fence" Teqtr3)
				(kd #"¬ kind_read = kind_write ∧ ¬ kind_read = kind_fence ∧ ¬ kind_write = kind_fence" kinds_differ)
				(by taut r w t kd)))
		(theorem F pub ex_W_not_F ((G class) (a set)) #"a ∈ ex_W G → ¬ a ∈ ex_F G"
			(proof
				(r #"a ∈ ex_W G ↔ a ∈ ex_E G ∧ ex_kind G a = kind_write" in_ex_W)
				(w #"a ∈ ex_F G ↔ a ∈ ex_E G ∧ ex_kind G a = kind_fence" in_ex_F)
				(t #"ex_kind G a = kind_write → ex_kind G a = kind_fence → kind_write = kind_fence" Teqtr3)
				(kd #"¬ kind_read = kind_write ∧ ¬ kind_read = kind_fence ∧ ¬ kind_write = kind_fence" kinds_differ)
				(by taut r w t kd)))
		# The parts of `ex_wf`
		(theorem F wf_part_po ((G class)) #"ex_wf G → wf_po G"
			(proof (by taut (ex_wf G))))
		(theorem F wf_part_init ((G class)) #"ex_wf G → wf_init G"
			(proof (by taut (ex_wf G))))
		(theorem F wf_part_rf ((G class)) #"ex_wf G → wf_rf G"
			(proof (by taut (ex_wf G))))
		(theorem F wf_part_mo ((G class)) #"ex_wf G → wf_mo G"
			(proof (by taut (ex_wf G))))
		(theorem F wf_part_rmw ((G class)) #"ex_wf G → wf_rmw G"
			(proof (by taut (ex_wf G))))
		(theorem F pub ex_finite ((G class)) #"ex_wf G → finite (ex_E G)"
			(proof (by taut (ex_wf G))))
		(theorem F pub ex_labels ((G class)) #"ex_wf G → wf_labels G"
			(proof (by taut (ex_wf G))))
		(theorem F pub ex_po_order ((G class)) #"ex_wf G → strict_order (ex_E G) (ex_po G)"
			(proof
				(p #"ex_wf G → wf_po G" wf_part_po)
				(v #"wf_po G ↔ strict_order (ex_E G) (ex_po G) ∧ ∀ s (¬ s = tid_init → total_on (ex_thread G s) (ex_po G)) ∧ ∀ x ∀ y (x ∈ ex_init G ∧ y ∈ ex_E G ∧ ¬ y ∈ ex_init G → related (ex_po G) x y) ∧ ∀ x ∀ y (related (ex_po G) x y → (x ∈ ex_init G ∧ ¬ y ∈ ex_init G) ∨ ex_tid G x = ex_tid G y)" Lbiid)
				(by taut p v)))
		(theorem F pub ex_po_irreflexive ((G class)) #"ex_wf G → irreflexive (ex_po G)"
			(proof
				(o #"ex_wf G → strict_order (ex_E G) (ex_po G)" ex_po_order)
				(so #"strict_order (ex_E G) (ex_po G) ↔ relation_on (ex_E G) (ex_po G) ∧ irreflexive (ex_po G) ∧ transitive (ex_po G)" Lbiid)
				(by taut o so)))
		(theorem F pub ex_po_total ((G class) (t set)) #"ex_wf G → ¬ t = tid_init → total_on (ex_thread G t) (ex_po G)"
			(proof
				(p #"ex_wf G → wf_po G" wf_part_po)
				(v #"wf_po G ↔ strict_order (ex_E G) (ex_po G) ∧ ∀ s (¬ s = tid_init → total_on (ex_thread G s) (ex_po G)) ∧ ∀ x ∀ y (x ∈ ex_init G ∧ y ∈ ex_E G ∧ ¬ y ∈ ex_init G → related (ex_po G) x y) ∧ ∀ x ∀ y (related (ex_po G) x y → (x ∈ ex_init G ∧ ¬ y ∈ ex_init G) ∨ ex_tid G x = ex_tid G y)" Lbiid)
				(h #"ex_wf G → ∀ s (¬ s = tid_init → total_on (ex_thread G s) (ex_po G))" (by taut p v))
				(by inst h t)))
		(theorem F pub ex_po_init ((G class) (a b set)) #"ex_wf G → a ∈ ex_init G ∧ b ∈ ex_E G ∧ ¬ b ∈ ex_init G → related (ex_po G) a b"
			(proof
				(p #"ex_wf G → wf_po G" wf_part_po)
				(v #"wf_po G ↔ strict_order (ex_E G) (ex_po G) ∧ ∀ s (¬ s = tid_init → total_on (ex_thread G s) (ex_po G)) ∧ ∀ x ∀ y (x ∈ ex_init G ∧ y ∈ ex_E G ∧ ¬ y ∈ ex_init G → related (ex_po G) x y) ∧ ∀ x ∀ y (related (ex_po G) x y → (x ∈ ex_init G ∧ ¬ y ∈ ex_init G) ∨ ex_tid G x = ex_tid G y)" Lbiid)
				(h #"ex_wf G → ∀ x ∀ y (x ∈ ex_init G ∧ y ∈ ex_E G ∧ ¬ y ∈ ex_init G → related (ex_po G) x y)" (by taut p v))
				(by inst h a b)))
		(theorem F pub ex_po_tid ((G class) (a b set))
			#"ex_wf G → related (ex_po G) a b → (a ∈ ex_init G ∧ ¬ b ∈ ex_init G) ∨ ex_tid G a = ex_tid G b"
			(proof
				(p #"ex_wf G → wf_po G" wf_part_po)
				(v #"wf_po G ↔ strict_order (ex_E G) (ex_po G) ∧ ∀ s (¬ s = tid_init → total_on (ex_thread G s) (ex_po G)) ∧ ∀ x ∀ y (x ∈ ex_init G ∧ y ∈ ex_E G ∧ ¬ y ∈ ex_init G → related (ex_po G) x y) ∧ ∀ x ∀ y (related (ex_po G) x y → (x ∈ ex_init G ∧ ¬ y ∈ ex_init G) ∨ ex_tid G x = ex_tid G y)" Lbiid)
				(h #"ex_wf G → ∀ x ∀ y (related (ex_po G) x y → (x ∈ ex_init G ∧ ¬ y ∈ ex_init G) ∨ ex_tid G x = ex_tid G y)" (by taut p v))
				(by inst h a b)))
		(theorem F pub ex_init_write ((G class)) #"ex_wf G → ex_init G ⊆ ex_W G"
			(proof
				(p #"ex_wf G → wf_init G" wf_part_init)
				(v #"wf_init G ↔ ex_init G ⊆ ex_W G ∧ ∀ x ∀ y (x ∈ ex_init G ∧ y ∈ ex_init G ∧ ex_loc G x = ex_loc G y → x = y)" Lbiid)
				(by taut p v)))
		(theorem F pub ex_init_unique ((G class) (a b set)) #"ex_wf G → a ∈ ex_init G ∧ b ∈ ex_init G ∧ ex_loc G a = ex_loc G b → a = b"
			(proof
				(p #"ex_wf G → wf_init G" wf_part_init)
				(v #"wf_init G ↔ ex_init G ⊆ ex_W G ∧ ∀ x ∀ y (x ∈ ex_init G ∧ y ∈ ex_init G ∧ ex_loc G x = ex_loc G y → x = y)" Lbiid)
				(h #"ex_wf G → ∀ x ∀ y (x ∈ ex_init G ∧ y ∈ ex_init G ∧ ex_loc G x = ex_loc G y → x = y)" (by taut p v))
				(by inst h a b)))
		(theorem F pub ex_rf_on ((G class)) #"ex_wf G → relation_on (ex_E G) (ex_rf G)"
			(proof
				(p #"ex_wf G → wf_rf G" wf_part_rf)
				(v #"wf_rf G ↔ relation_on (ex_E G) (ex_rf G) ∧ ∀ x ∀ y (related (ex_rf G) x y → (x ∈ ex_W G ∧ y ∈ ex_R G) ∧ (ex_loc G x = ex_loc G y ∧ ex_val G x = ex_val G y)) ∧ ∀ x ∀ y ∀ z (related (ex_rf G) x z ∧ related (ex_rf G) y z → x = y) ∧ ∀ x ∀ y (related (ex_rf G) x y ∧ ex_tid G x = ex_tid G y → related (ex_po G) x y)" Lbiid)
				(by taut p v)))
		(theorem F pub ex_rf_at ((G class) (a b set))
			#"ex_wf G → related (ex_rf G) a b → (a ∈ ex_W G ∧ b ∈ ex_R G) ∧ (ex_loc G a = ex_loc G b ∧ ex_val G a = ex_val G b)"
			(proof
				(p #"ex_wf G → wf_rf G" wf_part_rf)
				(v #"wf_rf G ↔ relation_on (ex_E G) (ex_rf G) ∧ ∀ x ∀ y (related (ex_rf G) x y → (x ∈ ex_W G ∧ y ∈ ex_R G) ∧ (ex_loc G x = ex_loc G y ∧ ex_val G x = ex_val G y)) ∧ ∀ x ∀ y ∀ z (related (ex_rf G) x z ∧ related (ex_rf G) y z → x = y) ∧ ∀ x ∀ y (related (ex_rf G) x y ∧ ex_tid G x = ex_tid G y → related (ex_po G) x y)" Lbiid)
				(h #"ex_wf G → ∀ x ∀ y (related (ex_rf G) x y → (x ∈ ex_W G ∧ y ∈ ex_R G) ∧ (ex_loc G x = ex_loc G y ∧ ex_val G x = ex_val G y))" (by taut p v))
				(by inst h a b)))
		(theorem F pub ex_rf_unique ((G class) (a b c set)) #"ex_wf G → related (ex_rf G) a c ∧ related (ex_rf G) b c → a = b"
			(proof
				(p #"ex_wf G → wf_rf G" wf_part_rf)
				(v #"wf_rf G ↔ relation_on (ex_E G) (ex_rf G) ∧ ∀ x ∀ y (related (ex_rf G) x y → (x ∈ ex_W G ∧ y ∈ ex_R G) ∧ (ex_loc G x = ex_loc G y ∧ ex_val G x = ex_val G y)) ∧ ∀ x ∀ y ∀ z (related (ex_rf G) x z ∧ related (ex_rf G) y z → x = y) ∧ ∀ x ∀ y (related (ex_rf G) x y ∧ ex_tid G x = ex_tid G y → related (ex_po G) x y)" Lbiid)
				(h #"ex_wf G → ∀ x ∀ y ∀ z (related (ex_rf G) x z ∧ related (ex_rf G) y z → x = y)" (by taut p v))
				(by inst h a b c)))
		(theorem F pub ex_rf_po ((G class) (a b set)) #"ex_wf G → related (ex_rf G) a b ∧ ex_tid G a = ex_tid G b → related (ex_po G) a b"
			(proof
				(p #"ex_wf G → wf_rf G" wf_part_rf)
				(v #"wf_rf G ↔ relation_on (ex_E G) (ex_rf G) ∧ ∀ x ∀ y (related (ex_rf G) x y → (x ∈ ex_W G ∧ y ∈ ex_R G) ∧ (ex_loc G x = ex_loc G y ∧ ex_val G x = ex_val G y)) ∧ ∀ x ∀ y ∀ z (related (ex_rf G) x z ∧ related (ex_rf G) y z → x = y) ∧ ∀ x ∀ y (related (ex_rf G) x y ∧ ex_tid G x = ex_tid G y → related (ex_po G) x y)" Lbiid)
				(h #"ex_wf G → ∀ x ∀ y (related (ex_rf G) x y ∧ ex_tid G x = ex_tid G y → related (ex_po G) x y)" (by taut p v))
				(by inst h a b)))
		(theorem F pub ex_mo_order ((G class)) #"ex_wf G → strict_order (ex_W G) (ex_mo G)"
			(proof
				(p #"ex_wf G → wf_mo G" wf_part_mo)
				(v #"wf_mo G ↔ strict_order (ex_W G) (ex_mo G) ∧ ∀ x ∀ y (related (ex_mo G) x y → ex_loc G x = ex_loc G y) ∧ ∀ x ∀ y (x ∈ ex_W G ∧ y ∈ ex_W G ∧ ex_loc G x = ex_loc G y ∧ ¬ x = y → related (ex_mo G) x y ∨ related (ex_mo G) y x)" Lbiid)
				(by taut p v)))
		(theorem F pub ex_mo_on ((G class)) #"ex_wf G → relation_on (ex_E G) (ex_mo G)"
			(proof
				(o #"ex_wf G → strict_order (ex_W G) (ex_mo G)" ex_mo_order)
				(so #"strict_order (ex_W G) (ex_mo G) ↔ relation_on (ex_W G) (ex_mo G) ∧ irreflexive (ex_mo G) ∧ transitive (ex_mo G)" Lbiid)
				(w #"relation_on (ex_W G) (ex_mo G) → ex_W G ⊆ ex_E G → relation_on (ex_E G) (ex_mo G)" relation_on_wider)
				(s #"ex_W G ⊆ ex_E G" ex_W_sub)
				(by taut o so w s)))
		(theorem F pub ex_mo_loc ((G class) (a b set)) #"ex_wf G → related (ex_mo G) a b → ex_loc G a = ex_loc G b"
			(proof
				(p #"ex_wf G → wf_mo G" wf_part_mo)
				(v #"wf_mo G ↔ strict_order (ex_W G) (ex_mo G) ∧ ∀ x ∀ y (related (ex_mo G) x y → ex_loc G x = ex_loc G y) ∧ ∀ x ∀ y (x ∈ ex_W G ∧ y ∈ ex_W G ∧ ex_loc G x = ex_loc G y ∧ ¬ x = y → related (ex_mo G) x y ∨ related (ex_mo G) y x)" Lbiid)
				(h #"ex_wf G → ∀ x ∀ y (related (ex_mo G) x y → ex_loc G x = ex_loc G y)" (by taut p v))
				(by inst h a b)))
		(theorem F pub ex_mo_total ((G class) (a b set))
			#"ex_wf G → a ∈ ex_W G ∧ b ∈ ex_W G ∧ ex_loc G a = ex_loc G b ∧ ¬ a = b → related (ex_mo G) a b ∨ related (ex_mo G) b a"
			(proof
				(p #"ex_wf G → wf_mo G" wf_part_mo)
				(v #"wf_mo G ↔ strict_order (ex_W G) (ex_mo G) ∧ ∀ x ∀ y (related (ex_mo G) x y → ex_loc G x = ex_loc G y) ∧ ∀ x ∀ y (x ∈ ex_W G ∧ y ∈ ex_W G ∧ ex_loc G x = ex_loc G y ∧ ¬ x = y → related (ex_mo G) x y ∨ related (ex_mo G) y x)" Lbiid)
				(h #"ex_wf G → ∀ x ∀ y (x ∈ ex_W G ∧ y ∈ ex_W G ∧ ex_loc G x = ex_loc G y ∧ ¬ x = y → related (ex_mo G) x y ∨ related (ex_mo G) y x)" (by taut p v))
				(by inst h a b)))
		(theorem F pub ex_rmw_on ((G class)) #"ex_wf G → relation_on (ex_E G) (ex_rmw G)"
			(proof
				(p #"ex_wf G → wf_rmw G" wf_part_rmw)
				(v #"wf_rmw G ↔ relation_on (ex_E G) (ex_rmw G) ∧ ∀ x ∀ y (related (ex_rmw G) x y → (x ∈ ex_Rex G ∧ y ∈ ex_Wex G) ∧ (related (immediate (ex_po G)) x y ∧ ex_loc G x = ex_loc G y)) ∧ ∀ y (y ∈ ex_Wex G → ∃ x related (ex_rmw G) x y) ∧ ∀ x (x ∈ ex_E G → ex_excl G x = excl_no ∨ (ex_excl G x = excl_yes ∧ x ∈ ex_access G))" Lbiid)
				(by taut p v)))
		(theorem F pub ex_rmw_at ((G class) (a b set))
			#"ex_wf G → related (ex_rmw G) a b → (a ∈ ex_Rex G ∧ b ∈ ex_Wex G) ∧ (related (immediate (ex_po G)) a b ∧ ex_loc G a = ex_loc G b)"
			(proof
				(p #"ex_wf G → wf_rmw G" wf_part_rmw)
				(v #"wf_rmw G ↔ relation_on (ex_E G) (ex_rmw G) ∧ ∀ x ∀ y (related (ex_rmw G) x y → (x ∈ ex_Rex G ∧ y ∈ ex_Wex G) ∧ (related (immediate (ex_po G)) x y ∧ ex_loc G x = ex_loc G y)) ∧ ∀ y (y ∈ ex_Wex G → ∃ x related (ex_rmw G) x y) ∧ ∀ x (x ∈ ex_E G → ex_excl G x = excl_no ∨ (ex_excl G x = excl_yes ∧ x ∈ ex_access G))" Lbiid)
				(h #"ex_wf G → ∀ x ∀ y (related (ex_rmw G) x y → (x ∈ ex_Rex G ∧ y ∈ ex_Wex G) ∧ (related (immediate (ex_po G)) x y ∧ ex_loc G x = ex_loc G y))" (by taut p v))
				(by inst h a b)))
		(theorem F pub ex_Wex_rmw ((G class) (b set) (bound a set)) #"ex_wf G → b ∈ ex_Wex G → ∃ a related (ex_rmw G) a b"
			(proof
				(p #"ex_wf G → wf_rmw G" wf_part_rmw)
				(v #"wf_rmw G ↔ relation_on (ex_E G) (ex_rmw G) ∧ ∀ a ∀ y (related (ex_rmw G) a y → (a ∈ ex_Rex G ∧ y ∈ ex_Wex G) ∧ (related (immediate (ex_po G)) a y ∧ ex_loc G a = ex_loc G y)) ∧ ∀ y (y ∈ ex_Wex G → ∃ a related (ex_rmw G) a y) ∧ ∀ a (a ∈ ex_E G → ex_excl G a = excl_no ∨ (ex_excl G a = excl_yes ∧ a ∈ ex_access G))" Lbiid)
				(h #"ex_wf G → ∀ y (y ∈ ex_Wex G → ∃ a related (ex_rmw G) a y)" (by taut p v))
				(by inst h b)))
		(theorem F pub ex_excl_at ((G class) (a set))
			#"ex_wf G → a ∈ ex_E G → ex_excl G a = excl_no ∨ (ex_excl G a = excl_yes ∧ a ∈ ex_access G)"
			(proof
				(p #"ex_wf G → wf_rmw G" wf_part_rmw)
				(v #"wf_rmw G ↔ relation_on (ex_E G) (ex_rmw G) ∧ ∀ x ∀ y (related (ex_rmw G) x y → (x ∈ ex_Rex G ∧ y ∈ ex_Wex G) ∧ (related (immediate (ex_po G)) x y ∧ ex_loc G x = ex_loc G y)) ∧ ∀ y (y ∈ ex_Wex G → ∃ x related (ex_rmw G) x y) ∧ ∀ x (x ∈ ex_E G → ex_excl G x = excl_no ∨ (ex_excl G x = excl_yes ∧ x ∈ ex_access G))" Lbiid)
				(h #"ex_wf G → ∀ x (x ∈ ex_E G → ex_excl G x = excl_no ∨ (ex_excl G x = excl_yes ∧ x ∈ ex_access G))" (by taut p v))
				(by inst h a)))
		(theorem F pub ex_orders ((G class)) #"ex_wf G → wf_orders G"
			(proof (by taut (ex_wf G))))
		(theorem F orders_at ((G class) (a set)) #"ex_wf G → a ∈ ex_E G → is_order (ex_ord G a) ∧ (a ∈ ex_access G → ¬ ex_ord G a = ord_sc)"
			(proof
				(p #"ex_wf G → wf_orders G" ex_orders)
				(v #"wf_orders G ↔ ∀ x (x ∈ ex_E G → is_order (ex_ord G x) ∧ (x ∈ ex_access G → ¬ ex_ord G x = ord_sc))" Lbiid)
				(h #"ex_wf G → ∀ x (x ∈ ex_E G → is_order (ex_ord G x) ∧ (x ∈ ex_access G → ¬ ex_ord G x = ord_sc))" (by taut p v))
				(by inst h a)))
		(theorem F pub ex_ord_listed ((G class) (a set)) #"ex_wf G → a ∈ ex_E G → is_order (ex_ord G a)"
			(proof (o #"ex_wf G → a ∈ ex_E G → is_order (ex_ord G a) ∧ (a ∈ ex_access G → ¬ ex_ord G a = ord_sc)" orders_at) (by taut o)))
		(theorem F pub access_not_sc ((G class) (a set)) #"ex_wf G → a ∈ ex_access G → ¬ ex_ord G a = ord_sc"
			(proof
				(o #"ex_wf G → a ∈ ex_E G → is_order (ex_ord G a) ∧ (a ∈ ex_access G → ¬ ex_ord G a = ord_sc)" orders_at)
				(s #"ex_access G ⊆ ex_E G" ex_access_sub)
				(sm #"ex_access G ⊆ ex_E G → a ∈ ex_access G → a ∈ ex_E G" sub_mem)
				(by taut o s sm)))
		(theorem F pub ex_E_is_set ((G class)) #"ex_wf G → is_set (ex_E G)"
			(proof
				(f #"ex_wf G → finite (ex_E G)" ex_finite)
				(s #"finite (ex_E G) → is_set (ex_E G)" finite_is_set)
				(by taut f s)))
		(theorem F pub ex_po_is_set ((G class)) #"ex_wf G → is_set (ex_po G)"
			(proof
				(e #"ex_wf G → is_set (ex_E G)" ex_E_is_set)
				(o #"ex_wf G → strict_order (ex_E G) (ex_po G)" ex_po_order)
				(so #"strict_order (ex_E G) (ex_po G) ↔ relation_on (ex_E G) (ex_po G) ∧ irreflexive (ex_po G) ∧ transitive (ex_po G)" Lbiid)
				(rs #"is_set (ex_E G) → relation_on (ex_E G) (ex_po G) → is_set (ex_po G)" relation_on_is_set)
				(by taut e o so rs)))
		(theorem F pub ex_rf_is_set ((G class)) #"ex_wf G → is_set (ex_rf G)"
			(proof
				(e #"ex_wf G → is_set (ex_E G)" ex_E_is_set)
				(o #"ex_wf G → relation_on (ex_E G) (ex_rf G)" ex_rf_on)
				(rs #"is_set (ex_E G) → relation_on (ex_E G) (ex_rf G) → is_set (ex_rf G)" relation_on_is_set)
				(by taut e o rs)))
		(theorem F pub ex_mo_is_set ((G class)) #"ex_wf G → is_set (ex_mo G)"
			(proof
				(e #"ex_wf G → is_set (ex_E G)" ex_E_is_set)
				(o #"ex_wf G → relation_on (ex_E G) (ex_mo G)" ex_mo_on)
				(rs #"is_set (ex_E G) → relation_on (ex_E G) (ex_mo G) → is_set (ex_mo G)" relation_on_is_set)
				(by taut e o rs)))
		(theorem F pub ex_rmw_is_set ((G class)) #"ex_wf G → is_set (ex_rmw G)"
			(proof
				(e #"ex_wf G → is_set (ex_E G)" ex_E_is_set)
				(o #"ex_wf G → relation_on (ex_E G) (ex_rmw G)" ex_rmw_on)
				(rs #"is_set (ex_E G) → relation_on (ex_E G) (ex_rmw G) → is_set (ex_rmw G)" relation_on_is_set)
				(by taut e o rs)))
		(theorem F pub ex_complete_at ((G class) (b set) (bound a set)) #"ex_complete G → b ∈ ex_R G → ∃ a related (ex_rf G) a b"
			(proof (h #"ex_complete G → ∀ x (x ∈ ex_R G → ∃ a related (ex_rf G) a x)" Lid) (by inst h b)))
		# The graph with no events has nothing
		(theorem F event_none ((a set)) #"¬ a ∈ ex_E empty_class"
			(proof
				(fe #"ex_E empty_class = empty_class" field_empty)
				(c #"ex_E empty_class = empty_class → (a ∈ ex_E empty_class ↔ a ∈ empty_class)" (by congr))
				(ne #"¬ a ∈ empty_class" in_empty)
				(by taut fe c ne)))
		(theorem F thread_none ((T class) (a set)) #"¬ a ∈ ex_thread empty_class T"
			(proof
				(m #"a ∈ ex_thread empty_class T ↔ a ∈ ex_E empty_class ∧ ex_tid empty_class a = T" in_ex_thread)
				(n #"¬ a ∈ ex_E empty_class" event_none)
				(by taut m n)))
		(theorem F read_none ((a set)) #"¬ a ∈ ex_R empty_class"
			(proof
				(m #"a ∈ ex_R empty_class ↔ a ∈ ex_E empty_class ∧ ex_kind empty_class a = kind_read" in_ex_R)
				(n #"¬ a ∈ ex_E empty_class" event_none)
				(by taut m n)))
		(theorem F write_none ((a set)) #"¬ a ∈ ex_W empty_class"
			(proof
				(m #"a ∈ ex_W empty_class ↔ a ∈ ex_E empty_class ∧ ex_kind empty_class a = kind_write" in_ex_W)
				(n #"¬ a ∈ ex_E empty_class" event_none)
				(by taut m n)))
		(theorem F related_none ((N class) (a b set)) #"¬ related (field empty_class N) a b"
			(proof
				(fe #"field empty_class N = empty_class" field_empty)
				(c #"field empty_class N = empty_class → (pair a b ∈ field empty_class N ↔ pair a b ∈ empty_class)" (by congr))
				(r #"related (field empty_class N) a b ↔ pair a b ∈ field empty_class N" Lbiid)
				(n #"¬ pair a b ∈ empty_class" not_in_empty)
				(by taut fe c r n)))
		(theorem F order_none ((C N class)) #"strict_order C (field empty_class N)"
			(proof
				(fe #"field empty_class N = empty_class" field_empty)
				(c #"field empty_class N = empty_class → (p ∈ field empty_class N ↔ p ∈ empty_class)" (by congr))
				(ne #"¬ p ∈ empty_class" in_empty)
				(k #"p ∈ field empty_class N → ∃ u ∃ v (p = pair u v ∧ u ∈ C ∧ v ∈ C)" (by taut fe c ne))
				(ro #"relation_on C (field empty_class N)" (!! ax_gen p k))
				(n1 #"¬ related (field empty_class N) x y" related_none)
				(n2 #"¬ related (field empty_class N) x x" related_none)
				(ir #"irreflexive (field empty_class N)" (!! ax_gen x n2))
				(t1 #"related (field empty_class N) x y ∧ related (field empty_class N) y z → related (field empty_class N) x z" (by taut n1))
				(tv #"transitive (field empty_class N)" (!! ax_gen x (!! ax_gen y (!! ax_gen z t1))))
				(so #"strict_order C (field empty_class N) ↔ relation_on C (field empty_class N) ∧ irreflexive (field empty_class N) ∧ transitive (field empty_class N)" Lbiid)
				(by taut so ro ir tv)))
		(theorem F on_none ((C N class)) #"relation_on C (field empty_class N)"
			(proof
				(o #"strict_order C (field empty_class N)" order_none)
				(so #"strict_order C (field empty_class N) ↔ relation_on C (field empty_class N) ∧ irreflexive (field empty_class N) ∧ transitive (field empty_class N)" Lbiid)
				(by taut o so)))
		(theorem F function_none ((F class)) #"function_on (ex_E empty_class) F"
			(proof
				(n #"¬ x ∈ ex_E empty_class" event_none)
				(k #"x ∈ ex_E empty_class → value_defined F x" (by taut n))
				(!! ax_gen x k)))
		(theorem F label_none ((N class)) #"label_on empty_class (field empty_class N)"
			(proof
				(f #"function_on (ex_E empty_class) (field empty_class N)" function_none)
				(fe #"field empty_class N = empty_class" field_empty)
				(c #"field empty_class N = empty_class → (p ∈ field empty_class N ↔ p ∈ empty_class)" (by congr))
				(ne #"¬ p ∈ empty_class" in_empty)
				(k #"p ∈ field empty_class N → ∃ u ∃ v (p = pair u v ∧ u ∈ ex_E empty_class)" (by taut fe c ne))
				(d #"domain_in (ex_E empty_class) (field empty_class N)" (!! ax_gen p k))
				(lo #"label_on empty_class (field empty_class N) ↔ function_on (ex_E empty_class) (field empty_class N) ∧ domain_in (ex_E empty_class) (field empty_class N)" Lbiid)
				(by taut f d lo)))
		(theorem F labels_none () #"wf_labels empty_class"
			(proof
				(l1 #"label_on empty_class (ex_tids empty_class)" label_none)
				(l2 #"label_on empty_class (ex_kinds empty_class)" label_none)
				(l3 #"label_on empty_class (ex_locs empty_class)" label_none)
				(l4 #"label_on empty_class (ex_ords empty_class)" label_none)
				(l5 #"label_on empty_class (ex_vals empty_class)" label_none)
				(l6 #"label_on empty_class (ex_excls empty_class)" label_none)
				(v #"wf_labels empty_class ↔ label_on empty_class (ex_tids empty_class) ∧ label_on empty_class (ex_kinds empty_class) ∧ label_on empty_class (ex_locs empty_class) ∧ label_on empty_class (ex_ords empty_class) ∧ label_on empty_class (ex_vals empty_class) ∧ label_on empty_class (ex_excls empty_class)" Lbiid)
				(by taut v l1 l2 l3 l4 l5 l6)))
		(theorem F po_none () #"wf_po empty_class"
			(proof
				(o1 #"strict_order (ex_E empty_class) (ex_po empty_class)" order_none)
				(nx #"¬ x ∈ ex_thread empty_class s" thread_none)
				(tt #"x ∈ ex_thread empty_class s ∧ y ∈ ex_thread empty_class s ∧ ¬ x = y → related (ex_po empty_class) x y ∨ related (ex_po empty_class) y x" (by taut nx))
				(to #"total_on (ex_thread empty_class s) (ex_po empty_class)" (!! ax_gen x (!! ax_gen y tt)))
				(t2 #"¬ s = tid_init → total_on (ex_thread empty_class s) (ex_po empty_class)" (by taut to))
				(o2 #"∀ s (¬ s = tid_init → total_on (ex_thread empty_class s) (ex_po empty_class))" (!! ax_gen s t2))
				(ni #"¬ x ∈ ex_init empty_class" thread_none)
				(p3 #"x ∈ ex_init empty_class ∧ y ∈ ex_E empty_class ∧ ¬ y ∈ ex_init empty_class → related (ex_po empty_class) x y" (by taut ni))
				(o3 #"∀ x ∀ y (x ∈ ex_init empty_class ∧ y ∈ ex_E empty_class ∧ ¬ y ∈ ex_init empty_class → related (ex_po empty_class) x y)" (!! ax_gen x (!! ax_gen y p3)))
				(np #"¬ related (ex_po empty_class) x y" related_none)
				(p4 #"related (ex_po empty_class) x y → (x ∈ ex_init empty_class ∧ ¬ y ∈ ex_init empty_class) ∨ ex_tid empty_class x = ex_tid empty_class y" (by taut np))
				(o4 #"∀ x ∀ y (related (ex_po empty_class) x y → (x ∈ ex_init empty_class ∧ ¬ y ∈ ex_init empty_class) ∨ ex_tid empty_class x = ex_tid empty_class y)" (!! ax_gen x (!! ax_gen y p4)))
				(v #"wf_po empty_class ↔ strict_order (ex_E empty_class) (ex_po empty_class) ∧ ∀ s (¬ s = tid_init → total_on (ex_thread empty_class s) (ex_po empty_class)) ∧ ∀ x ∀ y (x ∈ ex_init empty_class ∧ y ∈ ex_E empty_class ∧ ¬ y ∈ ex_init empty_class → related (ex_po empty_class) x y) ∧ ∀ x ∀ y (related (ex_po empty_class) x y → (x ∈ ex_init empty_class ∧ ¬ y ∈ ex_init empty_class) ∨ ex_tid empty_class x = ex_tid empty_class y)" Lbiid)
				(by taut v o1 o2 o3 o4)))
		(theorem F init_none () #"wf_init empty_class"
			(proof
				(ni #"¬ x ∈ ex_init empty_class" thread_none)
				(p1 #"x ∈ ex_init empty_class → x ∈ ex_W empty_class" (by taut ni))
				(i1 #"ex_init empty_class ⊆ ex_W empty_class" (!! ax_gen x p1))
				(p2 #"x ∈ ex_init empty_class ∧ y ∈ ex_init empty_class ∧ ex_loc empty_class x = ex_loc empty_class y → x = y" (by taut ni))
				(i2 #"∀ x ∀ y (x ∈ ex_init empty_class ∧ y ∈ ex_init empty_class ∧ ex_loc empty_class x = ex_loc empty_class y → x = y)" (!! ax_gen x (!! ax_gen y p2)))
				(v #"wf_init empty_class ↔ ex_init empty_class ⊆ ex_W empty_class ∧ ∀ x ∀ y (x ∈ ex_init empty_class ∧ y ∈ ex_init empty_class ∧ ex_loc empty_class x = ex_loc empty_class y → x = y)" Lbiid)
				(by taut v i1 i2)))
		(theorem F rf_none () #"wf_rf empty_class"
			(proof
				(r1 #"relation_on (ex_E empty_class) (ex_rf empty_class)" on_none)
				(nr #"¬ related (ex_rf empty_class) x y" related_none)
				(nz #"¬ related (ex_rf empty_class) x z" related_none)
				(p2 #"related (ex_rf empty_class) x y → (x ∈ ex_W empty_class ∧ y ∈ ex_R empty_class) ∧ (ex_loc empty_class x = ex_loc empty_class y ∧ ex_val empty_class x = ex_val empty_class y)" (by taut nr))
				(r2 #"∀ x ∀ y (related (ex_rf empty_class) x y → (x ∈ ex_W empty_class ∧ y ∈ ex_R empty_class) ∧ (ex_loc empty_class x = ex_loc empty_class y ∧ ex_val empty_class x = ex_val empty_class y))" (!! ax_gen x (!! ax_gen y p2)))
				(p3 #"related (ex_rf empty_class) x z ∧ related (ex_rf empty_class) y z → x = y" (by taut nz))
				(r3 #"∀ x ∀ y ∀ z (related (ex_rf empty_class) x z ∧ related (ex_rf empty_class) y z → x = y)" (!! ax_gen x (!! ax_gen y (!! ax_gen z p3))))
				(p4 #"related (ex_rf empty_class) x y ∧ ex_tid empty_class x = ex_tid empty_class y → related (ex_po empty_class) x y" (by taut nr))
				(r4 #"∀ x ∀ y (related (ex_rf empty_class) x y ∧ ex_tid empty_class x = ex_tid empty_class y → related (ex_po empty_class) x y)" (!! ax_gen x (!! ax_gen y p4)))
				(v #"wf_rf empty_class ↔ relation_on (ex_E empty_class) (ex_rf empty_class) ∧ ∀ x ∀ y (related (ex_rf empty_class) x y → (x ∈ ex_W empty_class ∧ y ∈ ex_R empty_class) ∧ (ex_loc empty_class x = ex_loc empty_class y ∧ ex_val empty_class x = ex_val empty_class y)) ∧ ∀ x ∀ y ∀ z (related (ex_rf empty_class) x z ∧ related (ex_rf empty_class) y z → x = y) ∧ ∀ x ∀ y (related (ex_rf empty_class) x y ∧ ex_tid empty_class x = ex_tid empty_class y → related (ex_po empty_class) x y)" Lbiid)
				(by taut v r1 r2 r3 r4)))
		(theorem F mo_none () #"wf_mo empty_class"
			(proof
				(m1 #"strict_order (ex_W empty_class) (ex_mo empty_class)" order_none)
				(nm #"¬ related (ex_mo empty_class) x y" related_none)
				(p2 #"related (ex_mo empty_class) x y → ex_loc empty_class x = ex_loc empty_class y" (by taut nm))
				(m2 #"∀ x ∀ y (related (ex_mo empty_class) x y → ex_loc empty_class x = ex_loc empty_class y)" (!! ax_gen x (!! ax_gen y p2)))
				(nw #"¬ x ∈ ex_W empty_class" write_none)
				(p3 #"x ∈ ex_W empty_class ∧ y ∈ ex_W empty_class ∧ ex_loc empty_class x = ex_loc empty_class y ∧ ¬ x = y → related (ex_mo empty_class) x y ∨ related (ex_mo empty_class) y x" (by taut nw))
				(m3 #"∀ x ∀ y (x ∈ ex_W empty_class ∧ y ∈ ex_W empty_class ∧ ex_loc empty_class x = ex_loc empty_class y ∧ ¬ x = y → related (ex_mo empty_class) x y ∨ related (ex_mo empty_class) y x)" (!! ax_gen x (!! ax_gen y p3)))
				(v #"wf_mo empty_class ↔ strict_order (ex_W empty_class) (ex_mo empty_class) ∧ ∀ x ∀ y (related (ex_mo empty_class) x y → ex_loc empty_class x = ex_loc empty_class y) ∧ ∀ x ∀ y (x ∈ ex_W empty_class ∧ y ∈ ex_W empty_class ∧ ex_loc empty_class x = ex_loc empty_class y ∧ ¬ x = y → related (ex_mo empty_class) x y ∨ related (ex_mo empty_class) y x)" Lbiid)
				(by taut v m1 m2 m3)))
		(theorem F rmw_none () #"wf_rmw empty_class"
			(proof
				(w1 #"relation_on (ex_E empty_class) (ex_rmw empty_class)" on_none)
				(nq #"¬ related (ex_rmw empty_class) x y" related_none)
				(p2 #"related (ex_rmw empty_class) x y → (x ∈ ex_Rex empty_class ∧ y ∈ ex_Wex empty_class) ∧ (related (immediate (ex_po empty_class)) x y ∧ ex_loc empty_class x = ex_loc empty_class y)" (by taut nq))
				(w2 #"∀ x ∀ y (related (ex_rmw empty_class) x y → (x ∈ ex_Rex empty_class ∧ y ∈ ex_Wex empty_class) ∧ (related (immediate (ex_po empty_class)) x y ∧ ex_loc empty_class x = ex_loc empty_class y))" (!! ax_gen x (!! ax_gen y p2)))
				(mw #"y ∈ ex_Wex empty_class ↔ y ∈ ex_W empty_class ∧ ex_excl empty_class y = excl_yes" in_ex_Wex)
				(nw #"¬ y ∈ ex_W empty_class" write_none)
				(p3 #"y ∈ ex_Wex empty_class → ∃ x related (ex_rmw empty_class) x y" (by taut mw nw))
				(w3 #"∀ y (y ∈ ex_Wex empty_class → ∃ x related (ex_rmw empty_class) x y)" (!! ax_gen y p3))
				(nv #"¬ x ∈ ex_E empty_class" event_none)
				(p4 #"x ∈ ex_E empty_class → ex_excl empty_class x = excl_no ∨ (ex_excl empty_class x = excl_yes ∧ x ∈ ex_access empty_class)" (by taut nv))
				(w4 #"∀ x (x ∈ ex_E empty_class → ex_excl empty_class x = excl_no ∨ (ex_excl empty_class x = excl_yes ∧ x ∈ ex_access empty_class))" (!! ax_gen x p4))
				(v #"wf_rmw empty_class ↔ relation_on (ex_E empty_class) (ex_rmw empty_class) ∧ ∀ x ∀ y (related (ex_rmw empty_class) x y → (x ∈ ex_Rex empty_class ∧ y ∈ ex_Wex empty_class) ∧ (related (immediate (ex_po empty_class)) x y ∧ ex_loc empty_class x = ex_loc empty_class y)) ∧ ∀ y (y ∈ ex_Wex empty_class → ∃ x related (ex_rmw empty_class) x y) ∧ ∀ x (x ∈ ex_E empty_class → ex_excl empty_class x = excl_no ∨ (ex_excl empty_class x = excl_yes ∧ x ∈ ex_access empty_class))" Lbiid)
				(by taut v w1 w2 w3 w4)))
		(theorem F orders_none () #"wf_orders empty_class"
			(proof
				(n #"¬ x ∈ ex_E empty_class" event_none)
				(k #"x ∈ ex_E empty_class → is_order (ex_ord empty_class x) ∧ (x ∈ ex_access empty_class → ¬ ex_ord empty_class x = ord_sc)" (by taut n))
				(!! ax_gen x k)))
		(theorem F pub ex_wf_empty () #"ex_wf empty_class"
			(proof
				(fe #"ex_E empty_class = empty_class" field_empty)
				(fc #"ex_E empty_class = empty_class → (finite (ex_E empty_class) ↔ finite empty_class)" (by congr))
				(ff #"finite empty_class" finite_empty)
				(pl #"wf_labels empty_class" labels_none)
				(pp #"wf_po empty_class" po_none)
				(pi #"wf_init empty_class" init_none)
				(pr #"wf_rf empty_class" rf_none)
				(pm #"wf_mo empty_class" mo_none)
				(pw #"wf_rmw empty_class" rmw_none)
				(po #"wf_orders empty_class" orders_none)
				(by taut (ex_wf empty_class) fe fc ff pl pp pi pr pm pw po)))
		(theorem F pub ex_complete_empty () #"ex_complete empty_class"
			(proof
				(n #"¬ x ∈ ex_R empty_class" read_none)
				(k #"x ∈ ex_R empty_class → ∃ y related (ex_rf empty_class) y x" (by taut n))
				(!! ax_gen x k)))))
