(define-library (model memory exec derived)
	(import (owl toplevel)
		(core file)
		(only (logic nat peano logic cong) congr-lemmas)
		(core mm1)
		(prefix (only (model memory exec exec) F) model/memory/exec/exec:))
	(export F)
	(begin
		(define F (unit "model/memory/exec/derived"))
		(import-unit F model/memory/exec/exec:F)
		(def F ex_same_loc ((G class) (dummy x y set)) class #"relation x y ((x ∈ ex_access G ∧ y ∈ ex_access G) ∧ ex_loc G x = ex_loc G y)")
		(def F ex_same_tid ((G class) (dummy x y set)) class #"relation x y ((x ∈ ex_E G ∧ y ∈ ex_E G) ∧ ex_tid G x = ex_tid G y)")
		(def F ex_other_tid ((G class) (dummy x y set)) class #"relation x y ((x ∈ ex_E G ∧ y ∈ ex_E G) ∧ ¬ ex_tid G x = ex_tid G y)")
		(def F internal ((G R class)) class #"inter_class R (ex_same_tid G)")
		(def F external ((G R class)) class #"inter_class R (ex_other_tid G)")
		(def F ex_po_loc ((G class)) class #"inter_class (ex_po G) (ex_same_loc G)")
		(def F ex_fr ((G class)) class #"compose (inverse (ex_rf G)) (ex_mo G)")
		(def F ex_eco ((G class)) class #"closure (union_class (union_class (ex_rf G) (ex_mo G)) (ex_fr G))")
		(def F ex_rfi ((G class)) class #"internal G (ex_rf G)")
		(def F ex_rfe ((G class)) class #"external G (ex_rf G)")
		(def F ex_moe ((G class)) class #"external G (ex_mo G)")
		(def F ex_fre ((G class)) class #"external G (ex_fr G)")
		(def F ex_race ((G H class) (a b set)) wff
			#"(a ∈ ex_access G ∧ b ∈ ex_access G) ∧ ¬ a = b ∧ ex_loc G a = ex_loc G b ∧ (a ∈ ex_W G ∨ b ∈ ex_W G) ∧ (ex_ord G a = ord_na ∨ ex_ord G b = ord_na) ∧ ¬ related H a b ∧ ¬ related H b a")
		(def F racy ((G H class) (dummy x y set)) wff #"∃ x ∃ y ex_race G H x y")
		(define F
			(congr-lemmas F
				'((ex_same_loc 1 #false) (ex_same_tid 1 #false) (ex_other_tid 1 #false) (internal 2 #false) (external 2 #false) (ex_po_loc 1 #false)
					(ex_fr 1 #false) (ex_eco 1 #false) (ex_rfi 1 #false) (ex_rfe 1 #false) (ex_moe 1 #false) (ex_fre 1 #false) (racy 2 #true))))
		(theorem F pub related_ex_same_loc ((G class) (a b set))
			#"related (ex_same_loc G) a b ↔ (a ∈ ex_access G ∧ b ∈ ex_access G) ∧ ex_loc G a = ex_loc G b"
			(proof
				(c #"x = a ∧ y = b → ((x ∈ ex_access G ∧ y ∈ ex_access G) ∧ ex_loc G x = ex_loc G y ↔ (a ∈ ex_access G ∧ b ∈ ex_access G) ∧ ex_loc G a = ex_loc G b)"
					(by congr))
				(!! related_relation x y c)))
		(theorem F pub related_ex_same_tid ((G class) (a b set))
			#"related (ex_same_tid G) a b ↔ (a ∈ ex_E G ∧ b ∈ ex_E G) ∧ ex_tid G a = ex_tid G b"
			(proof
				(c #"x = a ∧ y = b → ((x ∈ ex_E G ∧ y ∈ ex_E G) ∧ ex_tid G x = ex_tid G y ↔ (a ∈ ex_E G ∧ b ∈ ex_E G) ∧ ex_tid G a = ex_tid G b)"
					(by congr))
				(!! related_relation x y c)))
		(theorem F pub related_ex_other_tid ((G class) (a b set))
			#"related (ex_other_tid G) a b ↔ (a ∈ ex_E G ∧ b ∈ ex_E G) ∧ ¬ ex_tid G a = ex_tid G b"
			(proof
				(c #"x = a ∧ y = b → ((x ∈ ex_E G ∧ y ∈ ex_E G) ∧ ¬ ex_tid G x = ex_tid G y ↔ (a ∈ ex_E G ∧ b ∈ ex_E G) ∧ ¬ ex_tid G a = ex_tid G b)"
					(by congr))
				(!! related_relation x y c)))
		(theorem F pub related_internal ((G R class) (a b set))
			#"related (internal G R) a b ↔ related R a b ∧ ((a ∈ ex_E G ∧ b ∈ ex_E G) ∧ ex_tid G a = ex_tid G b)"
			(proof
				(i #"related (internal G R) a b ↔ related R a b ∧ related (ex_same_tid G) a b" related_inter)
				(s #"related (ex_same_tid G) a b ↔ (a ∈ ex_E G ∧ b ∈ ex_E G) ∧ ex_tid G a = ex_tid G b" related_ex_same_tid)
				(by taut i s)))
		(theorem F pub related_external ((G R class) (a b set))
			#"related (external G R) a b ↔ related R a b ∧ ((a ∈ ex_E G ∧ b ∈ ex_E G) ∧ ¬ ex_tid G a = ex_tid G b)"
			(proof
				(i #"related (external G R) a b ↔ related R a b ∧ related (ex_other_tid G) a b" related_inter)
				(s #"related (ex_other_tid G) a b ↔ (a ∈ ex_E G ∧ b ∈ ex_E G) ∧ ¬ ex_tid G a = ex_tid G b" related_ex_other_tid)
				(by taut i s)))
		(theorem F pub internal_sub ((G R class)) #"internal G R ⊆ R" 'inter_sub_left)
		(theorem F pub external_sub ((G R class)) #"external G R ⊆ R" 'inter_sub_left)
		(theorem F pub internal_or_external ((G R class) (a b set))
			#"relation_on (ex_E G) R → (related R a b ↔ related (internal G R) a b ∨ related (external G R) a b)"
			(proof
				(i #"related (internal G R) a b ↔ related R a b ∧ ((a ∈ ex_E G ∧ b ∈ ex_E G) ∧ ex_tid G a = ex_tid G b)" related_internal)
				(e #"related (external G R) a b ↔ related R a b ∧ ((a ∈ ex_E G ∧ b ∈ ex_E G) ∧ ¬ ex_tid G a = ex_tid G b)" related_external)
				(o #"relation_on (ex_E G) R → related R a b → a ∈ ex_E G ∧ b ∈ ex_E G" relation_on_at)
				(by taut i e o)))
		(theorem F pub related_ex_po_loc ((G class) (a b set)) #"related (ex_po_loc G) a b ↔ related (ex_po G) a b ∧ related (ex_same_loc G) a b"
			'related_inter)
		(theorem F pub related_ex_fr ((G class) (a b set) (bound z set))
			#"related (ex_fr G) a b ↔ ∃ z (related (ex_rf G) z a ∧ related (ex_mo G) z b)"
			(proof
				(c #"related (ex_fr G) a b ↔ ∃ z (related (inverse (ex_rf G)) a z ∧ related (ex_mo G) z b)" (!! related_compose z))
				(i #"related (inverse (ex_rf G)) a z ↔ related (ex_rf G) z a" related_inverse)
				(p #"related (inverse (ex_rf G)) a z ∧ related (ex_mo G) z b ↔ related (ex_rf G) z a ∧ related (ex_mo G) z b" (by taut i))
				(q #"∃ z (related (inverse (ex_rf G)) a z ∧ related (ex_mo G) z b) ↔ ∃ z (related (ex_rf G) z a ∧ related (ex_mo G) z b)" (!! exeqi z p))
				(by taut c q)))
		(theorem F pub ex_rfi_sub ((G class)) #"ex_rfi G ⊆ ex_rf G" 'internal_sub)
		(theorem F pub ex_rfe_sub ((G class)) #"ex_rfe G ⊆ ex_rf G" 'external_sub)
		(theorem F pub ex_moe_sub ((G class)) #"ex_moe G ⊆ ex_mo G" 'external_sub)
		(theorem F pub ex_fre_sub ((G class)) #"ex_fre G ⊆ ex_fr G" 'external_sub)
		(theorem F pub ex_fr_at ((G class) (a b set)) #"ex_wf G → related (ex_fr G) a b → (a ∈ ex_R G ∧ b ∈ ex_W G) ∧ ex_loc G a = ex_loc G b"
			(proof
				(f #"related (ex_fr G) a b ↔ ∃ z (related (ex_rf G) z a ∧ related (ex_mo G) z b)" (!! related_ex_fr z))
				(r #"ex_wf G → related (ex_rf G) z a → (z ∈ ex_W G ∧ a ∈ ex_R G) ∧ (ex_loc G z = ex_loc G a ∧ ex_val G z = ex_val G a)" ex_rf_at)
				(o #"ex_wf G → strict_order (ex_W G) (ex_mo G)" ex_mo_order)
				(on #"strict_order (ex_W G) (ex_mo G) → related (ex_mo G) z b → z ∈ ex_W G ∧ b ∈ ex_W G" strict_order_on)
				(l #"ex_wf G → related (ex_mo G) z b → ex_loc G z = ex_loc G b" ex_mo_loc)
				(t #"ex_loc G z = ex_loc G a → ex_loc G z = ex_loc G b → ex_loc G a = ex_loc G b" Teqtr3)
				(k #"ex_wf G → (related (ex_rf G) z a ∧ related (ex_mo G) z b → (a ∈ ex_R G ∧ b ∈ ex_W G) ∧ ex_loc G a = ex_loc G b)" (by taut r o on l t))
				(g #"ex_wf G → (∃ z (related (ex_rf G) z a ∧ related (ex_mo G) z b) → (a ∈ ex_R G ∧ b ∈ ex_W G) ∧ ex_loc G a = ex_loc G b)" (!! opsElim z k))
				(by taut f g)))
		(theorem F pub ex_fr_on ((G class)) #"ex_wf G → relation_on (ex_E G) (ex_fr G)"
			(proof
				(r #"ex_wf G → relation_on (ex_E G) (ex_rf G)" ex_rf_on)
				(m #"ex_wf G → relation_on (ex_E G) (ex_mo G)" ex_mo_on)
				(iv #"relation_on (ex_E G) (ex_rf G) → relation_on (ex_E G) (inverse (ex_rf G))" relation_on_inverse)
				(cp #"relation_on (ex_E G) (inverse (ex_rf G)) ∧ relation_on (ex_E G) (ex_mo G) → relation_on (ex_E G) (ex_fr G)" relation_on_compose)
				(by taut r m iv cp)))
		(theorem F pub ex_eco_on ((G class)) #"ex_wf G → relation_on (ex_E G) (ex_eco G)"
			(proof
				(r #"ex_wf G → relation_on (ex_E G) (ex_rf G)" ex_rf_on)
				(m #"ex_wf G → relation_on (ex_E G) (ex_mo G)" ex_mo_on)
				(f #"ex_wf G → relation_on (ex_E G) (ex_fr G)" ex_fr_on)
				(u1 #"relation_on (ex_E G) (ex_rf G) ∧ relation_on (ex_E G) (ex_mo G) → relation_on (ex_E G) (union_class (ex_rf G) (ex_mo G))" relation_on_union)
				(u2 #"relation_on (ex_E G) (union_class (ex_rf G) (ex_mo G)) ∧ relation_on (ex_E G) (ex_fr G) → relation_on (ex_E G) (union_class (union_class (ex_rf G) (ex_mo G)) (ex_fr G))" relation_on_union)
				(cl #"relation_on (ex_E G) (union_class (union_class (ex_rf G) (ex_mo G)) (ex_fr G)) → relation_on (ex_E G) (ex_eco G)" relation_on_closure)
				(by taut r m f u1 u2 cl)))
		(theorem F pub ex_eco_rf ((G class) (a b set)) #"related (ex_rf G) a b → related (ex_eco G) a b"
			(proof
				(cb #"related (union_class (union_class (ex_rf G) (ex_mo G)) (ex_fr G)) a b → related (ex_eco G) a b" related_closure_base)
				(u2 #"related (union_class (union_class (ex_rf G) (ex_mo G)) (ex_fr G)) a b ↔ related (union_class (ex_rf G) (ex_mo G)) a b ∨ related (ex_fr G) a b" related_union)
				(u1 #"related (union_class (ex_rf G) (ex_mo G)) a b ↔ related (ex_rf G) a b ∨ related (ex_mo G) a b" related_union)
				(by taut cb u2 u1)))
		(theorem F pub ex_eco_mo ((G class) (a b set)) #"related (ex_mo G) a b → related (ex_eco G) a b"
			(proof
				(cb #"related (union_class (union_class (ex_rf G) (ex_mo G)) (ex_fr G)) a b → related (ex_eco G) a b" related_closure_base)
				(u2 #"related (union_class (union_class (ex_rf G) (ex_mo G)) (ex_fr G)) a b ↔ related (union_class (ex_rf G) (ex_mo G)) a b ∨ related (ex_fr G) a b" related_union)
				(u1 #"related (union_class (ex_rf G) (ex_mo G)) a b ↔ related (ex_rf G) a b ∨ related (ex_mo G) a b" related_union)
				(by taut cb u2 u1)))
		(theorem F pub ex_eco_fr ((G class) (a b set)) #"related (ex_fr G) a b → related (ex_eco G) a b"
			(proof
				(cb #"related (union_class (union_class (ex_rf G) (ex_mo G)) (ex_fr G)) a b → related (ex_eco G) a b" related_closure_base)
				(u2 #"related (union_class (union_class (ex_rf G) (ex_mo G)) (ex_fr G)) a b ↔ related (union_class (ex_rf G) (ex_mo G)) a b ∨ related (ex_fr G) a b" related_union)
				(by taut cb u2)))
		(theorem F pub ex_eco_trans ((G class) (a b c set)) #"related (ex_eco G) a b ∧ related (ex_eco G) b c → related (ex_eco G) a c"
			'related_closure_trans)
		(theorem F pub ex_race_sym ((G H class) (a b set)) #"ex_race G H a b → ex_race G H b a"
			(proof
				(u1 #"ex_race G H a b ↔ (a ∈ ex_access G ∧ b ∈ ex_access G) ∧ ¬ a = b ∧ ex_loc G a = ex_loc G b ∧ (a ∈ ex_W G ∨ b ∈ ex_W G) ∧ (ex_ord G a = ord_na ∨ ex_ord G b = ord_na) ∧ ¬ related H a b ∧ ¬ related H b a" Lbiid)
				(u2 #"ex_race G H b a ↔ (b ∈ ex_access G ∧ a ∈ ex_access G) ∧ ¬ b = a ∧ ex_loc G b = ex_loc G a ∧ (b ∈ ex_W G ∨ a ∈ ex_W G) ∧ (ex_ord G b = ord_na ∨ ex_ord G a = ord_na) ∧ ¬ related H b a ∧ ¬ related H a b" Lbiid)
				(s #"b = a → a = b" Teqcom)
				(l #"ex_loc G a = ex_loc G b → ex_loc G b = ex_loc G a" Teqcom)
				(by taut u1 u2 s l)))
		(theorem F pub racy_of_race ((G H class) (a b set)) #"ex_race G H a b → racy G H"
			(proof (h #"ex_race G H a b → ex_race G H a b" Lid) (by exi h a b)))))
