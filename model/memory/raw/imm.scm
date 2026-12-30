(define-library (model memory raw imm)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model memory exec derived) F) model/memory/exec/derived:))
	(export F)
	(begin
		(define F (unit "model/memory/raw/imm"))
		(import-unit F model/memory/exec/derived:F)
		(def F imm_data ((G class)) class #"field G (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms mz)))))))))))")
		(def F imm_addr ((G class)) class #"field G (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms mz))))))))))))")
		(def F imm_ctrl ((G class)) class #"field G (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms mz)))))))))))))")
		(def F imm_casdep ((G class)) class #"field G (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms mz))))))))))))))")
		(def F imm_Wstrong ((G class)) class #"field G (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms mz)))))))))))))))")
		(def F imm_Wrel ((G class) (dummy x set)) class #"{x | x ∈ ex_W G ∧ at_least_rel (ex_ord G x)}")
		(def F imm_Racq ((G class) (dummy x set)) class #"{x | x ∈ ex_R G ∧ at_least_acq (ex_ord G x)}")
		(def F imm_Frel ((G class) (dummy x set)) class #"{x | x ∈ ex_F G ∧ at_least_rel (ex_ord G x)}")
		(def F imm_Facq ((G class) (dummy x set)) class #"{x | x ∈ ex_F G ∧ at_least_acq (ex_ord G x)}")
		(def F imm_Fsc ((G class) (dummy x set)) class #"{x | x ∈ ex_F G ∧ ex_ord G x = ord_sc}")
		(def F imm_internal ((G R class)) class #"inter_class R (ex_po G)")
		(def F imm_external ((G R class)) class #"minus_class R (ex_po G)")
		(def F imm_rfi ((G class)) class #"imm_internal G (ex_rf G)")
		(def F imm_rfe ((G class)) class #"imm_external G (ex_rf G)")
		(def F imm_moe ((G class)) class #"imm_external G (ex_mo G)")
		(def F imm_fre ((G class)) class #"imm_external G (ex_fr G)")
		(def F imm_rs ((G class)) class
			#"union_class (compose (identity_on (ex_W G)) (compose (ex_po_loc G) (identity_on (ex_W G)))) (compose (identity_on (ex_W G)) (star (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G)))))")
		(def F imm_release ((G class)) class
			#"compose (union_class (identity_on (imm_Wrel G)) (compose (identity_on (imm_Frel G)) (ex_po G))) (imm_rs G)")
		(def F imm_sw ((G class)) class
			#"compose (imm_release G) (compose (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G)))))")
		(def F imm_hb ((G class)) class #"closure (union_class (ex_po G) (imm_sw G))")
		(def F imm_eco ((G class)) class
			#"union_class (union_class (ex_rf G) (compose (ex_mo G) (optional (ex_rf G)))) (compose (ex_fr G) (optional (ex_rf G)))")
		(def F imm_bob ((G class)) class
			#"union_class (union_class (union_class (union_class (compose (ex_po G) (identity_on (imm_Wrel G))) (compose (identity_on (imm_Racq G)) (ex_po G))) (compose (ex_po G) (identity_on (ex_F G)))) (compose (identity_on (ex_F G)) (ex_po G))) (compose (identity_on (imm_Wrel G)) (compose (ex_po_loc G) (identity_on (ex_W G))))")
		(def F imm_deps ((G class)) class
			#"union_class (union_class (union_class (union_class (imm_data G) (imm_ctrl G)) (compose (imm_addr G) (optional (ex_po G)))) (imm_casdep G)) (compose (identity_on (ex_Rex G)) (ex_po G))")
		(def F imm_ppo ((G class)) class
			#"compose (identity_on (ex_R G)) (compose (closure (union_class (imm_deps G) (imm_rfi G))) (identity_on (ex_W G)))")
		(def F imm_detour ((G class)) class #"inter_class (compose (imm_moe G) (imm_rfe G)) (ex_po G)")
		(def F imm_psc ((G class)) class
			#"compose (identity_on (imm_Fsc G)) (compose (imm_hb G) (compose (imm_eco G) (compose (imm_hb G) (identity_on (imm_Fsc G)))))")
		(def F imm_ar ((G class)) class
			#"union_class (union_class (union_class (union_class (union_class (imm_rfe G) (imm_bob G)) (imm_ppo G)) (imm_detour G)) (imm_psc G)) (compose (identity_on (imm_Wstrong G)) (compose (ex_po G) (identity_on (ex_W G))))")
		(def F imm_wf_deps ((G class)) wff
			#"imm_data G ⊆ compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_W G))) ∧ imm_addr G ⊆ compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_access G))) ∧ (imm_ctrl G ⊆ compose (identity_on (ex_R G)) (ex_po G) ∧ compose (imm_ctrl G) (ex_po G) ⊆ imm_ctrl G) ∧ imm_casdep G ⊆ compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_Rex G)))")
		(def F imm_wf_strong ((G class) (dummy x y set)) wff #"∀ x (x ∈ imm_Wstrong G → ∃ y related (ex_rmw G) y x)")
		(def F imm_wf_modes ((G class) (dummy x set)) wff
			#"∀ x (x ∈ ex_init G → ex_ord G x = ord_na ∨ ex_ord G x = ord_rlx) ∧ ∀ x (x ∈ ex_F G → at_least_acq (ex_ord G x) ∨ at_least_rel (ex_ord G x))")
		(def F imm_wf ((G class)) wff #"ex_wf G ∧ imm_wf_deps G ∧ imm_wf_strong G ∧ imm_wf_modes G")
		(def F imm_coherent ((G class)) wff #"irreflexive (compose (imm_hb G) (optional (imm_eco G)))")
		(def F imm_atomic ((G class)) wff #"inter_class (ex_rmw G) (compose (imm_fre G) (imm_moe G)) = empty_class")
		(def F imm_consistent ((G class)) wff
			#"(imm_wf G ∧ ex_complete G) ∧ (imm_coherent G ∧ imm_atomic G ∧ acyclic (imm_ar G))")
		(theorem F pub imm_na_plain () #"¬ at_least_acq ord_na ∧ ¬ at_least_rel ord_na"
			(proof
				(u1 #"at_least_acq ord_na ↔ ord_na = ord_acq ∨ ord_na = ord_acqrel ∨ ord_na = ord_sc" Lbiid)
				(u2 #"at_least_rel ord_na ↔ ord_na = ord_rel ∨ ord_na = ord_acqrel ∨ ord_na = ord_sc" Lbiid)
				(d #"¬ ord_na = ord_rlx ∧ ¬ ord_na = ord_acq ∧ ¬ ord_na = ord_rel ∧ ¬ ord_na = ord_acqrel ∧ ¬ ord_na = ord_sc ∧ ¬ ord_rlx = ord_acq ∧ ¬ ord_rlx = ord_rel ∧ ¬ ord_rlx = ord_acqrel ∧ ¬ ord_rlx = ord_sc ∧ ¬ ord_acq = ord_rel ∧ ¬ ord_acq = ord_acqrel ∧ ¬ ord_acq = ord_sc ∧ ¬ ord_rel = ord_acqrel ∧ ¬ ord_rel = ord_sc ∧ ¬ ord_acqrel = ord_sc" orders_differ)
				(by taut u1 u2 d)))
		(theorem F pub imm_rlx_plain () #"¬ at_least_acq ord_rlx ∧ ¬ at_least_rel ord_rlx"
			(proof
				(u1 #"at_least_acq ord_rlx ↔ ord_rlx = ord_acq ∨ ord_rlx = ord_acqrel ∨ ord_rlx = ord_sc" Lbiid)
				(u2 #"at_least_rel ord_rlx ↔ ord_rlx = ord_rel ∨ ord_rlx = ord_acqrel ∨ ord_rlx = ord_sc" Lbiid)
				(d #"¬ ord_na = ord_rlx ∧ ¬ ord_na = ord_acq ∧ ¬ ord_na = ord_rel ∧ ¬ ord_na = ord_acqrel ∧ ¬ ord_na = ord_sc ∧ ¬ ord_rlx = ord_acq ∧ ¬ ord_rlx = ord_rel ∧ ¬ ord_rlx = ord_acqrel ∧ ¬ ord_rlx = ord_sc ∧ ¬ ord_acq = ord_rel ∧ ¬ ord_acq = ord_acqrel ∧ ¬ ord_acq = ord_sc ∧ ¬ ord_rel = ord_acqrel ∧ ¬ ord_rel = ord_sc ∧ ¬ ord_acqrel = ord_sc" orders_differ)
				(by taut u1 u2 d)))
		(theorem F pub related_identity_compose ((C R class) (a b set)) #"related (compose (identity_on C) R) a b ↔ a ∈ C ∧ related R a b"
			(proof
				(c #"related (compose (identity_on C) R) a b ↔ ∃ z (related (identity_on C) a z ∧ related R z b)" (!! related_compose z))
				(i #"related (identity_on C) a z ↔ a ∈ C ∧ a = z" related_identity_on)
				(e #"a = z → (related R a b ↔ related R z b)" (by congr))
				(f #"related (identity_on C) a z ∧ related R z b → a ∈ C ∧ related R a b" (by taut i e))
				(g #"∃ z (related (identity_on C) a z ∧ related R z b) → a ∈ C ∧ related R a b" (!! eex z f))
				(ia #"related (identity_on C) a a ↔ a ∈ C ∧ a = a" related_identity_on)
				(r #"a = a" mEqId)
				(h #"a ∈ C ∧ related R a b → related (identity_on C) a a ∧ related R a b" (by taut ia r))
				(k #"a ∈ C ∧ related R a b → ∃ z (related (identity_on C) a z ∧ related R z b)" (by exi h a))
				(by taut c g k)))
		(theorem F pub related_compose_identity ((C R class) (a b set)) #"related (compose R (identity_on C)) a b ↔ related R a b ∧ b ∈ C"
			(proof
				(c #"related (compose R (identity_on C)) a b ↔ ∃ z (related R a z ∧ related (identity_on C) z b)" (!! related_compose z))
				(i #"related (identity_on C) z b ↔ z ∈ C ∧ z = b" related_identity_on)
				(e1 #"z = b → (related R a z ↔ related R a b)" (by congr))
				(e2 #"z = b → (z ∈ C ↔ b ∈ C)" (by congr))
				(f #"related R a z ∧ related (identity_on C) z b → related R a b ∧ b ∈ C" (by taut i e1 e2))
				(g #"∃ z (related R a z ∧ related (identity_on C) z b) → related R a b ∧ b ∈ C" (!! eex z f))
				(ib #"related (identity_on C) b b ↔ b ∈ C ∧ b = b" related_identity_on)
				(r #"b = b" mEqId)
				(h #"related R a b ∧ b ∈ C → related R a b ∧ related (identity_on C) b b" (by taut ib r))
				(k #"related R a b ∧ b ∈ C → ∃ z (related R a z ∧ related (identity_on C) z b)" (by exi h b))
				(by taut c g k)))
		# A relation made by `compose` is a part of `Q` when all that it relates are related there
		(theorem F compose_sub ((R S Q class) (bound x y set) (h #"related (compose R S) x y → related Q x y")) #"compose R S ⊆ Q"
			(proof
				(c #"related (compose R S) x y ↔ ∃ z (related R x z ∧ related S z y)" (!! related_compose z))
				(k #"T. ∧ ∃ z (related R x z ∧ related S z y) → related Q x y" (by taut h c))
				(ax_mp tru (!! relation_sub x y k))))
		# Nothing is related where the first relation, the second one, or the relation under a closure relates nothing
		(theorem F compose_none_left ((R S class) (a b set) (bound z set) (h #"¬ related R a z")) #"¬ related (compose R S) a b"
			(proof
				(c #"related (compose R S) a b ↔ ∃ z (related R a z ∧ related S z b)" (!! related_compose z))
				(k #"related R a z ∧ related S z b → ¬ related (compose R S) a b" (by taut h))
				(g #"∃ z (related R a z ∧ related S z b) → ¬ related (compose R S) a b" (!! eex z k))
				(by taut c g)))
		(theorem F compose_none_right ((R S class) (a b set) (bound z set) (h #"¬ related S z b")) #"¬ related (compose R S) a b"
			(proof
				(c #"related (compose R S) a b ↔ ∃ z (related R a z ∧ related S z b)" (!! related_compose z))
				(k #"related R a z ∧ related S z b → ¬ related (compose R S) a b" (by taut h))
				(g #"∃ z (related R a z ∧ related S z b) → ¬ related (compose R S) a b" (!! eex z k))
				(by taut c g)))
		(theorem F closure_none ((R class) (a b set) (bound z set) (h #"¬ related R z b")) #"¬ related (closure R) a b"
			(proof
				(al #"∀ z ¬ related R z b" (!! ax_gen z h))
				(i #"T. → ¬ related R a b" (by inst al a))
				(cr #"related (closure R) a b ↔ related R a b ∨ ∃ z (related (closure R) a z ∧ related R z b)" (!! closure_right z))
				(k #"related (closure R) a z ∧ related R z b → ¬ related (closure R) a b" (by taut h))
				(g #"∃ z (related (closure R) a z ∧ related R z b) → ¬ related (closure R) a b" (!! eex z k))
				(by taut i cr g)))
		# A union of 5 and of 6 relations, as `imm_bob` and `imm_ar` are
		(theorem F related_union5 ((A B C D E class) (a b set))
			#"related (union_class (union_class (union_class (union_class A B) C) D) E) a b ↔ related A a b ∨ related B a b ∨ related C a b ∨ related D a b ∨ related E a b"
			(proof
				(u4 #"related (union_class (union_class (union_class (union_class A B) C) D) E) a b ↔ related (union_class (union_class (union_class A B) C) D) a b ∨ related E a b" related_union)
				(u3 #"related (union_class (union_class (union_class A B) C) D) a b ↔ related (union_class (union_class A B) C) a b ∨ related D a b" related_union)
				(u2 #"related (union_class (union_class A B) C) a b ↔ related (union_class A B) a b ∨ related C a b" related_union)
				(u1 #"related (union_class A B) a b ↔ related A a b ∨ related B a b" related_union)
				(by taut u4 u3 u2 u1)))
		(theorem F related_union6 ((A B C D E H class) (a b set))
			#"related (union_class (union_class (union_class (union_class (union_class A B) C) D) E) H) a b ↔ related A a b ∨ related B a b ∨ related C a b ∨ related D a b ∨ related E a b ∨ related H a b"
			(proof
				(u5 #"related (union_class (union_class (union_class (union_class (union_class A B) C) D) E) H) a b ↔ related (union_class (union_class (union_class (union_class A B) C) D) E) a b ∨ related H a b" related_union)
				(u4 #"related (union_class (union_class (union_class (union_class A B) C) D) E) a b ↔ related A a b ∨ related B a b ∨ related C a b ∨ related D a b ∨ related E a b" related_union5)
				(by taut u5 u4)))
		(theorem F in_union6 ((A B C D E H class) (a set))
			#"a ∈ union_class (union_class (union_class (union_class (union_class A B) C) D) E) H ↔ a ∈ A ∨ a ∈ B ∨ a ∈ C ∨ a ∈ D ∨ a ∈ E ∨ a ∈ H"
			(proof
				(m5 #"a ∈ union_class (union_class (union_class (union_class (union_class A B) C) D) E) H ↔ a ∈ union_class (union_class (union_class (union_class A B) C) D) E ∨ a ∈ H" in_union)
				(m4 #"a ∈ union_class (union_class (union_class (union_class A B) C) D) E ↔ a ∈ union_class (union_class (union_class A B) C) D ∨ a ∈ E" in_union)
				(m3 #"a ∈ union_class (union_class (union_class A B) C) D ↔ a ∈ union_class (union_class A B) C ∨ a ∈ D" in_union)
				(m2 #"a ∈ union_class (union_class A B) C ↔ a ∈ union_class A B ∨ a ∈ C" in_union)
				(m1 #"a ∈ union_class A B ↔ a ∈ A ∨ a ∈ B" in_union)
				(by taut m5 m4 m3 m2 m1)))
		(theorem F sub_union6_5((A B C D E H class)) #"E ⊆ union_class (union_class (union_class (union_class (union_class A B) C) D) E) H"
			(proof
				(m #"x ∈ union_class (union_class (union_class (union_class (union_class A B) C) D) E) H ↔ x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D ∨ x ∈ E ∨ x ∈ H" in_union6)
				(k #"x ∈ E → x ∈ union_class (union_class (union_class (union_class (union_class A B) C) D) E) H" (by taut m))
				(!! ax_gen x k)))
		(theorem F sub_union6_4 ((A B C D E H class)) #"D ⊆ union_class (union_class (union_class (union_class (union_class A B) C) D) E) H"
			(proof
				(m #"x ∈ union_class (union_class (union_class (union_class (union_class A B) C) D) E) H ↔ x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D ∨ x ∈ E ∨ x ∈ H" in_union6)
				(k #"x ∈ D → x ∈ union_class (union_class (union_class (union_class (union_class A B) C) D) E) H" (by taut m))
				(!! ax_gen x k)))
		(theorem F sub_union6_3 ((A B C D E H class)) #"C ⊆ union_class (union_class (union_class (union_class (union_class A B) C) D) E) H"
			(proof
				(m #"x ∈ union_class (union_class (union_class (union_class (union_class A B) C) D) E) H ↔ x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D ∨ x ∈ E ∨ x ∈ H" in_union6)
				(k #"x ∈ C → x ∈ union_class (union_class (union_class (union_class (union_class A B) C) D) E) H" (by taut m))
				(!! ax_gen x k)))
		(theorem F sub_union6_2 ((A B C D E H class)) #"B ⊆ union_class (union_class (union_class (union_class (union_class A B) C) D) E) H"
			(proof
				(m #"x ∈ union_class (union_class (union_class (union_class (union_class A B) C) D) E) H ↔ x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D ∨ x ∈ E ∨ x ∈ H" in_union6)
				(k #"x ∈ B → x ∈ union_class (union_class (union_class (union_class (union_class A B) C) D) E) H" (by taut m))
				(!! ax_gen x k)))
		(theorem F sub_union6_1 ((A B C D E H class)) #"A ⊆ union_class (union_class (union_class (union_class (union_class A B) C) D) E) H"
			(proof
				(m #"x ∈ union_class (union_class (union_class (union_class (union_class A B) C) D) E) H ↔ x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D ∨ x ∈ E ∨ x ∈ H" in_union6)
				(k #"x ∈ A → x ∈ union_class (union_class (union_class (union_class (union_class A B) C) D) E) H" (by taut m))
				(!! ax_gen x k)))
		(theorem F pub in_imm_Wrel ((G class) (a set)) #"a ∈ imm_Wrel G ↔ a ∈ ex_W G ∧ at_least_rel (ex_ord G a)"
			(proof (c #"x = a → (x ∈ ex_W G ∧ at_least_rel (ex_ord G x) ↔ a ∈ ex_W G ∧ at_least_rel (ex_ord G a))" (by congr)) (!! in_abs x c)))
		(theorem F pub in_imm_Racq ((G class) (a set)) #"a ∈ imm_Racq G ↔ a ∈ ex_R G ∧ at_least_acq (ex_ord G a)"
			(proof (c #"x = a → (x ∈ ex_R G ∧ at_least_acq (ex_ord G x) ↔ a ∈ ex_R G ∧ at_least_acq (ex_ord G a))" (by congr)) (!! in_abs x c)))
		(theorem F pub in_imm_Frel ((G class) (a set)) #"a ∈ imm_Frel G ↔ a ∈ ex_F G ∧ at_least_rel (ex_ord G a)"
			(proof (c #"x = a → (x ∈ ex_F G ∧ at_least_rel (ex_ord G x) ↔ a ∈ ex_F G ∧ at_least_rel (ex_ord G a))" (by congr)) (!! in_abs x c)))
		(theorem F pub in_imm_Facq ((G class) (a set)) #"a ∈ imm_Facq G ↔ a ∈ ex_F G ∧ at_least_acq (ex_ord G a)"
			(proof (c #"x = a → (x ∈ ex_F G ∧ at_least_acq (ex_ord G x) ↔ a ∈ ex_F G ∧ at_least_acq (ex_ord G a))" (by congr)) (!! in_abs x c)))
		(theorem F pub in_imm_Fsc ((G class) (a set)) #"a ∈ imm_Fsc G ↔ a ∈ ex_F G ∧ ex_ord G a = ord_sc"
			(proof (c #"x = a → (x ∈ ex_F G ∧ ex_ord G x = ord_sc ↔ a ∈ ex_F G ∧ ex_ord G a = ord_sc)" (by congr)) (!! in_abs x c)))
		(theorem F pub related_imm_internal ((G R class) (a b set)) #"related (imm_internal G R) a b ↔ related R a b ∧ related (ex_po G) a b"
			'related_inter)
		(theorem F pub related_imm_external ((G R class) (a b set)) #"related (imm_external G R) a b ↔ related R a b ∧ ¬ related (ex_po G) a b"
			'related_minus)
		(theorem F pub imm_internal_sub ((G R class)) #"imm_internal G R ⊆ R" 'inter_sub_left)
		(theorem F pub imm_external_sub ((G R class)) #"imm_external G R ⊆ R" 'minus_sub)
		(theorem F pub imm_hb_po ((G class) (a b set)) #"related (ex_po G) a b → related (imm_hb G) a b"
			(proof
				(cb #"related (union_class (ex_po G) (imm_sw G)) a b → related (imm_hb G) a b" related_closure_base)
				(u #"related (union_class (ex_po G) (imm_sw G)) a b ↔ related (ex_po G) a b ∨ related (imm_sw G) a b" related_union)
				(by taut cb u)))
		(theorem F imm_hb_sw ((G class) (a b set)) #"related (imm_sw G) a b → related (imm_hb G) a b"
			(proof
				(cb #"related (union_class (ex_po G) (imm_sw G)) a b → related (imm_hb G) a b" related_closure_base)
				(u #"related (union_class (ex_po G) (imm_sw G)) a b ↔ related (ex_po G) a b ∨ related (imm_sw G) a b" related_union)
				(by taut cb u)))
		(theorem F pub imm_sw_sub_hb ((G class)) #"imm_sw G ⊆ imm_hb G"
			(proof
				(h #"related (imm_sw G) x y → related (imm_hb G) x y" imm_hb_sw)
				(!! compose_sub x y h)))
		(theorem F pub imm_hb_trans ((G class) (a b c set)) #"related (imm_hb G) a b ∧ related (imm_hb G) b c → related (imm_hb G) a c"
			'related_closure_trans)
		(theorem F pub imm_eco_sub ((G class) (a b set)) #"related (imm_eco G) a b → related (ex_eco G) a b"
			(proof
				(u2 #"related (imm_eco G) a b ↔ related (union_class (ex_rf G) (compose (ex_mo G) (optional (ex_rf G)))) a b ∨ related (compose (ex_fr G) (optional (ex_rf G))) a b" related_union)
				(u1 #"related (union_class (ex_rf G) (compose (ex_mo G) (optional (ex_rf G)))) a b ↔ related (ex_rf G) a b ∨ related (compose (ex_mo G) (optional (ex_rf G))) a b" related_union)
				(c1 #"related (compose (ex_mo G) (optional (ex_rf G))) a b ↔ ∃ z (related (ex_mo G) a z ∧ related (optional (ex_rf G)) z b)" (!! related_compose z))
				(c2 #"related (compose (ex_fr G) (optional (ex_rf G))) a b ↔ ∃ z (related (ex_fr G) a z ∧ related (optional (ex_rf G)) z b)" (!! related_compose z))
				(o #"related (optional (ex_rf G)) z b ↔ z = b ∨ related (ex_rf G) z b" related_optional)
				(e #"z = b → (related (ex_eco G) a z ↔ related (ex_eco G) a b)" (by congr))
				(m #"related (ex_mo G) a z → related (ex_eco G) a z" ex_eco_mo)
				(f #"related (ex_fr G) a z → related (ex_eco G) a z" ex_eco_fr)
				(r #"related (ex_rf G) z b → related (ex_eco G) z b" ex_eco_rf)
				(t #"related (ex_eco G) a z ∧ related (ex_eco G) z b → related (ex_eco G) a b" ex_eco_trans)
				(k1 #"related (ex_mo G) a z ∧ related (optional (ex_rf G)) z b → related (ex_eco G) a b" (by taut o e m r t))
				(g1 #"∃ z (related (ex_mo G) a z ∧ related (optional (ex_rf G)) z b) → related (ex_eco G) a b" (!! eex z k1))
				(k2 #"related (ex_fr G) a z ∧ related (optional (ex_rf G)) z b → related (ex_eco G) a b" (by taut o e f r t))
				(g2 #"∃ z (related (ex_fr G) a z ∧ related (optional (ex_rf G)) z b) → related (ex_eco G) a b" (!! eex z k2))
				(r0 #"related (ex_rf G) a b → related (ex_eco G) a b" ex_eco_rf)
				(by taut u2 u1 c1 g1 c2 g2 r0)))
		(theorem F pub related_imm_bob ((G class) (a b set))
			#"related (imm_bob G) a b ↔ (related (ex_po G) a b ∧ b ∈ imm_Wrel G) ∨ (a ∈ imm_Racq G ∧ related (ex_po G) a b) ∨ (related (ex_po G) a b ∧ b ∈ ex_F G) ∨ (a ∈ ex_F G ∧ related (ex_po G) a b) ∨ (a ∈ imm_Wrel G ∧ (related (ex_po_loc G) a b ∧ b ∈ ex_W G))"
			(proof
				(u #"related (imm_bob G) a b ↔ related (compose (ex_po G) (identity_on (imm_Wrel G))) a b ∨ related (compose (identity_on (imm_Racq G)) (ex_po G)) a b ∨ related (compose (ex_po G) (identity_on (ex_F G))) a b ∨ related (compose (identity_on (ex_F G)) (ex_po G)) a b ∨ related (compose (identity_on (imm_Wrel G)) (compose (ex_po_loc G) (identity_on (ex_W G)))) a b" related_union5)
				(p1 #"related (compose (ex_po G) (identity_on (imm_Wrel G))) a b ↔ related (ex_po G) a b ∧ b ∈ imm_Wrel G" related_compose_identity)
				(p2 #"related (compose (identity_on (imm_Racq G)) (ex_po G)) a b ↔ a ∈ imm_Racq G ∧ related (ex_po G) a b" related_identity_compose)
				(p3 #"related (compose (ex_po G) (identity_on (ex_F G))) a b ↔ related (ex_po G) a b ∧ b ∈ ex_F G" related_compose_identity)
				(p4 #"related (compose (identity_on (ex_F G)) (ex_po G)) a b ↔ a ∈ ex_F G ∧ related (ex_po G) a b" related_identity_compose)
				(p5 #"related (compose (identity_on (imm_Wrel G)) (compose (ex_po_loc G) (identity_on (ex_W G)))) a b ↔ a ∈ imm_Wrel G ∧ related (compose (ex_po_loc G) (identity_on (ex_W G))) a b" related_identity_compose)
				(p6 #"related (compose (ex_po_loc G) (identity_on (ex_W G))) a b ↔ related (ex_po_loc G) a b ∧ b ∈ ex_W G" related_compose_identity)
				(q5 #"related (compose (identity_on (imm_Wrel G)) (compose (ex_po_loc G) (identity_on (ex_W G)))) a b ↔ a ∈ imm_Wrel G ∧ (related (ex_po_loc G) a b ∧ b ∈ ex_W G)" (by taut p5 p6))
				(by taut u p1 p2 p3 p4 q5)))
		(theorem F pub related_imm_ppo ((G class) (a b set))
			#"related (imm_ppo G) a b ↔ a ∈ ex_R G ∧ (related (closure (union_class (imm_deps G) (imm_rfi G))) a b ∧ b ∈ ex_W G)"
			(proof
				(p1 #"related (imm_ppo G) a b ↔ a ∈ ex_R G ∧ related (compose (closure (union_class (imm_deps G) (imm_rfi G))) (identity_on (ex_W G))) a b" related_identity_compose)
				(p2 #"related (compose (closure (union_class (imm_deps G) (imm_rfi G))) (identity_on (ex_W G))) a b ↔ related (closure (union_class (imm_deps G) (imm_rfi G))) a b ∧ b ∈ ex_W G" related_compose_identity)
				(by taut p1 p2)))
		(theorem F pub imm_rfe_sub_ar ((G class)) #"imm_rfe G ⊆ imm_ar G" 'sub_union6_1)
		(theorem F pub imm_bob_sub_ar ((G class)) #"imm_bob G ⊆ imm_ar G" 'sub_union6_2)
		(theorem F pub imm_ppo_sub_ar ((G class)) #"imm_ppo G ⊆ imm_ar G" 'sub_union6_3)
		(theorem F pub imm_detour_sub_ar ((G class)) #"imm_detour G ⊆ imm_ar G" 'sub_union6_4)
		(theorem F pub imm_psc_sub_ar ((G class)) #"imm_psc G ⊆ imm_ar G" 'sub_union6_5)
		(theorem F pub imm_strong_ar ((G class) (a b set)) #"a ∈ imm_Wstrong G ∧ (related (ex_po G) a b ∧ b ∈ ex_W G) → related (imm_ar G) a b"
			(proof
				(s #"compose (identity_on (imm_Wstrong G)) (compose (ex_po G) (identity_on (ex_W G))) ⊆ imm_ar G" sub_union_right)
				(r #"compose (identity_on (imm_Wstrong G)) (compose (ex_po G) (identity_on (ex_W G))) ⊆ imm_ar G → related (compose (identity_on (imm_Wstrong G)) (compose (ex_po G) (identity_on (ex_W G)))) a b → related (imm_ar G) a b" related_sub)
				(p1 #"related (compose (identity_on (imm_Wstrong G)) (compose (ex_po G) (identity_on (ex_W G)))) a b ↔ a ∈ imm_Wstrong G ∧ related (compose (ex_po G) (identity_on (ex_W G))) a b" related_identity_compose)
				(p2 #"related (compose (ex_po G) (identity_on (ex_W G))) a b ↔ related (ex_po G) a b ∧ b ∈ ex_W G" related_compose_identity)
				(by taut s r p1 p2)))
		(theorem F pub imm_wf_ex ((G class)) #"imm_wf G → ex_wf G"
			(proof (u #"imm_wf G ↔ ex_wf G ∧ imm_wf_deps G ∧ imm_wf_strong G ∧ imm_wf_modes G" Lbiid) (by taut u)))
		# The parts of `imm_wf_deps`
		(theorem F imm_wf_deps_parts ((G class))
			#"imm_wf G → imm_data G ⊆ compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_W G))) ∧ imm_addr G ⊆ compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_access G))) ∧ (imm_ctrl G ⊆ compose (identity_on (ex_R G)) (ex_po G) ∧ compose (imm_ctrl G) (ex_po G) ⊆ imm_ctrl G) ∧ imm_casdep G ⊆ compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_Rex G)))"
			(proof
				(u #"imm_wf G ↔ ex_wf G ∧ imm_wf_deps G ∧ imm_wf_strong G ∧ imm_wf_modes G" Lbiid)
				(d #"imm_wf_deps G ↔ imm_data G ⊆ compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_W G))) ∧ imm_addr G ⊆ compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_access G))) ∧ (imm_ctrl G ⊆ compose (identity_on (ex_R G)) (ex_po G) ∧ compose (imm_ctrl G) (ex_po G) ⊆ imm_ctrl G) ∧ imm_casdep G ⊆ compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_Rex G)))" Lbiid)
				(by taut u d)))
		(theorem F pub imm_data_at ((G class) (a b set)) #"imm_wf G → related (imm_data G) a b → a ∈ ex_R G ∧ (related (ex_po G) a b ∧ b ∈ ex_W G)"
			(proof
				(w #"imm_wf G → imm_data G ⊆ compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_W G))) ∧ imm_addr G ⊆ compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_access G))) ∧ (imm_ctrl G ⊆ compose (identity_on (ex_R G)) (ex_po G) ∧ compose (imm_ctrl G) (ex_po G) ⊆ imm_ctrl G) ∧ imm_casdep G ⊆ compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_Rex G)))" imm_wf_deps_parts)
				(s #"imm_data G ⊆ compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_W G))) → related (imm_data G) a b → related (compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_W G)))) a b" related_sub)
				(p1 #"related (compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_W G)))) a b ↔ a ∈ ex_R G ∧ related (compose (ex_po G) (identity_on (ex_W G))) a b" related_identity_compose)
				(p2 #"related (compose (ex_po G) (identity_on (ex_W G))) a b ↔ related (ex_po G) a b ∧ b ∈ ex_W G" related_compose_identity)
				(by taut w s p1 p2)))
		(theorem F pub imm_addr_at ((G class) (a b set)) #"imm_wf G → related (imm_addr G) a b → a ∈ ex_R G ∧ (related (ex_po G) a b ∧ b ∈ ex_access G)"
			(proof
				(w #"imm_wf G → imm_data G ⊆ compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_W G))) ∧ imm_addr G ⊆ compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_access G))) ∧ (imm_ctrl G ⊆ compose (identity_on (ex_R G)) (ex_po G) ∧ compose (imm_ctrl G) (ex_po G) ⊆ imm_ctrl G) ∧ imm_casdep G ⊆ compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_Rex G)))" imm_wf_deps_parts)
				(s #"imm_addr G ⊆ compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_access G))) → related (imm_addr G) a b → related (compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_access G)))) a b" related_sub)
				(p1 #"related (compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_access G)))) a b ↔ a ∈ ex_R G ∧ related (compose (ex_po G) (identity_on (ex_access G))) a b" related_identity_compose)
				(p2 #"related (compose (ex_po G) (identity_on (ex_access G))) a b ↔ related (ex_po G) a b ∧ b ∈ ex_access G" related_compose_identity)
				(by taut w s p1 p2)))
		(theorem F pub imm_ctrl_at ((G class) (a b set)) #"imm_wf G → related (imm_ctrl G) a b → a ∈ ex_R G ∧ related (ex_po G) a b"
			(proof
				(w #"imm_wf G → imm_data G ⊆ compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_W G))) ∧ imm_addr G ⊆ compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_access G))) ∧ (imm_ctrl G ⊆ compose (identity_on (ex_R G)) (ex_po G) ∧ compose (imm_ctrl G) (ex_po G) ⊆ imm_ctrl G) ∧ imm_casdep G ⊆ compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_Rex G)))" imm_wf_deps_parts)
				(s #"imm_ctrl G ⊆ compose (identity_on (ex_R G)) (ex_po G) → related (imm_ctrl G) a b → related (compose (identity_on (ex_R G)) (ex_po G)) a b" related_sub)
				(p1 #"related (compose (identity_on (ex_R G)) (ex_po G)) a b ↔ a ∈ ex_R G ∧ related (ex_po G) a b" related_identity_compose)
				(by taut w s p1)))
		(theorem F pub imm_ctrl_po ((G class) (a b c set)) #"imm_wf G → related (imm_ctrl G) a b ∧ related (ex_po G) b c → related (imm_ctrl G) a c"
			(proof
				(w #"imm_wf G → imm_data G ⊆ compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_W G))) ∧ imm_addr G ⊆ compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_access G))) ∧ (imm_ctrl G ⊆ compose (identity_on (ex_R G)) (ex_po G) ∧ compose (imm_ctrl G) (ex_po G) ⊆ imm_ctrl G) ∧ imm_casdep G ⊆ compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_Rex G)))" imm_wf_deps_parts)
				(s #"compose (imm_ctrl G) (ex_po G) ⊆ imm_ctrl G → related (compose (imm_ctrl G) (ex_po G)) a c → related (imm_ctrl G) a c" related_sub)
				(cc #"related (compose (imm_ctrl G) (ex_po G)) a c ↔ ∃ z (related (imm_ctrl G) a z ∧ related (ex_po G) z c)" (!! related_compose z))
				(h #"related (imm_ctrl G) a b ∧ related (ex_po G) b c → related (imm_ctrl G) a b ∧ related (ex_po G) b c" Lid)
				(e #"related (imm_ctrl G) a b ∧ related (ex_po G) b c → ∃ z (related (imm_ctrl G) a z ∧ related (ex_po G) z c)" (by exi h b))
				(by taut w s cc e)))
		(theorem F pub imm_casdep_at ((G class) (a b set)) #"imm_wf G → related (imm_casdep G) a b → a ∈ ex_R G ∧ (related (ex_po G) a b ∧ b ∈ ex_Rex G)"
			(proof
				(w #"imm_wf G → imm_data G ⊆ compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_W G))) ∧ imm_addr G ⊆ compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_access G))) ∧ (imm_ctrl G ⊆ compose (identity_on (ex_R G)) (ex_po G) ∧ compose (imm_ctrl G) (ex_po G) ⊆ imm_ctrl G) ∧ imm_casdep G ⊆ compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_Rex G)))" imm_wf_deps_parts)
				(s #"imm_casdep G ⊆ compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_Rex G))) → related (imm_casdep G) a b → related (compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_Rex G)))) a b" related_sub)
				(p1 #"related (compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_Rex G)))) a b ↔ a ∈ ex_R G ∧ related (compose (ex_po G) (identity_on (ex_Rex G))) a b" related_identity_compose)
				(p2 #"related (compose (ex_po G) (identity_on (ex_Rex G))) a b ↔ related (ex_po G) a b ∧ b ∈ ex_Rex G" related_compose_identity)
				(by taut w s p1 p2)))
		(theorem F pub imm_Wstrong_rmw ((G class) (b set) (bound a set)) #"imm_wf G → b ∈ imm_Wstrong G → ∃ a related (ex_rmw G) a b"
			(proof
				(u #"imm_wf G ↔ ex_wf G ∧ imm_wf_deps G ∧ imm_wf_strong G ∧ imm_wf_modes G" Lbiid)
				(h #"imm_wf_strong G → ∀ x (x ∈ imm_Wstrong G → ∃ a related (ex_rmw G) a x)" Lid)
				(i #"imm_wf_strong G → (b ∈ imm_Wstrong G → ∃ a related (ex_rmw G) a b)" (by inst h b))
				(by taut u i)))
		(theorem F pub imm_init_ord ((G class) (a set)) #"imm_wf G → a ∈ ex_init G → ex_ord G a = ord_na ∨ ex_ord G a = ord_rlx"
			(proof
				(u #"imm_wf G ↔ ex_wf G ∧ imm_wf_deps G ∧ imm_wf_strong G ∧ imm_wf_modes G" Lbiid)
				(m #"imm_wf_modes G ↔ ∀ x (x ∈ ex_init G → ex_ord G x = ord_na ∨ ex_ord G x = ord_rlx) ∧ ∀ x (x ∈ ex_F G → at_least_acq (ex_ord G x) ∨ at_least_rel (ex_ord G x))" Lbiid)
				(h #"∀ x (x ∈ ex_init G → ex_ord G x = ord_na ∨ ex_ord G x = ord_rlx) → ∀ x (x ∈ ex_init G → ex_ord G x = ord_na ∨ ex_ord G x = ord_rlx)" Lid)
				(i #"∀ x (x ∈ ex_init G → ex_ord G x = ord_na ∨ ex_ord G x = ord_rlx) → (a ∈ ex_init G → ex_ord G a = ord_na ∨ ex_ord G a = ord_rlx)" (by inst h a))
				(by taut u m i)))
		(theorem F pub imm_fence_ord ((G class) (a set)) #"imm_wf G → a ∈ ex_F G → at_least_acq (ex_ord G a) ∨ at_least_rel (ex_ord G a)"
			(proof
				(u #"imm_wf G ↔ ex_wf G ∧ imm_wf_deps G ∧ imm_wf_strong G ∧ imm_wf_modes G" Lbiid)
				(m #"imm_wf_modes G ↔ ∀ x (x ∈ ex_init G → ex_ord G x = ord_na ∨ ex_ord G x = ord_rlx) ∧ ∀ x (x ∈ ex_F G → at_least_acq (ex_ord G x) ∨ at_least_rel (ex_ord G x))" Lbiid)
				(h #"∀ x (x ∈ ex_F G → at_least_acq (ex_ord G x) ∨ at_least_rel (ex_ord G x)) → ∀ x (x ∈ ex_F G → at_least_acq (ex_ord G x) ∨ at_least_rel (ex_ord G x))" Lid)
				(i #"∀ x (x ∈ ex_F G → at_least_acq (ex_ord G x) ∨ at_least_rel (ex_ord G x)) → (a ∈ ex_F G → at_least_acq (ex_ord G a) ∨ at_least_rel (ex_ord G a))" (by inst h a))
				(by taut u m i)))
		(theorem F pub imm_consistent_wf ((G class)) #"imm_consistent G → imm_wf G"
			(proof
				(u #"imm_consistent G ↔ (imm_wf G ∧ ex_complete G) ∧ (imm_coherent G ∧ imm_atomic G ∧ acyclic (imm_ar G))" Lbiid)
				(by taut u)))
		(theorem F pub imm_consistent_complete ((G class)) #"imm_consistent G → ex_complete G"
			(proof
				(u #"imm_consistent G ↔ (imm_wf G ∧ ex_complete G) ∧ (imm_coherent G ∧ imm_atomic G ∧ acyclic (imm_ar G))" Lbiid)
				(by taut u)))
		(theorem F pub imm_coherent_at ((G class) (a b set)) #"imm_consistent G → related (imm_hb G) a b → ¬ b = a ∧ ¬ related (imm_eco G) b a"
			(proof
				(u #"imm_consistent G ↔ (imm_wf G ∧ ex_complete G) ∧ (imm_coherent G ∧ imm_atomic G ∧ acyclic (imm_ar G))" Lbiid)
				(ir #"imm_coherent G → ¬ related (compose (imm_hb G) (optional (imm_eco G))) a a" irreflexive_at)
				(c #"related (compose (imm_hb G) (optional (imm_eco G))) a a ↔ ∃ z (related (imm_hb G) a z ∧ related (optional (imm_eco G)) z a)" (!! related_compose z))
				(o #"related (optional (imm_eco G)) b a ↔ b = a ∨ related (imm_eco G) b a" related_optional)
				(h #"related (imm_hb G) a b ∧ related (optional (imm_eco G)) b a → related (imm_hb G) a b ∧ related (optional (imm_eco G)) b a" Lid)
				(e #"related (imm_hb G) a b ∧ related (optional (imm_eco G)) b a → ∃ z (related (imm_hb G) a z ∧ related (optional (imm_eco G)) z a)" (by exi h b))
				(by taut u ir c o e)))
		(theorem F pub imm_atomic_at ((G class) (a b c set))
			#"imm_consistent G → related (ex_rmw G) a b → ¬ (related (imm_fre G) a c ∧ related (imm_moe G) c b)"
			(proof
				(u #"imm_consistent G ↔ (imm_wf G ∧ ex_complete G) ∧ (imm_coherent G ∧ imm_atomic G ∧ acyclic (imm_ar G))" Lbiid)
				(ua #"imm_atomic G ↔ inter_class (ex_rmw G) (compose (imm_fre G) (imm_moe G)) = empty_class" Lbiid)
				(q #"inter_class (ex_rmw G) (compose (imm_fre G) (imm_moe G)) = empty_class → (pair a b ∈ inter_class (ex_rmw G) (compose (imm_fre G) (imm_moe G)) ↔ pair a b ∈ empty_class)" (by congr))
				(n #"¬ pair a b ∈ empty_class" not_in_empty)
				(rr #"related (inter_class (ex_rmw G) (compose (imm_fre G) (imm_moe G))) a b ↔ pair a b ∈ inter_class (ex_rmw G) (compose (imm_fre G) (imm_moe G))" Lbiid)
				(ri #"related (inter_class (ex_rmw G) (compose (imm_fre G) (imm_moe G))) a b ↔ related (ex_rmw G) a b ∧ related (compose (imm_fre G) (imm_moe G)) a b" related_inter)
				(cc #"related (compose (imm_fre G) (imm_moe G)) a b ↔ ∃ z (related (imm_fre G) a z ∧ related (imm_moe G) z b)" (!! related_compose z))
				(h #"related (imm_fre G) a c ∧ related (imm_moe G) c b → related (imm_fre G) a c ∧ related (imm_moe G) c b" Lid)
				(e #"related (imm_fre G) a c ∧ related (imm_moe G) c b → ∃ z (related (imm_fre G) a z ∧ related (imm_moe G) z b)" (by exi h c))
				(by taut u ua q n rr ri cc e)))
		(theorem F pub imm_ar_acyclic ((G class) (a set)) #"imm_consistent G → ¬ related (closure (imm_ar G)) a a"
			(proof
				(u #"imm_consistent G ↔ (imm_wf G ∧ ex_complete G) ∧ (imm_coherent G ∧ imm_atomic G ∧ acyclic (imm_ar G))" Lbiid)
				(ac #"acyclic (imm_ar G) → ¬ related (closure (imm_ar G)) a a" acyclic_at)
				(by taut u ac)))
		# The graph with no events: its relations relate nothing
		(theorem F field_none_sub ((N X class)) #"field empty_class N ⊆ X"
			(proof
				(fe #"field empty_class N = empty_class" field_empty)
				(se #"field empty_class N = empty_class → field empty_class N ⊆ empty_class" sub_of_eq)
				(es #"empty_class ⊆ X" empty_sub)
				(t #"field empty_class N ⊆ empty_class ∧ empty_class ⊆ X → field empty_class N ⊆ X" sub_trans)
				(by taut fe se es t)))
		(theorem F imm_release_none ((a b set)) #"¬ related (imm_release empty_class) a b"
			(proof
				(u #"related (union_class (identity_on (imm_Wrel empty_class)) (compose (identity_on (imm_Frel empty_class)) (ex_po empty_class))) a z ↔ related (identity_on (imm_Wrel empty_class)) a z ∨ related (compose (identity_on (imm_Frel empty_class)) (ex_po empty_class)) a z" related_union)
				(i #"related (identity_on (imm_Wrel empty_class)) a z ↔ a ∈ imm_Wrel empty_class ∧ a = z" related_identity_on)
				(w #"a ∈ imm_Wrel empty_class ↔ a ∈ ex_W empty_class ∧ at_least_rel (ex_ord empty_class a)" in_imm_Wrel)
				(nw #"¬ a ∈ ex_W empty_class" write_none)
				(p #"related (compose (identity_on (imm_Frel empty_class)) (ex_po empty_class)) a z ↔ a ∈ imm_Frel empty_class ∧ related (ex_po empty_class) a z" related_identity_compose)
				(np #"¬ related (ex_po empty_class) a z" related_none)
				(h #"¬ related (union_class (identity_on (imm_Wrel empty_class)) (compose (identity_on (imm_Frel empty_class)) (ex_po empty_class))) a z" (by taut u i w nw p np))
				(!! compose_none_left z h)))
		(theorem F imm_sw_none ((a b set)) #"¬ related (imm_sw empty_class) a b"
			(proof
				(h #"¬ related (imm_release empty_class) a z" imm_release_none)
				(!! compose_none_left z h)))
		(theorem F imm_hb_none ((a b set)) #"¬ related (imm_hb empty_class) a b"
			(proof
				(u #"related (union_class (ex_po empty_class) (imm_sw empty_class)) z b ↔ related (ex_po empty_class) z b ∨ related (imm_sw empty_class) z b" related_union)
				(np #"¬ related (ex_po empty_class) z b" related_none)
				(ns #"¬ related (imm_sw empty_class) z b" imm_sw_none)
				(h #"¬ related (union_class (ex_po empty_class) (imm_sw empty_class)) z b" (by taut u np ns))
				(!! closure_none z h)))
		(theorem F imm_bob_none ((a b set)) #"¬ related (imm_bob empty_class) a b"
			(proof
				(u #"related (imm_bob empty_class) a b ↔ (related (ex_po empty_class) a b ∧ b ∈ imm_Wrel empty_class) ∨ (a ∈ imm_Racq empty_class ∧ related (ex_po empty_class) a b) ∨ (related (ex_po empty_class) a b ∧ b ∈ ex_F empty_class) ∨ (a ∈ ex_F empty_class ∧ related (ex_po empty_class) a b) ∨ (a ∈ imm_Wrel empty_class ∧ (related (ex_po_loc empty_class) a b ∧ b ∈ ex_W empty_class))" related_imm_bob)
				(np #"¬ related (ex_po empty_class) a b" related_none)
				(nw #"¬ b ∈ ex_W empty_class" write_none)
				(by taut u np nw)))
		(theorem F imm_ar_none ((a b set)) #"¬ related (imm_ar empty_class) a b"
			(proof
				(u #"related (imm_ar empty_class) a b ↔ related (imm_rfe empty_class) a b ∨ related (imm_bob empty_class) a b ∨ related (imm_ppo empty_class) a b ∨ related (imm_detour empty_class) a b ∨ related (imm_psc empty_class) a b ∨ related (compose (identity_on (imm_Wstrong empty_class)) (compose (ex_po empty_class) (identity_on (ex_W empty_class)))) a b" related_union6)
				(np #"¬ related (ex_po empty_class) a b" related_none)
				(nr #"¬ related (ex_rf empty_class) a b" related_none)
				(p1 #"related (imm_rfe empty_class) a b ↔ related (ex_rf empty_class) a b ∧ ¬ related (ex_po empty_class) a b" related_imm_external)
				(p2 #"¬ related (imm_bob empty_class) a b" imm_bob_none)
				(p3 #"related (imm_ppo empty_class) a b ↔ a ∈ ex_R empty_class ∧ (related (closure (union_class (imm_deps empty_class) (imm_rfi empty_class))) a b ∧ b ∈ ex_W empty_class)" related_imm_ppo)
				(nd #"¬ a ∈ ex_R empty_class" read_none)
				(p4 #"related (imm_detour empty_class) a b ↔ related (compose (imm_moe empty_class) (imm_rfe empty_class)) a b ∧ related (ex_po empty_class) a b" related_inter)
				(p5 #"related (imm_psc empty_class) a b ↔ a ∈ imm_Fsc empty_class ∧ related (compose (imm_hb empty_class) (compose (imm_eco empty_class) (compose (imm_hb empty_class) (identity_on (imm_Fsc empty_class))))) a b" related_identity_compose)
				(f1 #"a ∈ imm_Fsc empty_class ↔ a ∈ ex_F empty_class ∧ ex_ord empty_class a = ord_sc" in_imm_Fsc)
				(f2 #"a ∈ ex_F empty_class ↔ a ∈ ex_E empty_class ∧ ex_kind empty_class a = kind_fence" in_ex_F)
				(ne #"¬ a ∈ ex_E empty_class" event_none)
				(p6 #"related (compose (identity_on (imm_Wstrong empty_class)) (compose (ex_po empty_class) (identity_on (ex_W empty_class)))) a b ↔ a ∈ imm_Wstrong empty_class ∧ related (compose (ex_po empty_class) (identity_on (ex_W empty_class))) a b" related_identity_compose)
				(p7 #"related (compose (ex_po empty_class) (identity_on (ex_W empty_class))) a b ↔ related (ex_po empty_class) a b ∧ b ∈ ex_W empty_class" related_compose_identity)
				(q1 #"¬ related (imm_rfe empty_class) a b" (by taut p1 nr))
				(q3 #"¬ related (imm_ppo empty_class) a b" (by taut p3 nd))
				(q4 #"¬ related (imm_detour empty_class) a b" (by taut p4 np))
				(q5 #"¬ related (imm_psc empty_class) a b" (by taut p5 f1 f2 ne))
				(q6 #"¬ related (compose (identity_on (imm_Wstrong empty_class)) (compose (ex_po empty_class) (identity_on (ex_W empty_class)))) a b" (by taut p6 p7 np))
				(by taut u q1 p2 q3 q4 q5 q6)))
		(theorem F imm_wf_deps_empty () #"imm_wf_deps empty_class"
			(proof
				(d #"imm_wf_deps empty_class ↔ imm_data empty_class ⊆ compose (identity_on (ex_R empty_class)) (compose (ex_po empty_class) (identity_on (ex_W empty_class))) ∧ imm_addr empty_class ⊆ compose (identity_on (ex_R empty_class)) (compose (ex_po empty_class) (identity_on (ex_access empty_class))) ∧ (imm_ctrl empty_class ⊆ compose (identity_on (ex_R empty_class)) (ex_po empty_class) ∧ compose (imm_ctrl empty_class) (ex_po empty_class) ⊆ imm_ctrl empty_class) ∧ imm_casdep empty_class ⊆ compose (identity_on (ex_R empty_class)) (compose (ex_po empty_class) (identity_on (ex_Rex empty_class)))" Lbiid)
				(d1 #"imm_data empty_class ⊆ compose (identity_on (ex_R empty_class)) (compose (ex_po empty_class) (identity_on (ex_W empty_class)))" field_none_sub)
				(d2 #"imm_addr empty_class ⊆ compose (identity_on (ex_R empty_class)) (compose (ex_po empty_class) (identity_on (ex_access empty_class)))" field_none_sub)
				(d3 #"imm_ctrl empty_class ⊆ compose (identity_on (ex_R empty_class)) (ex_po empty_class)" field_none_sub)
				(h #"¬ related (ex_po empty_class) z y" related_none)
				(n #"¬ related (compose (imm_ctrl empty_class) (ex_po empty_class)) x y" (!! compose_none_right z h))
				(k #"related (compose (imm_ctrl empty_class) (ex_po empty_class)) x y → related (imm_ctrl empty_class) x y" (by taut n))
				(d4 #"compose (imm_ctrl empty_class) (ex_po empty_class) ⊆ imm_ctrl empty_class" (!! compose_sub x y k))
				(d5 #"imm_casdep empty_class ⊆ compose (identity_on (ex_R empty_class)) (compose (ex_po empty_class) (identity_on (ex_Rex empty_class)))" field_none_sub)
				(by taut d d1 d2 d3 d4 d5)))
		(theorem F imm_wf_strong_empty () #"imm_wf_strong empty_class"
			(proof
				(m #"x ∈ imm_Wstrong empty_class ↔ pair (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms mz))))))))))))))) x ∈ empty_class" in_field)
				(n #"¬ pair (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms mz))))))))))))))) x ∈ empty_class" not_in_empty)
				(k #"x ∈ imm_Wstrong empty_class → ∃ y related (ex_rmw empty_class) y x" (by taut m n))
				(!! ax_gen x k)))
		(theorem F imm_wf_modes_empty () #"imm_wf_modes empty_class"
			(proof
				(ni #"¬ x ∈ ex_init empty_class" thread_none)
				(k1 #"x ∈ ex_init empty_class → ex_ord empty_class x = ord_na ∨ ex_ord empty_class x = ord_rlx" (by taut ni))
				(a1 #"∀ x (x ∈ ex_init empty_class → ex_ord empty_class x = ord_na ∨ ex_ord empty_class x = ord_rlx)" (!! ax_gen x k1))
				(f #"x ∈ ex_F empty_class ↔ x ∈ ex_E empty_class ∧ ex_kind empty_class x = kind_fence" in_ex_F)
				(ne #"¬ x ∈ ex_E empty_class" event_none)
				(k2 #"x ∈ ex_F empty_class → at_least_acq (ex_ord empty_class x) ∨ at_least_rel (ex_ord empty_class x)" (by taut f ne))
				(a2 #"∀ x (x ∈ ex_F empty_class → at_least_acq (ex_ord empty_class x) ∨ at_least_rel (ex_ord empty_class x))" (!! ax_gen x k2))
				(m #"imm_wf_modes empty_class ↔ ∀ x (x ∈ ex_init empty_class → ex_ord empty_class x = ord_na ∨ ex_ord empty_class x = ord_rlx) ∧ ∀ x (x ∈ ex_F empty_class → at_least_acq (ex_ord empty_class x) ∨ at_least_rel (ex_ord empty_class x))" Lbiid)
				(by taut m a1 a2)))
		(theorem F imm_coherent_empty () #"imm_coherent empty_class"
			(proof
				(h #"¬ related (imm_hb empty_class) x z" imm_hb_none)
				(n #"¬ related (compose (imm_hb empty_class) (optional (imm_eco empty_class))) x x" (!! compose_none_left z h))
				(!! ax_gen x n)))
		(theorem F imm_atomic_empty () #"imm_atomic empty_class"
			(proof
				(ua #"imm_atomic empty_class ↔ inter_class (ex_rmw empty_class) (compose (imm_fre empty_class) (imm_moe empty_class)) = empty_class" Lbiid)
				(s #"inter_class (ex_rmw empty_class) (compose (imm_fre empty_class) (imm_moe empty_class)) ⊆ ex_rmw empty_class" inter_sub_left)
				(fs #"ex_rmw empty_class ⊆ empty_class" field_none_sub)
				(t #"inter_class (ex_rmw empty_class) (compose (imm_fre empty_class) (imm_moe empty_class)) ⊆ ex_rmw empty_class ∧ ex_rmw empty_class ⊆ empty_class → inter_class (ex_rmw empty_class) (compose (imm_fre empty_class) (imm_moe empty_class)) ⊆ empty_class" sub_trans)
				(z #"inter_class (ex_rmw empty_class) (compose (imm_fre empty_class) (imm_moe empty_class)) ⊆ empty_class → inter_class (ex_rmw empty_class) (compose (imm_fre empty_class) (imm_moe empty_class)) = empty_class" sub_empty)
				(by taut ua s fs t z)))
		(theorem F imm_acyclic_empty () #"acyclic (imm_ar empty_class)"
			(proof
				(h #"¬ related (imm_ar empty_class) z x" imm_ar_none)
				(n #"¬ related (closure (imm_ar empty_class)) x x" (!! closure_none z h))
				(!! ax_gen x n)))
		(theorem F pub imm_consistent_empty () #"imm_consistent empty_class"
			(proof
				(u #"imm_consistent empty_class ↔ (imm_wf empty_class ∧ ex_complete empty_class) ∧ (imm_coherent empty_class ∧ imm_atomic empty_class ∧ acyclic (imm_ar empty_class))" Lbiid)
				(w #"imm_wf empty_class ↔ ex_wf empty_class ∧ imm_wf_deps empty_class ∧ imm_wf_strong empty_class ∧ imm_wf_modes empty_class" Lbiid)
				(w1 #"ex_wf empty_class" ex_wf_empty)
				(w2 #"imm_wf_deps empty_class" imm_wf_deps_empty)
				(w3 #"imm_wf_strong empty_class" imm_wf_strong_empty)
				(w4 #"imm_wf_modes empty_class" imm_wf_modes_empty)
				(c1 #"ex_complete empty_class" ex_complete_empty)
				(c2 #"imm_coherent empty_class" imm_coherent_empty)
				(c3 #"imm_atomic empty_class" imm_atomic_empty)
				(c4 #"acyclic (imm_ar empty_class)" imm_acyclic_empty)
				(by taut u w w1 w2 w3 w4 c1 c2 c3 c4)))))
