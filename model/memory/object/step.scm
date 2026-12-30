(define-library (model memory object step)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model memory object c20) F) model/memory/object/c20:)
		(prefix (only (model memory exec trace) F) model/memory/exec/trace:))
	(export F)
	(begin
		(define F (unit "model/memory/object/step"))
		(import-unit F model/memory/object/c20:F)
		(import-unit F model/memory/exec/trace:F)
		(def F class_if ((p wff) (A class) (dummy z set)) class #"{z | p ∧ z ∈ A}")
		(def F writes_of ((G L class) (dummy x set)) class #"{x | x ∈ ex_W G ∧ ex_loc G x = L}")
		(def F delta_po ((G E T class)) class #"cross_class (union_class (ex_init G) (ex_thread G T)) (single_class E)")
		(def F delta_rf_read ((G K W E class)) class #"class_if (K = kind_read ∧ W ∈ ex_W G) (single_class (pair W E))")
		(def F delta_rf_write ((G K R E class)) class #"class_if (K = kind_write ∧ R ⊆ ex_R G) (cross_class (single_class E) R)")
		(def F delta_mo ((G K L W1 W2 E class)) class
			#"class_if (K = kind_write ∧ (W1 ⊆ writes_of G L ∧ W2 ⊆ writes_of G L)) (union_class (cross_class W1 (single_class E)) (cross_class (single_class E) W2))")
		(def F delta_rmw ((G K X R E class)) class #"class_if ((K = kind_write ∧ R ∈ ex_R G) ∧ X = excl_yes) (single_class (pair R E))")
		(def F add_labels ((G H class) (e t k l o v x set)) wff
			#"(¬ e ∈ ex_E G ∧ ex_E H = adjoin_class (ex_E G) e) ∧ (ex_tids H = adjoin_class (ex_tids G) (pair e t) ∧ ex_kinds H = adjoin_class (ex_kinds G) (pair e k) ∧ ex_locs H = adjoin_class (ex_locs G) (pair e l) ∧ ex_ords H = adjoin_class (ex_ords G) (pair e o) ∧ ex_vals H = adjoin_class (ex_vals G) (pair e v) ∧ ex_excls H = adjoin_class (ex_excls G) (pair e x))")
		(def F add_edges ((G H class) (e t k l x set) (dummy w rs w1 w2 r set)) wff
			#"ex_po H = union_class (ex_po G) (delta_po G e t) ∧ ∃ w ∃ rs ∃ w1 ∃ w2 ∃ r (ex_rf H = union_class (union_class (ex_rf G) (delta_rf_read G k w e)) (delta_rf_write G k rs e) ∧ ex_mo H = union_class (ex_mo G) (delta_mo G k l w1 w2 e) ∧ ex_rmw H = union_class (ex_rmw G) (delta_rmw G k x r e))")
		(def F add_event ((G H class) (e t set) (L class) (dummy k l o v x set)) wff
			#"∃ k ∃ l ∃ o ∃ v ∃ x (L = pair k (pair l (pair o (pair v x))) ∧ add_labels G H e t k l o v x ∧ add_edges G H e t k l x)")
		(def F execute ((G H class) (e t set) (L class)) wff #"add_event G H e t L ∧ (ex_complete H ∧ object_consistent H)")
		(def F from_class ((F D class) (dummy x y set)) class #"relation x y (related F x y ∧ x ∈ D)")
		(def F sub_graph ((S G D class)) wff
			#"ex_E S = inter_class (ex_E G) D ∧ (ex_tids S = from_class (ex_tids G) D ∧ ex_kinds S = from_class (ex_kinds G) D ∧ ex_locs S = from_class (ex_locs G) D ∧ ex_ords S = from_class (ex_ords G) D ∧ ex_vals S = from_class (ex_vals G) D ∧ ex_excls S = from_class (ex_excls G) D) ∧ (ex_po S = restrict (ex_po G) D ∧ ex_rf S = restrict (ex_rf G) D ∧ ex_mo S = restrict (ex_mo G) D ∧ ex_rmw S = restrict (ex_rmw G) D)")
		(def F same_on ((G H D class)) wff
			#"inter_class (ex_E G) D = inter_class (ex_E H) D ∧ (from_class (ex_tids G) D = from_class (ex_tids H) D ∧ from_class (ex_kinds G) D = from_class (ex_kinds H) D ∧ from_class (ex_locs G) D = from_class (ex_locs H) D ∧ from_class (ex_ords G) D = from_class (ex_ords H) D ∧ from_class (ex_vals G) D = from_class (ex_vals H) D ∧ from_class (ex_excls G) D = from_class (ex_excls H) D) ∧ (restrict (ex_po G) D = restrict (ex_po H) D ∧ restrict (ex_rf G) D = restrict (ex_rf H) D ∧ restrict (ex_mo G) D = restrict (ex_mo H) D ∧ restrict (ex_rmw G) D = restrict (ex_rmw H) D)")
		(def F config_wf ((G H C class) (dummy x y set)) wff
			#"(ex_wf G ∧ same_on H G (inter_class (ex_E G) C)) ∧ (∀ x (x ∈ ex_R H ∧ x ∈ C → ∃ y (y ∈ C ∧ related (ex_rf H) y x)) ∧ ∀ x (x ∈ ex_R G → (∃ y related (ex_rf G) y x) ∨ x ∈ C))")
		(def F guided_step ((H C G K class) (e t set) (L class)) wff #"add_event G K e t L ∧ config_wf K H C")
		(def F guided_steps ((H C class) (dummy a b e t l set)) class #"relation a b (∃ e ∃ t ∃ l guided_step H C a b e t l)")
		(def F guided_reach ((H C S class) (dummy s h set)) wff #"∃ s ∃ h ((s = S ∧ h = H) ∧ reaches (guided_steps H C) s h)")
		(def F image_class ((F C class) (dummy x y set)) class #"{y | ∃ x (x ∈ C ∧ related F x y)}")
		(def F map_relation ((F R class)) class #"compose (inverse F) (compose R F)")
		(def F partial_injection ((A B F class) (dummy x y z set)) wff
			#"∀ x ∀ y (related F x y → x ∈ A ∧ y ∈ B) ∧ ∀ x ∀ y ∀ z (related F x y ∧ related F x z → y = z) ∧ ∀ x ∀ y ∀ z (related F x z ∧ related F y z → x = y)")
		(def F embeds ((F C RH RG class)) wff #"map_relation F (restrict RH C) = restrict RG (image_class F C)")
		(def F commit_embedded ((G H C F class) (dummy x y set)) wff
			#"(partial_injection (ex_E H) (ex_E G) F ∧ ∀ x (x ∈ C → ∃ y (related F x y ∧ ex_label H x = ex_label G y))) ∧ (embeds F C (object_rpo H) (object_rpo G) ∧ embeds F C (ex_rf H) (ex_rf G) ∧ embeds F C (ex_mo H) (ex_mo G) ∧ embeds F C (ex_rmw H) (ex_rmw G))")
		(def F object_vf ((G class)) class #"compose (identity_on (ex_W G)) (compose (optional (ex_rf G)) (optional (object_hb G)))")
		(def F thread_ordered ((H C O class) (dummy x y set)) wff
			#"∀ x ∀ y (related (compose (object_vf H) (compose (ex_same_tid H) (identity_on (minus_class (ex_E H) C)))) x y → ex_tid H x = ex_tid H y ∨ related O (ex_tid H x) (ex_tid H y))")
		(def F re_threads ((H D class) (dummy t x set)) class #"{t | ∃ x (x ∈ minus_class (ex_E H) D ∧ ex_tid H x = t)}")
		(def F ex_threads ((G T class) (dummy x set)) class #"{x | x ∈ ex_E G ∧ ex_tid G x ∈ T}")
		(def F determined ((G A D class) (dummy d set)) wff #"down_closed A (ex_po G) D ∧ ∀ d (down_closed A (ex_po G) d → d ⊆ D)")
		(def F re_start ((G H C F D class) (dummy x y s set)) wff
			#"(D ⊆ image_class F C ∧ ex_E G = union_class D (ex_threads G (re_threads H D))) ∧ (determined G (image_class F C) D ∧ ∀ x ∀ y (related (object_rpo H) x y ∧ y ∈ minus_class (ex_E H) D → x ∈ D)) ∧ ∃ s (sub_graph s G D ∧ (config_wf s H C ∧ guided_reach H C s))")
		(def F re_execute ((G H C class) (dummy f d o set)) wff
			#"(C ⊆ ex_E H ∧ object_consistent H) ∧ ∃ f ∃ d ∃ o (commit_embedded G H C f ∧ re_start G H C f d ∧ ((irreflexive o ∧ transitive o) ∧ thread_ordered H C o))")
		(def F object_steps ((P class) (dummy g h e t l c set)) class
			#"relation g h (((∃ e ∃ t ∃ l execute g h e t l) ∨ (∃ c re_execute g h c)) ∧ runs P h)")
		(def F object_reach ((P G class) (dummy e g set)) wff #"∃ e ∃ g ((e = empty_class ∧ g = G) ∧ reaches (object_steps P) e g)")
		(def F object_ub ((P class) (dummy g set)) wff #"∃ g (object_reach P g ∧ (racy g (object_hb g) ∨ mixed g))")
		(theorem F pub in_class_if ((p wff) (A class) (a set)) #"a ∈ class_if p A ↔ p ∧ a ∈ A"
			(proof (c #"z = a → (p ∧ z ∈ A ↔ p ∧ a ∈ A)" (by subst)) (!! in_abs z c)))
		(theorem F pub related_class_if ((p wff) (A class) (a b set)) #"related (class_if p A) a b ↔ p ∧ related A a b"
			(proof
				(u #"q ∈ class_if p A ↔ p ∧ q ∈ A" in_class_if)
				(e1 #"q = pair a b → (q ∈ class_if p A ↔ pair a b ∈ class_if p A)" (by congr))
				(e2 #"q = pair a b → (q ∈ A ↔ pair a b ∈ A)" (by congr))
				(k #"q = pair a b → (pair a b ∈ class_if p A ↔ p ∧ pair a b ∈ A)" (by taut u e1 e2))
				(!! pair_name q k)))
		(theorem F pub related_single_pair ((a b c d set)) #"related (single_class (pair c d)) a b ↔ a = c ∧ b = d"
			(proof
				(u #"q ∈ single_class (pair c d) ↔ q = pair c d" in_single)
				(e1 #"q = pair a b → (q ∈ single_class (pair c d) ↔ pair a b ∈ single_class (pair c d))" (by congr))
				(e2 #"q = pair a b → (q = pair c d ↔ pair a b = pair c d)" (by congr))
				(inj #"pair a b = pair c d → a = c ∧ b = d" pair_inj_set)
				(pe #"a = c → b = d → pair a b = pair c d" pair_eq)
				(k #"q = pair a b → (pair a b ∈ single_class (pair c d) ↔ a = c ∧ b = d)" (by taut u e1 e2 inj pe))
				(!! pair_name q k)))
		(theorem F pub in_writes_of ((G L class) (a set)) #"a ∈ writes_of G L ↔ a ∈ ex_W G ∧ ex_loc G a = L"
			(proof (c #"z = a → (z ∈ ex_W G ∧ ex_loc G z = L ↔ a ∈ ex_W G ∧ ex_loc G a = L)" (by congr)) (!! in_abs z c)))
		(theorem F pub related_delta_po ((G class) (e t a b set)) #"related (delta_po G e t) a b ↔ (a ∈ ex_init G ∨ a ∈ ex_thread G t) ∧ b = e"
			(proof
				(c #"related (delta_po G e t) a b ↔ a ∈ union_class (ex_init G) (ex_thread G t) ∧ b ∈ single_class e" related_cross)
				(u #"a ∈ union_class (ex_init G) (ex_thread G t) ↔ a ∈ ex_init G ∨ a ∈ ex_thread G t" in_union)
				(s #"b ∈ single_class e ↔ b = e" in_single)
				(by taut c u s)))
		(theorem F pub related_delta_rf_read ((G class) (k w e a b set))
			#"related (delta_rf_read G k w e) a b ↔ (k = kind_read ∧ w ∈ ex_W G) ∧ (a = w ∧ b = e)"
			(proof
				(c #"related (delta_rf_read G k w e) a b ↔ (k = kind_read ∧ w ∈ ex_W G) ∧ related (single_class (pair w e)) a b" related_class_if)
				(s #"related (single_class (pair w e)) a b ↔ a = w ∧ b = e" related_single_pair)
				(by taut c s)))
		(theorem F pub related_delta_rf_write ((G class) (k r e a b set))
			#"related (delta_rf_write G k r e) a b ↔ (k = kind_write ∧ r ⊆ ex_R G) ∧ (a = e ∧ b ∈ r)"
			(proof
				(c #"related (delta_rf_write G k r e) a b ↔ (k = kind_write ∧ r ⊆ ex_R G) ∧ related (cross_class (single_class e) r) a b" related_class_if)
				(x #"related (cross_class (single_class e) r) a b ↔ a ∈ single_class e ∧ b ∈ r" related_cross)
				(s #"a ∈ single_class e ↔ a = e" in_single)
				(by taut c x s)))
		(theorem F pub related_delta_mo ((G class) (k l w1 w2 e a b set))
			#"related (delta_mo G k l w1 w2 e) a b ↔ (k = kind_write ∧ (w1 ⊆ writes_of G l ∧ w2 ⊆ writes_of G l)) ∧ ((a ∈ w1 ∧ b = e) ∨ (a = e ∧ b ∈ w2))"
			(proof
				(c #"related (delta_mo G k l w1 w2 e) a b ↔ (k = kind_write ∧ (w1 ⊆ writes_of G l ∧ w2 ⊆ writes_of G l)) ∧ related (union_class (cross_class w1 (single_class e)) (cross_class (single_class e) w2)) a b" related_class_if)
				(u #"related (union_class (cross_class w1 (single_class e)) (cross_class (single_class e) w2)) a b ↔ related (cross_class w1 (single_class e)) a b ∨ related (cross_class (single_class e) w2) a b" related_union)
				(x1 #"related (cross_class w1 (single_class e)) a b ↔ a ∈ w1 ∧ b ∈ single_class e" related_cross)
				(x2 #"related (cross_class (single_class e) w2) a b ↔ a ∈ single_class e ∧ b ∈ w2" related_cross)
				(s1 #"b ∈ single_class e ↔ b = e" in_single)
				(s2 #"a ∈ single_class e ↔ a = e" in_single)
				(by taut c u x1 x2 s1 s2)))
		(theorem F pub related_delta_rmw ((G class) (k x r e a b set))
			#"related (delta_rmw G k x r e) a b ↔ ((k = kind_write ∧ r ∈ ex_R G) ∧ x = excl_yes) ∧ (a = r ∧ b = e)"
			(proof
				(c #"related (delta_rmw G k x r e) a b ↔ ((k = kind_write ∧ r ∈ ex_R G) ∧ x = excl_yes) ∧ related (single_class (pair r e)) a b" related_class_if)
				(s #"related (single_class (pair r e)) a b ↔ a = r ∧ b = e" related_single_pair)
				(by taut c s)))
		(theorem F add_edges_po ((G H class) (e t k l x a b set))
			#"add_edges G H e t k l x → (related (ex_po H) a b ↔ related (ex_po G) a b ∨ ((a ∈ ex_init G ∨ a ∈ ex_thread G t) ∧ b = e))"
			(proof
				(d #"add_edges G H e t k l x ↔ ex_po H = union_class (ex_po G) (delta_po G e t) ∧ ∃ w ∃ rs ∃ w1 ∃ w2 ∃ r (ex_rf H = union_class (union_class (ex_rf G) (delta_rf_read G k w e)) (delta_rf_write G k rs e) ∧ ex_mo H = union_class (ex_mo G) (delta_mo G k l w1 w2 e) ∧ ex_rmw H = union_class (ex_rmw G) (delta_rmw G k x r e))" Lbiid)
				(q #"ex_po H = union_class (ex_po G) (delta_po G e t) → (pair a b ∈ ex_po H ↔ pair a b ∈ union_class (ex_po G) (delta_po G e t))" (by congr))
				(r1 #"related (ex_po H) a b ↔ pair a b ∈ ex_po H" Lbiid)
				(r2 #"related (union_class (ex_po G) (delta_po G e t)) a b ↔ pair a b ∈ union_class (ex_po G) (delta_po G e t)" Lbiid)
				(u #"related (union_class (ex_po G) (delta_po G e t)) a b ↔ related (ex_po G) a b ∨ related (delta_po G e t) a b" related_union)
				(dp #"related (delta_po G e t) a b ↔ (a ∈ ex_init G ∨ a ∈ ex_thread G t) ∧ b = e" related_delta_po)
				(by taut d q r1 r2 u dp)))
		(theorem F pub add_event_events ((G H class) (e t set) (L class)) #"add_event G H e t L → ¬ e ∈ ex_E G ∧ ex_E H = adjoin_class (ex_E G) e"
			(proof
				(lb #"add_labels G H e t k l o v x → ¬ e ∈ ex_E G ∧ ex_E H = adjoin_class (ex_E G) e" anl)
				(f #"L = pair k (pair l (pair o (pair v x))) ∧ add_labels G H e t k l o v x ∧ add_edges G H e t k l x → ¬ e ∈ ex_E G ∧ ex_E H = adjoin_class (ex_E G) e" (by taut lb))
				(g #"∃ k ∃ l ∃ o ∃ v ∃ x (L = pair k (pair l (pair o (pair v x))) ∧ add_labels G H e t k l o v x ∧ add_edges G H e t k l x) → ¬ e ∈ ex_E G ∧ ex_E H = adjoin_class (ex_E G) e"
					(!! eex k (!! eex l (!! eex o (!! eex v (!! eex x f))))))
				(d #"add_event G H e t L ↔ ∃ k ∃ l ∃ o ∃ v ∃ x (L = pair k (pair l (pair o (pair v x))) ∧ add_labels G H e t k l o v x ∧ add_edges G H e t k l x)" Lbiid)
				(by taut g d)))
		(theorem F pub add_event_po ((G H class) (e t set) (L class) (a b set))
			#"add_event G H e t L → (related (ex_po H) a b ↔ related (ex_po G) a b ∨ ((a ∈ ex_init G ∨ a ∈ ex_thread G t) ∧ b = e))"
			(proof
				(ep #"add_edges G H e t k l x → (related (ex_po H) a b ↔ related (ex_po G) a b ∨ ((a ∈ ex_init G ∨ a ∈ ex_thread G t) ∧ b = e))" add_edges_po)
				(f #"L = pair k (pair l (pair o (pair v x))) ∧ add_labels G H e t k l o v x ∧ add_edges G H e t k l x → (related (ex_po H) a b ↔ related (ex_po G) a b ∨ ((a ∈ ex_init G ∨ a ∈ ex_thread G t) ∧ b = e))" (by taut ep))
				(g #"∃ k ∃ l ∃ o ∃ v ∃ x (L = pair k (pair l (pair o (pair v x))) ∧ add_labels G H e t k l o v x ∧ add_edges G H e t k l x) → (related (ex_po H) a b ↔ related (ex_po G) a b ∨ ((a ∈ ex_init G ∨ a ∈ ex_thread G t) ∧ b = e))"
					(!! eex k (!! eex l (!! eex o (!! eex v (!! eex x f))))))
				(d #"add_event G H e t L ↔ ∃ k ∃ l ∃ o ∃ v ∃ x (L = pair k (pair l (pair o (pair v x))) ∧ add_labels G H e t k l o v x ∧ add_edges G H e t k l x)" Lbiid)
				(by taut g d)))
		(theorem F pub execute_result ((G H class) (e t set) (L class)) #"execute G H e t L → ex_complete H ∧ object_consistent H" 'anr)
		(theorem F pub config_wf_wf ((G H C class)) #"config_wf G H C → ex_wf G"
			(proof
				(p #"config_wf G H C ↔ (ex_wf G ∧ same_on H G (inter_class (ex_E G) C)) ∧ (∀ x (x ∈ ex_R H ∧ x ∈ C → ∃ y (y ∈ C ∧ related (ex_rf H) y x)) ∧ ∀ x (x ∈ ex_R G → (∃ y related (ex_rf G) y x) ∨ x ∈ C))" Lbiid)
				(by taut p)))
		(theorem F pub related_guided_steps ((H C class) (g k set) (bound e t l set))
			#"related (guided_steps H C) g k ↔ ∃ e ∃ t ∃ l guided_step H C g k e t l"
			(proof
				(c #"a = g ∧ b = k → (∃ e ∃ t ∃ l guided_step H C a b e t l ↔ ∃ e ∃ t ∃ l guided_step H C g k e t l)" (by congr))
				(!! related_relation a b c)))
		(theorem F pub guided_reach_refl ((C class) (h set)) #"guided_reach h C h"
			(proof
				(r #"reaches (guided_steps h C) h h" reaches_refl)
				(q #"h = h" mEqId)
				(k1 #"T. → (h = h ∧ h = h) ∧ reaches (guided_steps h C) h h" (by taut r q))
				(k2 #"T. → ∃ s ∃ u ((s = h ∧ u = h) ∧ reaches (guided_steps h C) s u)" (by exi k1 h h))
				(d #"guided_reach h C h ↔ ∃ s ∃ u ((s = h ∧ u = h) ∧ reaches (guided_steps h C) s u)" Lbiid)
				(by taut k2 d)))
		(theorem F pub in_image_class ((F C class) (b set) (bound x set)) #"b ∈ image_class F C ↔ ∃ x (x ∈ C ∧ related F x b)"
			(proof (c #"y = b → (∃ x (x ∈ C ∧ related F x y) ↔ ∃ x (x ∈ C ∧ related F x b))" (by subst)) (!! in_abs y c)))
		(theorem F pub related_map_relation ((F R class) (a b set) (bound x y set))
			#"related (map_relation F R) a b ↔ ∃ x ∃ y (related F x a ∧ related R x y ∧ related F y b)"
			(proof
				(c1 #"related (map_relation F R) a b ↔ ∃ u (related (inverse F) a u ∧ related (compose R F) u b)" (!! related_compose u))
				(iv #"related (inverse F) a u ↔ related F u a" related_inverse)
				(c2 #"related (compose R F) u b ↔ ∃ v (related R u v ∧ related F v b)" (!! related_compose v))
				(h1 #"related F u a ∧ (related R u v ∧ related F v b) → related F u a ∧ related R u v ∧ related F v b" (by taut))
				(h2 #"related F u a ∧ (related R u v ∧ related F v b) → ∃ x ∃ y (related F x a ∧ related R x y ∧ related F y b)" (by exi h1 u v))
				(h3 #"related F u a → (related R u v ∧ related F v b → ∃ x ∃ y (related F x a ∧ related R x y ∧ related F y b))" (by taut h2))
				(h4 #"related F u a → (∃ v (related R u v ∧ related F v b) → ∃ x ∃ y (related F x a ∧ related R x y ∧ related F y b))" (!! opsElim v h3))
				(h5 #"related (inverse F) a u ∧ related (compose R F) u b → ∃ x ∃ y (related F x a ∧ related R x y ∧ related F y b)" (by taut iv c2 h4))
				(h6 #"∃ u (related (inverse F) a u ∧ related (compose R F) u b) → ∃ x ∃ y (related F x a ∧ related R x y ∧ related F y b)" (!! eex u h5))
				(g1 #"related F x a ∧ related R x y ∧ related F y b → related R x y ∧ related F y b" (by taut))
				(g2 #"related F x a ∧ related R x y ∧ related F y b → ∃ w (related R x w ∧ related F w b)" (by exi g1 y))
				(cx #"related (compose R F) x b ↔ ∃ w (related R x w ∧ related F w b)" (!! related_compose w))
				(ix #"related (inverse F) a x ↔ related F x a" related_inverse)
				(g3 #"related F x a ∧ related R x y ∧ related F y b → related (inverse F) a x ∧ related (compose R F) x b" (by taut g2 cx ix))
				(g4 #"related F x a ∧ related R x y ∧ related F y b → ∃ w (related (inverse F) a w ∧ related (compose R F) w b)" (by exi g3 x))
				(c3 #"related (map_relation F R) a b ↔ ∃ w (related (inverse F) a w ∧ related (compose R F) w b)" (!! related_compose w))
				(g5 #"related F x a ∧ related R x y ∧ related F y b → related (map_relation F R) a b" (by taut g4 c3))
				(g6 #"∃ x ∃ y (related F x a ∧ related R x y ∧ related F y b) → related (map_relation F R) a b" (!! eex x (!! eex y g5)))
				(by taut c1 h6 g6)))
		(theorem F pub commit_embedded_at ((G H C F class) (c set) (bound y set))
			#"commit_embedded G H C F → c ∈ C → ∃ y (related F c y ∧ ex_label H c = ex_label G y)"
			(proof
				(p #"commit_embedded G H C F → partial_injection (ex_E H) (ex_E G) F ∧ ∀ x (x ∈ C → ∃ y (related F x y ∧ ex_label H x = ex_label G y))" anl)
				(h #"commit_embedded G H C F → ∀ x (x ∈ C → ∃ y (related F x y ∧ ex_label H x = ex_label G y))" (by taut p))
				(by inst h c)))
		(theorem F pub re_execute_result ((G H C class)) #"re_execute G H C → C ⊆ ex_E H ∧ object_consistent H"
			(proof
				(u #"re_execute G H C ↔ (C ⊆ ex_E H ∧ object_consistent H) ∧ ∃ f ∃ d ∃ o (commit_embedded G H C f ∧ re_start G H C f d ∧ ((irreflexive o ∧ transitive o) ∧ thread_ordered H C o))" Lbiid)
				(by taut u)))
		(theorem F pub related_object_steps ((P class) (g h set) (bound e t l c set))
			#"related (object_steps P) g h ↔ ((∃ e ∃ t ∃ l execute g h e t l) ∨ (∃ c re_execute g h c)) ∧ runs P h"
			(proof
				(s #"a = g ∧ b = h → (((∃ e ∃ t ∃ l execute a b e t l) ∨ (∃ c re_execute a b c)) ∧ runs P b ↔ ((∃ e ∃ t ∃ l execute g h e t l) ∨ (∃ c re_execute g h c)) ∧ runs P h)" (by congr))
				(!! related_relation a b s)))
		(theorem F pub object_reach_empty ((P class)) #"object_reach P empty_class"
			(proof
				(r #"reaches (object_steps P) e e" reaches_refl)
				(k #"e = empty_class → (e = empty_class ∧ e = empty_class) ∧ reaches (object_steps P) e e" (by taut r))
				(x1 #"e = empty_class → ∃ g ((e = empty_class ∧ g = empty_class) ∧ reaches (object_steps P) e g)" (by exi k e))
				(x2 #"e = empty_class → ∃ e ∃ g ((e = empty_class ∧ g = empty_class) ∧ reaches (object_steps P) e g)" (Lsyl (!! iex e) x1))
				(u #"object_reach P empty_class ↔ ∃ e ∃ g ((e = empty_class ∧ g = empty_class) ∧ reaches (object_steps P) e g)" Lbiid)
				(x3 #"e = empty_class → object_reach P empty_class" (by taut x2 u))
				(ax_mp empty_is_set (!! eex e x3))))
		(theorem F pub object_reach_step ((P class) (g h set)) #"object_reach P g ∧ related (object_steps P) g h → object_reach P h"
			(proof
				(u1 #"object_reach P g ↔ ∃ e ∃ c ((e = empty_class ∧ c = g) ∧ reaches (object_steps P) e c)" Lbiid)
				(cg #"c = g → (related (object_steps P) c h ↔ related (object_steps P) g h)" (by congr))
				(st #"reaches (object_steps P) e c ∧ related (object_steps P) c h → reaches (object_steps P) e h" reaches_step)
				(hh #"h = h" mEqId)
				(k1 #"((e = empty_class ∧ c = g) ∧ reaches (object_steps P) e c) ∧ related (object_steps P) g h → (e = empty_class ∧ h = h) ∧ reaches (object_steps P) e h" (by taut cg st hh))
				(k2 #"((e = empty_class ∧ c = g) ∧ reaches (object_steps P) e c) ∧ related (object_steps P) g h → ∃ d ((e = empty_class ∧ d = h) ∧ reaches (object_steps P) e d)" (by exi k1 h))
				(k3 #"((e = empty_class ∧ c = g) ∧ reaches (object_steps P) e c) ∧ related (object_steps P) g h → ∃ e ∃ d ((e = empty_class ∧ d = h) ∧ reaches (object_steps P) e d)" (Lsyl (!! iex e) k2))
				(u2 #"object_reach P h ↔ ∃ e ∃ d ((e = empty_class ∧ d = h) ∧ reaches (object_steps P) e d)" Lbiid)
				(k4 #"(e = empty_class ∧ c = g) ∧ reaches (object_steps P) e c → (related (object_steps P) g h → object_reach P h)" (by taut k3 u2))
				(k5 #"∃ e ∃ c ((e = empty_class ∧ c = g) ∧ reaches (object_steps P) e c) → (related (object_steps P) g h → object_reach P h)" (!! eex e (!! eex c k4)))
				(by taut u1 k5)))
		(def F local kept ((P class) (dummy z set)) class #"{z | object_consistent z ∧ runs P z}")
		(theorem F kept_at ((P class) (a set)) #"a ∈ kept P ↔ object_consistent a ∧ runs P a"
			(proof (c #"z = a → (object_consistent z ∧ runs P z ↔ object_consistent a ∧ runs P a)" (by congr)) (!! in_abs z c)))
		(theorem F kept_step ((P class) (g h set)) #"related (object_steps P) g h → h ∈ kept P"
			(proof
				(s #"related (object_steps P) g h ↔ ((∃ e ∃ t ∃ l execute g h e t l) ∨ (∃ c re_execute g h c)) ∧ runs P h" (!! related_object_steps e t l c))
				(x1 #"execute g h e t l → ex_complete h ∧ object_consistent h" execute_result)
				(x2 #"execute g h e t l → object_consistent h" (by taut x1))
				(x3 #"∃ e ∃ t ∃ l execute g h e t l → object_consistent h" (!! eex e (!! eex t (!! eex l x2))))
				(r1 #"re_execute g h c → c ⊆ ex_E h ∧ object_consistent h" re_execute_result)
				(r2 #"re_execute g h c → object_consistent h" (by taut r1))
				(r3 #"∃ c re_execute g h c → object_consistent h" (!! eex c r2))
				(m #"h ∈ kept P ↔ object_consistent h ∧ runs P h" kept_at)
				(by taut s x3 r3 m)))
		(theorem F pub object_reach_consistent ((P G class)) #"object_reach P G → object_consistent G ∧ runs P G"
			(proof
				(i #"e ∈ kept P → ∀ x ∀ y (x ∈ kept P ∧ related (object_steps P) x y → y ∈ kept P) → reaches (object_steps P) e c → c ∈ kept P" reaches_induction)
				(ks #"related (object_steps P) x y → y ∈ kept P" kept_step)
				(k1 #"x ∈ kept P ∧ related (object_steps P) x y → y ∈ kept P" (by taut ks))
				(al #"∀ x ∀ y (x ∈ kept P ∧ related (object_steps P) x y → y ∈ kept P)" (!! ax_gen x (!! ax_gen y k1)))
				(me #"e ∈ kept P ↔ object_consistent e ∧ runs P e" kept_at)
				(ce #"e = empty_class → (object_consistent e ∧ runs P e ↔ object_consistent empty_class ∧ runs P empty_class)" (by congr))
				(c0 #"object_consistent empty_class" object_consistent_empty)
				(r0 #"runs P empty_class" runs_empty)
				(mc #"c ∈ kept P ↔ object_consistent c ∧ runs P c" kept_at)
				(cc #"c = G → (object_consistent c ∧ runs P c ↔ object_consistent G ∧ runs P G)" (by congr))
				(k #"(e = empty_class ∧ c = G) ∧ reaches (object_steps P) e c → object_consistent G ∧ runs P G" (by taut i al me ce c0 r0 mc cc))
				(kk #"∃ e ∃ c ((e = empty_class ∧ c = G) ∧ reaches (object_steps P) e c) → object_consistent G ∧ runs P G" (!! eex e (!! eex c k)))
				(u #"object_reach P G ↔ ∃ e ∃ c ((e = empty_class ∧ c = G) ∧ reaches (object_steps P) e c)" Lbiid)
				(by taut u kk)))
		(theorem F pub object_ub_at ((P class) (g set)) #"object_reach P g ∧ (racy g (object_hb g) ∨ mixed g) → object_ub P"
			(proof
				(i #"object_reach P w ∧ (racy w (object_hb w) ∨ mixed w) → object_ub P" (!! iex w))
				(c #"w = g → (object_reach P w ∧ (racy w (object_hb w) ∨ mixed w) ↔ object_reach P g ∧ (racy g (object_hb g) ∨ mixed g))" (by congr))
				(k #"w = g → (object_reach P g ∧ (racy g (object_hb g) ∨ mixed g) → object_ub P)" (by taut i c))
				(ax_mp set_is_set (!! eex w k))))))
