(define-library (model memory litmus eval)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model memory litmus graph) F) model/memory/litmus/graph:)
		(prefix (only (model memory litmus raw) F) model/memory/litmus/raw:)
		(prefix (only (model memory exec eco) F) model/memory/exec/eco:)
		(prefix (only (model memory exec within) F) model/memory/exec/within:)
		(only (model memory litmus graph) litmus-related add-theorem named app numeral set-of g-name g-events g-relation members chain
			field-text ne member-proof related-proof ev tid-of kind-of ids in? each-event each-two inject not-related
			add-fields add-differences add-members add-tables add-events add-checks position unique unary-ne event-of lit
			kinds orders kind-of-event ord-of-event exclusive-event? number pair-of mo-from fr-from same-loc? loc-ne))
	(export F litmus-graph litmus-related)
	(begin
		(define F (unit "model/memory/litmus/eval"))
		(import-unit F model/memory/litmus/graph:F)
		(import-unit F model/memory/litmus/raw:F)
		(import-unit F model/memory/exec/eco:F)
		(import-unit F model/memory/exec/within:F)
		(def F pub put_node ((G A T K L O V X class)) class
			#"put_field (put_field (put_field (put_field (put_field (put_field (put_field G mz A) (ms mz) (pair A T)) (ms (ms mz)) (pair A K)) (ms (ms (ms mz))) (pair A L)) (ms (ms (ms (ms mz)))) (pair A O)) (ms (ms (ms (ms (ms mz))))) (pair A V)) (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms mz)))))))))) (pair A X)")
		(def F pub put_rmw ((G A B class)) class #"put_field G (ms (ms (ms (ms (ms (ms (ms (ms (ms mz))))))))) (pair A B)")
		(def F pub put_data ((G A B class)) class #"put_field G (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms mz))))))))))) (pair A B)")
		(def F pub put_addr ((G A B class)) class #"put_field G (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms mz)))))))))))) (pair A B)")
		(def F pub put_ctrl ((G A B class)) class #"put_field G (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms mz))))))))))))) (pair A B)")
		(def F pub put_casdep ((G A B class)) class #"put_field G (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms mz)))))))))))))) (pair A B)")
		# --Events
		(def F pub le_event ((G A T K L O V X class)) wff
			#"A ∈ ex_E G ∧ ((ex_tid G A = T ∧ ex_kind G A = K) ∧ (ex_loc G A = L ∧ ex_ord G A = O)) ∧ (ex_val G A = V ∧ ex_excl G A = X)")
		(theorem F pub le_event_of ((G A T K L O V X class) (h1 #"A ∈ ex_E G") (h2 #"ex_tid G A = T") (h3 #"ex_kind G A = K") (h4 #"ex_loc G A = L")
				(h5 #"ex_ord G A = O") (h6 #"ex_val G A = V") (h7 #"ex_excl G A = X")) #"le_event G A T K L O V X"
			(proof (by taut h1 h2 h3 h4 h5 h6 h7 (le_event G A T K L O V X))))
		(theorem F pub le_event_val ((G A T K L O V X class)) #"le_event G A T K L O V X → ex_val G A = V"
			(proof (by taut (le_event G A T K L O V X))))
		(theorem F pub le_event_ord ((G A T K L O V X class)) #"le_event G A T K L O V X → ex_ord G A = O"
			(proof (by taut (le_event G A T K L O V X))))
		(theorem F pub le_event_tid ((G A T K L O V X class)) #"le_event G A T K L O V X → ex_tid G A = T"
			(proof (by taut (le_event G A T K L O V X))))
		(theorem F pub le_event_kind ((G A T K L O V X class)) #"le_event G A T K L O V X → ex_kind G A = K"
			(proof (by taut (le_event G A T K L O V X))))
		(theorem F pub le_event_excl ((G A T K L O V X class)) #"le_event G A T K L O V X → ex_excl G A = X"
			(proof (by taut (le_event G A T K L O V X))))
		(theorem F le_at ((G A T K L O V X class) (x set) (h1 #"le_event G A T K L O V X")) #"x = A → le_event G x T K L O V X"
			(proof
				(c1 #"x = A → (le_event G x T K L O V X ↔ le_event G A T K L O V X)" (by congr))
				(by taut c1 h1)))
		(theorem F pub le_E ((G A T K L O V X class) (x set) (h1 #"le_event G A T K L O V X")) #"x = A → x ∈ ex_E G"
			(proof
				(k1 #"x = A → le_event G x T K L O V X" (le_at h1))
				(by taut k1 (le_event G x T K L O V X))))
		(theorem F pub le_tid ((G A T K L O V X class) (x set) (h1 #"le_event G A T K L O V X")) #"x = A → ex_tid G x = T"
			(proof
				(k1 #"x = A → le_event G x T K L O V X" (le_at h1))
				(by taut k1 (le_event G x T K L O V X))))
		(theorem F pub le_tid_not ((G A T K L O V X T2 class) (x set) (h1 #"le_event G A T K L O V X") (h2 #"¬ T = T2")) #"x = A → ¬ ex_tid G x = T2"
			(proof
				(k1 #"x = A → le_event G x T K L O V X" (le_at h1))
				(q1 #"ex_tid G x = T → ex_tid G x = T2 → T = T2" Teqtr3)
				(by taut k1 q1 h2 (le_event G x T K L O V X))))
		(theorem F pub le_kind ((G A T K L O V X class) (x set) (h1 #"le_event G A T K L O V X")) #"x = A → ex_kind G x = K"
			(proof
				(k1 #"x = A → le_event G x T K L O V X" (le_at h1))
				(by taut k1 (le_event G x T K L O V X))))
		(theorem F pub le_kind_not ((G A T K L O V X K2 class) (x set) (h1 #"le_event G A T K L O V X") (h2 #"¬ K = K2")) #"x = A → ¬ ex_kind G x = K2"
			(proof
				(k1 #"x = A → le_event G x T K L O V X" (le_at h1))
				(q1 #"ex_kind G x = K → ex_kind G x = K2 → K = K2" Teqtr3)
				(by taut k1 q1 h2 (le_event G x T K L O V X))))
		(theorem F pub le_ord ((G A T K L O V X class) (x set) (h1 #"le_event G A T K L O V X")) #"x = A → ex_ord G x = O"
			(proof
				(k1 #"x = A → le_event G x T K L O V X" (le_at h1))
				(by taut k1 (le_event G x T K L O V X))))
		(theorem F pub le_ord_not ((G A T K L O V X O2 class) (x set) (h1 #"le_event G A T K L O V X") (h2 #"¬ O = O2")) #"x = A → ¬ ex_ord G x = O2"
			(proof
				(k1 #"x = A → le_event G x T K L O V X" (le_at h1))
				(q1 #"ex_ord G x = O → ex_ord G x = O2 → O = O2" Teqtr3)
				(by taut k1 q1 h2 (le_event G x T K L O V X))))
		(theorem F pub le_excl ((G A T K L O V X class) (x set) (h1 #"le_event G A T K L O V X")) #"x = A → ex_excl G x = X"
			(proof
				(k1 #"x = A → le_event G x T K L O V X" (le_at h1))
				(by taut k1 (le_event G x T K L O V X))))
		(theorem F pub le_excl_not ((G A T K L O V X X2 class) (x set) (h1 #"le_event G A T K L O V X") (h2 #"¬ X = X2")) #"x = A → ¬ ex_excl G x = X2"
			(proof
				(k1 #"x = A → le_event G x T K L O V X" (le_at h1))
				(q1 #"ex_excl G x = X → ex_excl G x = X2 → X = X2" Teqtr3)
				(by taut k1 q1 h2 (le_event G x T K L O V X))))
		(theorem F pub le_write ((G A T L O V X class) (h1 #"le_event G A T kind_write L O V X")) #"A ∈ ex_W G"
			(proof
				(k1 #"x = A → le_event G x T kind_write L O V X" (le_at h1))
				(m1 #"x ∈ ex_W G ↔ x ∈ ex_E G ∧ ex_kind G x = kind_write" in_ex_W)
				(c1 #"x = A → (x ∈ ex_W G ↔ A ∈ ex_W G)" (by congr))
				(k2 #"x = A → A ∈ ex_W G" (by taut k1 m1 c1 (le_event G x T kind_write L O V X)))
				(i1 #"A ∈ ex_E G" (by taut h1 (le_event G A T kind_write L O V X)))
				(ax_mp (ax_mp i1 mem_is_set) (!! eex x k2))))
		(theorem F pub le_tid_ne ((G A T K L O V X B T2 K2 L2 O2 V2 X2 class) (x y set) (h1 #"le_event G A T K L O V X") (h2 #"le_event G B T2 K2 L2 O2 V2 X2") (h3 #"¬ T = T2"))
			#"y = B → x = A → ¬ ex_tid G x = ex_tid G y"
			(proof
				(k1 #"x = A → le_event G x T K L O V X" (le_at h1))
				(k2 #"y = B → le_event G y T2 K2 L2 O2 V2 X2" (le_at h2))
				(c3 #"ex_tid G x = T ∧ ex_tid G y = T2 → (ex_tid G x = ex_tid G y ↔ T = T2)" (by congr))
				(by taut k1 k2 c3 h3 (le_event G x T K L O V X) (le_event G y T2 K2 L2 O2 V2 X2))))
		(theorem F pub le_tid_eq ((G A T K L O V X B K2 L2 O2 V2 X2 class) (x y set) (h1 #"le_event G A T K L O V X") (h2 #"le_event G B T K2 L2 O2 V2 X2"))
			#"y = B → x = A → ex_tid G x = ex_tid G y"
			(proof
				(k1 #"x = A → le_event G x T K L O V X" (le_at h1))
				(k2 #"y = B → le_event G y T K2 L2 O2 V2 X2" (le_at h2))
				(q1 #"ex_tid G x = T → ex_tid G y = T → ex_tid G x = ex_tid G y" (exp (mEqTrd anl (opsSym anr))))
				(by taut k1 k2 q1 (le_event G x T K L O V X) (le_event G y T K2 L2 O2 V2 X2))))
		(theorem F pub le_loc_ne ((G A T K L O V X B T2 K2 L2 O2 V2 X2 class) (x y set) (h1 #"le_event G A T K L O V X") (h2 #"le_event G B T2 K2 L2 O2 V2 X2") (h3 #"¬ L = L2"))
			#"y = B → x = A → ¬ ex_loc G x = ex_loc G y"
			(proof
				(k1 #"x = A → le_event G x T K L O V X" (le_at h1))
				(k2 #"y = B → le_event G y T2 K2 L2 O2 V2 X2" (le_at h2))
				(c3 #"ex_loc G x = L ∧ ex_loc G y = L2 → (ex_loc G x = ex_loc G y ↔ L = L2)" (by congr))
				(by taut k1 k2 c3 h3 (le_event G x T K L O V X) (le_event G y T2 K2 L2 O2 V2 X2))))
		(theorem F pub le_loc_eq ((G A T K L O V X B T2 K2 O2 V2 X2 class) (x y set) (h1 #"le_event G A T K L O V X") (h2 #"le_event G B T2 K2 L O2 V2 X2"))
			#"y = B → x = A → ex_loc G x = ex_loc G y"
			(proof
				(k1 #"x = A → le_event G x T K L O V X" (le_at h1))
				(k2 #"y = B → le_event G y T2 K2 L O2 V2 X2" (le_at h2))
				(q1 #"ex_loc G x = L → ex_loc G y = L → ex_loc G x = ex_loc G y" (exp (mEqTrd anl (opsSym anr))))
				(by taut k1 k2 q1 (le_event G x T K L O V X) (le_event G y T2 K2 L O2 V2 X2))))
		(theorem F pub le_rf_pair ((G A T L O V X B T2 O2 X2 class) (x y set) (h1 #"le_event G A T kind_write L O V X") (h2 #"le_event G B T2 kind_read L O2 V X2"))
			#"y = B → x = A → ((x ∈ ex_W G ∧ y ∈ ex_R G) ∧ (ex_loc G x = ex_loc G y ∧ ex_val G x = ex_val G y))"
			(proof
				(k1 #"x = A → le_event G x T kind_write L O V X" (le_at h1))
				(k2 #"y = B → le_event G y T2 kind_read L O2 V X2" (le_at h2))
				(m1 #"x ∈ ex_W G ↔ x ∈ ex_E G ∧ ex_kind G x = kind_write" in_ex_W)
				(m2 #"y ∈ ex_R G ↔ y ∈ ex_E G ∧ ex_kind G y = kind_read" in_ex_R)
				(q1 #"ex_loc G x = L → ex_loc G y = L → ex_loc G x = ex_loc G y" (exp (mEqTrd anl (opsSym anr))))
				(q2 #"ex_val G x = V → ex_val G y = V → ex_val G x = ex_val G y" (exp (mEqTrd anl (opsSym anr))))
				(by taut k1 k2 m1 m2 q1 q2 (le_event G x T kind_write L O V X) (le_event G y T2 kind_read L O2 V X2))))
		# --How the cases are put together
		(theorem F pub le_both ((a p q r wff) (h1 #"r ↔ p ∧ q") (h2 #"a → p") (h3 #"a → q")) #"a → r" (proof (by taut h1 h2 h3)))
		(theorem F pub le_not_left ((a p q r wff) (h1 #"r ↔ p ∧ q") (h2 #"a → ¬ p")) #"a → ¬ r" (proof (by taut h1 h2)))
		(theorem F pub le_not_right ((a p q r wff) (h1 #"r ↔ p ∧ q") (h2 #"a → ¬ q")) #"a → ¬ r" (proof (by taut h1 h2)))
		(theorem F pub le_left ((a p q r wff) (h1 #"r ↔ p ∨ q") (h2 #"a → p")) #"a → r" (proof (by taut h1 h2)))
		(theorem F pub le_right ((a p q r wff) (h1 #"r ↔ p ∨ q") (h2 #"a → q")) #"a → r" (proof (by taut h1 h2)))
		(theorem F pub le_neither ((a p q r wff) (h1 #"r ↔ p ∨ q") (h2 #"a → ¬ p") (h3 #"a → ¬ q")) #"a → ¬ r" (proof (by taut h1 h2 h3)))
		(theorem F pub le_none3 ((a p q r wff) (h1 #"a → ¬ p") (h2 #"a → ¬ q") (h3 #"a → ¬ r")) #"a → ¬ (p ∨ q ∨ r)" (proof (by taut h1 h2 h3)))
		(theorem F pub le_and1 ((a f g wff) (h1 #"a → f") (h2 #"a → g")) #"a → f ∧ g" (proof (by taut h1 h2)))
		(theorem F pub le_imp_yes1 ((a s f wff) (h1 #"a → f")) #"a → s → f" (proof (by taut h1)))
		(theorem F pub le_imp_no1 ((a s f wff) (h1 #"a → ¬ s")) #"a → s → f" (proof (by taut h1)))
		(theorem F pub le_imp_yes2 ((a b s f wff) (h1 #"b → a → f")) #"b → a → s → f" (proof (by taut h1)))
		(theorem F pub le_imp_no2 ((a b s f wff) (h1 #"b → a → ¬ s")) #"b → a → s → f" (proof (by taut h1)))
		(theorem F pub le_imp_have2 ((a b s f wff) (h1 #"b → a → s")) #"b → a → ¬ s → f" (proof (by taut h1)))
		(theorem F pub le_contra_x ((c d s p q wff) (h1 #"s → p ∧ q") (h2 #"c → ¬ p")) #"d → c → ¬ s" (proof (by taut h1 h2)))
		(theorem F pub le_contra_y ((c d s p q wff) (h1 #"s → p ∧ q") (h2 #"d → ¬ q")) #"d → c → ¬ s" (proof (by taut h1 h2)))
		(theorem F pub le_cases2 ((p q r s wff) (h1 #"s → p ∧ q") (h2 #"p → q → s → r")) #"s → r" (proof (by taut h1 h2)))
		(theorem F pub le_then ((p q r wff) (h1 #"p → q") (h2 #"q → r")) #"p → r" (proof (by taut h1 h2)))
		(theorem F pub le_differ ((A B class) (x y set) (h1 #"¬ B = A")) #"y = B → x = A → ¬ y = x"
			(proof
				(c1 #"y = B ∧ x = A → (y = x ↔ B = A)" (by congr))
				(by taut c1 h1)))
		(theorem F pub le_not_rel ((R A B class) (x y set) (h1 #"¬ related R B A")) #"y = B → x = A → ¬ related R y x"
			(proof
				(c1 #"y = B ∧ x = A → (related R y x ↔ related R B A)" (by congr))
				(by taut c1 h1)))
		(theorem F pub le_stop_left ((R D B class) (z set) (h1 #"¬ related R D B")) #"z = D → ¬ related R z B"
			(proof
				(c1 #"z = D → (related R z B ↔ related R D B)" (by congr))
				(by taut c1 h1)))
		(theorem F pub le_stop_right ((R U V class) (v set) (h1 #"¬ related R U V")) #"v = V → ¬ related R U v"
			(proof
				(c1 #"v = V → (related R U v ↔ related R U V)" (by congr))
				(by taut c1 h1)))
		(theorem F pub le_leaf_no ((R S A D B class) (z set) (h1 #"¬ related R D B")) #"z = D → (¬ related R z B ∨ related S A z ∨ related S z B)"
			(proof
				(c1 #"z = D → (related R z B ↔ related R D B)" (by congr))
				(by taut c1 h1)))
		(theorem F pub le_leaf_mid ((R S A D B class) (z set) (h1 #"related S A D")) #"z = D → (¬ related R z B ∨ related S A z ∨ related S z B)"
			(proof
				(c1 #"z = D → (related S A z ↔ related S A D)" (by congr))
				(by taut c1 h1)))
		(theorem F pub le_leaf_last ((R S A D B class) (z set) (h1 #"related S D B")) #"z = D → (¬ related R z B ∨ related S A z ∨ related S z B)"
			(proof
				(c1 #"z = D → (related S z B ↔ related S D B)" (by congr))
				(by taut c1 h1)))
		# --The parts of a well formed graph, and of an execution of IMM
		(theorem F pub le_imm_case ((G A B class) (x y z set) (h1 #"related (ex_po G) A z → ¬ related (ex_po G) z B"))
			#"x = A ∧ y = B → related (ex_po G) x z → ¬ related (ex_po G) z y"
			(proof
				(c1 #"x = A ∧ y = B → (related (ex_po G) x z ↔ related (ex_po G) A z)" (by congr))
				(c2 #"x = A ∧ y = B → (related (ex_po G) z y ↔ related (ex_po G) z B)" (by congr))
				(by taut c1 c2 h1)))
		(theorem F pub le_wf_rmw ((G class) (bound x y z set) (h1 #"relation_on (ex_E G) (ex_rmw G)")
				(h2 #"related (ex_rmw G) x y → ((x ∈ ex_Rex G ∧ y ∈ ex_Wex G) ∧ (related (ex_po G) x y ∧ ex_loc G x = ex_loc G y))")
				(h3 #"related (ex_rmw G) x y → related (ex_po G) x z → ¬ related (ex_po G) z y")
				(h4 #"y ∈ ex_E G → (¬ y ∈ ex_Wex G ∨ ∃ x related (ex_rmw G) x y)")
				(h5 #"x ∈ ex_E G → (ex_excl G x = excl_no ∨ (ex_excl G x = excl_yes ∧ x ∈ ex_access G))"))
			#"wf_rmw G"
			(proof
				(im #"related (immediate (ex_po G)) x y ↔ related (ex_po G) x y ∧ ¬ ∃ z (related (ex_po G) x z ∧ related (ex_po G) z y)" (!! related_immediate z))
				(k1 #"related (ex_po G) x z ∧ related (ex_po G) z y → ¬ related (ex_rmw G) x y" (by taut h3))
				(k2 #"∃ z (related (ex_po G) x z ∧ related (ex_po G) z y) → ¬ related (ex_rmw G) x y" (!! eex z k1))
				(a1 #"related (ex_rmw G) x y → (x ∈ ex_Rex G ∧ y ∈ ex_Wex G) ∧ (related (immediate (ex_po G)) x y ∧ ex_loc G x = ex_loc G y)" (by taut h2 im k2))
				(a2 #"∀ x ∀ y (related (ex_rmw G) x y → (x ∈ ex_Rex G ∧ y ∈ ex_Wex G) ∧ (related (immediate (ex_po G)) x y ∧ ex_loc G x = ex_loc G y))" (!! ax_gen x (!! ax_gen y a1)))
				(m1 #"y ∈ ex_Wex G ↔ y ∈ ex_W G ∧ ex_excl G y = excl_yes" in_ex_Wex)
				(m2 #"y ∈ ex_W G ↔ y ∈ ex_E G ∧ ex_kind G y = kind_write" in_ex_W)
				(b1 #"y ∈ ex_Wex G → ∃ x related (ex_rmw G) x y" (by taut h4 m1 m2))
				(b2 #"∀ y (y ∈ ex_Wex G → ∃ x related (ex_rmw G) x y)" (!! ax_gen y b1))
				(d1 #"x ∈ ex_E G → ex_excl G x = excl_no ∨ (ex_excl G x = excl_yes ∧ x ∈ ex_access G)" (by taut h5))
				(d2 #"∀ x (x ∈ ex_E G → ex_excl G x = excl_no ∨ (ex_excl G x = excl_yes ∧ x ∈ ex_access G))" (!! ax_gen x d1))
				(iani (iani (iani h1 a2) b2) d2)))
		(theorem F pub le_wf_orders ((G class) (bound x set) (h1 #"x ∈ ex_E G → (is_order (ex_ord G x) ∧ (x ∈ ex_access G → ¬ ex_ord G x = ord_sc))"))
			#"wf_orders G"
			(proof
				(a1 #"x ∈ ex_E G → is_order (ex_ord G x) ∧ (x ∈ ex_access G → ¬ ex_ord G x = ord_sc)" (by taut h1))
				(!! ax_gen x a1)))
		(theorem F pub le_wf_deps ((G class) (bound x y z set) (h1 #"relation_on (ex_E G) (imm_data G)") (h2 #"relation_on (ex_E G) (imm_addr G)")
				(h3 #"relation_on (ex_E G) (imm_ctrl G)") (h4 #"relation_on (ex_E G) (imm_casdep G)")
				(h9 #"related (imm_casdep G) x y → (x ∈ ex_R G ∧ (related (ex_po G) x y ∧ y ∈ ex_Rex G))")
				(h5 #"related (imm_data G) x y → (x ∈ ex_R G ∧ (related (ex_po G) x y ∧ y ∈ ex_W G))")
				(h6 #"related (imm_addr G) x y → (x ∈ ex_R G ∧ (related (ex_po G) x y ∧ y ∈ ex_access G))")
				(h7 #"related (imm_ctrl G) x y → (x ∈ ex_R G ∧ related (ex_po G) x y)")
				(h8 #"related (imm_ctrl G) x z → related (ex_po G) z y → related (imm_ctrl G) x y"))
			#"imm_wf_deps G"
			(proof
				(p1 #"related (compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_W G)))) x y ↔ x ∈ ex_R G ∧ related (compose (ex_po G) (identity_on (ex_W G))) x y" related_identity_compose)
				(p2 #"related (compose (ex_po G) (identity_on (ex_W G))) x y ↔ related (ex_po G) x y ∧ y ∈ ex_W G" related_compose_identity)
				(k1 #"related (imm_data G) x y → related (compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_W G)))) x y" (by taut h5 p1 p2))
				(g1 #"∀ x ∀ y (related (imm_data G) x y → related (compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_W G)))) x y)" (!! ax_gen x (!! ax_gen y k1)))
				(s1 #"relation_on (ex_E G) (imm_data G) → ∀ x ∀ y (related (imm_data G) x y → related (compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_W G)))) x y) → imm_data G ⊆ compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_W G)))" (!! sub_of_related x y))
				(r1 #"imm_data G ⊆ compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_W G)))" (by taut s1 g1 h1))
				(p3 #"related (compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_access G)))) x y ↔ x ∈ ex_R G ∧ related (compose (ex_po G) (identity_on (ex_access G))) x y" related_identity_compose)
				(p4 #"related (compose (ex_po G) (identity_on (ex_access G))) x y ↔ related (ex_po G) x y ∧ y ∈ ex_access G" related_compose_identity)
				(k2 #"related (imm_addr G) x y → related (compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_access G)))) x y" (by taut h6 p3 p4))
				(g2 #"∀ x ∀ y (related (imm_addr G) x y → related (compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_access G)))) x y)" (!! ax_gen x (!! ax_gen y k2)))
				(s2 #"relation_on (ex_E G) (imm_addr G) → ∀ x ∀ y (related (imm_addr G) x y → related (compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_access G)))) x y) → imm_addr G ⊆ compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_access G)))" (!! sub_of_related x y))
				(r2 #"imm_addr G ⊆ compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_access G)))" (by taut s2 g2 h2))
				(p5 #"related (compose (identity_on (ex_R G)) (ex_po G)) x y ↔ x ∈ ex_R G ∧ related (ex_po G) x y" related_identity_compose)
				(k3 #"related (imm_ctrl G) x y → related (compose (identity_on (ex_R G)) (ex_po G)) x y" (by taut h7 p5))
				(g3 #"∀ x ∀ y (related (imm_ctrl G) x y → related (compose (identity_on (ex_R G)) (ex_po G)) x y)" (!! ax_gen x (!! ax_gen y k3)))
				(s3 #"relation_on (ex_E G) (imm_ctrl G) → ∀ x ∀ y (related (imm_ctrl G) x y → related (compose (identity_on (ex_R G)) (ex_po G)) x y) → imm_ctrl G ⊆ compose (identity_on (ex_R G)) (ex_po G)" (!! sub_of_related x y))
				(r3 #"imm_ctrl G ⊆ compose (identity_on (ex_R G)) (ex_po G)" (by taut s3 g3 h3))
				(cc #"related (compose (imm_ctrl G) (ex_po G)) x y ↔ ∃ z (related (imm_ctrl G) x z ∧ related (ex_po G) z y)" (!! related_compose z))
				(k4 #"related (imm_ctrl G) x z ∧ related (ex_po G) z y → related (imm_ctrl G) x y" (by taut h8))
				(e4 #"∃ z (related (imm_ctrl G) x z ∧ related (ex_po G) z y) → related (imm_ctrl G) x y" (!! eex z k4))
				(k5 #"related (compose (imm_ctrl G) (ex_po G)) x y → related (imm_ctrl G) x y" (by taut cc e4))
				(g5 #"∀ x ∀ y (related (compose (imm_ctrl G) (ex_po G)) x y → related (imm_ctrl G) x y)" (!! ax_gen x (!! ax_gen y k5)))
				(s5 #"∀ x ∀ y (related (compose (imm_ctrl G) (ex_po G)) x y → related (imm_ctrl G) x y) → compose (imm_ctrl G) (ex_po G) ⊆ imm_ctrl G" (!! compose_sub x y))
				(r5 #"compose (imm_ctrl G) (ex_po G) ⊆ imm_ctrl G" (by taut s5 g5))
				(p6 #"related (compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_Rex G)))) x y ↔ x ∈ ex_R G ∧ related (compose (ex_po G) (identity_on (ex_Rex G))) x y" related_identity_compose)
				(p7 #"related (compose (ex_po G) (identity_on (ex_Rex G))) x y ↔ related (ex_po G) x y ∧ y ∈ ex_Rex G" related_compose_identity)
				(k6 #"related (imm_casdep G) x y → related (compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_Rex G)))) x y" (by taut h9 p6 p7))
				(g6 #"∀ x ∀ y (related (imm_casdep G) x y → related (compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_Rex G)))) x y)" (!! ax_gen x (!! ax_gen y k6)))
				(s6 #"relation_on (ex_E G) (imm_casdep G) → ∀ x ∀ y (related (imm_casdep G) x y → related (compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_Rex G)))) x y) → imm_casdep G ⊆ compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_Rex G)))" (!! sub_of_related x y))
				(r6 #"imm_casdep G ⊆ compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_Rex G)))" (by taut s6 g6 h4))
				(iani (iani (iani r1 r2) (iani r3 r5)) r6)))
		(theorem F pub le_imm_wf ((G class) (bound x set) (h1 #"ex_wf G") (h2 #"imm_wf_deps G") (h3 #"imm_Wstrong G = empty_class")
				(h4 #"x ∈ ex_E G → ((x ∈ ex_init G → ex_ord G x = ord_na ∨ ex_ord G x = ord_rlx) ∧ (x ∈ ex_F G → at_least_acq (ex_ord G x) ∨ at_least_rel (ex_ord G x)))"))
			#"imm_wf G"
			(proof
				(ni #"imm_Wstrong G = empty_class → ¬ x ∈ imm_Wstrong G" pl_not_in)
				(ks #"x ∈ imm_Wstrong G → ∃ y related (ex_rmw G) y x" (by taut ni h3))
				(ws #"∀ x (x ∈ imm_Wstrong G → ∃ y related (ex_rmw G) y x)" (!! ax_gen x ks))
				(us #"imm_wf_strong G ↔ ∀ x (x ∈ imm_Wstrong G → ∃ y related (ex_rmw G) y x)" Lbiid)
				(ii #"x ∈ ex_init G ↔ x ∈ ex_E G ∧ ex_tid G x = tid_init" in_ex_init)
				(ff #"x ∈ ex_F G ↔ x ∈ ex_E G ∧ ex_kind G x = kind_fence" in_ex_F)
				(k1 #"x ∈ ex_init G → ex_ord G x = ord_na ∨ ex_ord G x = ord_rlx" (by taut ii h4))
				(a1 #"∀ x (x ∈ ex_init G → ex_ord G x = ord_na ∨ ex_ord G x = ord_rlx)" (!! ax_gen x k1))
				(k2 #"x ∈ ex_F G → at_least_acq (ex_ord G x) ∨ at_least_rel (ex_ord G x)" (by taut ff h4))
				(a2 #"∀ x (x ∈ ex_F G → at_least_acq (ex_ord G x) ∨ at_least_rel (ex_ord G x))" (!! ax_gen x k2))
				(um #"imm_wf_modes G ↔ ∀ x (x ∈ ex_init G → ex_ord G x = ord_na ∨ ex_ord G x = ord_rlx) ∧ ∀ x (x ∈ ex_F G → at_least_acq (ex_ord G x) ∨ at_least_rel (ex_ord G x))" Lbiid)
				(uw #"imm_wf G ↔ ex_wf G ∧ imm_wf_deps G ∧ imm_wf_strong G ∧ imm_wf_modes G" Lbiid)
				(by taut h1 h2 ws us a1 a2 um uw)))
		# --`sw` and `hb`
		(theorem F le_release_at ((G class) (a z set)) #"related (imm_release G) a z → a ∈ raw_barrier G"
			(proof
				(r1 #"related (imm_release G) a z ↔ ∃ v (related (union_class (identity_on (imm_Wrel G)) (compose (identity_on (imm_Frel G)) (ex_po G))) a v ∧ related (imm_rs G) v z)" (!! related_compose v))
				(u1 #"related (union_class (identity_on (imm_Wrel G)) (compose (identity_on (imm_Frel G)) (ex_po G))) a v ↔ related (identity_on (imm_Wrel G)) a v ∨ related (compose (identity_on (imm_Frel G)) (ex_po G)) a v" related_union)
				(i1 #"related (identity_on (imm_Wrel G)) a v ↔ a ∈ imm_Wrel G ∧ a = v" related_identity_on)
				(i2 #"related (compose (identity_on (imm_Frel G)) (ex_po G)) a v ↔ a ∈ imm_Frel G ∧ related (ex_po G) a v" related_identity_compose)
				(bb #"a ∈ raw_barrier G ↔ a ∈ imm_Wrel G ∨ a ∈ imm_Frel G" in_raw_barrier)
				(k1 #"related (union_class (identity_on (imm_Wrel G)) (compose (identity_on (imm_Frel G)) (ex_po G))) a v ∧ related (imm_rs G) v z → a ∈ raw_barrier G" (by taut u1 i1 i2 bb))
				(e1 #"∃ v (related (union_class (identity_on (imm_Wrel G)) (compose (identity_on (imm_Frel G)) (ex_po G))) a v ∧ related (imm_rs G) v z) → a ∈ raw_barrier G" (!! eex v k1))
				(by taut r1 e1)))
		(theorem F le_mid_at ((G class) (z w set) (h1 #"ex_wf G"))
			#"related (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) z w → w ∈ ex_R G"
			(proof
				(m1 #"related (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) z w ↔ related (imm_rfi G) z w ∨ related (compose (optional (ex_po_loc G)) (imm_rfe G)) z w" related_union)
				(m2 #"related (imm_rfi G) z w ↔ related (ex_rf G) z w ∧ related (ex_po G) z w" related_imm_internal)
				(m3 #"related (compose (optional (ex_po_loc G)) (imm_rfe G)) z w ↔ ∃ q (related (optional (ex_po_loc G)) z q ∧ related (imm_rfe G) q w)" (!! related_compose q))
				(m4 #"related (imm_rfe G) q w ↔ related (ex_rf G) q w ∧ ¬ related (ex_po G) q w" related_imm_external)
				(ra #"ex_wf G → related (ex_rf G) z w → (z ∈ ex_W G ∧ w ∈ ex_R G) ∧ (ex_loc G z = ex_loc G w ∧ ex_val G z = ex_val G w)" ex_rf_at)
				(rb #"ex_wf G → related (ex_rf G) q w → (q ∈ ex_W G ∧ w ∈ ex_R G) ∧ (ex_loc G q = ex_loc G w ∧ ex_val G q = ex_val G w)" ex_rf_at)
				(k2 #"related (optional (ex_po_loc G)) z q ∧ related (imm_rfe G) q w → w ∈ ex_R G" (by taut m4 rb h1))
				(e2 #"∃ q (related (optional (ex_po_loc G)) z q ∧ related (imm_rfe G) q w) → w ∈ ex_R G" (!! eex q k2))
				(by taut m1 m2 m3 e2 ra h1)))
		(theorem F le_last_at ((G class) (w b set) (bound r set))
			#"w ∈ ex_R G → related (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G)))) w b → b ∈ imm_Racq G ∨ (b ∈ imm_Facq G ∧ ∃ r (r ∈ ex_R G ∧ related (ex_po G) r b))"
			(proof
				(l1 #"related (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G)))) w b ↔ related (identity_on (imm_Racq G)) w b ∨ related (compose (ex_po G) (identity_on (imm_Facq G))) w b" related_union)
				(l2 #"related (identity_on (imm_Racq G)) w b ↔ w ∈ imm_Racq G ∧ w = b" related_identity_on)
				(l3 #"related (compose (ex_po G) (identity_on (imm_Facq G))) w b ↔ related (ex_po G) w b ∧ b ∈ imm_Facq G" related_compose_identity)
				(c1 #"w = b → (w ∈ imm_Racq G ↔ b ∈ imm_Racq G)" (by congr))
				(xh #"w ∈ ex_R G ∧ related (ex_po G) w b → w ∈ ex_R G ∧ related (ex_po G) w b" Lid)
				(x1 #"w ∈ ex_R G ∧ related (ex_po G) w b → ∃ r (r ∈ ex_R G ∧ related (ex_po G) r b)" (by exi xh w))
				(by taut l1 l2 l3 c1 x1)))
		(theorem F pub le_sw_at ((G class) (a b set) (bound r set) (h1 #"ex_wf G"))
			#"related (imm_sw G) a b → a ∈ raw_barrier G ∧ (b ∈ imm_Racq G ∨ (b ∈ imm_Facq G ∧ ∃ r (r ∈ ex_R G ∧ related (ex_po G) r b)))"
			(proof
				(t1 #"related (imm_sw G) a b ↔ ∃ z (related (imm_release G) a z ∧ related (compose (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G))))) z b)" (!! related_compose z))
				(t2 #"related (compose (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G))))) z b ↔ ∃ w (related (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) z w ∧ related (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G)))) w b)" (!! related_compose w))
				(rl #"related (imm_release G) a z → a ∈ raw_barrier G" le_release_at)
				(md #"related (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) z w → w ∈ ex_R G" (le_mid_at h1))
				(la #"w ∈ ex_R G → related (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G)))) w b → b ∈ imm_Racq G ∨ (b ∈ imm_Facq G ∧ ∃ r (r ∈ ex_R G ∧ related (ex_po G) r b))" (!! le_last_at r))
				(k3 #"related (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) z w ∧ related (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G)))) w b → b ∈ imm_Racq G ∨ (b ∈ imm_Facq G ∧ ∃ r (r ∈ ex_R G ∧ related (ex_po G) r b))" (by taut md la))
				(e3 #"∃ w (related (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) z w ∧ related (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G)))) w b) → b ∈ imm_Racq G ∨ (b ∈ imm_Facq G ∧ ∃ r (r ∈ ex_R G ∧ related (ex_po G) r b))" (!! eex w k3))
				(k4 #"related (imm_release G) a z ∧ related (compose (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G))))) z b → a ∈ raw_barrier G ∧ (b ∈ imm_Racq G ∨ (b ∈ imm_Facq G ∧ ∃ r (r ∈ ex_R G ∧ related (ex_po G) r b)))" (by taut rl t2 e3))
				(e4 #"∃ z (related (imm_release G) a z ∧ related (compose (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G))))) z b) → a ∈ raw_barrier G ∧ (b ∈ imm_Racq G ∨ (b ∈ imm_Facq G ∧ ∃ r (r ∈ ex_R G ∧ related (ex_po G) r b)))" (!! eex z k4))
				(by taut t1 e4)))
		(theorem F pub le_sw_events ((G class) (a b set) (h1 #"ex_wf G")) #"related (imm_sw G) a b → a ∈ ex_E G ∧ b ∈ ex_E G"
			(proof
				(at #"related (imm_sw G) a b → a ∈ raw_barrier G ∧ (b ∈ imm_Racq G ∨ (b ∈ imm_Facq G ∧ ∃ r (r ∈ ex_R G ∧ related (ex_po G) r b)))" (!! le_sw_at r h1))
				(bb #"a ∈ raw_barrier G ↔ a ∈ imm_Wrel G ∨ a ∈ imm_Frel G" in_raw_barrier)
				(m1 #"a ∈ imm_Wrel G ↔ a ∈ ex_W G ∧ at_least_rel (ex_ord G a)" in_imm_Wrel)
				(m2 #"a ∈ imm_Frel G ↔ a ∈ ex_F G ∧ at_least_rel (ex_ord G a)" in_imm_Frel)
				(m3 #"a ∈ ex_W G ↔ a ∈ ex_E G ∧ ex_kind G a = kind_write" in_ex_W)
				(m4 #"a ∈ ex_F G ↔ a ∈ ex_E G ∧ ex_kind G a = kind_fence" in_ex_F)
				(ka #"a ∈ raw_barrier G → a ∈ ex_E G" (by taut bb m1 m2 m3 m4))
				(n1 #"b ∈ imm_Racq G ↔ b ∈ ex_R G ∧ at_least_acq (ex_ord G b)" in_imm_Racq)
				(n2 #"b ∈ imm_Facq G ↔ b ∈ ex_F G ∧ at_least_acq (ex_ord G b)" in_imm_Facq)
				(n3 #"b ∈ ex_R G ↔ b ∈ ex_E G ∧ ex_kind G b = kind_read" in_ex_R)
				(n4 #"b ∈ ex_F G ↔ b ∈ ex_E G ∧ ex_kind G b = kind_fence" in_ex_F)
				(kb #"b ∈ imm_Racq G ∨ b ∈ imm_Facq G → b ∈ ex_E G" (by taut n1 n2 n3 n4))
				(by taut at ka kb)))
		(theorem F pub le_sw_no_to ((G class) (x y set) (c d wff) (h1 #"ex_wf G") (h2 #"d → ¬ y ∈ imm_Racq G") (h3 #"d → ¬ y ∈ imm_Facq G"))
			#"d → c → ¬ related (imm_sw G) x y"
			(proof
				(at #"related (imm_sw G) x y → x ∈ raw_barrier G ∧ (y ∈ imm_Racq G ∨ (y ∈ imm_Facq G ∧ ∃ r (r ∈ ex_R G ∧ related (ex_po G) r y)))" (!! le_sw_at r h1))
				(by taut at h2 h3)))
		(theorem F pub le_sw_no_read ((G B class) (x y set) (bound r set) (c wff) (h1 #"ex_wf G") (h2 #"y = B → ¬ y ∈ imm_Racq G")
				(h3 #"related (ex_po G) r B → ¬ r ∈ ex_R G"))
			#"y = B → c → ¬ related (imm_sw G) x y"
			(proof
				(at #"related (imm_sw G) x y → x ∈ raw_barrier G ∧ (y ∈ imm_Racq G ∨ (y ∈ imm_Facq G ∧ ∃ r (r ∈ ex_R G ∧ related (ex_po G) r y)))" (!! le_sw_at r h1))
				(c1 #"y = B → (related (ex_po G) r y ↔ related (ex_po G) r B)" (by congr))
				(k1 #"r ∈ ex_R G ∧ related (ex_po G) r y → ¬ y = B" (by taut c1 h3))
				(e1 #"∃ r (r ∈ ex_R G ∧ related (ex_po G) r y) → ¬ y = B" (!! eex r k1))
				(by taut at h2 e1)))
		# `sw` from above, by its parts. `le_seen N a`: what `a` stands in `N` to
		(def F local le_seen ((N class) (a set) (dummy v set)) class #"{v | related N a v}")
		(theorem F le_in_seen ((N class) (a b set)) #"b ∈ le_seen N a ↔ related N a b"
			(proof (c #"v = b → (related N a v ↔ related N a b)" (by subst)) (!! in_abs v c)))
		(theorem F le_seen_loc ((G N P class) (a p q set) (bound x y z set)
				(h1 #"related (ex_po G) x y → ex_loc G x = ex_loc G y → y ∈ ex_W G → related P x y")
				(h2 #"related N x y → related P y z → related N x z"))
			#"related N a p → related (optional (ex_po_loc G)) p q → q ∈ ex_W G → related N a q"
			(proof
				(g1 #"∀ x ∀ y (related (ex_po G) x y → ex_loc G x = ex_loc G y → y ∈ ex_W G → related P x y)" (!! ax_gen x (!! ax_gen y h1)))
				(i1 #"T. → (related (ex_po G) p q → ex_loc G p = ex_loc G q → q ∈ ex_W G → related P p q)" (by inst g1 p q))
				(g2 #"∀ x ∀ y ∀ z (related N x y → related P y z → related N x z)" (!! ax_gen x (!! ax_gen y (!! ax_gen z h2))))
				(i2 #"T. → (related N a p → related P p q → related N a q)" (by inst g2 a p q))
				(oo #"related (optional (ex_po_loc G)) p q ↔ p = q ∨ related (ex_po_loc G) p q" related_optional)
				(pl #"related (ex_po_loc G) p q ↔ related (ex_po G) p q ∧ related (ex_same_loc G) p q" related_ex_po_loc)
				(sl #"related (ex_same_loc G) p q ↔ (p ∈ ex_access G ∧ q ∈ ex_access G) ∧ ex_loc G p = ex_loc G q" related_ex_same_loc)
				(cq #"p = q → (related N a p ↔ related N a q)" (by congr))
				(k1 #"related (ex_po_loc G) p q → q ∈ ex_W G → related P p q" (by taut pl sl i1))
				(by taut oo cq k1 i2)))
		(theorem F pub le_rel_self ((R A class) (x set) (h1 #"related R A A")) #"x = A → related R x x"
			(proof
				(c1 #"x = A → (related R x x ↔ related R A A)" (by congr))
				(by taut c1 h1)))
		(theorem F pub le_release_in ((G N P U class) (a b set) (bound x y z set) (h1 #"ex_wf G")
				(h2 #"x ∈ ex_E G → (¬ x ∈ imm_Wrel G ∨ related N x x)")
				(h3 #"related (ex_po G) x y → x ∈ imm_Frel G → y ∈ ex_W G → related N x y")
				(h4 #"related (ex_po G) x y → ex_loc G x = ex_loc G y → y ∈ ex_W G → related P x y")
				(h5 #"related N x y → related P y z → related N x z")
				(h6 #"related (ex_rf G) x y → related (ex_rmw G) y z → related U x z")
				(h7 #"related N x y → related U y z → related N x z"))
			#"related (imm_release G) a b → related N a b"
			(proof
				(r1 #"related (imm_release G) a b ↔ ∃ v (related (union_class (identity_on (imm_Wrel G)) (compose (identity_on (imm_Frel G)) (ex_po G))) a v ∧ related (imm_rs G) v b)" (!! related_compose v))
				(u1 #"related (union_class (identity_on (imm_Wrel G)) (compose (identity_on (imm_Frel G)) (ex_po G))) a v ↔ related (identity_on (imm_Wrel G)) a v ∨ related (compose (identity_on (imm_Frel G)) (ex_po G)) a v" related_union)
				(j1 #"related (identity_on (imm_Wrel G)) a v ↔ a ∈ imm_Wrel G ∧ a = v" related_identity_on)
				(j2 #"related (compose (identity_on (imm_Frel G)) (ex_po G)) a v ↔ a ∈ imm_Frel G ∧ related (ex_po G) a v" related_identity_compose)
				(m1 #"a ∈ imm_Wrel G ↔ a ∈ ex_W G ∧ at_least_rel (ex_ord G a)" in_imm_Wrel)
				(m2 #"a ∈ ex_W G ↔ a ∈ ex_E G ∧ ex_kind G a = kind_write" in_ex_W)
				(g2 #"∀ x (x ∈ ex_E G → (¬ x ∈ imm_Wrel G ∨ related N x x))" (!! ax_gen x h2))
				(i2 #"T. → (a ∈ ex_E G → (¬ a ∈ imm_Wrel G ∨ related N a a))" (by inst g2 a))
				(g3 #"∀ x ∀ y (related (ex_po G) x y → x ∈ imm_Frel G → y ∈ ex_W G → related N x y)" (!! ax_gen x (!! ax_gen y h3)))
				(i3 #"T. → (related (ex_po G) a v → a ∈ imm_Frel G → v ∈ ex_W G → related N a v)" (by inst g3 a v))
				(c0 #"a = v → (related N a a ↔ related N a v)" (by congr))
				(s1 #"related (union_class (identity_on (imm_Wrel G)) (compose (identity_on (imm_Frel G)) (ex_po G))) a v → v ∈ ex_W G → related N a v" (by taut u1 j1 j2 m1 m2 i2 c0 i3))
				(t1 #"related (imm_rs G) v b ↔ related (compose (identity_on (ex_W G)) (compose (ex_po_loc G) (identity_on (ex_W G)))) v b ∨ related (compose (identity_on (ex_W G)) (star (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))))) v b" related_union)
				(t2 #"related (compose (identity_on (ex_W G)) (compose (ex_po_loc G) (identity_on (ex_W G)))) v b ↔ v ∈ ex_W G ∧ related (compose (ex_po_loc G) (identity_on (ex_W G))) v b" related_identity_compose)
				(t3 #"related (compose (ex_po_loc G) (identity_on (ex_W G))) v b ↔ related (ex_po_loc G) v b ∧ b ∈ ex_W G" related_compose_identity)
				(t4 #"related (compose (identity_on (ex_W G)) (star (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))))) v b ↔ v ∈ ex_W G ∧ related (star (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G)))) v b" related_identity_compose)
				(t5 #"related (star (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G)))) v b ↔ reaches (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))) v b" related_star)
				(oo #"related (optional (ex_po_loc G)) v b ↔ v = b ∨ related (ex_po_loc G) v b" related_optional)
				(l1 #"related N a v → related (optional (ex_po_loc G)) v b → b ∈ ex_W G → related N a b" (!! le_seen_loc x y z h4 h5))
				(k1 #"related N a v → related (ex_po_loc G) v b ∧ b ∈ ex_W G → related N a b" (by taut oo l1))
				(w1 #"v ∈ le_seen N a ↔ related N a v" le_in_seen)
				(w2 #"b ∈ le_seen N a ↔ related N a b" le_in_seen)
				(w3 #"p ∈ le_seen N a ↔ related N a p" le_in_seen)
				(w4 #"t ∈ le_seen N a ↔ related N a t" le_in_seen)
				(d1 #"related (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))) p t ↔ ∃ q (related (optional (ex_po_loc G)) p q ∧ related (compose (ex_rf G) (ex_rmw G)) q t)" (!! related_compose q))
				(d2 #"related (compose (ex_rf G) (ex_rmw G)) q t ↔ ∃ r (related (ex_rf G) q r ∧ related (ex_rmw G) r t)" (!! related_compose r))
				(ra #"ex_wf G → related (ex_rf G) q r → (q ∈ ex_W G ∧ r ∈ ex_R G) ∧ (ex_loc G q = ex_loc G r ∧ ex_val G q = ex_val G r)" ex_rf_at)
				(l2 #"related N a p → related (optional (ex_po_loc G)) p q → q ∈ ex_W G → related N a q" (!! le_seen_loc x y z h4 h5))
				(g6 #"∀ x ∀ y ∀ z (related (ex_rf G) x y → related (ex_rmw G) y z → related U x z)" (!! ax_gen x (!! ax_gen y (!! ax_gen z h6))))
				(i6 #"T. → (related (ex_rf G) q r → related (ex_rmw G) r t → related U q t)" (by inst g6 q r t))
				(g7 #"∀ x ∀ y ∀ z (related N x y → related U y z → related N x z)" (!! ax_gen x (!! ax_gen y (!! ax_gen z h7))))
				(i7 #"T. → (related N a q → related U q t → related N a t)" (by inst g7 a q t))
				(e1 #"related (ex_rf G) q r ∧ related (ex_rmw G) r t → (related N a p → related (optional (ex_po_loc G)) p q → related N a t)" (by taut ra h1 l2 i6 i7))
				(x1 #"∃ r (related (ex_rf G) q r ∧ related (ex_rmw G) r t) → (related N a p → related (optional (ex_po_loc G)) p q → related N a t)" (!! eex r e1))
				(e2 #"related (optional (ex_po_loc G)) p q ∧ related (compose (ex_rf G) (ex_rmw G)) q t → (related N a p → related N a t)" (by taut d2 x1))
				(x2 #"∃ q (related (optional (ex_po_loc G)) p q ∧ related (compose (ex_rf G) (ex_rmw G)) q t) → (related N a p → related N a t)" (!! eex q e2))
				(e3 #"p ∈ le_seen N a ∧ related (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))) p t → t ∈ le_seen N a" (by taut d1 x2 w3 w4))
				(g8 #"∀ p ∀ t (p ∈ le_seen N a ∧ related (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))) p t → t ∈ le_seen N a)" (!! ax_gen p (!! ax_gen t e3)))
				(nd #"v ∈ le_seen N a → ∀ p ∀ t (p ∈ le_seen N a ∧ related (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))) p t → t ∈ le_seen N a) → reaches (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))) v b → b ∈ le_seen N a" (!! reaches_induction p t))
				(k2 #"related N a v → reaches (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))) v b → related N a b" (by taut nd g8 w1 w2))
				(k3 #"related (union_class (identity_on (imm_Wrel G)) (compose (identity_on (imm_Frel G)) (ex_po G))) a v ∧ related (imm_rs G) v b → related N a b" (by taut s1 t1 t2 t3 t4 t5 k1 k2))
				(x3 #"∃ v (related (union_class (identity_on (imm_Wrel G)) (compose (identity_on (imm_Frel G)) (ex_po G))) a v ∧ related (imm_rs G) v b) → related N a b" (!! eex v k3))
				(by taut r1 x3)))
		(theorem F pub le_sw_in ((G N P R A H class) (a b set) (bound x y z set) (h1 #"ex_wf G")
				(h2 #"related (imm_release G) x y → related N x y")
				(h3 #"related (ex_po G) x y → ex_loc G x = ex_loc G y → y ∈ ex_W G → related P x y")
				(h4 #"related N x y → related P y z → related N x z")
				(h5 #"related N x y → related (ex_rf G) y z → related R x z")
				(h6 #"related R x y → y ∈ imm_Racq G → related H x y")
				(h7 #"related (ex_po G) x y → y ∈ imm_Facq G → related A x y")
				(h8 #"related R x y → related A y z → related H x z"))
			#"related (imm_sw G) a b → related H a b"
			(proof
				(t1 #"related (imm_sw G) a b ↔ ∃ v (related (imm_release G) a v ∧ related (compose (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G))))) v b)" (!! related_compose v))
				(t2 #"related (compose (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G))))) v b ↔ ∃ w (related (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) v w ∧ related (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G)))) w b)" (!! related_compose w))
				(m1 #"related (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) v w ↔ related (imm_rfi G) v w ∨ related (compose (optional (ex_po_loc G)) (imm_rfe G)) v w" related_union)
				(m2 #"related (imm_rfi G) v w ↔ related (ex_rf G) v w ∧ related (ex_po G) v w" related_imm_internal)
				(m3 #"related (compose (optional (ex_po_loc G)) (imm_rfe G)) v w ↔ ∃ q (related (optional (ex_po_loc G)) v q ∧ related (imm_rfe G) q w)" (!! related_compose q))
				(m4 #"related (imm_rfe G) q w ↔ related (ex_rf G) q w ∧ ¬ related (ex_po G) q w" related_imm_external)
				(ra #"ex_wf G → related (ex_rf G) q w → (q ∈ ex_W G ∧ w ∈ ex_R G) ∧ (ex_loc G q = ex_loc G w ∧ ex_val G q = ex_val G w)" ex_rf_at)
				(l1 #"related N a v → related (optional (ex_po_loc G)) v q → q ∈ ex_W G → related N a q" (!! le_seen_loc x y z h3 h4))
				(g5 #"∀ x ∀ y ∀ z (related N x y → related (ex_rf G) y z → related R x z)" (!! ax_gen x (!! ax_gen y (!! ax_gen z h5))))
				(i5 #"T. → (related N a v → related (ex_rf G) v w → related R a w)" (by inst g5 a v w))
				(i9 #"T. → (related N a q → related (ex_rf G) q w → related R a w)" (by inst g5 a q w))
				(e1 #"related (optional (ex_po_loc G)) v q ∧ related (imm_rfe G) q w → (related N a v → related R a w)" (by taut m4 ra h1 l1 i9))
				(x1 #"∃ q (related (optional (ex_po_loc G)) v q ∧ related (imm_rfe G) q w) → (related N a v → related R a w)" (!! eex q e1))
				(md #"related N a v → related (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) v w → related R a w" (by taut m1 m2 m3 x1 i5))
				(n1 #"related (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G)))) w b ↔ related (identity_on (imm_Racq G)) w b ∨ related (compose (ex_po G) (identity_on (imm_Facq G))) w b" related_union)
				(n2 #"related (identity_on (imm_Racq G)) w b ↔ w ∈ imm_Racq G ∧ w = b" related_identity_on)
				(n3 #"related (compose (ex_po G) (identity_on (imm_Facq G))) w b ↔ related (ex_po G) w b ∧ b ∈ imm_Facq G" related_compose_identity)
				(g6 #"∀ x ∀ y (related R x y → y ∈ imm_Racq G → related H x y)" (!! ax_gen x (!! ax_gen y h6)))
				(i6 #"T. → (related R a w → w ∈ imm_Racq G → related H a w)" (by inst g6 a w))
				(cw #"w = b → (related H a w ↔ related H a b)" (by congr))
				(g7 #"∀ x ∀ y (related (ex_po G) x y → y ∈ imm_Facq G → related A x y)" (!! ax_gen x (!! ax_gen y h7)))
				(i7 #"T. → (related (ex_po G) w b → b ∈ imm_Facq G → related A w b)" (by inst g7 w b))
				(g8 #"∀ x ∀ y ∀ z (related R x y → related A y z → related H x z)" (!! ax_gen x (!! ax_gen y (!! ax_gen z h8))))
				(i8 #"T. → (related R a w → related A w b → related H a b)" (by inst g8 a w b))
				(la #"related R a w → related (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G)))) w b → related H a b" (by taut n1 n2 n3 i6 cw i7 i8))
				(g2 #"∀ x ∀ y (related (imm_release G) x y → related N x y)" (!! ax_gen x (!! ax_gen y h2)))
				(i2 #"T. → (related (imm_release G) a v → related N a v)" (by inst g2 a v))
				(k3 #"related (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) v w ∧ related (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G)))) w b → (related N a v → related H a b)" (by taut md la))
				(x3 #"∃ w (related (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) v w ∧ related (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G)))) w b) → (related N a v → related H a b)" (!! eex w k3))
				(k4 #"related (imm_release G) a v ∧ related (compose (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G))))) v b → related H a b" (by taut i2 t2 x3))
				(x4 #"∃ v (related (imm_release G) a v ∧ related (compose (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G))))) v b) → related H a b" (!! eex v k4))
				(by taut t1 x4)))
		(theorem F pub le_hb ((G H class) (a b set) (bound x y z set) (h1 #"related (ex_po G) x y → related H x y")
				(h2 #"related (imm_sw G) x y → related H x y") (h3 #"related H x y → related H y z → related H x z"))
			#"related (imm_hb G) a b → related H a b"
			(proof
				(uu #"related (union_class (ex_po G) (imm_sw G)) x y ↔ related (ex_po G) x y ∨ related (imm_sw G) x y" related_union)
				(kk #"related (union_class (ex_po G) (imm_sw G)) x y → related H x y" (by taut uu h1 h2))
				(al #"∀ x ∀ y (related (union_class (ex_po G) (imm_sw G)) x y → related H x y)" (!! ax_gen x (!! ax_gen y kk)))
				(t1 #"related H x y ∧ related H y z → related H x z" (by taut h3))
				(t2 #"transitive H" (!! ax_gen x (!! ax_gen y (!! ax_gen z t1))))
				(cl #"∀ x ∀ y (related (union_class (ex_po G) (imm_sw G)) x y → related H x y) → transitive H → related (closure (union_class (ex_po G) (imm_sw G))) a b → related H a b" (!! closure_least_at x y))
				(uh #"related (imm_hb G) a b ↔ related (closure (union_class (ex_po G) (imm_sw G))) a b" Lbiid)
				(by taut al t2 cl uh)))
		# --Coherence and atomicity
		(theorem F pub le_no_eco ((G B A class) (bound z w set) (h1 #"is_set B") (h2 #"is_set A") (h3 #"¬ related (ex_rf G) B A")
				(h4 #"related (ex_mo G) B z → ¬ (z = A ∨ related (ex_rf G) z A)")
				(h5 #"related (ex_rf G) w B → related (ex_mo G) w z → ¬ (z = A ∨ related (ex_rf G) z A)"))
			#"¬ related (imm_eco G) B A"
			(proof
				(k1 #"y = B → x = A → ¬ related (imm_eco G) y x" (!! lg_no_eco z w h3 h4 h5))
				(c1 #"y = B ∧ x = A → (related (imm_eco G) y x ↔ related (imm_eco G) B A)" (by congr))
				(k2 #"x = A → (y = B → ¬ related (imm_eco G) B A)" (by taut k1 c1))
				(k3 #"y = B → ¬ related (imm_eco G) B A" (ax_mp h2 (!! eex x k2)))
				(ax_mp h1 (!! eex y k3))))
		(theorem F pub le_coherent ((G H class) (bound x y set) (h1 #"related (imm_hb G) x y → related H x y")
				(h2 #"related H x y → ¬ y = x ∧ ¬ related (imm_eco G) y x"))
			#"imm_coherent G"
			(proof
				(cc #"related (compose (imm_hb G) (optional (imm_eco G))) u u ↔ ∃ w (related (imm_hb G) u w ∧ related (optional (imm_eco G)) w u)" (!! related_compose w))
				(oo #"related (optional (imm_eco G)) w u ↔ w = u ∨ related (imm_eco G) w u" related_optional)
				(g1 #"∀ x ∀ y (related (imm_hb G) x y → related H x y)" (!! ax_gen x (!! ax_gen y h1)))
				(i1 #"T. → (related (imm_hb G) u w → related H u w)" (by inst g1 u w))
				(g2 #"∀ x ∀ y (related H x y → ¬ y = x ∧ ¬ related (imm_eco G) y x)" (!! ax_gen x (!! ax_gen y h2)))
				(i2 #"T. → (related H u w → ¬ w = u ∧ ¬ related (imm_eco G) w u)" (by inst g2 u w))
				(kk #"related (imm_hb G) u w ∧ related (optional (imm_eco G)) w u → ¬ T." (by taut oo i1 i2))
				(gg #"∃ w (related (imm_hb G) u w ∧ related (optional (imm_eco G)) w u) → ¬ T." (!! eex w kk))
				(nn #"¬ related (compose (imm_hb G) (optional (imm_eco G))) u u" (by taut cc gg))
				(al #"∀ u ¬ related (compose (imm_hb G) (optional (imm_eco G))) u u" (!! ax_gen u nn))
				(ui #"irreflexive (compose (imm_hb G) (optional (imm_eco G))) ↔ ∀ u ¬ related (compose (imm_hb G) (optional (imm_eco G))) u u" Lbiid)
				(uc #"imm_coherent G ↔ irreflexive (compose (imm_hb G) (optional (imm_eco G)))" Lbiid)
				(by taut al ui uc)))
		(theorem F pub le_atomic_case ((G A B class) (x y z w set)
				(h1 #"related (ex_rf G) w A → related (ex_mo G) w z → (¬ related (ex_mo G) z B ∨ related (ex_po G) A z ∨ related (ex_po G) z B)"))
			#"x = A ∧ y = B → related (ex_rf G) w x → related (ex_mo G) w z → (¬ related (ex_mo G) z y ∨ related (ex_po G) x z ∨ related (ex_po G) z y)"
			(proof
				(c1 #"x = A ∧ y = B → (related (ex_rf G) w x ↔ related (ex_rf G) w A)" (by congr))
				(c2 #"x = A ∧ y = B → (related (ex_mo G) z y ↔ related (ex_mo G) z B)" (by congr))
				(c3 #"x = A ∧ y = B → (related (ex_po G) x z ↔ related (ex_po G) A z)" (by congr))
				(c4 #"x = A ∧ y = B → (related (ex_po G) z y ↔ related (ex_po G) z B)" (by congr))
				(by taut c1 c2 c3 c4 h1)))
		(theorem F pub le_atomic ((G class) (bound x y z w set) (h1 #"ex_wf G")
				(h2 #"related (ex_rmw G) x y → related (ex_rf G) w x → related (ex_mo G) w z → (¬ related (ex_mo G) z y ∨ related (ex_po G) x z ∨ related (ex_po G) z y)"))
			#"imm_atomic G"
			(proof
				(ua #"imm_atomic G ↔ inter_class (ex_rmw G) (compose (imm_fre G) (imm_moe G)) = empty_class" Lbiid)
				(ro #"ex_wf G → relation_on (ex_E G) (ex_rmw G)" ex_rmw_on)
				(ri #"relation_on (ex_E G) (ex_rmw G) → relation_on (ex_E G) (inter_class (ex_rmw G) (compose (imm_fre G) (imm_moe G)))" relation_on_inter)
				(ii #"related (inter_class (ex_rmw G) (compose (imm_fre G) (imm_moe G))) x y ↔ related (ex_rmw G) x y ∧ related (compose (imm_fre G) (imm_moe G)) x y" related_inter)
				(cc #"related (compose (imm_fre G) (imm_moe G)) x y ↔ ∃ z (related (imm_fre G) x z ∧ related (imm_moe G) z y)" (!! related_compose z))
				(e1 #"related (imm_fre G) x z ↔ related (ex_fr G) x z ∧ ¬ related (ex_po G) x z" related_imm_external)
				(e2 #"related (imm_moe G) z y ↔ related (ex_mo G) z y ∧ ¬ related (ex_po G) z y" related_imm_external)
				(f1 #"related (ex_fr G) x z ↔ ∃ w (related (ex_rf G) w x ∧ related (ex_mo G) w z)" (!! related_ex_fr w))
				(k1 #"related (ex_rf G) w x ∧ related (ex_mo G) w z → (related (ex_rmw G) x y → ¬ related (ex_mo G) z y ∨ related (ex_po G) x z ∨ related (ex_po G) z y)" (by taut h2))
				(x1 #"∃ w (related (ex_rf G) w x ∧ related (ex_mo G) w z) → (related (ex_rmw G) x y → ¬ related (ex_mo G) z y ∨ related (ex_po G) x z ∨ related (ex_po G) z y)" (!! eex w k1))
				(k2 #"related (imm_fre G) x z ∧ related (imm_moe G) z y → ¬ related (ex_rmw G) x y" (by taut e1 e2 f1 x1))
				(x2 #"∃ z (related (imm_fre G) x z ∧ related (imm_moe G) z y) → ¬ related (ex_rmw G) x y" (!! eex z k2))
				(k3 #"related (inter_class (ex_rmw G) (compose (imm_fre G) (imm_moe G))) x y → related empty_class x y" (by taut ii cc x2))
				(g3 #"∀ x ∀ y (related (inter_class (ex_rmw G) (compose (imm_fre G) (imm_moe G))) x y → related empty_class x y)" (!! ax_gen x (!! ax_gen y k3)))
				(ss #"relation_on (ex_E G) (inter_class (ex_rmw G) (compose (imm_fre G) (imm_moe G))) → ∀ x ∀ y (related (inter_class (ex_rmw G) (compose (imm_fre G) (imm_moe G))) x y → related empty_class x y) → inter_class (ex_rmw G) (compose (imm_fre G) (imm_moe G)) ⊆ empty_class" (!! sub_of_related x y))
				(ze #"inter_class (ex_rmw G) (compose (imm_fre G) (imm_moe G)) ⊆ empty_class → inter_class (ex_rmw G) (compose (imm_fre G) (imm_moe G)) = empty_class" sub_empty)
				(by taut ua ro ri h1 g3 ss ze)))
		# --The parts of `ar`
		(theorem F pub le_no_bob ((G class) (x y set) (c d wff) (h1 #"d → ¬ y ∈ imm_Wrel G") (h2 #"c → ¬ x ∈ imm_Racq G") (h3 #"d → ¬ y ∈ ex_F G")
				(h4 #"c → ¬ x ∈ ex_F G") (h5 #"d → c → (¬ x ∈ imm_Wrel G ∨ ¬ y ∈ ex_W G ∨ ¬ ex_loc G x = ex_loc G y)"))
			#"d → c → ¬ related (imm_bob G) x y"
			(proof
				(bb #"related (imm_bob G) x y ↔ (related (ex_po G) x y ∧ y ∈ imm_Wrel G) ∨ (x ∈ imm_Racq G ∧ related (ex_po G) x y) ∨ (related (ex_po G) x y ∧ y ∈ ex_F G) ∨ (x ∈ ex_F G ∧ related (ex_po G) x y) ∨ (x ∈ imm_Wrel G ∧ (related (ex_po_loc G) x y ∧ y ∈ ex_W G))" related_imm_bob)
				(pl #"related (ex_po_loc G) x y ↔ related (ex_po G) x y ∧ related (ex_same_loc G) x y" related_ex_po_loc)
				(sl #"related (ex_same_loc G) x y ↔ (x ∈ ex_access G ∧ y ∈ ex_access G) ∧ ex_loc G x = ex_loc G y" related_ex_same_loc)
				(by taut bb pl sl h1 h2 h3 h4 h5)))
		(theorem F pub le_ppo ((G P class) (a b set) (bound x y z set) (h1 #"related (imm_data G) x y → related P x y")
				(h2 #"related (imm_ctrl G) x y → related P x y")
				(h3 #"related (imm_addr G) x y → related P x y ∧ (related (ex_po G) y z → related P x z)") (h4 #"related (imm_casdep G) x y → related P x y")
				(h5 #"related (ex_po G) x y → x ∈ ex_Rex G → related P x y") (h6 #"related (ex_rf G) x y → related (ex_po G) x y → related P x y")
				(h7 #"related P x y → related P y z → related P x z"))
			#"related (imm_ppo G) a b → a ∈ ex_R G ∧ (related P a b ∧ b ∈ ex_W G)"
			(proof
				(pp #"related (imm_ppo G) a b ↔ a ∈ ex_R G ∧ (related (closure (union_class (imm_deps G) (imm_rfi G))) a b ∧ b ∈ ex_W G)" related_imm_ppo)
				(uu #"related (union_class (imm_deps G) (imm_rfi G)) x y ↔ related (imm_deps G) x y ∨ related (imm_rfi G) x y" related_union)
				(ri #"related (imm_rfi G) x y ↔ related (ex_rf G) x y ∧ related (ex_po G) x y" related_imm_internal)
				(u1 #"related (imm_deps G) x y ↔ related (union_class (union_class (union_class (imm_data G) (imm_ctrl G)) (compose (imm_addr G) (optional (ex_po G)))) (imm_casdep G)) x y ∨ related (compose (identity_on (ex_Rex G)) (ex_po G)) x y" related_union)
				(u2 #"related (union_class (union_class (union_class (imm_data G) (imm_ctrl G)) (compose (imm_addr G) (optional (ex_po G)))) (imm_casdep G)) x y ↔ related (union_class (union_class (imm_data G) (imm_ctrl G)) (compose (imm_addr G) (optional (ex_po G)))) x y ∨ related (imm_casdep G) x y" related_union)
				(u3 #"related (union_class (union_class (imm_data G) (imm_ctrl G)) (compose (imm_addr G) (optional (ex_po G)))) x y ↔ related (union_class (imm_data G) (imm_ctrl G)) x y ∨ related (compose (imm_addr G) (optional (ex_po G))) x y" related_union)
				(u4 #"related (union_class (imm_data G) (imm_ctrl G)) x y ↔ related (imm_data G) x y ∨ related (imm_ctrl G) x y" related_union)
				(p5 #"related (compose (identity_on (ex_Rex G)) (ex_po G)) x y ↔ x ∈ ex_Rex G ∧ related (ex_po G) x y" related_identity_compose)
				(ca #"related (compose (imm_addr G) (optional (ex_po G))) x y ↔ ∃ w (related (imm_addr G) x w ∧ related (optional (ex_po G)) w y)" (!! related_compose w))
				(oo #"related (optional (ex_po G)) w y ↔ w = y ∨ related (ex_po G) w y" related_optional)
				(g3 #"∀ x ∀ y ∀ z (related (imm_addr G) x y → related P x y ∧ (related (ex_po G) y z → related P x z))" (!! ax_gen x (!! ax_gen y (!! ax_gen z h3))))
				(j3 #"T. → (related (imm_addr G) m w → related P m w ∧ (related (ex_po G) w n → related P m n))" (by inst g3 m w n))
				(j4 #"related (imm_addr G) m w → related P m w ∧ (related (ex_po G) w n → related P m n)" (by taut j3))
				(g4 #"∀ m ∀ n (related (imm_addr G) m w → related P m w ∧ (related (ex_po G) w n → related P m n))" (!! ax_gen m (!! ax_gen n j4)))
				(i3 #"T. → (related (imm_addr G) x w → related P x w ∧ (related (ex_po G) w y → related P x y))" (by inst g4 x y))
				(cw #"w = y → (related P x w ↔ related P x y)" (by congr))
				(ka #"related (imm_addr G) x w ∧ related (optional (ex_po G)) w y → related P x y" (by taut i3 oo cw))
				(ea #"∃ w (related (imm_addr G) x w ∧ related (optional (ex_po G)) w y) → related P x y" (!! eex w ka))
				(d3 #"related (union_class (union_class (union_class (imm_data G) (imm_ctrl G)) (compose (imm_addr G) (optional (ex_po G)))) (imm_casdep G)) x y → related P x y" (by taut u2 u3 u4 h1 h2 ca ea h4))
				(dd #"related (imm_deps G) x y → related P x y" (by taut u1 d3 p5 h5))
				(st #"related (union_class (imm_deps G) (imm_rfi G)) x y → related P x y" (by taut uu ri dd h6))
				(al #"∀ x ∀ y (related (union_class (imm_deps G) (imm_rfi G)) x y → related P x y)" (!! ax_gen x (!! ax_gen y st)))
				(t1 #"related P x y ∧ related P y z → related P x z" (by taut h7))
				(t2 #"transitive P" (!! ax_gen x (!! ax_gen y (!! ax_gen z t1))))
				(cl #"∀ x ∀ y (related (union_class (imm_deps G) (imm_rfi G)) x y → related P x y) → transitive P → related (closure (union_class (imm_deps G) (imm_rfi G))) a b → related P a b" (!! closure_least_at x y))
				(by taut pp al t2 cl)))
		(theorem F pub le_ppo_in ((P T class) (x y set) (s p q wff) (h1 #"s → p ∧ (related P x y ∧ q)") (h2 #"related P x y → p → q → related T x y"))
			#"s → related T x y" (proof (by taut h1 h2)))
		(theorem F pub le_no_detour ((G A B class) (x y set) (bound z set)
				(h1 #"related (ex_mo G) A z → (¬ related (ex_rf G) z B ∨ related (ex_po G) A z ∨ related (ex_po G) z B)"))
			#"y = B → x = A → ¬ related (compose (imm_moe G) (imm_rfe G)) x y"
			(proof
				(cc #"related (compose (imm_moe G) (imm_rfe G)) x y ↔ ∃ z (related (imm_moe G) x z ∧ related (imm_rfe G) z y)" (!! related_compose z))
				(e1 #"related (imm_moe G) x z ↔ related (ex_mo G) x z ∧ ¬ related (ex_po G) x z" related_imm_external)
				(e2 #"related (imm_rfe G) z y ↔ related (ex_rf G) z y ∧ ¬ related (ex_po G) z y" related_imm_external)
				(c1 #"y = B ∧ x = A → (related (ex_mo G) x z ↔ related (ex_mo G) A z)" (by congr))
				(c2 #"y = B ∧ x = A → (related (ex_rf G) z y ↔ related (ex_rf G) z B)" (by congr))
				(c3 #"y = B ∧ x = A → (related (ex_po G) x z ↔ related (ex_po G) A z)" (by congr))
				(c4 #"y = B ∧ x = A → (related (ex_po G) z y ↔ related (ex_po G) z B)" (by congr))
				(k1 #"related (imm_moe G) x z ∧ related (imm_rfe G) z y → ¬ (y = B ∧ x = A)" (by taut e1 e2 c1 c2 c3 c4 h1))
				(x1 #"∃ z (related (imm_moe G) x z ∧ related (imm_rfe G) z y) → ¬ (y = B ∧ x = A)" (!! eex z k1))
				(by taut cc x1)))
		(theorem F pub le_psc_at ((G class) (a b set)) #"related (imm_psc G) a b → a ∈ imm_Fsc G ∧ b ∈ imm_Fsc G"
			(proof
				(p1 #"related (imm_psc G) a b ↔ a ∈ imm_Fsc G ∧ related (compose (imm_hb G) (compose (imm_eco G) (compose (imm_hb G) (identity_on (imm_Fsc G))))) a b" related_identity_compose)
				(c2 #"related (compose (imm_hb G) (compose (imm_eco G) (compose (imm_hb G) (identity_on (imm_Fsc G))))) a b ↔ ∃ u (related (imm_hb G) a u ∧ related (compose (imm_eco G) (compose (imm_hb G) (identity_on (imm_Fsc G)))) u b)" (!! related_compose u))
				(c3 #"related (compose (imm_eco G) (compose (imm_hb G) (identity_on (imm_Fsc G)))) u b ↔ ∃ v (related (imm_eco G) u v ∧ related (compose (imm_hb G) (identity_on (imm_Fsc G))) v b)" (!! related_compose v))
				(p4 #"related (compose (imm_hb G) (identity_on (imm_Fsc G))) v b ↔ related (imm_hb G) v b ∧ b ∈ imm_Fsc G" related_compose_identity)
				(k3 #"related (imm_eco G) u v ∧ related (compose (imm_hb G) (identity_on (imm_Fsc G))) v b → b ∈ imm_Fsc G" (by taut p4))
				(e3 #"∃ v (related (imm_eco G) u v ∧ related (compose (imm_hb G) (identity_on (imm_Fsc G))) v b) → b ∈ imm_Fsc G" (!! eex v k3))
				(k2 #"related (imm_hb G) a u ∧ related (compose (imm_eco G) (compose (imm_hb G) (identity_on (imm_Fsc G)))) u b → b ∈ imm_Fsc G" (by taut c3 e3))
				(e2 #"∃ u (related (imm_hb G) a u ∧ related (compose (imm_eco G) (compose (imm_hb G) (identity_on (imm_Fsc G)))) u b) → b ∈ imm_Fsc G" (!! eex u k2))
				(by taut p1 c2 e2)))
		(theorem F pub le_psc_events ((G class) (a b set)) #"related (imm_psc G) a b → a ∈ ex_E G ∧ b ∈ ex_E G"
			(proof
				(at #"related (imm_psc G) a b → a ∈ imm_Fsc G ∧ b ∈ imm_Fsc G" le_psc_at)
				(m1 #"a ∈ imm_Fsc G ↔ a ∈ ex_F G ∧ ex_ord G a = ord_sc" in_imm_Fsc)
				(m2 #"a ∈ ex_F G ↔ a ∈ ex_E G ∧ ex_kind G a = kind_fence" in_ex_F)
				(n1 #"b ∈ imm_Fsc G ↔ b ∈ ex_F G ∧ ex_ord G b = ord_sc" in_imm_Fsc)
				(n2 #"b ∈ ex_F G ↔ b ∈ ex_E G ∧ ex_kind G b = kind_fence" in_ex_F)
				(by taut at m1 m2 n1 n2)))
		(theorem F pub le_psc_u ((G U class) (u v set) (p wff) (h1 #"p → ¬ related (imm_eco G) U v")) #"u = U → p → ¬ related (imm_eco G) u v"
			(proof
				(c1 #"u = U → (related (imm_eco G) u v ↔ related (imm_eco G) U v)" (by congr))
				(by taut c1 h1)))
		(theorem F pub le_no_psc ((G H A B class) (x y set) (bound u v set) (h1 #"related (imm_hb G) u v → related H u v")
				(h2 #"related H A u → related H v B → ¬ related (imm_eco G) u v"))
			#"y = B → x = A → ¬ related (imm_psc G) x y"
			(proof
				(p1 #"related (imm_psc G) x y ↔ x ∈ imm_Fsc G ∧ related (compose (imm_hb G) (compose (imm_eco G) (compose (imm_hb G) (identity_on (imm_Fsc G))))) x y" related_identity_compose)
				(c2 #"related (compose (imm_hb G) (compose (imm_eco G) (compose (imm_hb G) (identity_on (imm_Fsc G))))) x y ↔ ∃ s (related (imm_hb G) x s ∧ related (compose (imm_eco G) (compose (imm_hb G) (identity_on (imm_Fsc G)))) s y)" (!! related_compose s))
				(c3 #"related (compose (imm_eco G) (compose (imm_hb G) (identity_on (imm_Fsc G)))) s y ↔ ∃ t (related (imm_eco G) s t ∧ related (compose (imm_hb G) (identity_on (imm_Fsc G))) t y)" (!! related_compose t))
				(p4 #"related (compose (imm_hb G) (identity_on (imm_Fsc G))) t y ↔ related (imm_hb G) t y ∧ y ∈ imm_Fsc G" related_compose_identity)
				(g1 #"∀ u ∀ v (related (imm_hb G) u v → related H u v)" (!! ax_gen u (!! ax_gen v h1)))
				(i1 #"T. → (related (imm_hb G) x s → related H x s)" (by inst g1 x s))
				(i2 #"T. → (related (imm_hb G) t y → related H t y)" (by inst g1 t y))
				(g2 #"∀ u ∀ v (related H A u → related H v B → ¬ related (imm_eco G) u v)" (!! ax_gen u (!! ax_gen v h2)))
				(i3 #"T. → (related H A s → related H t B → ¬ related (imm_eco G) s t)" (by inst g2 s t))
				(d1 #"y = B ∧ x = A → (related H x s ↔ related H A s)" (by congr))
				(d2 #"y = B ∧ x = A → (related H t y ↔ related H t B)" (by congr))
				(k3 #"related (imm_eco G) s t ∧ related (compose (imm_hb G) (identity_on (imm_Fsc G))) t y → (related (imm_hb G) x s → ¬ (y = B ∧ x = A))" (by taut p4 i1 i2 i3 d1 d2))
				(e3 #"∃ t (related (imm_eco G) s t ∧ related (compose (imm_hb G) (identity_on (imm_Fsc G))) t y) → (related (imm_hb G) x s → ¬ (y = B ∧ x = A))" (!! eex t k3))
				(k2 #"related (imm_hb G) x s ∧ related (compose (imm_eco G) (compose (imm_hb G) (identity_on (imm_Fsc G)))) s y → ¬ (y = B ∧ x = A)" (by taut c3 e3))
				(e2 #"∃ s (related (imm_hb G) x s ∧ related (compose (imm_eco G) (compose (imm_hb G) (identity_on (imm_Fsc G)))) s y) → ¬ (y = B ∧ x = A)" (!! eex s k2))
				(by taut p1 c2 e2)))
		(theorem F pub le_ar ((G T class) (x y set) (h1 #"related (ex_rf G) x y → ¬ related (ex_po G) x y → related T x y")
				(h2 #"related (ex_po G) x y → related (imm_bob G) x y → related T x y") (h3 #"related (imm_ppo G) x y → related T x y")
				(h4 #"related (ex_po G) x y → related (compose (imm_moe G) (imm_rfe G)) x y → related T x y")
				(h5 #"related (imm_psc G) x y → related T x y") (h6 #"imm_Wstrong G = empty_class"))
			#"related (imm_ar G) x y → related T x y"
			(proof
				(u5 #"related (imm_ar G) x y ↔ related (union_class (union_class (union_class (union_class (imm_rfe G) (imm_bob G)) (imm_ppo G)) (imm_detour G)) (imm_psc G)) x y ∨ related (compose (identity_on (imm_Wstrong G)) (compose (ex_po G) (identity_on (ex_W G)))) x y" related_union)
				(u4 #"related (union_class (union_class (union_class (union_class (imm_rfe G) (imm_bob G)) (imm_ppo G)) (imm_detour G)) (imm_psc G)) x y ↔ related (union_class (union_class (union_class (imm_rfe G) (imm_bob G)) (imm_ppo G)) (imm_detour G)) x y ∨ related (imm_psc G) x y" related_union)
				(u3 #"related (union_class (union_class (union_class (imm_rfe G) (imm_bob G)) (imm_ppo G)) (imm_detour G)) x y ↔ related (union_class (union_class (imm_rfe G) (imm_bob G)) (imm_ppo G)) x y ∨ related (imm_detour G) x y" related_union)
				(u2 #"related (union_class (union_class (imm_rfe G) (imm_bob G)) (imm_ppo G)) x y ↔ related (union_class (imm_rfe G) (imm_bob G)) x y ∨ related (imm_ppo G) x y" related_union)
				(u1 #"related (union_class (imm_rfe G) (imm_bob G)) x y ↔ related (imm_rfe G) x y ∨ related (imm_bob G) x y" related_union)
				(e1 #"related (imm_rfe G) x y ↔ related (ex_rf G) x y ∧ ¬ related (ex_po G) x y" related_imm_external)
				(bb #"related (imm_bob G) x y ↔ (related (ex_po G) x y ∧ y ∈ imm_Wrel G) ∨ (x ∈ imm_Racq G ∧ related (ex_po G) x y) ∨ (related (ex_po G) x y ∧ y ∈ ex_F G) ∨ (x ∈ ex_F G ∧ related (ex_po G) x y) ∨ (x ∈ imm_Wrel G ∧ (related (ex_po_loc G) x y ∧ y ∈ ex_W G))" related_imm_bob)
				(pl #"related (ex_po_loc G) x y ↔ related (ex_po G) x y ∧ related (ex_same_loc G) x y" related_ex_po_loc)
				(q2 #"related (imm_bob G) x y → related T x y" (by taut bb pl h2))
				(w1 #"related (union_class (imm_rfe G) (imm_bob G)) x y → related T x y" (by taut u1 e1 h1 q2))
				(w2 #"related (union_class (union_class (imm_rfe G) (imm_bob G)) (imm_ppo G)) x y → related T x y" (by taut u2 w1 h3))
				(dt #"related (imm_detour G) x y ↔ related (compose (imm_moe G) (imm_rfe G)) x y ∧ related (ex_po G) x y" related_inter)
				(w3 #"related (union_class (union_class (union_class (imm_rfe G) (imm_bob G)) (imm_ppo G)) (imm_detour G)) x y → related T x y" (by taut u3 w2 dt h4))
				(w4 #"related (union_class (union_class (union_class (union_class (imm_rfe G) (imm_bob G)) (imm_ppo G)) (imm_detour G)) (imm_psc G)) x y → related T x y" (by taut u4 w3 h5))
				(p6 #"related (compose (identity_on (imm_Wstrong G)) (compose (ex_po G) (identity_on (ex_W G)))) x y ↔ x ∈ imm_Wstrong G ∧ related (compose (ex_po G) (identity_on (ex_W G))) x y" related_identity_compose)
				(ni #"imm_Wstrong G = empty_class → ¬ x ∈ imm_Wstrong G" pl_not_in)
				(by taut u5 w4 p6 ni h6)))
		(theorem F pub le_acyclic ((G T class) (bound x y z set) (h1 #"related (imm_ar G) x y → related T x y")
				(h2 #"related T x x → ¬ related T x x") (h3 #"related T x y → related T y z → related T x z"))
			#"acyclic (imm_ar G)"
			(proof
				(al #"∀ x ∀ y (related (imm_ar G) x y → related T x y)" (!! ax_gen x (!! ax_gen y h1)))
				(t1 #"related T x y ∧ related T y z → related T x z" (by taut h3))
				(t2 #"transitive T" (!! ax_gen x (!! ax_gen y (!! ax_gen z t1))))
				(cl #"∀ x ∀ y (related (imm_ar G) x y → related T x y) → transitive T → related (closure (imm_ar G)) u u → related T u u" (!! closure_least_at x y))
				(g2 #"∀ x (related T x x → ¬ related T x x)" (!! ax_gen x h2))
				(i2 #"T. → (related T u u → ¬ related T u u)" (by inst g2 u))
				(nn #"¬ related (closure (imm_ar G)) u u" (by taut al t2 cl i2))
				(a2 #"∀ u ¬ related (closure (imm_ar G)) u u" (!! ax_gen u nn))
				(ui #"irreflexive (closure (imm_ar G)) ↔ ∀ u ¬ related (closure (imm_ar G)) u u" Lbiid)
				(ua #"acyclic (imm_ar G) ↔ irreflexive (closure (imm_ar G))" Lbiid)
				(by taut a2 ui ua)))
		# --Publication
		(theorem F pub le_pub_at ((G C A class) (x z set) (bound w set) (h1 #"¬ related (ex_mo G) C A")
				(h2 #"related (ex_rf G) w C → ¬ related (ex_mo G) w A"))
			#"z = C → x = A → ¬ related (ex_mo G) z x ∧ ¬ related (ex_fr G) z x"
			(proof
				(f1 #"related (ex_fr G) z x ↔ ∃ w (related (ex_rf G) w z ∧ related (ex_mo G) w x)" (!! related_ex_fr w))
				(c1 #"z = C ∧ x = A → (related (ex_mo G) z x ↔ related (ex_mo G) C A)" (by congr))
				(c2 #"z = C ∧ x = A → (related (ex_rf G) w z ↔ related (ex_rf G) w C)" (by congr))
				(c3 #"z = C ∧ x = A → (related (ex_mo G) w x ↔ related (ex_mo G) w A)" (by congr))
				(k1 #"related (ex_rf G) w z ∧ related (ex_mo G) w x → ¬ (z = C ∧ x = A)" (by taut c2 c3 h2))
				(x1 #"∃ w (related (ex_rf G) w z ∧ related (ex_mo G) w x) → ¬ (z = C ∧ x = A)" (!! eex w k1))
				(by taut f1 c1 x1 h1)))
		(theorem F pub le_pub_case ((Q A B class) (x y z set) (s t r wff) (h1 #"z = B → x = A → r") (h2 #"related Q B z → x = A → r"))
			#"x = A ∧ y = B → s → t → (z = y ∨ related Q y z) → r"
			(proof
				(c1 #"x = A ∧ y = B → (z = y ↔ z = B)" (by congr))
				(c2 #"x = A ∧ y = B → (related Q y z ↔ related Q B z)" (by congr))
				(by taut c1 c2 h1 h2)))
		(theorem F pub le_publication ((G Q class) (bound x y z set) (h1 #"ex_wf G") (h2 #"related (imm_ar G) x y → related Q x y")
				(h3 #"related (imm_addr G) x y → related Q x y") (h4 #"related Q x y → related Q y z → related Q x z")
				(h5 #"related (ex_po G) x y → x ∈ ex_W G → y ∈ raw_barrier G → (z = y ∨ related Q y z) → ¬ related (ex_mo G) z x ∧ ¬ related (ex_fr G) z x"))
			#"raw_publication G"
			(proof
				(p1 #"related (compose (identity_on (ex_W G)) (compose (ex_po G) (compose (identity_on (raw_barrier G)) (compose (star (union_class (imm_ar G) (imm_addr G))) (ex_eco G))))) u u ↔ u ∈ ex_W G ∧ related (compose (ex_po G) (compose (identity_on (raw_barrier G)) (compose (star (union_class (imm_ar G) (imm_addr G))) (ex_eco G)))) u u" related_identity_compose)
				(c2 #"related (compose (ex_po G) (compose (identity_on (raw_barrier G)) (compose (star (union_class (imm_ar G) (imm_addr G))) (ex_eco G)))) u u ↔ ∃ w (related (ex_po G) u w ∧ related (compose (identity_on (raw_barrier G)) (compose (star (union_class (imm_ar G) (imm_addr G))) (ex_eco G))) w u)" (!! related_compose w))
				(p3 #"related (compose (identity_on (raw_barrier G)) (compose (star (union_class (imm_ar G) (imm_addr G))) (ex_eco G))) w u ↔ w ∈ raw_barrier G ∧ related (compose (star (union_class (imm_ar G) (imm_addr G))) (ex_eco G)) w u" related_identity_compose)
				(c4 #"related (compose (star (union_class (imm_ar G) (imm_addr G))) (ex_eco G)) w u ↔ ∃ v (related (star (union_class (imm_ar G) (imm_addr G))) w v ∧ related (ex_eco G) v u)" (!! related_compose v))
				(uq #"related (union_class (imm_ar G) (imm_addr G)) x y ↔ related (imm_ar G) x y ∨ related (imm_addr G) x y" related_union)
				(r0 #"T. → related (union_class (imm_ar G) (imm_addr G)) x y → x = y ∨ related Q x y" (by taut uq h2 h3))
				(t1 #"related Q x y ∧ related Q y z → related Q x z" (by taut h4))
				(t2 #"transitive Q" (!! ax_gen x (!! ax_gen y (!! ax_gen z t1))))
				(t0 #"T. → transitive Q" (by taut t2))
				(ws #"T. → related (star (union_class (imm_ar G) (imm_addr G))) w v → w = v ∨ related Q w v" (!! within_star x y t0 r0))
				(sy #"w = v → v = w" Teqcom)
				(ew #"ex_wf G → u ∈ ex_W G → related (ex_eco G) v u → related (ex_mo G) v u ∨ related (ex_fr G) v u" ex_eco_into_write)
				(g5 #"∀ x ∀ y ∀ z (related (ex_po G) x y → x ∈ ex_W G → y ∈ raw_barrier G → (z = y ∨ related Q y z) → ¬ related (ex_mo G) z x ∧ ¬ related (ex_fr G) z x)" (!! ax_gen x (!! ax_gen y (!! ax_gen z h5))))
				(i5 #"T. → (related (ex_po G) u w → u ∈ ex_W G → w ∈ raw_barrier G → (v = w ∨ related Q w v) → ¬ related (ex_mo G) v u ∧ ¬ related (ex_fr G) v u)" (by inst g5 u w v))
				(k4 #"related (star (union_class (imm_ar G) (imm_addr G))) w v ∧ related (ex_eco G) v u → ¬ (u ∈ ex_W G ∧ (related (ex_po G) u w ∧ w ∈ raw_barrier G))" (by taut ws sy ew h1 i5))
				(e4 #"∃ v (related (star (union_class (imm_ar G) (imm_addr G))) w v ∧ related (ex_eco G) v u) → ¬ (u ∈ ex_W G ∧ (related (ex_po G) u w ∧ w ∈ raw_barrier G))" (!! eex v k4))
				(k2 #"related (ex_po G) u w ∧ related (compose (identity_on (raw_barrier G)) (compose (star (union_class (imm_ar G) (imm_addr G))) (ex_eco G))) w u → ¬ u ∈ ex_W G" (by taut p3 c4 e4))
				(e2 #"∃ w (related (ex_po G) u w ∧ related (compose (identity_on (raw_barrier G)) (compose (star (union_class (imm_ar G) (imm_addr G))) (ex_eco G))) w u) → ¬ u ∈ ex_W G" (!! eex w k2))
				(nn #"¬ related (compose (identity_on (ex_W G)) (compose (ex_po G) (compose (identity_on (raw_barrier G)) (compose (star (union_class (imm_ar G) (imm_addr G))) (ex_eco G))))) u u" (by taut p1 c2 e2))
				(al #"∀ u ¬ related (compose (identity_on (ex_W G)) (compose (ex_po G) (compose (identity_on (raw_barrier G)) (compose (star (union_class (imm_ar G) (imm_addr G))) (ex_eco G))))) u u" (!! ax_gen u nn))
				(ui #"irreflexive (compose (identity_on (ex_W G)) (compose (ex_po G) (compose (identity_on (raw_barrier G)) (compose (star (union_class (imm_ar G) (imm_addr G))) (ex_eco G))))) ↔ ∀ u ¬ related (compose (identity_on (ex_W G)) (compose (ex_po G) (compose (identity_on (raw_barrier G)) (compose (star (union_class (imm_ar G) (imm_addr G))) (ex_eco G))))) u u" Lbiid)
				(up #"raw_publication G ↔ irreflexive (compose (identity_on (ex_W G)) (compose (ex_po G) (compose (identity_on (raw_barrier G)) (compose (star (union_class (imm_ar G) (imm_addr G))) (ex_eco G)))))" Lbiid)
				(by taut al ui up)))
		# --Races
		(theorem F pub le_no_race ((G class) (x y set) (c d wff)
				(h1 #"d → c → (x = y ∨ ¬ x ∈ ex_access G ∨ ¬ y ∈ ex_access G ∨ ¬ ex_loc G x = ex_loc G y ∨ (¬ x ∈ ex_W G ∧ ¬ y ∈ ex_W G) ∨ (¬ ex_ord G x = ord_na ∧ ¬ ex_ord G y = ord_na) ∨ related (imm_hb G) x y ∨ related (imm_hb G) y x)"))
			#"d → c → ¬ ex_race G (imm_hb G) x y"
			(proof
				(rc #"ex_race G (imm_hb G) x y ↔ (x ∈ ex_access G ∧ y ∈ ex_access G) ∧ ¬ x = y ∧ ex_loc G x = ex_loc G y ∧ (x ∈ ex_W G ∨ y ∈ ex_W G) ∧ (ex_ord G x = ord_na ∨ ex_ord G y = ord_na) ∧ ¬ related (imm_hb G) x y ∧ ¬ related (imm_hb G) y x" Lbiid)
				(by taut rc h1)))
		(theorem F pub le_no_ub ((G class) (bound x y set) (h1 #"x ∈ ex_E G → y ∈ ex_E G → ¬ ex_race G (imm_hb G) x y")) #"¬ raw_ub G"
			(proof
				(ub #"raw_ub G ↔ raw_consistent G ∧ racy G (imm_hb G)" Lbiid)
				(rc #"ex_race G (imm_hb G) u v ↔ (u ∈ ex_access G ∧ v ∈ ex_access G) ∧ ¬ u = v ∧ ex_loc G u = ex_loc G v ∧ (u ∈ ex_W G ∨ v ∈ ex_W G) ∧ (ex_ord G u = ord_na ∨ ex_ord G v = ord_na) ∧ ¬ related (imm_hb G) u v ∧ ¬ related (imm_hb G) v u" Lbiid)
				(sb #"ex_access G ⊆ ex_E G" ex_access_sub)
				(m1 #"ex_access G ⊆ ex_E G → u ∈ ex_access G → u ∈ ex_E G" sub_mem)
				(m2 #"ex_access G ⊆ ex_E G → v ∈ ex_access G → v ∈ ex_E G" sub_mem)
				(g1 #"∀ x ∀ y (x ∈ ex_E G → y ∈ ex_E G → ¬ ex_race G (imm_hb G) x y)" (!! ax_gen x (!! ax_gen y h1)))
				(i1 #"T. → (u ∈ ex_E G → v ∈ ex_E G → ¬ ex_race G (imm_hb G) u v)" (by inst g1 u v))
				(k1 #"ex_race G (imm_hb G) u v → ¬ T." (by taut rc sb m1 m2 i1))
				(k2 #"∃ u ∃ v ex_race G (imm_hb G) u v → ¬ T." (!! eex u (!! eex v k1)))
				(dr #"racy G (imm_hb G) ↔ ∃ u ∃ v ex_race G (imm_hb G) u v" Lbiid)
				(by taut ub k2 dr)))
		(theorem F pub le_hb_po ((G A B class) (x y set) (h1 #"related (ex_po G) A B")) #"y = B → x = A → related (imm_hb G) x y"
			(proof
				(c1 #"y = B ∧ x = A → (related (ex_po G) x y ↔ related (ex_po G) A B)" (by congr))
				(p1 #"related (ex_po G) x y → related (imm_hb G) x y" imm_hb_po)
				(by taut c1 p1 h1)))
		(theorem F pub le_hb_sw ((G class) (x y set) (c d wff) (h1 #"c → x ∈ imm_Wrel G") (h2 #"d → y ∈ imm_Racq G")
				(h3 #"d → c → related (ex_rf G) x y"))
			#"d → c → related (imm_hb G) x y"
			(proof
				(s1 #"x ∈ imm_Wrel G ∧ related (ex_rf G) x y ∧ y ∈ imm_Racq G → related (imm_sw G) x y" lr_sw)
				(sh #"imm_sw G ⊆ imm_hb G" imm_sw_sub_hb)
				(sr #"imm_sw G ⊆ imm_hb G → related (imm_sw G) x y → related (imm_hb G) x y" related_sub)
				(by taut s1 sh sr h1 h2 h3)))
		(theorem F pub le_hb_then ((G M class) (x y set) (bound z set) (c d wff) (h1 #"is_set M") (h2 #"z = M → c → related (imm_hb G) x z")
				(h3 #"d → z = M → related (imm_hb G) z y"))
			#"d → c → related (imm_hb G) x y"
			(proof
				(t1 #"related (imm_hb G) x z ∧ related (imm_hb G) z y → related (imm_hb G) x y" imm_hb_trans)
				(k1 #"z = M → (d → c → related (imm_hb G) x y)" (by taut t1 h2 h3))
				(ax_mp h1 (!! eex z k1))))
		# `sw` from below, by its parts
		(theorem F le_rs_refl ((G class) (v set)) #"v ∈ ex_W G → related (imm_rs G) v v"
			(proof
				(r #"related (imm_rs G) v v ↔ related (compose (identity_on (ex_W G)) (compose (ex_po_loc G) (identity_on (ex_W G)))) v v ∨ related (compose (identity_on (ex_W G)) (star (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))))) v v" related_union)
				(r1 #"related (compose (identity_on (ex_W G)) (star (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))))) v v ↔ v ∈ ex_W G ∧ related (star (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G)))) v v" related_identity_compose)
				(r2 #"related (star (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G)))) v v ↔ reaches (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))) v v" related_star)
				(r3 #"reaches (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))) v v" reaches_refl)
				(by taut r r1 r2 r3)))
		(theorem F le_rs_step ((G class) (v w r u set))
			#"related (imm_rs G) v w → related (ex_rf G) w r → related (ex_rmw G) r u → related (imm_rs G) v u"
			(proof
				(a1 #"related (imm_rs G) v w ↔ related (compose (identity_on (ex_W G)) (compose (ex_po_loc G) (identity_on (ex_W G)))) v w ∨ related (compose (identity_on (ex_W G)) (star (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))))) v w" related_union)
				(a2 #"related (compose (identity_on (ex_W G)) (compose (ex_po_loc G) (identity_on (ex_W G)))) v w ↔ v ∈ ex_W G ∧ related (compose (ex_po_loc G) (identity_on (ex_W G))) v w" related_identity_compose)
				(a3 #"related (compose (ex_po_loc G) (identity_on (ex_W G))) v w ↔ related (ex_po_loc G) v w ∧ w ∈ ex_W G" related_compose_identity)
				(a4 #"related (compose (identity_on (ex_W G)) (star (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))))) v w ↔ v ∈ ex_W G ∧ related (star (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G)))) v w" related_identity_compose)
				(a5 #"related (star (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G)))) v w ↔ reaches (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))) v w" related_star)
				(b1 #"related (imm_rs G) v u ↔ related (compose (identity_on (ex_W G)) (compose (ex_po_loc G) (identity_on (ex_W G)))) v u ∨ related (compose (identity_on (ex_W G)) (star (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))))) v u" related_union)
				(b4 #"related (compose (identity_on (ex_W G)) (star (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))))) v u ↔ v ∈ ex_W G ∧ related (star (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G)))) v u" related_identity_compose)
				(b5 #"related (star (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G)))) v u ↔ reaches (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))) v u" related_star)
				(c1 #"related (compose (ex_rf G) (ex_rmw G)) w u ↔ ∃ z (related (ex_rf G) w z ∧ related (ex_rmw G) z u)" (!! related_compose z))
				(h1 #"related (ex_rf G) w r ∧ related (ex_rmw G) r u → related (ex_rf G) w r ∧ related (ex_rmw G) r u" Lid)
				(e1 #"related (ex_rf G) w r ∧ related (ex_rmw G) r u → ∃ z (related (ex_rf G) w z ∧ related (ex_rmw G) z u)" (by exi h1 r))
				(k1 #"related (ex_rf G) w r → related (ex_rmw G) r u → related (compose (ex_rf G) (ex_rmw G)) w u" (by taut c1 e1))
				(c2 #"related (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))) v u ↔ ∃ z (related (optional (ex_po_loc G)) v z ∧ related (compose (ex_rf G) (ex_rmw G)) z u)" (!! related_compose z))
				(h2 #"related (optional (ex_po_loc G)) v w ∧ related (compose (ex_rf G) (ex_rmw G)) w u → related (optional (ex_po_loc G)) v w ∧ related (compose (ex_rf G) (ex_rmw G)) w u" Lid)
				(e2 #"related (optional (ex_po_loc G)) v w ∧ related (compose (ex_rf G) (ex_rmw G)) w u → ∃ z (related (optional (ex_po_loc G)) v z ∧ related (compose (ex_rf G) (ex_rmw G)) z u)" (by exi h2 w))
				(o2 #"related (optional (ex_po_loc G)) v w ↔ v = w ∨ related (ex_po_loc G) v w" related_optional)
				(c3 #"related (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))) w u ↔ ∃ z (related (optional (ex_po_loc G)) w z ∧ related (compose (ex_rf G) (ex_rmw G)) z u)" (!! related_compose z))
				(h3 #"related (optional (ex_po_loc G)) w w ∧ related (compose (ex_rf G) (ex_rmw G)) w u → related (optional (ex_po_loc G)) w w ∧ related (compose (ex_rf G) (ex_rmw G)) w u" Lid)
				(e3 #"related (optional (ex_po_loc G)) w w ∧ related (compose (ex_rf G) (ex_rmw G)) w u → ∃ z (related (optional (ex_po_loc G)) w z ∧ related (compose (ex_rf G) (ex_rmw G)) z u)" (by exi h3 w))
				(o3 #"related (optional (ex_po_loc G)) w w ↔ w = w ∨ related (ex_po_loc G) w w" related_optional)
				(q #"w = w" mEqId)
				(r1 #"reaches (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))) v v" reaches_refl)
				(s1 #"reaches (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))) v v ∧ related (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))) v u → reaches (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))) v u" reaches_step)
				(s2 #"reaches (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))) v w ∧ related (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))) w u → reaches (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))) v u" reaches_step)
				(k4 #"related (compose (identity_on (ex_W G)) (compose (ex_po_loc G) (identity_on (ex_W G)))) v w → related (compose (ex_rf G) (ex_rmw G)) w u → v ∈ ex_W G ∧ reaches (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))) v u" (by taut a2 a3 o2 c2 e2 r1 s1))
				(k5 #"related (compose (identity_on (ex_W G)) (star (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))))) v w → related (compose (ex_rf G) (ex_rmw G)) w u → v ∈ ex_W G ∧ reaches (compose (optional (ex_po_loc G)) (compose (ex_rf G) (ex_rmw G))) v u" (by taut a4 a5 c3 e3 o3 q s2))
				(by taut a1 b1 b4 b5 k1 k4 k5)))
		(theorem F le_release_low ((G class) (a v w set))
			#"(a ∈ imm_Wrel G ∧ a = v) ∨ (a ∈ imm_Frel G ∧ related (ex_po G) a v) → related (imm_rs G) v w → related (imm_release G) a w"
			(proof
				(t #"related (imm_release G) a w ↔ ∃ z (related (union_class (identity_on (imm_Wrel G)) (compose (identity_on (imm_Frel G)) (ex_po G))) a z ∧ related (imm_rs G) z w)" (!! related_compose z))
				(h #"related (union_class (identity_on (imm_Wrel G)) (compose (identity_on (imm_Frel G)) (ex_po G))) a v ∧ related (imm_rs G) v w → related (union_class (identity_on (imm_Wrel G)) (compose (identity_on (imm_Frel G)) (ex_po G))) a v ∧ related (imm_rs G) v w" Lid)
				(e #"related (union_class (identity_on (imm_Wrel G)) (compose (identity_on (imm_Frel G)) (ex_po G))) a v ∧ related (imm_rs G) v w → ∃ z (related (union_class (identity_on (imm_Wrel G)) (compose (identity_on (imm_Frel G)) (ex_po G))) a z ∧ related (imm_rs G) z w)" (by exi h v))
				(u #"related (union_class (identity_on (imm_Wrel G)) (compose (identity_on (imm_Frel G)) (ex_po G))) a v ↔ related (identity_on (imm_Wrel G)) a v ∨ related (compose (identity_on (imm_Frel G)) (ex_po G)) a v" related_union)
				(i1 #"related (identity_on (imm_Wrel G)) a v ↔ a ∈ imm_Wrel G ∧ a = v" related_identity_on)
				(i2 #"related (compose (identity_on (imm_Frel G)) (ex_po G)) a v ↔ a ∈ imm_Frel G ∧ related (ex_po G) a v" related_identity_compose)
				(by taut t e u i1 i2)))
		(theorem F le_sw_low ((G class) (a w r b set))
			#"related (imm_release G) a w → related (ex_rf G) w r → (r ∈ imm_Racq G ∧ r = b) ∨ (related (ex_po G) r b ∧ b ∈ imm_Facq G) → related (imm_sw G) a b"
			(proof
				(m #"related (ex_rf G) w r → related (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) w r" lr_mid)
				(l1 #"related (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G)))) r b ↔ related (identity_on (imm_Racq G)) r b ∨ related (compose (ex_po G) (identity_on (imm_Facq G))) r b" related_union)
				(l2 #"related (identity_on (imm_Racq G)) r b ↔ r ∈ imm_Racq G ∧ r = b" related_identity_on)
				(l3 #"related (compose (ex_po G) (identity_on (imm_Facq G))) r b ↔ related (ex_po G) r b ∧ b ∈ imm_Facq G" related_compose_identity)
				(t2 #"related (compose (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G))))) w b ↔ ∃ z (related (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) w z ∧ related (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G)))) z b)" (!! related_compose z))
				(h2 #"related (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) w r ∧ related (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G)))) r b → related (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) w r ∧ related (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G)))) r b" Lid)
				(e2 #"related (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) w r ∧ related (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G)))) r b → ∃ z (related (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) w z ∧ related (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G)))) z b)" (by exi h2 r))
				(t1 #"related (imm_sw G) a b ↔ ∃ z (related (imm_release G) a z ∧ related (compose (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G))))) z b)" (!! related_compose z))
				(h1 #"related (imm_release G) a w ∧ related (compose (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G))))) w b → related (imm_release G) a w ∧ related (compose (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G))))) w b" Lid)
				(e1 #"related (imm_release G) a w ∧ related (compose (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G))))) w b → ∃ z (related (imm_release G) a z ∧ related (compose (union_class (imm_rfi G) (compose (optional (ex_po_loc G)) (imm_rfe G))) (union_class (identity_on (imm_Racq G)) (compose (ex_po G) (identity_on (imm_Facq G))))) z b)" (by exi h1 w))
				(by taut m l1 l2 l3 t2 e2 t1 e1)))
		(theorem F pub le_rs_none ((G V class) (bound v set) (h1 #"is_set V") (h2 #"v = V → v ∈ ex_W G")) #"related (imm_rs G) V V"
			(proof
				(s #"v ∈ ex_W G → related (imm_rs G) v v" le_rs_refl)
				(c #"v = V → (related (imm_rs G) v v ↔ related (imm_rs G) V V)" (by congr))
				(k #"v = V → related (imm_rs G) V V" (by taut s c h2))
				(ax_mp h1 (!! eex v k))))
		(theorem F pub le_rs_more ((G V W R U class) (h1 #"is_set V") (h2 #"is_set W") (h3 #"is_set R") (h4 #"is_set U")
				(h5 #"related (imm_rs G) V W") (h6 #"related (ex_rf G) W R") (h7 #"related (ex_rmw G) R U"))
			#"related (imm_rs G) V U"
			(proof
				(s #"related (imm_rs G) v w → related (ex_rf G) w r → related (ex_rmw G) r u → related (imm_rs G) v u" le_rs_step)
				(c1 #"v = V ∧ w = W → (related (imm_rs G) v w ↔ related (imm_rs G) V W)" (by congr))
				(c2 #"w = W ∧ r = R → (related (ex_rf G) w r ↔ related (ex_rf G) W R)" (by congr))
				(c3 #"r = R ∧ u = U → (related (ex_rmw G) r u ↔ related (ex_rmw G) R U)" (by congr))
				(c4 #"v = V ∧ u = U → (related (imm_rs G) v u ↔ related (imm_rs G) V U)" (by congr))
				(k1 #"v = V → (w = W → (r = R → (u = U → related (imm_rs G) V U)))" (by taut s c1 c2 c3 c4 h5 h6 h7))
				(k2 #"w = W → (r = R → (u = U → related (imm_rs G) V U))" (ax_mp h1 (!! eex v k1)))
				(k3 #"r = R → (u = U → related (imm_rs G) V U)" (ax_mp h2 (!! eex w k2)))
				(k4 #"u = U → related (imm_rs G) V U" (ax_mp h3 (!! eex r k3)))
				(ax_mp h4 (!! eex u k4))))
		(theorem F pub le_release_write ((G A W class) (bound a set) (h1 #"is_set A") (h2 #"is_set W") (h3 #"a = A → a ∈ imm_Wrel G")
				(h4 #"related (imm_rs G) A W"))
			#"related (imm_release G) A W"
			(proof
				(s #"(a ∈ imm_Wrel G ∧ a = a) ∨ (a ∈ imm_Frel G ∧ related (ex_po G) a a) → related (imm_rs G) a w → related (imm_release G) a w" le_release_low)
				(q #"a = a" mEqId)
				(c1 #"a = A ∧ w = W → (related (imm_rs G) a w ↔ related (imm_rs G) A W)" (by congr))
				(c2 #"a = A ∧ w = W → (related (imm_release G) a w ↔ related (imm_release G) A W)" (by congr))
				(k1 #"a = A → (w = W → related (imm_release G) A W)" (by taut s q c1 c2 h3 h4))
				(k2 #"w = W → related (imm_release G) A W" (ax_mp h1 (!! eex a k1)))
				(ax_mp h2 (!! eex w k2))))
		(theorem F pub le_release_fence ((G A V W class) (bound a set) (h1 #"is_set A") (h2 #"is_set V") (h3 #"is_set W")
				(h4 #"a = A → a ∈ imm_Frel G") (h5 #"related (ex_po G) A V") (h6 #"related (imm_rs G) V W"))
			#"related (imm_release G) A W"
			(proof
				(s #"(a ∈ imm_Wrel G ∧ a = v) ∨ (a ∈ imm_Frel G ∧ related (ex_po G) a v) → related (imm_rs G) v w → related (imm_release G) a w" le_release_low)
				(c1 #"a = A ∧ v = V → (related (ex_po G) a v ↔ related (ex_po G) A V)" (by congr))
				(c2 #"v = V ∧ w = W → (related (imm_rs G) v w ↔ related (imm_rs G) V W)" (by congr))
				(c3 #"a = A ∧ w = W → (related (imm_release G) a w ↔ related (imm_release G) A W)" (by congr))
				(k1 #"a = A → (v = V → (w = W → related (imm_release G) A W))" (by taut s c1 c2 c3 h4 h5 h6))
				(k2 #"v = V → (w = W → related (imm_release G) A W)" (ax_mp h1 (!! eex a k1)))
				(k3 #"w = W → related (imm_release G) A W" (ax_mp h2 (!! eex v k2)))
				(ax_mp h3 (!! eex w k3))))
		(theorem F pub le_sw_read ((G A W R class) (bound r set) (h1 #"is_set A") (h2 #"is_set W") (h3 #"is_set R")
				(h4 #"related (imm_release G) A W") (h5 #"related (ex_rf G) W R") (h6 #"r = R → r ∈ imm_Racq G"))
			#"related (imm_sw G) A R"
			(proof
				(s #"related (imm_release G) a w → related (ex_rf G) w r → (r ∈ imm_Racq G ∧ r = r) ∨ (related (ex_po G) r r ∧ r ∈ imm_Facq G) → related (imm_sw G) a r" le_sw_low)
				(q #"r = r" mEqId)
				(c1 #"a = A ∧ w = W → (related (imm_release G) a w ↔ related (imm_release G) A W)" (by congr))
				(c2 #"w = W ∧ r = R → (related (ex_rf G) w r ↔ related (ex_rf G) W R)" (by congr))
				(c3 #"a = A ∧ r = R → (related (imm_sw G) a r ↔ related (imm_sw G) A R)" (by congr))
				(k1 #"a = A → (w = W → (r = R → related (imm_sw G) A R))" (by taut s q c1 c2 c3 h4 h5 h6))
				(k2 #"w = W → (r = R → related (imm_sw G) A R)" (ax_mp h1 (!! eex a k1)))
				(k3 #"r = R → related (imm_sw G) A R" (ax_mp h2 (!! eex w k2)))
				(ax_mp h3 (!! eex r k3))))
		(theorem F pub le_sw_fence ((G A W R B class) (bound b set) (h1 #"is_set A") (h2 #"is_set W") (h3 #"is_set R") (h4 #"is_set B")
				(h5 #"related (imm_release G) A W") (h6 #"related (ex_rf G) W R") (h7 #"related (ex_po G) R B") (h8 #"b = B → b ∈ imm_Facq G"))
			#"related (imm_sw G) A B"
			(proof
				(s #"related (imm_release G) a w → related (ex_rf G) w r → (r ∈ imm_Racq G ∧ r = b) ∨ (related (ex_po G) r b ∧ b ∈ imm_Facq G) → related (imm_sw G) a b" le_sw_low)
				(c1 #"a = A ∧ w = W → (related (imm_release G) a w ↔ related (imm_release G) A W)" (by congr))
				(c2 #"w = W ∧ r = R → (related (ex_rf G) w r ↔ related (ex_rf G) W R)" (by congr))
				(c3 #"r = R ∧ b = B → (related (ex_po G) r b ↔ related (ex_po G) R B)" (by congr))
				(c4 #"a = A ∧ b = B → (related (imm_sw G) a b ↔ related (imm_sw G) A B)" (by congr))
				(k1 #"a = A → (w = W → (r = R → (b = B → related (imm_sw G) A B)))" (by taut s c1 c2 c3 c4 h5 h6 h7 h8))
				(k2 #"w = W → (r = R → (b = B → related (imm_sw G) A B))" (ax_mp h1 (!! eex a k1)))
				(k3 #"r = R → (b = B → related (imm_sw G) A B)" (ax_mp h2 (!! eex w k2)))
				(k4 #"b = B → related (imm_sw G) A B" (ax_mp h3 (!! eex r k3)))
				(ax_mp h4 (!! eex b k4))))
		(theorem F pub le_hb_sw_at ((G A B class) (x y set) (h1 #"related (imm_sw G) A B")) #"y = B → x = A → related (imm_hb G) x y"
			(proof
				(c1 #"y = B ∧ x = A → (related (imm_sw G) x y ↔ related (imm_sw G) A B)" (by congr))
				(sh #"imm_sw G ⊆ imm_hb G" imm_sw_sub_hb)
				(sr #"imm_sw G ⊆ imm_hb G → related (imm_sw G) x y → related (imm_hb G) x y" related_sub)
				(by taut c1 sh sr h1)))
		(theorem F pub le_not_hb ((G H A B class) (bound x y set) (h1 #"related (imm_hb G) x y → related H x y") (h2 #"is_set A") (h3 #"is_set B")
				(h4 #"¬ related H A B"))
			#"¬ related (imm_hb G) A B"
			(proof
				(c1 #"y = B ∧ x = A → (related H x y ↔ related H A B)" (by congr))
				(c2 #"y = B ∧ x = A → (related (imm_hb G) x y ↔ related (imm_hb G) A B)" (by congr))
				(k2 #"x = A → (y = B → ¬ related (imm_hb G) A B)" (by taut c1 c2 h1 h4))
				(k3 #"y = B → ¬ related (imm_hb G) A B" (ax_mp h2 (!! eex x k2)))
				(ax_mp h3 (!! eex y k3))))
		(theorem F pub le_race ((G H A B class) (bound x y set) (h1 #"raw_consistent G") (h2 #"related (imm_hb G) x y → related H x y")
				(h3 #"is_set A") (h4 #"is_set B")
				(h5 #"y = B → x = A → ((x ∈ ex_access G ∧ y ∈ ex_access G) ∧ ex_loc G x = ex_loc G y) ∧ ((x ∈ ex_W G ∨ y ∈ ex_W G) ∧ (ex_ord G x = ord_na ∨ ex_ord G y = ord_na))")
				(h6 #"¬ A = B") (h7 #"¬ related H A B") (h8 #"¬ related H B A"))
			#"raw_ub G"
			(proof
				(c1 #"y = B ∧ x = A → (related H x y ↔ related H A B)" (by congr))
				(c2 #"y = B ∧ x = A → (related H y x ↔ related H B A)" (by congr))
				(c3 #"y = B ∧ x = A → (x = y ↔ A = B)" (by congr))
				(g1 #"∀ x ∀ y (related (imm_hb G) x y → related H x y)" (!! ax_gen x (!! ax_gen y h2)))
				(j1 #"T. → (related (imm_hb G) s t → related H s t)" (by inst g1 s t))
				(j2 #"related (imm_hb G) s t → related H s t" (by taut j1))
				(g2 #"∀ s ∀ t (related (imm_hb G) s t → related H s t)" (!! ax_gen s (!! ax_gen t j2)))
				(i2 #"T. → (related (imm_hb G) y x → related H y x)" (by inst g2 y x))
				(rc #"ex_race G (imm_hb G) x y ↔ (x ∈ ex_access G ∧ y ∈ ex_access G) ∧ ¬ x = y ∧ ex_loc G x = ex_loc G y ∧ (x ∈ ex_W G ∨ y ∈ ex_W G) ∧ (ex_ord G x = ord_na ∨ ex_ord G y = ord_na) ∧ ¬ related (imm_hb G) x y ∧ ¬ related (imm_hb G) y x" Lbiid)
				(n1 #"y = B ∧ x = A → ¬ related (imm_hb G) x y ∧ ¬ related (imm_hb G) y x ∧ ¬ x = y" (by taut c1 c2 c3 h2 i2 h6 h7 h8))
				(k1 #"y = B ∧ x = A → ex_race G (imm_hb G) x y" (by taut h5 n1 rc))
				(ur #"raw_consistent G ∧ ex_race G (imm_hb G) x y → raw_ub G" raw_ub_of_race)
				(k2 #"x = A → (y = B → raw_ub G)" (by taut k1 ur h1))
				(k3 #"y = B → raw_ub G" (ax_mp h3 (!! eex x k2)))
				(ax_mp h4 (!! eex y k3))))
		# --The generator. Its description is that of `litmus-plain` and goes on: (NAME PREFIX EVENTS PO RF MO RMW DATA ADDR CTRL),
		# an event (ID THREAD KIND LOCATION VALUE [ORDER [x]]) of the KIND `r`, `w` or `f`, `x` if it is exclusive. A LOCATION or VALUE is
		# a number or a class (TEXT . PROOF), PROOF that it is a set; then the description may end with APART, each (LOCATION LOCATION . PROOF)
		# that 2 locations, not both numbers, differ, in one of the 2 orders; and, after APART, with EXTRA, each (FIELD MEMBER ..): what the
		# definition puts last, a FIELD once and from 16 on. PREFIX_fFIELD is what such a field is, and nothing else is proved of it. After
		# EXTRA goes CASDEP, the pairs of `casdep`, which the definition puts after `ctrl`
		(define (some? p xs) (cond ((null? xs) #f) ((p (car xs)) #t) (else (some? p (cdr xs)))))
		(define (order-number o) (caddr (assq o orders)))
		(define (kind-number k) (caddr (assq k kinds)))
		# the classes of events: those of 1 label, and those made of 2 others (NAME HOW LEFT RIGHT LEMMA)
		(define kind-classes '(("R" r in_ex_R) ("W" w in_ex_W) ("F" f in_ex_F)))
		(define compound
			'(("access" or "R" "W" in_ex_access) ("Rex" and "R" "excl" in_ex_Rex) ("Wex" and "W" "excl" in_ex_Wex)
				("Wrel" and "W" "rel" in_imm_Wrel) ("Racq" and "R" "acq" in_imm_Racq) ("Frel" and "F" "rel" in_imm_Frel)
				("Facq" and "F" "acq" in_imm_Facq) ("Fsc" and "F" "sc" in_imm_Fsc) ("barrier" or "Wrel" "Frel" in_raw_barrier)))
		(define classes '("init" "R" "W" "F" "rel" "acq" "na" "sc" "excl" "access" "Rex" "Wex" "Wrel" "Racq" "Frel" "Facq" "Fsc" "barrier"))
		(define class-names
			'(("init" . "ex_init") ("R" . "ex_R") ("W" . "ex_W") ("F" . "ex_F") ("access" . "ex_access") ("Rex" . "ex_Rex") ("Wex" . "ex_Wex")
				("Wrel" . "imm_Wrel") ("Racq" . "imm_Racq") ("Frel" . "imm_Frel") ("Facq" . "imm_Facq") ("Fsc" . "imm_Fsc") ("barrier" . "raw_barrier")))
		(define (holds? g c id)
			(lets ((e (event-of g id)) (o (ord-of-event e)) (k (assoc c kind-classes)))
				(cond
					((equal? c "init") (= (cadr e) 0))
					(k (eq? (kind-of-event e) (cadr k)))
					((equal? c "rel") (if (memq o '(rel acqrel sc)) #t #f))
					((equal? c "acq") (if (memq o '(acq acqrel sc)) #t #f))
					((equal? c "na") (eq? o 'na))
					((equal? c "sc") (eq? o 'sc))
					((equal? c "excl") (exclusive-event? e))
					(else
						(lets ((d (cdr (assoc c compound))) (l (holds? g (cadr d) id)) (r (holds? g (caddr d) id)))
							(if (eq? (car d) 'and) (and l r) (or l r)))))))
		(define (class-text g c v)
			(let ((n (g-name g)))
				(cond
					((equal? c "rel") (string-append "at_least_rel (ex_ord " n " " v ")"))
					((equal? c "acq") (string-append "at_least_acq (ex_ord " n " " v ")"))
					((equal? c "na") (string-append "ex_ord " n " " v " = ord_na"))
					((equal? c "sc") (string-append "ex_ord " n " " v " = ord_sc"))
					((equal? c "excl") (string-append "ex_excl " n " " v " = excl_yes"))
					(else (string-append v " ∈ " (cdr (assoc c class-names)) " " n)))))
		(define (lit-proof g c id)
			(lets ((e (event-of g id)) (v (ev g id)) (yes (holds? g c id)) (o (order-number (ord-of-event e))) (k (assoc c kind-classes))
					(sub (λ (c) (lit g c id)))
					(not-order (λ (n) `(le_ord_not ,v ,(unary-ne o n))))
					(order-is (λ (n) (if yes `(le_ord ,v) (not-order n))))
					(at-least
						(λ (low)
							(cond
								((not yes) (cons 'le_none3 (map not-order (list low 4 5))))
								((= o low) `(lg_inl1 (lg_inl1 (le_ord ,v))))
								((= o 4) `(lg_inl1 (lg_inr1 (le_ord ,v))))
								(else `(lg_inr1 (le_ord ,v)))))))
				(cond
					((equal? c "init") (if yes `(le_both in_ex_init (le_E ,v) (le_tid ,v)) `(le_not_right in_ex_init (le_tid_not ,v ,(ne g (cadr e) 0)))))
					(k
						(if yes `(le_both ,(caddr k) (le_E ,v) (le_kind ,v))
							`(le_not_right ,(caddr k) (le_kind_not ,v ,(unary-ne (kind-number (kind-of-event e)) (kind-number (cadr k)))))))
					((equal? c "rel") (at-least 3))
					((equal? c "acq") (at-least 2))
					((equal? c "na") (order-is 0))
					((equal? c "sc") (order-is 5))
					((equal? c "excl") (if yes `(le_excl ,v) `(le_excl_not ,v ,(unary-ne 0 1))))
					(else
						(lets ((d (cdr (assoc c compound))) (how (car d)) (l (cadr d)) (r (caddr d)) (iff (list-ref d 3)))
							(cond
								((and (eq? how 'and) yes) `(le_both ,iff ,(sub l) ,(sub r)))
								((eq? how 'and) (if (holds? g l id) `(le_not_right ,iff ,(sub r)) `(le_not_left ,iff ,(sub l))))
								((not yes) `(le_neither ,iff ,(sub l) ,(sub r)))
								((holds? g l id) `(le_left ,iff ,(sub l)))
								(else `(le_right ,iff ,(sub r)))))))))
		# PREFIX_cCLASS_ID for each event and class: `x = ID → x ∈ CLASS G`, or that it is not in it
		(define (add-literals u g)
			(fold
				(λ (u id)
					(fold
						(λ (u c)
							(add-theorem u (lit g c id) '((x set))
								(string-append "x = " (numeral id) " → " (if (holds? g c id) "" "¬ ") (class-text g c "x")) (lit-proof g c id)))
						u classes))
				u (ids g)))
		# a relation: (TEXT PAIRS EQ PROOF), EQ a proof of `TEXT = the written out pairs` or #f if TEXT is them, (PROOF A B) of `related TEXT A B`
		(define (r-text r) (car r))
		(define (r-pairs r) (cadr r))
		(define (r-eq r) (caddr r))
		(define (r-has? r a b) (if (member (list a b) (r-pairs r)) #t #f))
		(define (r-proof r a b) (if (r-has? r a b) ((list-ref r 3) a b) 'lg_fails))
		(define (field-rel g f) (list (field-text g f) (g-relation g f) (named g "_f" f) (λ (a b) (related-proof g f a b))))
		(define (pair-set p) (pair-of (number (car p)) (number (cadr p))))
		(define (made-rel g tag pairs) (list (chain (map pair-set pairs)) pairs #f (λ (a b) (named g "_m" tag "_" a "_" b))))
		(define (add-made u g r)
			(lets ((ps (r-pairs r)) (n (length ps)))
				(fold
					(λ (u i)
						(let ((p (list-ref ps i)))
							(add-theorem u (r-proof r (car p) (cadr p)) '() (app "related" (r-text r) (numeral (car p)) (numeral (cadr p)))
								(fold (λ (t j) `(lg_still ,t)) `(lg_last ,(cdr (pair-set p))) (iota 0 1 (- n (+ i 1)))))))
					u (iota 0 1 n))))
		(define (with-eq r lemma t) (if (r-eq r) (list lemma (r-eq r) t) t))
		# `related R x y → p` from (case A B) of `x = A ∧ y = B → p`
		(define (r-all r case)
			(with-eq r 'lg_all_eq
				(fold (λ (t p) `(lg_all_put ,(set-of (car p)) ,(set-of (cadr p)) ,t ,(case (car p) (cadr p)))) 'lg_all_none (r-pairs r))))
		# `related R A z → p` from (case D) of `z = D → p`
		(define (r-from g r a case)
			(with-eq r 'lg_from_eq
				(fold
					(λ (t p)
						(lets ((c (car p)) (d (cadr p)))
							(if (= a c) `(lg_from_put ,(set-of a) ,(set-of d) ,t ,(case d))
								`(lg_from_skip ,(set-of a) ,(set-of c) ,(set-of d) ,(ne g a c) ,t))))
					'lg_from_none (r-pairs r))))
		# `related R w B → p` from (case C) of `w = C → p`
		(define (r-into g r b case)
			(with-eq r 'lg_into_eq
				(fold
					(λ (t p)
						(lets ((c (car p)) (d (cadr p)))
							(if (= b d) `(lg_into_put ,(set-of c) ,(set-of b) ,t ,(case c))
								`(lg_into_skip ,(set-of b) ,(set-of c) ,(set-of d) ,(ne g b d) ,t))))
					'lg_into_none (r-pairs r))))
		# `¬ related R A B`
		(define (r-not g r a b)
			(with-eq r 'lg_not_member
				(fold
					(λ (t p)
						(lets ((c (car p)) (d (cadr p)) (sets (λ (lemma n) `(,lemma ,(set-of a) ,(set-of b) ,(set-of c) ,(set-of d) ,n))))
							`(lg_absent (pair_is_set ,(set-of a) ,(set-of b)) ,t
								,(cond ((not (= a c)) (sets 'lg_pair_left (ne g a c))) ((not (= b d)) (sets 'lg_pair_right (ne g b d))) (else 'lg_fails)))))
					'lg_none (r-pairs r))))
		# `related R x y → related S y z → related T x z`
		(define (r-chain g r s t)
			(r-all r
				(λ (a b)
					`(lg_com
						,(r-all s
							(λ (c d)
								(cond
									((not (= b c)) `(lg_trans_no ,(ne g b c)))
									((r-has? t a d) `(lg_trans_yes ,(r-proof t a d)))
									(else 'lg_fails))))))))
		(define (compose-pairs ps qs)
			(fold append '() (map (λ (p) (map (λ (q) (list (car p) (cadr q))) (filter (λ (q) (= (cadr p) (car q))) qs))) ps)))
		(define (closure pairs)
			(let loop ((ps (unique pairs)))
				(let ((new (unique (append ps (compose-pairs ps ps)))))
					(if (= (length new) (length ps)) ps (loop new)))))
		# the disjunct k of n, left nested, with the lemmas `inl` and `inr`
		(define (inject-left inl inr k n t) (fold (λ (t i) (list inl t)) (if (= k 0) t (list inr t)) (iota 0 1 (- n (+ k 1)))))
		# the events after `a` on a way to `b` by `low?`, or #f
		(define (way low? all a b seen)
			(if (low? a b) (list b)
				(let loop ((ms (filter (λ (m) (and (low? a m) (not (memv m seen)))) all)))
					(if (null? ms) #f
						(let ((rest (way low? all (car ms) b (cons (car ms) seen))))
							(if rest (cons (car ms) rest) (loop (cdr ms))))))))
		# What is proved of the relations of IMM: `hb`, the closure of `ppo` and `ar` are inside written out relations, PREFIX_mhb_A_B,
		# PREFIX_mp_A_B and PREFIX_mar_A_B their pairs. `sw` is taken to go from a barrier along `po|loc` to writes and along `rf ; rmw`,
		# in any order, and then along `rf`; that is more than it does only where an `rf` inside `po` comes after `rf ; rmw` and then
		# `po|loc`. A graph that is consistent only for less is rejected
		(define (add-general u g)
			(lets ((n (g-name g)) (e (app "ex_E" n)) (thm (λ parts (apply named (cons g parts)))) (all (ids g))
					(is? (λ (c id) (holds? g c id)))
					(po (field-rel g 6)) (rf (field-rel g 7)) (mo (field-rel g 8)) (rmw (field-rel g 9))
					(data (field-rel g 11)) (addr (field-rel g 12)) (ctrl (field-rel g 13)) (casdep (field-rel g 14))
					(rel (λ (r a b) (string-append "related " (r-text r) " " a " " b)))
					(named-rel (λ (name a b) (string-append "related (" name " " n ") " a " " b)))
					(yes (λ (r a b) `(lg_rel ,(r-proof r a b))))
					(two-of (λ (keep?) (fold append '() (map (λ (a) (map (λ (b) (list a b)) (filter (λ (b) (keep? a b)) all))) all))))
					(in-events (λ (id) (member-proof g 0 (position id all))))
					(on
						(λ (r)
							`(lg_on ,(r-eq r)
								,(fold (λ (t p) `(relation_on_adjoin ,(set-of (car p)) ,(set-of (cadr p)) ,(in-events (car p)) ,(in-events (cadr p)) ,t))
									'relation_on_empty (r-pairs r)))))
					(add-on (λ (u f r) (add-theorem u (thm "_on" f) '() (string-append "relation_on " e " " (r-text r)) (on r))))
					(add-order
						(λ (u name r)
							(add-theorem u (thm name) '((x y z set)) (string-append (rel r "x" "y") " → " (rel r "y" "z") " → " (rel r "x" "z")) (r-chain g r r r))))
					(vx '((x set))) (vxy '((x y set))) (xyz '((x y z set)))
					# a leaf of `related S A z → ..`: `¬ related R z B ∨ related (ex_po G) A z ∨ related (ex_po G) z B` at `z = D`
					(leaf?  (λ (r a d b) (or (not (r-has? r d b)) (r-has? po a d) (r-has? po d b))))
					(leaf
						(λ (r a d b)
							(cond
								((not (r-has? r d b)) `(le_leaf_no ,(r-not g r d b)))
								((r-has? po a d) `(le_leaf_mid ,(r-proof po a d)))
								((r-has? po d b) `(le_leaf_last ,(r-proof po d b)))
								(else 'lg_fails))))
					# --well formed
					(u (add-on u 9 rmw)) (u (add-on u 11 data)) (u (add-on u 12 addr)) (u (add-on u 13 ctrl)) (u (add-on u 14 casdep))
					(u (add-theorem u (thm "_rmw_at") vxy
						(string-append (rel rmw "x" "y") " → ((x ∈ ex_Rex " n " ∧ y ∈ ex_Wex " n ") ∧ (" (rel po "x" "y") " ∧ ex_loc " n " x = ex_loc " n " y))")
						(r-all rmw
							(λ (a b)
								`(lg_pair
									(lg_and (lg_and (lg_fx ,(lit g "Rex" a)) (lg_fy ,(lit g "Wex" b)))
										(lg_and ,(yes po a b) ,(if (same-loc? g a b) `(le_loc_eq ,(ev g a) ,(ev g b)) 'lg_fails))))))))
					(u (add-theorem u (thm "_rmw_imm") xyz (string-append (rel rmw "x" "y") " → " (rel po "x" "z") " → ¬ " (rel po "z" "y"))
						(r-all rmw
							(λ (a b) `(le_imm_case ,(r-from g po a (λ (d) (if (r-has? po d b) 'lg_fails `(le_stop_left ,(r-not g po d b))))))))))
					(u (add-theorem u (thm "_wf_rmw") '() (string-append "wf_rmw " n)
						`(!! le_wf_rmw x y z ,(thm "_on" 9) ,(thm "_rmw_at") ,(thm "_rmw_imm")
							,(each-event g
								(λ (a)
									(let ((p (find (λ (p) (= (cadr p) a)) (r-pairs rmw))))
										(cond
											((not (is? "Wex" a)) `(lg_inl1 ,(lit g "Wex" a)))
											(p `(lg_inr1 (!! lg_has x ,(set-of (car p)) ,(r-proof rmw (car p) a))))
											(else 'lg_fails)))))
							,(each-event g
								(λ (a)
									(if (is? "excl" a) `(lg_inr1 (le_and1 (le_excl ,(ev g a)) ,(if (is? "access" a) (lit g "access" a) 'lg_fails)))
										`(lg_inl1 (le_excl ,(ev g a)))))))))
					(u (add-theorem u (thm "_wf_orders") '() (string-append "wf_orders " n)
						`(!! le_wf_orders x
							,(each-event g
								(λ (a)
									`(le_and1 ,(inject-left 'lg_inl1 'lg_inr1 (order-number (ord-of-event (event-of g a))) 6 `(le_ord ,(ev g a)))
										,(cond
											((not (is? "sc" a)) `(le_imp_yes1 ,(lit g "sc" a)))
											((not (is? "access" a)) `(le_imp_no1 ,(lit g "access" a)))
											(else 'lg_fails))))))))
					(u (add-theorem u (thm "_wf") '() (string-append "ex_wf " n)
						`(iani (iani (iani (iani (iani (iani (iani ,(thm "_finite") ,(thm "_labels")) ,(thm "_wf_po")) ,(thm "_wf_init")) ,(thm "_wf_rf"))
							,(thm "_wf_mo")) ,(thm "_wf_rmw")) ,(thm "_wf_orders"))))
					(wf (thm "_wf"))
					(u (add-theorem u (thm "_dep_data") vxy
						(string-append (rel data "x" "y") " → (x ∈ ex_R " n " ∧ (" (rel po "x" "y") " ∧ y ∈ ex_W " n "))")
						(r-all data (λ (a b) `(lg_pair (lg_and (lg_fx ,(lit g "R" a)) (lg_and ,(yes po a b) (lg_fy ,(lit g "W" b)))))))))
					(u (add-theorem u (thm "_dep_addr") vxy
						(string-append (rel addr "x" "y") " → (x ∈ ex_R " n " ∧ (" (rel po "x" "y") " ∧ y ∈ ex_access " n "))")
						(r-all addr (λ (a b) `(lg_pair (lg_and (lg_fx ,(lit g "R" a)) (lg_and ,(yes po a b) (lg_fy ,(lit g "access" b)))))))))
					(u (add-theorem u (thm "_dep_ctrl") vxy (string-append (rel ctrl "x" "y") " → (x ∈ ex_R " n " ∧ " (rel po "x" "y") ")")
						(r-all ctrl (λ (a b) `(lg_pair (lg_and (lg_fx ,(lit g "R" a)) ,(yes po a b)))))))
					(u (add-theorem u (thm "_dep_ctrl_po") xyz (string-append (rel ctrl "x" "y") " → " (rel po "y" "z") " → " (rel ctrl "x" "z"))
						(r-chain g ctrl po ctrl)))
					(u (add-theorem u (thm "_dep_cas") vxy
						(string-append (rel casdep "x" "y") " → (x ∈ ex_R " n " ∧ (" (rel po "x" "y") " ∧ y ∈ ex_Rex " n "))")
						(r-all casdep (λ (a b) `(lg_pair (lg_and (lg_fx ,(lit g "R" a)) (lg_and ,(yes po a b) (lg_fy ,(lit g "Rex" b)))))))))
					(u (add-theorem u (thm "_wf_deps") '() (string-append "imm_wf_deps " n)
						`(!! le_wf_deps x y z ,(thm "_on" 11) ,(thm "_on" 12) ,(thm "_on" 13) ,(thm "_on" 14) ,(thm "_dep_cas") ,(thm "_dep_data") ,(thm "_dep_addr")
							,(thm "_dep_ctrl") ,(thm "_dep_ctrl_po"))))
					(u (add-theorem u (thm "_imm_wf") '() (string-append "imm_wf " n)
						`(!! le_imm_wf x ,wf ,(thm "_wf_deps") ,(thm "_f" 15)
							,(each-event g
								(λ (a)
									(let ((o (ord-of-event (event-of g a))))
										`(le_and1
											,(cond
												((not (is? "init" a)) `(le_imp_no1 ,(lit g "init" a)))
												((eq? o 'na) `(le_imp_yes1 (lg_inl1 (le_ord ,(ev g a)))))
												((eq? o 'rlx) `(le_imp_yes1 (lg_inr1 (le_ord ,(ev g a)))))
												(else 'lg_fails))
											,(cond
												((not (is? "F" a)) `(le_imp_no1 ,(lit g "F" a)))
												((is? "acq" a) `(le_imp_yes1 (lg_inl1 ,(lit g "acq" a))))
												((is? "rel" a) `(le_imp_yes1 (lg_inr1 ,(lit g "rel" a))))
												(else 'lg_fails)))))))))
					# --`hb`
					# `pl`: `po` to a write of the same location; `uu`: `rf ; rmw`; `rl`: from a barrier to the writes that its release sequence, and then
					# `po|loc`, may end at; `rr`: on along `rf`; `fa`: `po` to a fence at least `acq`
					(pl (made-rel g "pl" (filter (λ (p) (and (same-loc? g (car p) (cadr p)) (is? "W" (cadr p)))) (r-pairs po))))
					(uu (made-rel g "u" (unique (compose-pairs (r-pairs rf) (r-pairs rmw)))))
					(rl (made-rel g "rl"
						(let loop ((ps (append (map (λ (a) (list a a)) (filter (λ (a) (is? "Wrel" a)) all))
									(filter (λ (p) (and (is? "Frel" (car p)) (is? "W" (cadr p)))) (r-pairs po)))))
							(let ((new (unique (append ps (compose-pairs ps (r-pairs pl)) (compose-pairs ps (r-pairs uu))))))
								(if (= (length new) (length ps)) ps (loop new))))))
					(rr (made-rel g "rr" (unique (compose-pairs (r-pairs rl) (r-pairs rf)))))
					(fa (made-rel g "fa" (filter (λ (p) (is? "Facq" (cadr p))) (r-pairs po))))
					(hb (made-rel g "hb"
						(closure (append (r-pairs po) (filter (λ (p) (is? "Racq" (cadr p))) (r-pairs rr)) (compose-pairs (r-pairs rr) (r-pairs fa))))))
					(u (fold (λ (u r) (add-made u g r)) u (list pl uu rl rr fa hb)))
					(add-chain (λ (u name r s t) (add-theorem u (thm name) xyz (string-append (rel r "x" "y") " → " (rel s "y" "z") " → " (rel t "x" "z")) (r-chain g r s t))))
					(u (add-theorem u (thm "_pl_at") vxy
						(string-append (rel po "x" "y") " → ex_loc " n " x = ex_loc " n " y → y ∈ ex_W " n " → " (rel pl "x" "y"))
						(r-all po
							(λ (a b)
								(cond
									((not (same-loc? g a b)) `(lg_pair (le_imp_no2 (le_loc_ne ,(ev g a) ,(ev g b) ,(loc-ne g a b)))))
									((not (is? "W" b)) `(lg_pair (le_imp_yes2 (le_imp_no2 (lg_fy ,(lit g "W" b))))))
									(else `(lg_pair (le_imp_yes2 (le_imp_yes2 ,(yes pl a b))))))))))
					(u (add-theorem u (thm "_rl_w") vx (string-append "x ∈ " e " → (¬ x ∈ imm_Wrel " n " ∨ " (rel rl "x" "x") ")")
						(each-event g (λ (a) (if (is? "Wrel" a) `(lg_inr1 (le_rel_self ,(r-proof rl a a))) `(lg_inl1 ,(lit g "Wrel" a)))))))
					(u (add-theorem u (thm "_rl_f") vxy (string-append (rel po "x" "y") " → x ∈ imm_Frel " n " → y ∈ ex_W " n " → " (rel rl "x" "y"))
						(r-all po
							(λ (a b)
								(cond
									((not (is? "Frel" a)) `(lg_pair (le_imp_no2 (lg_fx ,(lit g "Frel" a)))))
									((not (is? "W" b)) `(lg_pair (le_imp_yes2 (le_imp_no2 (lg_fy ,(lit g "W" b))))))
									(else `(lg_pair (le_imp_yes2 (le_imp_yes2 ,(yes rl a b))))))))))
					(u (add-chain u "_rl_pl" rl pl rl))
					(u (add-chain u "_u_at" rf rmw uu))
					(u (add-chain u "_rl_u" rl uu rl))
					(u (add-theorem u (thm "_release") '((a b set)) (string-append (named-rel "imm_release" "a" "b") " → " (rel rl "a" "b"))
						`(!! le_release_in x y z ,wf ,(thm "_rl_w") ,(thm "_rl_f") ,(thm "_pl_at") ,(thm "_rl_pl") ,(thm "_u_at") ,(thm "_rl_u"))))
					(u (add-chain u "_rr_at" rl rf rr))
					(u (add-theorem u (thm "_sw_r") vxy (string-append (rel rr "x" "y") " → y ∈ imm_Racq " n " → " (rel hb "x" "y"))
						(r-all rr (λ (a b) (if (is? "Racq" b) `(lg_pair (le_imp_yes2 ,(yes hb a b))) `(lg_pair (le_imp_no2 (lg_fy ,(lit g "Racq" b)))))))))
					(u (add-theorem u (thm "_fa_at") vxy (string-append (rel po "x" "y") " → y ∈ imm_Facq " n " → " (rel fa "x" "y"))
						(r-all po (λ (a b) (if (is? "Facq" b) `(lg_pair (le_imp_yes2 ,(yes fa a b))) `(lg_pair (le_imp_no2 (lg_fy ,(lit g "Facq" b)))))))))
					(u (add-chain u "_sw_f" rr fa hb))
					(u (add-theorem u (thm "_hb_po") vxy (string-append (rel po "x" "y") " → " (rel hb "x" "y")) (r-all po (λ (a b) `(lg_pair ,(yes hb a b))))))
					(u (add-theorem u (thm "_hb_sw") '((a b set)) (string-append (named-rel "imm_sw" "a" "b") " → " (rel hb "a" "b"))
						`(!! le_sw_in x y z ,wf ,(thm "_release") ,(thm "_pl_at") ,(thm "_rl_pl") ,(thm "_rr_at") ,(thm "_sw_r") ,(thm "_fa_at") ,(thm "_sw_f"))))
					(u (add-order u "_hb_tr" hb))
					(u (add-theorem u (thm "_hb") '((a b set)) (string-append (named-rel "imm_hb" "a" "b") " → " (rel hb "a" "b"))
						`(!! le_hb x y z ,(thm "_hb_po") ,(thm "_hb_sw") ,(thm "_hb_tr"))))
					# --`eco`: PREFIX_necoB_A, that the pair is not in it, for the pairs that coherence and `psc` ask for
					(fr (compose-pairs (map reverse (r-pairs rf)) (r-pairs mo)))
					(eco (unique (append (r-pairs rf) (r-pairs mo) (compose-pairs (r-pairs mo) (r-pairs rf)) fr (compose-pairs fr (r-pairs rf)))))
					(eco? (λ (a b) (if (member (list a b) eco) #t #f)))
					(sc-fences (filter (λ (a) (is? "Fsc" a)) all))
					(psc? (λ (a b) (some? (λ (p) (and (r-has? hb a (car p)) (r-has? hb (cadr p) b))) eco)))
					(psc-free (fold append '() (map (λ (a) (map (λ (b) (list a b)) (filter (λ (b) (not (psc? a b))) sc-fences))) sc-fences)))
					(from-hb (λ (a) (map cadr (filter (λ (p) (= (car p) a)) (r-pairs hb)))))
					(into-hb (λ (b) (map car (filter (λ (p) (= (cadr p) b)) (r-pairs hb)))))
					(no-eco
						(unique
							(append
								(filter (λ (p) (not (eco? (car p) (cadr p)))) (map reverse (r-pairs hb)))
								(fold append '()
									(map (λ (p) (fold append '() (map (λ (c) (map (λ (d) (list c d)) (into-hb (cadr p)))) (from-hb (car p))))) psc-free)))))
					(neco (λ (b a) (if (member (list b a) no-eco) (thm "_neco" b "_" a) 'lg_fails)))
					(u (fold
						(λ (u p)
							(lets ((b (car p)) (a (cadr p)))
								(add-theorem u (neco b a) '() (string-append "¬ " (named-rel "imm_eco" (numeral b) (numeral a)))
									`(!! le_no_eco z w ,(set-of b) ,(set-of a) ,(not-related g 7 b a) ,(mo-from g b a) ,(fr-from g b a)))))
						u no-eco))
					# --coherence and atomicity
					(u (add-theorem u (thm "_coh") vxy (string-append (rel hb "x" "y") " → ¬ y = x ∧ ¬ " (named-rel "imm_eco" "y" "x"))
						(r-all hb (λ (a b) (if (= a b) 'lg_fails `(lg_pair (lg_and (le_differ ,(ne g b a)) (le_not_rel ,(neco b a)))))))))
					(u (add-theorem u (thm "_coherent") '() (string-append "imm_coherent " n) `(!! le_coherent x y ,(thm "_hb") ,(thm "_coh"))))
					(u (add-theorem u (thm "_atom") '((x y z w set))
						(string-append (rel rmw "x" "y") " → " (rel rf "w" "x") " → " (rel mo "w" "z") " → (¬ " (rel mo "z" "y") " ∨ " (rel po "x" "z") " ∨ "
							(rel po "z" "y") ")")
						(r-all rmw (λ (a b) `(le_atomic_case ,(r-into g rf a (λ (c) `(lg_via ,(r-from g mo c (λ (d) (leaf mo a d b)))))))))))
					(u (add-theorem u (thm "_atomic") '() (string-append "imm_atomic " n) `(!! le_atomic x y z w ,wf ,(thm "_atom"))))
					# --`ppo`
					(pp (made-rel g "p"
						(closure
							(append (r-pairs data) (r-pairs ctrl) (r-pairs casdep) (r-pairs addr) (compose-pairs (r-pairs addr) (r-pairs po))
								(filter (λ (p) (is? "Rex" (car p))) (r-pairs po)) (filter (λ (p) (r-has? po (car p) (cadr p))) (r-pairs rf))))))
					(u (add-made u g pp))
					(u (add-theorem u (thm "_p_data") vxy (string-append (rel data "x" "y") " → " (rel pp "x" "y")) (r-all data (λ (a b) `(lg_pair ,(yes pp a b))))))
					(u (add-theorem u (thm "_p_ctrl") vxy (string-append (rel ctrl "x" "y") " → " (rel pp "x" "y")) (r-all ctrl (λ (a b) `(lg_pair ,(yes pp a b))))))
					(u (add-theorem u (thm "_p_cas") vxy (string-append (rel casdep "x" "y") " → " (rel pp "x" "y"))
						(r-all casdep (λ (a b) `(lg_pair ,(yes pp a b))))))
					(u (add-theorem u (thm "_p_addr") xyz
						(string-append (rel addr "x" "y") " → " (rel pp "x" "y") " ∧ (" (rel po "y" "z") " → " (rel pp "x" "z") ")")
						(r-all addr
							(λ (a b)
								`(le_and1 (lg_pair ,(yes pp a b))
									(lg_com
										,(r-all po
											(λ (c d) (if (= b c) `(lg_trans_yes ,(r-proof pp a d)) `(lg_trans_no ,(ne g b c)))))))))))
					(u (add-theorem u (thm "_p_rex") vxy (string-append (rel po "x" "y") " → x ∈ ex_Rex " n " → " (rel pp "x" "y"))
						(r-all po
							(λ (a b) (if (is? "Rex" a) `(lg_pair (le_imp_yes2 ,(yes pp a b))) `(lg_pair (le_imp_no2 (lg_fx ,(lit g "Rex" a)))))))))
					(u (add-theorem u (thm "_p_rfi") vxy (string-append (rel rf "x" "y") " → " (rel po "x" "y") " → " (rel pp "x" "y"))
						(r-all rf
							(λ (a b)
								(if (r-has? po a b) `(lg_pair (le_imp_yes2 ,(yes pp a b))) `(lg_pair (le_imp_no2 (lg_com (le_not_rel ,(r-not g po a b))))))))))
					(u (add-order u "_p_tr" pp))
					(u (add-theorem u (thm "_ppo") '((a b set))
						(string-append (named-rel "imm_ppo" "a" "b") " → a ∈ ex_R " n " ∧ (" (rel pp "a" "b") " ∧ b ∈ ex_W " n ")")
						`(!! le_ppo x y z ,(thm "_p_data") ,(thm "_p_ctrl") ,(thm "_p_addr") ,(thm "_p_cas") ,(thm "_p_rex") ,(thm "_p_rfi") ,(thm "_p_tr"))))
					# --`ar`
					(bob?
						(λ (a b)
							(or (is? "Wrel" b) (is? "Racq" a) (is? "F" b) (is? "F" a) (and (is? "Wrel" a) (is? "W" b) (same-loc? g a b)))))
					(detour? (λ (a b) (some? (λ (d) (not (leaf? rf a d b))) (map cadr (filter (λ (p) (= (car p) a)) (r-pairs mo))))))
					(ar (made-rel g "ar"
						(closure
							(append
								(filter (λ (p) (not (r-has? po (car p) (cadr p)))) (r-pairs rf))
								(filter (λ (p) (or (bob? (car p) (cadr p)) (detour? (car p) (cadr p)))) (r-pairs po))
								(filter (λ (p) (and (is? "R" (car p)) (is? "W" (cadr p)))) (r-pairs pp))
								(filter (λ (p) (psc? (car p) (cadr p))) (two-of (λ (a b) (and (is? "Fsc" a) (is? "Fsc" b)))))))))
					(u (add-made u g ar))
					(u (add-theorem u (thm "_ar_rfe") vxy (string-append (rel rf "x" "y") " → ¬ " (rel po "x" "y") " → " (rel ar "x" "y"))
						(r-all rf
							(λ (a b) (if (r-has? po a b) `(lg_pair (le_imp_have2 ,(yes po a b))) `(lg_pair (le_imp_yes2 ,(yes ar a b))))))))
					(u (add-theorem u (thm "_ar_bob") vxy (string-append (rel po "x" "y") " → " (named-rel "imm_bob" "x" "y") " → " (rel ar "x" "y"))
						(r-all po
							(λ (a b)
								(if (bob? a b) `(lg_pair (le_imp_yes2 ,(yes ar a b)))
									`(lg_pair
										(le_imp_no2
											(le_no_bob ,(lit g "Wrel" b) ,(lit g "Racq" a) ,(lit g "F" b) ,(lit g "F" a)
												,(cond
													((not (is? "Wrel" a)) (inject-left 'lg_inl 'lg_inr 0 3 `(lg_fx ,(lit g "Wrel" a))))
													((not (is? "W" b)) (inject-left 'lg_inl 'lg_inr 1 3 `(lg_fy ,(lit g "W" b))))
													(else (inject-left 'lg_inl 'lg_inr 2 3 `(le_loc_ne ,(ev g a) ,(ev g b) ,(loc-ne g a b)))))))))))))
					(u (add-theorem u (thm "_ppo_in") vxy (string-append (rel pp "x" "y") " → x ∈ ex_R " n " → y ∈ ex_W " n " → " (rel ar "x" "y"))
						(r-all pp
							(λ (a b)
								(cond
									((not (is? "R" a)) `(lg_pair (le_imp_no2 (lg_fx ,(lit g "R" a)))))
									((not (is? "W" b)) `(lg_pair (le_imp_yes2 (le_imp_no2 (lg_fy ,(lit g "W" b))))))
									(else `(lg_pair (le_imp_yes2 (le_imp_yes2 ,(yes ar a b))))))))))
					(u (add-theorem u (thm "_ar_ppo") vxy (string-append (named-rel "imm_ppo" "x" "y") " → " (rel ar "x" "y"))
						`(le_ppo_in ,(thm "_ppo") ,(thm "_ppo_in"))))
					(u (add-theorem u (thm "_ar_det") vxy
						(string-append (rel po "x" "y") " → related (compose (imm_moe " n ") (imm_rfe " n ")) x y → " (rel ar "x" "y"))
						(r-all po
							(λ (a b)
								(if (detour? a b) `(lg_pair (le_imp_yes2 ,(yes ar a b)))
									`(lg_pair (le_imp_no2 (!! le_no_detour z ,(r-from g mo a (λ (d) (leaf rf a d b)))))))))))
					(u (add-theorem u (thm "_ar_psc") vxy (string-append (named-rel "imm_psc" "x" "y") " → " (rel ar "x" "y"))
						`(le_cases2 le_psc_events
							,(each-two g
								(λ (a b)
									(cond
										((r-has? ar a b) `(le_imp_yes2 ,(yes ar a b)))
										((not (is? "Fsc" a)) `(le_imp_no2 (le_contra_x le_psc_at ,(lit g "Fsc" a))))
										((not (is? "Fsc" b)) `(le_imp_no2 (le_contra_y le_psc_at ,(lit g "Fsc" b))))
										(else
											`(le_imp_no2
												(!! le_no_psc u v ,(thm "_hb")
													,(r-from g hb a (λ (c) `(le_psc_u ,(r-into g hb b (λ (d) `(le_stop_right ,(neco c d))))))))))))))))
					(u (add-theorem u (thm "_ar") vxy (string-append (named-rel "imm_ar" "x" "y") " → " (rel ar "x" "y"))
						`(le_ar ,(thm "_ar_rfe") ,(thm "_ar_bob") ,(thm "_ar_ppo") ,(thm "_ar_det") ,(thm "_ar_psc") ,(thm "_f" 15))))
					(u (add-theorem u (thm "_ar_irr") vx (string-append (rel ar "x" "x") " → ¬ " (rel ar "x" "x"))
						(r-all ar (λ (a b) (if (= a b) 'lg_fails `(lg_irr ,(ne g a b)))))))
					(u (add-order u "_ar_tr" ar))
					(u (add-theorem u (thm "_acyclic") '() (string-append "acyclic (imm_ar " n ")")
						`(!! le_acyclic x y z ,(thm "_ar") ,(thm "_ar_irr") ,(thm "_ar_tr"))))
					# --publication: what a barrier reaches by `ar` and `addr`
					(plain (null? (r-pairs addr)))
					(q (if plain ar (made-rel g "q" (closure (append (r-pairs ar) (r-pairs addr))))))
					(u (if plain u (add-made u g q)))
					(u (if plain u
						(add-theorem u (thm "_q_ar") vxy (string-append (named-rel "imm_ar" "x" "y") " → " (rel q "x" "y"))
							`(le_then ,(thm "_ar") ,(r-all ar (λ (a b) `(lg_pair ,(yes q a b))))))))
					(u (add-theorem u (thm "_q_addr") vxy (string-append (rel addr "x" "y") " → " (rel q "x" "y")) (r-all addr (λ (a b) `(lg_pair ,(yes q a b))))))
					(u (if plain u (add-order u "_q_tr" q)))
					(pub-at
						(λ (c a)
							(if (r-has? mo c a) 'lg_fails
								`(!! le_pub_at w ,(r-not g mo c a)
									,(r-into g rf c (λ (d) (if (r-has? mo d a) 'lg_fails `(le_stop_left ,(r-not g mo d a)))))))))
					(u (add-theorem u (thm "_pub") xyz
						(string-append (rel po "x" "y") " → x ∈ ex_W " n " → y ∈ raw_barrier " n " → (z = y ∨ " (rel q "y" "z") ") → ¬ " (rel mo "z" "x")
							" ∧ ¬ " (named-rel "ex_fr" "z" "x"))
						(r-all po
							(λ (a b)
								(cond
									((not (is? "W" a)) `(lg_pair (le_imp_no2 (lg_fx ,(lit g "W" a)))))
									((not (is? "barrier" b)) `(lg_pair (le_imp_yes2 (le_imp_no2 (lg_fy ,(lit g "barrier" b))))))
									(else `(le_pub_case ,(pub-at b a) ,(r-from g q b (λ (c) (pub-at c a))))))))))
					(u (add-theorem u (thm "_publication") '() (string-append "raw_publication " n)
						`(!! le_publication x y z ,wf ,(thm (if plain "_ar" "_q_ar")) ,(thm "_q_addr") ,(thm (if plain "_ar_tr" "_q_tr")) ,(thm "_pub"))))
					(u (add-theorem u (thm "_consistent") '() (string-append "raw_consistent " n)
						`(iani (iani (iani ,(thm "_imm_wf") ,(thm "_complete")) (iani (iani ,(thm "_coherent") ,(thm "_atomic")) ,(thm "_acyclic")))
							,(thm "_publication"))))
					# --races
					(conflict?
						(λ (a b)
							(and (not (= a b)) (is? "access" a) (is? "access" b) (same-loc? g a b) (or (is? "W" a) (is? "W" b)) (or (is? "na" a) (is? "na" b)))))
					(races (two-of (λ (a b) (and (conflict? a b) (not (r-has? hb a b)) (not (r-has? hb b a))))))
					# `sw` from below. The read that ends it at `b` from the write `w`: `b`, at least `acq`, or one before the fence `b` at least `acq`
					(sw-end
						(λ (w b) (find (λ (r) (and (r-has? rf w r) (or (and (= r b) (is? "Racq" r)) (and (r-has? po r b) (is? "Facq" b))))) all)))
					# (STEPS W R): from the write `v` along STEPS of `rf ; rmw`, each (W R U), to the write `W` that `R` of `sw-end` reads from, or #f
					(rs-to
						(λ (v b)
							(let loop ((w v) (steps '()) (seen (list v)))
								(let ((r (sw-end w b)))
									(if r (list (reverse steps) w r)
										(let next ((ps (filter (λ (p) (and (r-has? rf w (car p)) (not (memv (cadr p) seen)))) (r-pairs rmw))))
											(cond
												((null? ps) #f)
												((loop (cadr (car ps)) (cons (cons w (car ps)) steps) (cons (cadr (car ps)) seen)) => (λ (found) found))
												(else (next (cdr ps))))))))))
					# (V STEPS W R), V the write that starts it: `a`, at least `rel`, or one after the fence `a` at least `rel`; or #f
					(sw-low
						(λ (a b)
							(cond
								((is? "Wrel" a) (let ((t (rs-to a b))) (and t (cons a t))))
								((is? "Frel" a)
									(let next ((vs (filter (λ (v) (and (r-has? po a v) (is? "W" v))) all)))
										(cond
											((null? vs) #f)
											((rs-to (car vs) b) => (λ (t) (cons (car vs) t)))
											(else (next (cdr vs))))))
								(else #f))))
					# `related (imm_sw G) A B`
					(sw-proof
						(λ (a b)
							(lets ((t (sw-low a b)) (v (car t)) (steps (cadr t)) (w (caddr t)) (r (list-ref t 3))
									(rs
										(fold
											(λ (p s)
												`(le_rs_more ,(set-of v) ,(set-of (car s)) ,(set-of (cadr s)) ,(set-of (caddr s)) ,p ,(r-proof rf (car s) (cadr s))
													,(r-proof rmw (cadr s) (caddr s))))
											`(!! le_rs_none s ,(set-of v) ,(lit g "W" v)) steps))
									(release
										(if (= a v) `(!! le_release_write s ,(set-of a) ,(set-of w) ,(lit g "Wrel" a) ,rs)
											`(!! le_release_fence s ,(set-of a) ,(set-of v) ,(set-of w) ,(lit g "Frel" a) ,(r-proof po a v) ,rs))))
								(if (= r b) `(!! le_sw_read s ,(set-of a) ,(set-of w) ,(set-of r) ,release ,(r-proof rf w r) ,(lit g "Racq" r))
									`(!! le_sw_fence s ,(set-of a) ,(set-of w) ,(set-of r) ,(set-of b) ,release ,(r-proof rf w r) ,(r-proof po r b)
										,(lit g "Facq" b))))))
					(low? (λ (a b) (or (r-has? po a b) (if (sw-low a b) #t #f))))
					(step
						(λ (a b)
							(cond
								((r-has? po a b) `(le_hb_po ,(r-proof po a b)))
								((and (is? "Wrel" a) (is? "Racq" b) (r-has? rf a b)) `(le_hb_sw ,(lit g "Wrel" a) ,(lit g "Racq" b) ,(yes rf a b)))
								(else `(le_hb_sw_at ,(sw-proof a b))))))
					# `y = B → x = A → related (imm_hb G) x y` along the events `ms`, the bound variable of each step its own
					(along
						(λ (a ms)
							(let loop ((a a) (ms ms) (k 0))
								(if (null? (cdr ms)) (step a (car ms))
									`(!! le_hb_then ,(string->symbol (string-append "m" (number->string k))) ,(set-of (car ms)) ,(step a (car ms))
										,(loop (car ms) (cdr ms) (+ k 1)))))))
					(before (λ (a b) (let ((ms (way low? all a b (list a)))) (if ms (along a ms) #f))))
					(no-race
						(λ (a b)
							(lets ((d (λ (k t) (inject-left 'lg_inl 'lg_inr k 8 t))))
								(cond
									((= a b) (d 0 'lg_same))
									((not (is? "access" a)) (d 1 `(lg_fx ,(lit g "access" a))))
									((not (is? "access" b)) (d 2 `(lg_fy ,(lit g "access" b))))
									((not (same-loc? g a b)) (d 3 `(le_loc_ne ,(ev g a) ,(ev g b) ,(loc-ne g a b))))
									((not (or (is? "W" a) (is? "W" b))) (d 4 `(lg_and (lg_fx ,(lit g "W" a)) (lg_fy ,(lit g "W" b)))))
									((not (or (is? "na" a) (is? "na" b))) (d 5 `(lg_and (lg_fx ,(lit g "na" a)) (lg_fy ,(lit g "na" b)))))
									((before a b) (d 6 (before a b)))
									((before b a) (d 7 `(lg_com ,(before b a))))
									(else 'lg_fails))))))
				(if (null? races)
					(pipe u
						(add-theorem (thm "_no_ub") '() (string-append "¬ raw_ub " n) `(!! le_no_ub x y ,(each-two g (λ (a b) `(le_no_race ,(no-race a b))))))
						(add-theorem (thm "_allowed") '() (string-append "raw_consistent " n " ∧ ¬ raw_ub " n) `(iani ,(thm "_consistent") ,(thm "_no_ub"))))
					(lets ((a (car (car races))) (b (cadr (car races)))
							(u (add-theorem u (thm "_unordered") '()
								(string-append "¬ " (named-rel "imm_hb" (numeral a) (numeral b)) " ∧ ¬ " (named-rel "imm_hb" (numeral b) (numeral a)))
								`(iani (!! le_not_hb x y ,(thm "_hb") ,(set-of a) ,(set-of b) ,(r-not g hb a b))
									(!! le_not_hb x y ,(thm "_hb") ,(set-of b) ,(set-of a) ,(r-not g hb b a))))))
						(add-theorem u (thm "_ub") '() (string-append "raw_ub " n)
							`(!! le_race x y ,(thm "_consistent") ,(thm "_hb") ,(set-of a) ,(set-of b)
								(lg_and
									(lg_and (lg_and (lg_fx ,(lit g "access" a)) (lg_fy ,(lit g "access" b))) (le_loc_eq ,(ev g a) ,(ev g b)))
									(lg_and ,(if (is? "W" a) `(lg_inl (lg_fx ,(lit g "W" a))) `(lg_inr (lg_fy ,(lit g "W" b))))
										,(if (is? "na" a) `(lg_inl (lg_fx ,(lit g "na" a))) `(lg_inr (lg_fy ,(lit g "na" b))))))
								,(ne g a b) ,(r-not g hb a b) ,(r-not g hb b a)))))))
		# The theorems of the litmus test g, a graph with any orders, fences, dependencies and updates, in the unit u: PREFIX_set,
		# that the graph is a set, PREFIX_consistent, that raw memory allows it, and then PREFIX_no_ub and PREFIX_allowed if no
		# 2 accesses race, else PREFIX_unordered, that `hb` orders the first 2 that do neither way, and PREFIX_ub, undefined behaviour
		(define (litmus-graph u g)
			(pipe (add-fields u g) (add-differences g) (add-members g) (add-tables g) (add-events g) (add-literals g) (add-checks g) (add-general g)))))

