(define-library (model memory litmus graph)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core form) assert-text)
		(prefix (only (model memory litmus plain) F) model/memory/litmus/plain:)
		(prefix (only (model memory exec finite_graph) F) model/memory/exec/finite_graph:)
		(prefix (only (logic word lia) F) logic/word/lia:))
	(export F litmus-plain litmus-related add-theorem named app numeral set-of g-name g-events g-relation members chain
		field-text ne member-proof related-proof ev tid-of kind-of loc-of ids in? each-event each-two inject not-related
		add-fields add-differences add-members add-tables add-events add-checks position unique unary-ne event-of lit
		kinds orders kind-of-event ord-of-event exclusive-event? number pair-of mo-from fr-from same-loc? loc-ne)
	(begin
		(define F (unit "model/memory/litmus/graph"))
		(import-unit F model/memory/litmus/plain:F)
		(import-unit F model/memory/exec/finite_graph:F)
		(import-unit F logic/word/lia:F)
		# --Members of a class that is written out
		(theorem F pub lg_nat_set ((A class) (h #"pNat A")) #"is_set A" '(ax_mp h (!! eximi n anr)))
		(theorem F lg_in_adjoin ((D E Q class) (h #"is_set Q")) #"Q ∈ adjoin_class D E ↔ Q ∈ D ∨ Q = E"
			(proof
				(m #"q ∈ adjoin_class D E ↔ q ∈ D ∨ q = E" in_adjoin)
				(c1 #"q = Q → (q ∈ adjoin_class D E ↔ Q ∈ adjoin_class D E)" (by congr))
				(c2 #"q = Q → (q ∈ D ↔ Q ∈ D)" (by congr))
				(c3 #"q = Q → (q = E ↔ Q = E)" (by congr))
				(k #"q = Q → (Q ∈ adjoin_class D E ↔ Q ∈ D ∨ Q = E)" (by taut m c1 c2 c3))
				(ax_mp h (!! eex q k))))
		(theorem F pub lg_last ((D E class) (h #"is_set E")) #"E ∈ adjoin_class D E"
			(proof
				(m #"E ∈ adjoin_class D E ↔ E ∈ D ∨ E = E" (lg_in_adjoin h))
				(e #"E = E" mEqId)
				(by taut m e)))
		(theorem F pub lg_still ((D E Q class) (h #"Q ∈ D")) #"Q ∈ adjoin_class D E"
			(proof
				(m #"Q ∈ adjoin_class D E ↔ Q ∈ D ∨ Q = E" (lg_in_adjoin (ax_mp h mem_is_set)))
				(by taut m h)))
		(theorem F pub lg_member ((C D Q class) (e #"C = D") (h #"Q ∈ D")) #"Q ∈ C"
			(proof
				(c #"C = D → (Q ∈ C ↔ Q ∈ D)" (by congr))
				(by taut c e h)))
		(theorem F pub lg_none ((Q class)) #"¬ Q ∈ empty_class" 'not_in_empty)
		(theorem F pub lg_absent ((D E Q class) (s #"is_set Q") (h #"¬ Q ∈ D") (n #"¬ Q = E")) #"¬ Q ∈ adjoin_class D E"
			(proof
				(m #"Q ∈ adjoin_class D E ↔ Q ∈ D ∨ Q = E" (lg_in_adjoin s))
				(by taut m h n)))
		(theorem F pub lg_not_member ((C D Q class) (e #"C = D") (h #"¬ Q ∈ D")) #"¬ Q ∈ C"
			(proof
				(c #"C = D → (Q ∈ C ↔ Q ∈ D)" (by congr))
				(by taut c e h)))
		(theorem F pub lg_adjoin_eq ((C D X class) (h #"C = D")) #"adjoin_class C X = adjoin_class D X"
			(proof
				(c #"C = D → adjoin_class C X = adjoin_class D X" (by congr))
				(ax_mp h c)))
		(theorem F pub lg_zero_ne ((A class) (h #"pNat A")) #"¬ mz = ms A"
			(proof
				(a #"pNat A → ¬ ms A = mz" pPeano1)
				(b #"mz = ms A → ms A = mz" Teqcom)
				(by taut h a b)))
		(theorem F pub lg_succ_ne ((A B class) (ha #"pNat A") (hb #"pNat B") (n #"¬ A = B")) #"¬ ms A = ms B"
			(proof
				(a #"pNat A → pNat B → (ms A = ms B ↔ A = B)" pPeano2)
				(by taut ha hb n a)))
		(theorem F pub lg_value ((D H A V class) (e #"D = H") (v #"value_defined H A ∧ value H A = V")) #"value D A = V"
			(proof
				(c #"D = H → value D A = value H A" (by congr))
				(t #"value D A = value H A → value H A = V → value D A = V" Teqtr)
				(by taut e v c t)))
		# --Events
		(def F pub lg_event ((G A T K L O V class)) wff
			#"A ∈ ex_E G ∧ ((ex_tid G A = T ∧ ex_kind G A = K) ∧ (ex_loc G A = L ∧ ex_ord G A = O)) ∧ (ex_val G A = V ∧ ex_excl G A = excl_no)")
		(theorem F pub lg_event_of ((G A T K L O V class) (i #"A ∈ ex_E G") (t #"ex_tid G A = T") (k #"ex_kind G A = K") (l #"ex_loc G A = L")
				(o #"ex_ord G A = O") (v #"ex_val G A = V") (e #"ex_excl G A = excl_no")) #"lg_event G A T K L O V"
			(proof (by taut i t k l o v e (lg_event G A T K L O V))))
		(theorem F pub lg_event_val ((G A T K L O V class)) #"lg_event G A T K L O V → ex_val G A = V"
			(proof (by taut (lg_event G A T K L O V))))
		(theorem F pub lg_finite ((C D class) (he #"C = D") (h1 #"finite D")) #"finite C"
			(proof
				(c1 #"C = D → (finite C ↔ finite D)" (by congr))
				(by taut c1 he h1)))
		(theorem F pub lg_on ((C R S class) (he #"R = S") (h1 #"relation_on C S")) #"relation_on C R"
			(proof
				(c1 #"R = S → (relation_on C R ↔ relation_on C S)" (by congr))
				(by taut c1 he h1)))
		(theorem F pub lg_label ((G D H E class) (hq #"ex_E G = E") (he #"D = H") (h1 #"function_on E H ∧ domain_in E H")) #"label_on G D"
			(proof
				(c1 #"ex_E G = E ∧ D = H → (function_on (ex_E G) D ↔ function_on E H)" (by congr))
				(c2 #"ex_E G = E ∧ D = H → (domain_in (ex_E G) D ↔ domain_in E H)" (by congr))
				(by taut hq he h1 c1 c2 (label_on G D))))
		(theorem F pub lg_labels ((G class) (h1 #"label_on G (ex_tids G)") (h2 #"label_on G (ex_kinds G)") (h3 #"label_on G (ex_locs G)")
				(h4 #"label_on G (ex_ords G)") (h5 #"label_on G (ex_vals G)") (h6 #"label_on G (ex_excls G)")) #"wf_labels G"
			(proof (by taut h1 h2 h3 h4 h5 h6 (wf_labels G))))
		(theorem F pub lg_pair_left ((A B C D class) (sa #"is_set A") (sb #"is_set B") (sc #"is_set C") (sd #"is_set D") (hn #"¬ A = C")) #"¬ pair A B = pair C D"
			(proof
				(i1 #"is_set A → is_set B → is_set C → is_set D → pair A B = pair C D → A = C ∧ B = D" pair_inj)
				(by taut i1 sa sb sc sd hn)))
		(theorem F pub lg_pair_right ((A B C D class) (sa #"is_set A") (sb #"is_set B") (sc #"is_set C") (sd #"is_set D") (hn #"¬ B = D")) #"¬ pair A B = pair C D"
			(proof
				(i1 #"is_set A → is_set B → is_set C → is_set D → pair A B = pair C D → A = C ∧ B = D" pair_inj)
				(by taut i1 sa sb sc sd hn)))
		(theorem F pub lg_ne_com ((A B class) (hn #"¬ B = A")) #"¬ A = B"
			(proof
				(c1 #"A = B → B = A" Teqcom)
				(by taut c1 hn)))
		# --What holds of the event `A` holds of `x` where `x = A`
		(theorem F pub lg_is_write ((G A T L O V class) (x set) (he #"lg_event G A T kind_write L O V")) #"x = A → x ∈ ex_W G"
			(proof
				(c1 #"x = A → (lg_event G x T kind_write L O V ↔ lg_event G A T kind_write L O V)" (by congr))
				(m1 #"x ∈ ex_W G ↔ x ∈ ex_E G ∧ ex_kind G x = kind_write" in_ex_W)
				(by taut c1 he m1 (lg_event G x T kind_write L O V))))
		(theorem F pub lg_not_write ((G A T L O V class) (x set) (he #"lg_event G A T kind_read L O V")) #"x = A → ¬ x ∈ ex_W G"
			(proof
				(c1 #"x = A → (lg_event G x T kind_read L O V ↔ lg_event G A T kind_read L O V)" (by congr))
				(m1 #"x ∈ ex_W G ↔ x ∈ ex_E G ∧ ex_kind G x = kind_write" in_ex_W)
				(q1 #"ex_kind G x = kind_read → ex_kind G x = kind_write → kind_read = kind_write" Teqtr3)
				(kd #"¬ kind_read = kind_write ∧ ¬ kind_read = kind_fence ∧ ¬ kind_write = kind_fence" kinds_differ)
				(by taut c1 he m1 q1 kd (lg_event G x T kind_read L O V))))
		(theorem F pub lg_not_read ((G A T L O V class) (x set) (he #"lg_event G A T kind_write L O V")) #"x = A → ¬ x ∈ ex_R G"
			(proof
				(c1 #"x = A → (lg_event G x T kind_write L O V ↔ lg_event G A T kind_write L O V)" (by congr))
				(m1 #"x ∈ ex_R G ↔ x ∈ ex_E G ∧ ex_kind G x = kind_read" in_ex_R)
				(q1 #"ex_kind G x = kind_read → ex_kind G x = kind_write → kind_read = kind_write" Teqtr3)
				(kd #"¬ kind_read = kind_write ∧ ¬ kind_read = kind_fence ∧ ¬ kind_write = kind_fence" kinds_differ)
				(by taut c1 he m1 q1 kd (lg_event G x T kind_write L O V))))
		(theorem F pub lg_is_init ((G A K L O V class) (x set) (he #"lg_event G A tid_init K L O V")) #"x = A → x ∈ ex_init G"
			(proof
				(c1 #"x = A → (lg_event G x tid_init K L O V ↔ lg_event G A tid_init K L O V)" (by congr))
				(m1 #"x ∈ ex_init G ↔ x ∈ ex_E G ∧ ex_tid G x = tid_init" in_ex_init)
				(by taut c1 he m1 (lg_event G x tid_init K L O V))))
		(theorem F pub lg_not_init ((G A T K L O V class) (x set) (he #"lg_event G A T K L O V") (hn #"¬ T = tid_init")) #"x = A → ¬ x ∈ ex_init G"
			(proof
				(c1 #"x = A → (lg_event G x T K L O V ↔ lg_event G A T K L O V)" (by congr))
				(m1 #"x ∈ ex_init G ↔ x ∈ ex_E G ∧ ex_tid G x = tid_init" in_ex_init)
				(q1 #"ex_tid G x = T → ex_tid G x = tid_init → T = tid_init" Teqtr3)
				(by taut c1 he hn m1 q1 (lg_event G x T K L O V))))
		(theorem F pub lg_plain_read ((G A T L V class) (x set) (he #"lg_event G A T kind_read L ord_rlx V"))
			#"x = A → ((ex_ord G x = ord_rlx ∧ ex_excl G x = excl_no) ∧ ¬ x ∈ ex_F G)"
			(proof
				(c1 #"x = A → (lg_event G x T kind_read L ord_rlx V ↔ lg_event G A T kind_read L ord_rlx V)" (by congr))
				(m1 #"x ∈ ex_F G ↔ x ∈ ex_E G ∧ ex_kind G x = kind_fence" in_ex_F)
				(q1 #"ex_kind G x = kind_read → ex_kind G x = kind_fence → kind_read = kind_fence" Teqtr3)
				(kd #"¬ kind_read = kind_write ∧ ¬ kind_read = kind_fence ∧ ¬ kind_write = kind_fence" kinds_differ)
				(by taut c1 he m1 q1 kd (lg_event G x T kind_read L ord_rlx V))))
		(theorem F pub lg_plain_write ((G A T L V class) (x set) (he #"lg_event G A T kind_write L ord_rlx V"))
			#"x = A → ((ex_ord G x = ord_rlx ∧ ex_excl G x = excl_no) ∧ ¬ x ∈ ex_F G)"
			(proof
				(c1 #"x = A → (lg_event G x T kind_write L ord_rlx V ↔ lg_event G A T kind_write L ord_rlx V)" (by congr))
				(m1 #"x ∈ ex_F G ↔ x ∈ ex_E G ∧ ex_kind G x = kind_fence" in_ex_F)
				(q1 #"ex_kind G x = kind_write → ex_kind G x = kind_fence → kind_write = kind_fence" Teqtr3)
				(kd #"¬ kind_read = kind_write ∧ ¬ kind_read = kind_fence ∧ ¬ kind_write = kind_fence" kinds_differ)
				(by taut c1 he m1 q1 kd (lg_event G x T kind_write L ord_rlx V))))
		(theorem F pub lg_has ((R C A class) (x set) (bound y set) (sc #"is_set C") (h1 #"related R C A")) #"x = A → ∃ y related R y x"
			(proof
				(c1 #"v = C ∧ x = A → (related R v x ↔ related R C A)" (by congr))
				(k1 #"v = C ∧ x = A → related R v x" (by taut c1 h1))
				(k2 #"v = C ∧ x = A → ∃ y related R y x" (by exi k1 v))
				(k3 #"v = C → x = A → ∃ y related R y x" (by taut k2))
				(ax_mp sc (!! eex v k3))))
		(theorem F pub lg_write ((G A T L O V class) (he #"lg_event G A T kind_write L O V")) #"A ∈ ex_W G"
			(proof
				(k1 #"x = A → x ∈ ex_W G" (lg_is_write he))
				(c1 #"x = A → (x ∈ ex_W G ↔ A ∈ ex_W G)" (by congr))
				(k2 #"x = A → A ∈ ex_W G" (by taut k1 c1))
				(i1 #"A ∈ ex_E G" (by taut he (lg_event G A T kind_write L O V)))
				(ax_mp (ax_mp i1 mem_is_set) (!! eex x k2))))
		# --What holds of the events `A` and `B` holds of `x` and `y` where `x = A` and `y = B`
		(theorem F pub lg_same ((A class) (x y set)) #"y = A → x = A → x = y"
			(proof
				(q1 #"x = A → y = A → x = y" (exp (mEqTrd anl (opsSym anr))))
				(by taut q1)))
		(theorem F pub lg_rel ((R A B class) (x y set) (h1 #"related R A B")) #"y = B → x = A → related R x y"
			(proof
				(c1 #"y = B ∧ x = A → (related R x y ↔ related R A B)" (by congr))
				(by taut c1 h1)))
		(theorem F pub lg_rel_back ((R A B class) (x y set) (h1 #"related R B A")) #"y = B → x = A → related R y x"
			(proof
				(c1 #"y = B ∧ x = A → (related R y x ↔ related R B A)" (by congr))
				(by taut c1 h1)))
		(theorem F pub lg_tid_ne ((G A T K L O V B T2 K2 L2 O2 V2 class) (x y set) (ha #"lg_event G A T K L O V") (hb #"lg_event G B T2 K2 L2 O2 V2") (hn #"¬ T = T2"))
			#"y = B → x = A → ¬ ex_tid G x = ex_tid G y"
			(proof
				(c1 #"x = A → (lg_event G x T K L O V ↔ lg_event G A T K L O V)" (by congr))
				(c2 #"y = B → (lg_event G y T2 K2 L2 O2 V2 ↔ lg_event G B T2 K2 L2 O2 V2)" (by congr))
				(c3 #"ex_tid G x = T ∧ ex_tid G y = T2 → (ex_tid G x = ex_tid G y ↔ T = T2)" (by congr))
				(by taut c1 c2 c3 ha hb hn (lg_event G x T K L O V) (lg_event G y T2 K2 L2 O2 V2))))
		(theorem F pub lg_tid_eq ((G A T K L O V B K2 L2 O2 V2 class) (x y set) (ha #"lg_event G A T K L O V") (hb #"lg_event G B T K2 L2 O2 V2"))
			#"y = B → x = A → ex_tid G x = ex_tid G y"
			(proof
				(c1 #"x = A → (lg_event G x T K L O V ↔ lg_event G A T K L O V)" (by congr))
				(c2 #"y = B → (lg_event G y T K2 L2 O2 V2 ↔ lg_event G B T K2 L2 O2 V2)" (by congr))
				(q1 #"ex_tid G x = T → ex_tid G y = T → ex_tid G x = ex_tid G y" (exp (mEqTrd anl (opsSym anr))))
				(by taut c1 c2 q1 ha hb (lg_event G x T K L O V) (lg_event G y T K2 L2 O2 V2))))
		(theorem F pub lg_loc_ne ((G A T K L O V B T2 K2 L2 O2 V2 class) (x y set) (ha #"lg_event G A T K L O V") (hb #"lg_event G B T2 K2 L2 O2 V2") (hn #"¬ L = L2"))
			#"y = B → x = A → ¬ ex_loc G x = ex_loc G y"
			(proof
				(c1 #"x = A → (lg_event G x T K L O V ↔ lg_event G A T K L O V)" (by congr))
				(c2 #"y = B → (lg_event G y T2 K2 L2 O2 V2 ↔ lg_event G B T2 K2 L2 O2 V2)" (by congr))
				(c3 #"ex_loc G x = L ∧ ex_loc G y = L2 → (ex_loc G x = ex_loc G y ↔ L = L2)" (by congr))
				(by taut c1 c2 c3 ha hb hn (lg_event G x T K L O V) (lg_event G y T2 K2 L2 O2 V2))))
		(theorem F pub lg_loc_eq ((G A T K L O V B T2 K2 O2 V2 class) (x y set) (ha #"lg_event G A T K L O V") (hb #"lg_event G B T2 K2 L O2 V2"))
			#"y = B → x = A → ex_loc G x = ex_loc G y"
			(proof
				(c1 #"x = A → (lg_event G x T K L O V ↔ lg_event G A T K L O V)" (by congr))
				(c2 #"y = B → (lg_event G y T2 K2 L O2 V2 ↔ lg_event G B T2 K2 L O2 V2)" (by congr))
				(q1 #"ex_loc G x = L → ex_loc G y = L → ex_loc G x = ex_loc G y" (exp (mEqTrd anl (opsSym anr))))
				(by taut c1 c2 q1 ha hb (lg_event G x T K L O V) (lg_event G y T2 K2 L O2 V2))))
		# A write and a read of 1 location and value, what `rf` takes
		(theorem F pub lg_rf_pair ((G A T L O V B T2 O2 class) (x y set) (ha #"lg_event G A T kind_write L O V") (hb #"lg_event G B T2 kind_read L O2 V"))
			#"y = B → x = A → ((x ∈ ex_W G ∧ y ∈ ex_R G) ∧ (ex_loc G x = ex_loc G y ∧ ex_val G x = ex_val G y))"
			(proof
				(c1 #"x = A → (lg_event G x T kind_write L O V ↔ lg_event G A T kind_write L O V)" (by congr))
				(c2 #"y = B → (lg_event G y T2 kind_read L O2 V ↔ lg_event G B T2 kind_read L O2 V)" (by congr))
				(m1 #"x ∈ ex_W G ↔ x ∈ ex_E G ∧ ex_kind G x = kind_write" in_ex_W)
				(m2 #"y ∈ ex_R G ↔ y ∈ ex_E G ∧ ex_kind G y = kind_read" in_ex_R)
				(q1 #"ex_loc G x = L → ex_loc G y = L → ex_loc G x = ex_loc G y" (exp (mEqTrd anl (opsSym anr))))
				(q2 #"ex_val G x = V → ex_val G y = V → ex_val G x = ex_val G y" (exp (mEqTrd anl (opsSym anr))))
				(by taut c1 c2 m1 m2 q1 q2 ha hb (lg_event G x T kind_write L O V) (lg_event G y T2 kind_read L O2 V))))
		# --How the cases are put together
		(theorem F pub lg_fx ((a b f wff) (h1 #"a → f")) #"b → a → f" (proof (by taut h1)))
		(theorem F pub lg_fy ((a b f wff) (h1 #"b → f")) #"b → a → f" (proof (by taut h1)))
		(theorem F pub lg_inl ((a b f g wff) (h1 #"b → a → f")) #"b → a → f ∨ g" (proof (by taut h1)))
		(theorem F pub lg_inr ((a b f g wff) (h1 #"b → a → g")) #"b → a → f ∨ g" (proof (by taut h1)))
		(theorem F pub lg_inl1 ((a f g wff) (h1 #"a → f")) #"a → f ∨ g" (proof (by taut h1)))
		(theorem F pub lg_inr1 ((a f g wff) (h1 #"a → g")) #"a → f ∨ g" (proof (by taut h1)))
		(theorem F pub lg_and ((a b f g wff) (h1 #"b → a → f") (h2 #"b → a → g")) #"b → a → f ∧ g" (proof (by taut h1 h2)))
		(theorem F pub lg_com ((a b f wff) (h1 #"a → b → f")) #"b → a → f" (proof (by taut h1)))
		(theorem F pub lg_pair ((a b f wff) (h1 #"b → a → f")) #"a ∧ b → f" (proof (by taut h1)))
		# 2 numbers for 1 variable
		(theorem F pub lg_irr ((A B class) (x set) (p wff) (hn #"¬ A = B")) #"x = A ∧ x = B → p"
			(proof
				(q1 #"x = A → x = B → A = B" Teqtr3)
				(by taut q1 hn)))
		(theorem F pub lg_trans_no ((A B C D class) (x y z set) (p wff) (hn #"¬ B = C")) #"y = C ∧ z = D → x = A ∧ y = B → p"
			(proof
				(q1 #"y = B → y = C → B = C" Teqtr3)
				(by taut q1 hn)))
		(theorem F pub lg_trans_yes ((R A B C D class) (x y z set) (h1 #"related R A D")) #"y = C ∧ z = D → x = A ∧ y = B → related R x z"
			(proof
				(c1 #"x = A ∧ z = D → (related R x z ↔ related R A D)" (by congr))
				(by taut c1 h1)))
		(theorem F pub lg_fun_no ((A B C D class) (x y z set) (p wff) (hn #"¬ C = D")) #"y = B ∧ z = D → x = A ∧ z = C → p"
			(proof
				(q1 #"z = C → z = D → C = D" Teqtr3)
				(by taut q1 hn)))
		(theorem F pub lg_fun_same ((A C D class) (x y z set)) #"y = A ∧ z = D → x = A ∧ z = C → x = y"
			(proof
				(q1 #"x = A → y = A → x = y" (exp (mEqTrd anl (opsSym anr))))
				(by taut q1)))
		# --Each member of a class, and each pair of a relation, that is written out
		(theorem F pub lg_each_none ((x set) (p wff)) #"x ∈ empty_class → p"
			(proof
				(n1 #"¬ x ∈ empty_class" in_empty)
				(by taut n1)))
		(theorem F pub lg_each_put ((C A class) (x set) (p wff) (h1 #"x ∈ C → p") (h2 #"x = A → p")) #"x ∈ adjoin_class C A → p"
			(proof
				(m1 #"x ∈ adjoin_class C A ↔ x ∈ C ∨ x = A" in_adjoin)
				(by taut m1 h1 h2)))
		(theorem F pub lg_each_eq ((C D class) (x set) (p wff) (he #"C = D") (h1 #"x ∈ D → p")) #"x ∈ C → p"
			(proof
				(c1 #"C = D → (x ∈ C ↔ x ∈ D)" (by congr))
				(by taut c1 he h1)))
		(theorem F lg_related_adjoin ((R A B P Q class) (sp #"is_set P") (sq #"is_set Q") (sa #"is_set A") (sb #"is_set B"))
			#"related (adjoin_class R (pair A B)) P Q ↔ related R P Q ∨ (P = A ∧ Q = B)"
			(proof
				(m1 #"pair P Q ∈ adjoin_class R (pair A B) ↔ pair P Q ∈ R ∨ pair P Q = pair A B" (lg_in_adjoin (pair_is_set sp sq)))
				(i1 #"is_set P → is_set Q → is_set A → is_set B → pair P Q = pair A B → P = A ∧ Q = B" pair_inj)
				(e1 #"P = A → Q = B → pair P Q = pair A B" pair_eq)
				(d1 #"related (adjoin_class R (pair A B)) P Q ↔ pair P Q ∈ adjoin_class R (pair A B)" Lbiid)
				(d2 #"related R P Q ↔ pair P Q ∈ R" Lbiid)
				(by taut m1 i1 e1 d1 d2 sp sq sa sb)))
		(theorem F lg_related_none ((P Q class)) #"¬ related empty_class P Q"
			(proof
				(d1 #"related empty_class P Q ↔ pair P Q ∈ empty_class" Lbiid)
				(n1 #"¬ pair P Q ∈ empty_class" not_in_empty)
				(by taut d1 n1)))
		(theorem F pub lg_all_none ((x y set) (p wff)) #"related empty_class x y → p"
			(proof
				(n1 #"¬ related empty_class x y" lg_related_none)
				(by taut n1)))
		(theorem F pub lg_all_put ((R A B class) (x y set) (p wff) (sa #"is_set A") (sb #"is_set B") (h1 #"related R x y → p") (h2 #"x = A ∧ y = B → p"))
			#"related (adjoin_class R (pair A B)) x y → p"
			(proof
				(m1 #"related (adjoin_class R (pair A B)) x y ↔ related R x y ∨ (x = A ∧ y = B)" (related_adjoin sa sb))
				(by taut m1 h1 h2)))
		(theorem F pub lg_all_eq ((R S class) (x y set) (p wff) (he #"R = S") (h1 #"related S x y → p")) #"related R x y → p"
			(proof
				(c1 #"R = S → (related R x y ↔ related S x y)" (by congr))
				(by taut c1 he h1)))
		# The pairs from the event `A`
		(theorem F pub lg_from_none ((A class) (z set) (p wff)) #"related empty_class A z → p"
			(proof
				(n1 #"¬ related empty_class A z" lg_related_none)
				(by taut n1)))
		(theorem F pub lg_from_put ((R A D class) (z set) (p wff) (sa #"is_set A") (sd #"is_set D") (h1 #"related R A z → p") (h2 #"z = D → p"))
			#"related (adjoin_class R (pair A D)) A z → p"
			(proof
				(m1 #"related (adjoin_class R (pair A D)) A z ↔ related R A z ∨ (A = A ∧ z = D)" (lg_related_adjoin sa set_is_set sa sd))
				(by taut m1 h1 h2)))
		(theorem F pub lg_from_skip ((R A C D class) (z set) (p wff) (sa #"is_set A") (sc #"is_set C") (sd #"is_set D") (hn #"¬ A = C") (h1 #"related R A z → p"))
			#"related (adjoin_class R (pair C D)) A z → p"
			(proof
				(m1 #"related (adjoin_class R (pair C D)) A z ↔ related R A z ∨ (A = C ∧ z = D)" (lg_related_adjoin sa set_is_set sc sd))
				(by taut m1 h1 hn)))
		(theorem F pub lg_from_eq ((R S A class) (z set) (p wff) (he #"R = S") (h1 #"related S A z → p")) #"related R A z → p"
			(proof
				(c1 #"R = S → (related R A z ↔ related S A z)" (by congr))
				(by taut c1 he h1)))
		# The pairs to the event `B`
		(theorem F pub lg_into_none ((B class) (w set) (p wff)) #"related empty_class w B → p"
			(proof
				(n1 #"¬ related empty_class w B" lg_related_none)
				(by taut n1)))
		(theorem F pub lg_into_put ((R C B class) (w set) (p wff) (sc #"is_set C") (sb #"is_set B") (h1 #"related R w B → p") (h2 #"w = C → p"))
			#"related (adjoin_class R (pair C B)) w B → p"
			(proof
				(m1 #"related (adjoin_class R (pair C B)) w B ↔ related R w B ∨ (w = C ∧ B = B)" (lg_related_adjoin set_is_set sb sc sb))
				(by taut m1 h1 h2)))
		(theorem F pub lg_into_skip ((R B C D class) (w set) (p wff) (sb #"is_set B") (sc #"is_set C") (sd #"is_set D") (hn #"¬ B = D") (h1 #"related R w B → p"))
			#"related (adjoin_class R (pair C D)) w B → p"
			(proof
				(m1 #"related (adjoin_class R (pair C D)) w B ↔ related R w B ∨ (w = C ∧ B = D)" (lg_related_adjoin set_is_set sb sc sd))
				(by taut m1 h1 hn)))
		(theorem F pub lg_into_eq ((R S B class) (w set) (p wff) (he #"R = S") (h1 #"related S w B → p")) #"related R w B → p"
			(proof
				(c1 #"R = S → (related R w B ↔ related S w B)" (by congr))
				(by taut c1 he h1)))
		# --`eco` from the event `B` doesn't reach the event `A`
		(theorem F pub lg_stop ((R D A class) (z set) (hn #"¬ D = A") (h1 #"¬ related R D A")) #"z = D → ¬ (z = A ∨ related R z A)"
			(proof
				(c1 #"z = D → (z = A ↔ D = A)" (by congr))
				(c2 #"z = D → (related R z A ↔ related R D A)" (by congr))
				(by taut c1 c2 hn h1)))
		(theorem F pub lg_via ((R C class) (w z set) (p wff) (h1 #"related R C z → p")) #"w = C → related R w z → p"
			(proof
				(c1 #"w = C → (related R w z ↔ related R C z)" (by congr))
				(by taut c1 h1)))
		(theorem F pub lg_no_eco ((G B A class) (x y set) (bound z w set) (h1 #"¬ related (ex_rf G) B A")
				(h2 #"related (ex_mo G) B z → ¬ (z = A ∨ related (ex_rf G) z A)")
				(h3 #"related (ex_rf G) w B → related (ex_mo G) w z → ¬ (z = A ∨ related (ex_rf G) z A)"))
			#"y = B → x = A → ¬ related (imm_eco G) y x"
			(proof
				(e1 #"related (imm_eco G) y x ↔ related (ex_rf G) y x ∨ ∃ z (related (ex_mo G) y z ∧ (z = x ∨ related (ex_rf G) z x)) ∨ ∃ z (related (ex_fr G) y z ∧ (z = x ∨ related (ex_rf G) z x))" (!! related_imm_eco z))
				(c1 #"y = B ∧ x = A → (related (ex_rf G) y x ↔ related (ex_rf G) B A)" (by congr))
				(c2 #"y = B ∧ x = A → (related (ex_mo G) y z ↔ related (ex_mo G) B z)" (by congr))
				(c3 #"y = B ∧ x = A → (z = x ∨ related (ex_rf G) z x ↔ z = A ∨ related (ex_rf G) z A)" (by congr))
				(k2 #"related (ex_mo G) y z ∧ (z = x ∨ related (ex_rf G) z x) → (y = B ∧ x = A → ¬ T.)" (by taut c2 c3 h2))
				(k3 #"∃ z (related (ex_mo G) y z ∧ (z = x ∨ related (ex_rf G) z x)) → (y = B ∧ x = A → ¬ T.)" (!! eex z k2))
				(f1 #"related (ex_fr G) y z ↔ ∃ w (related (ex_rf G) w y ∧ related (ex_mo G) w z)" (!! related_ex_fr w))
				(c4 #"y = B ∧ x = A → (related (ex_rf G) w y ↔ related (ex_rf G) w B)" (by congr))
				(k4 #"related (ex_rf G) w y ∧ related (ex_mo G) w z → (y = B ∧ x = A → ¬ (z = x ∨ related (ex_rf G) z x))" (by taut c4 c3 h3))
				(k5 #"∃ w (related (ex_rf G) w y ∧ related (ex_mo G) w z) → (y = B ∧ x = A → ¬ (z = x ∨ related (ex_rf G) z x))" (!! eex w k4))
				(k6 #"related (ex_fr G) y z ∧ (z = x ∨ related (ex_rf G) z x) → (y = B ∧ x = A → ¬ T.)" (by taut f1 k5))
				(k7 #"∃ z (related (ex_fr G) y z ∧ (z = x ∨ related (ex_rf G) z x)) → (y = B ∧ x = A → ¬ T.)" (!! eex z k6))
				(by taut e1 c1 h1 k3 k7)))
		# --The parts of a plain graph, from what holds of each event and each pair
		(theorem F pub lg_wf_po ((G class) (bound x y z set) (hon #"relation_on (ex_E G) (ex_po G)")
				(hirr #"related (ex_po G) x x → ¬ related (ex_po G) x x")
				(htr #"related (ex_po G) x y → related (ex_po G) y z → related (ex_po G) x z")
				(htot #"x ∈ ex_E G → y ∈ ex_E G → (x = y ∨ (¬ ex_tid G x = ex_tid G y ∨ (x ∈ ex_init G ∨ (related (ex_po G) x y ∨ related (ex_po G) y x))))")
				(hbef #"x ∈ ex_E G → y ∈ ex_E G → (¬ x ∈ ex_init G ∨ (y ∈ ex_init G ∨ related (ex_po G) x y))")
				(htid #"related (ex_po G) x y → ((x ∈ ex_init G ∧ ¬ y ∈ ex_init G) ∨ ex_tid G x = ex_tid G y)"))
			#"wf_po G"
			(proof
				(i1 #"¬ related (ex_po G) x x" (by taut hirr))
				(i2 #"irreflexive (ex_po G)" (!! ax_gen x i1))
				(t1 #"related (ex_po G) x y ∧ related (ex_po G) y z → related (ex_po G) x z" (by taut htr))
				(t2 #"transitive (ex_po G)" (!! ax_gen x (!! ax_gen y (!! ax_gen z t1))))
				(so #"strict_order (ex_E G) (ex_po G)" (iani (iani hon i2) t2))
				(mx #"x ∈ ex_thread G t ↔ x ∈ ex_E G ∧ ex_tid G x = t" in_ex_thread)
				(my #"y ∈ ex_thread G t ↔ y ∈ ex_E G ∧ ex_tid G y = t" in_ex_thread)
				(jx #"x ∈ ex_init G ↔ x ∈ ex_E G ∧ ex_tid G x = tid_init" in_ex_init)
				(q1 #"ex_tid G x = t → ex_tid G y = t → ex_tid G x = ex_tid G y" (exp (mEqTrd anl (opsSym anr))))
				(q2 #"ex_tid G x = t → ex_tid G x = tid_init → t = tid_init" Teqtr3)
				(a1 #"¬ t = tid_init → (x ∈ ex_thread G t ∧ y ∈ ex_thread G t ∧ ¬ x = y → related (ex_po G) x y ∨ related (ex_po G) y x)" (by taut htot mx my jx q1 q2))
				(a2 #"¬ t = tid_init → total_on (ex_thread G t) (ex_po G)" (!! iald x (!! iald y a1)))
				(a3 #"∀ t (¬ t = tid_init → total_on (ex_thread G t) (ex_po G))" (!! ax_gen t a2))
				(b1 #"x ∈ ex_init G ∧ y ∈ ex_E G ∧ ¬ y ∈ ex_init G → related (ex_po G) x y" (by taut hbef jx))
				(b2 #"∀ x ∀ y (x ∈ ex_init G ∧ y ∈ ex_E G ∧ ¬ y ∈ ex_init G → related (ex_po G) x y)" (!! ax_gen x (!! ax_gen y b1)))
				(d1 #"related (ex_po G) x y → (x ∈ ex_init G ∧ ¬ y ∈ ex_init G) ∨ ex_tid G x = ex_tid G y" (by taut htid))
				(d2 #"∀ x ∀ y (related (ex_po G) x y → (x ∈ ex_init G ∧ ¬ y ∈ ex_init G) ∨ ex_tid G x = ex_tid G y)" (!! ax_gen x (!! ax_gen y d1)))
				(iani (iani (iani so a3) b2) d2)))
		(theorem F pub lg_wf_init ((G class) (bound x y set) (h1 #"x ∈ ex_E G → (¬ x ∈ ex_init G ∨ x ∈ ex_W G)")
				(h2 #"x ∈ ex_E G → y ∈ ex_E G → (x = y ∨ (¬ x ∈ ex_init G ∨ (¬ y ∈ ex_init G ∨ ¬ ex_loc G x = ex_loc G y)))"))
			#"wf_init G"
			(proof
				(jx #"x ∈ ex_init G ↔ x ∈ ex_E G ∧ ex_tid G x = tid_init" in_ex_init)
				(jy #"y ∈ ex_init G ↔ y ∈ ex_E G ∧ ex_tid G y = tid_init" in_ex_init)
				(a1 #"x ∈ ex_init G → x ∈ ex_W G" (by taut h1 jx))
				(a2 #"ex_init G ⊆ ex_W G" (!! ax_gen x a1))
				(b1 #"x ∈ ex_init G ∧ y ∈ ex_init G ∧ ex_loc G x = ex_loc G y → x = y" (by taut h2 jx jy))
				(b2 #"∀ x ∀ y (x ∈ ex_init G ∧ y ∈ ex_init G ∧ ex_loc G x = ex_loc G y → x = y)" (!! ax_gen x (!! ax_gen y b1)))
				(iani a2 b2)))
		(theorem F pub lg_wf_rf ((G class) (bound x y z set) (hon #"relation_on (ex_E G) (ex_rf G)")
				(h1 #"related (ex_rf G) x y → (((x ∈ ex_W G ∧ y ∈ ex_R G) ∧ (ex_loc G x = ex_loc G y ∧ ex_val G x = ex_val G y)) ∧ (¬ ex_tid G x = ex_tid G y ∨ related (ex_po G) x y))")
				(h2 #"related (ex_rf G) x z → related (ex_rf G) y z → x = y"))
			#"wf_rf G"
			(proof
				(a1 #"related (ex_rf G) x y → (x ∈ ex_W G ∧ y ∈ ex_R G) ∧ (ex_loc G x = ex_loc G y ∧ ex_val G x = ex_val G y)" (by taut h1))
				(a2 #"∀ x ∀ y (related (ex_rf G) x y → (x ∈ ex_W G ∧ y ∈ ex_R G) ∧ (ex_loc G x = ex_loc G y ∧ ex_val G x = ex_val G y))" (!! ax_gen x (!! ax_gen y a1)))
				(b1 #"related (ex_rf G) x z ∧ related (ex_rf G) y z → x = y" (by taut h2))
				(b2 #"∀ x ∀ y ∀ z (related (ex_rf G) x z ∧ related (ex_rf G) y z → x = y)" (!! ax_gen x (!! ax_gen y (!! ax_gen z b1))))
				(d1 #"related (ex_rf G) x y ∧ ex_tid G x = ex_tid G y → related (ex_po G) x y" (by taut h1))
				(d2 #"∀ x ∀ y (related (ex_rf G) x y ∧ ex_tid G x = ex_tid G y → related (ex_po G) x y)" (!! ax_gen x (!! ax_gen y d1)))
				(iani (iani (iani hon a2) b2) d2)))
		(theorem F pub lg_wf_mo ((G class) (bound x y z set) (hon #"relation_on (ex_W G) (ex_mo G)")
				(hirr #"related (ex_mo G) x x → ¬ related (ex_mo G) x x")
				(htr #"related (ex_mo G) x y → related (ex_mo G) y z → related (ex_mo G) x z")
				(h1 #"related (ex_mo G) x y → ex_loc G x = ex_loc G y")
				(h2 #"x ∈ ex_E G → y ∈ ex_E G → (x = y ∨ (¬ x ∈ ex_W G ∨ (¬ y ∈ ex_W G ∨ (¬ ex_loc G x = ex_loc G y ∨ (related (ex_mo G) x y ∨ related (ex_mo G) y x)))))"))
			#"wf_mo G"
			(proof
				(i1 #"¬ related (ex_mo G) x x" (by taut hirr))
				(i2 #"irreflexive (ex_mo G)" (!! ax_gen x i1))
				(t1 #"related (ex_mo G) x y ∧ related (ex_mo G) y z → related (ex_mo G) x z" (by taut htr))
				(t2 #"transitive (ex_mo G)" (!! ax_gen x (!! ax_gen y (!! ax_gen z t1))))
				(so #"strict_order (ex_W G) (ex_mo G)" (iani (iani hon i2) t2))
				(a2 #"∀ x ∀ y (related (ex_mo G) x y → ex_loc G x = ex_loc G y)" (!! ax_gen x (!! ax_gen y h1)))
				(mx #"x ∈ ex_W G ↔ x ∈ ex_E G ∧ ex_kind G x = kind_write" in_ex_W)
				(my #"y ∈ ex_W G ↔ y ∈ ex_E G ∧ ex_kind G y = kind_write" in_ex_W)
				(b1 #"x ∈ ex_W G ∧ y ∈ ex_W G ∧ ex_loc G x = ex_loc G y ∧ ¬ x = y → related (ex_mo G) x y ∨ related (ex_mo G) y x" (by taut h2 mx my))
				(b2 #"∀ x ∀ y (x ∈ ex_W G ∧ y ∈ ex_W G ∧ ex_loc G x = ex_loc G y ∧ ¬ x = y → related (ex_mo G) x y ∨ related (ex_mo G) y x)" (!! ax_gen x (!! ax_gen y b1)))
				(iani (iani so a2) b2)))
		(theorem F lg_wf_rmw ((G class) (bound x set) (h9 #"ex_rmw G = empty_class")
				(h1 #"x ∈ ex_E G → ((ex_ord G x = ord_rlx ∧ ex_excl G x = excl_no) ∧ ¬ x ∈ ex_F G)"))
			#"wf_rmw G"
			(proof
				(o1 #"relation_on (ex_E G) (ex_rmw G)" (lg_on h9 relation_on_empty))
				(c1 #"ex_rmw G = empty_class → (related (ex_rmw G) x y ↔ related empty_class x y)" (by congr))
				(n1 #"¬ related empty_class x y" lg_related_none)
				(a1 #"related (ex_rmw G) x y → (x ∈ ex_Rex G ∧ y ∈ ex_Wex G) ∧ (related (immediate (ex_po G)) x y ∧ ex_loc G x = ex_loc G y)" (by taut c1 n1 h9))
				(a2 #"∀ x ∀ y (related (ex_rmw G) x y → (x ∈ ex_Rex G ∧ y ∈ ex_Wex G) ∧ (related (immediate (ex_po G)) x y ∧ ex_loc G x = ex_loc G y))" (!! ax_gen x (!! ax_gen y a1)))
				(g1 #"∀ x (x ∈ ex_E G → ((ex_ord G x = ord_rlx ∧ ex_excl G x = excl_no) ∧ ¬ x ∈ ex_F G))" (!! ax_gen x h1))
				(g2 #"T. → (y ∈ ex_E G → ((ex_ord G y = ord_rlx ∧ ex_excl G y = excl_no) ∧ ¬ y ∈ ex_F G))" (by inst g1 y))
				(m1 #"y ∈ ex_Wex G ↔ y ∈ ex_W G ∧ ex_excl G y = excl_yes" in_ex_Wex)
				(m2 #"y ∈ ex_W G ↔ y ∈ ex_E G ∧ ex_kind G y = kind_write" in_ex_W)
				(q1 #"ex_excl G y = excl_no → ex_excl G y = excl_yes → excl_no = excl_yes" Teqtr3)
				(ne #"¬ excl_no = excl_yes" excl_differ)
				(b1 #"y ∈ ex_Wex G → ∃ x related (ex_rmw G) x y" (by taut g2 m1 m2 q1 ne))
				(b2 #"∀ y (y ∈ ex_Wex G → ∃ x related (ex_rmw G) x y)" (!! ax_gen y b1))
				(d1 #"x ∈ ex_E G → ex_excl G x = excl_no ∨ (ex_excl G x = excl_yes ∧ x ∈ ex_access G)" (by taut h1))
				(d2 #"∀ x (x ∈ ex_E G → ex_excl G x = excl_no ∨ (ex_excl G x = excl_yes ∧ x ∈ ex_access G))" (!! ax_gen x d1))
				(iani (iani (iani o1 a2) b2) d2)))
		(theorem F lg_wf_orders ((G class) (bound x set) (h1 #"x ∈ ex_E G → ((ex_ord G x = ord_rlx ∧ ex_excl G x = excl_no) ∧ ¬ x ∈ ex_F G)"))
			#"wf_orders G"
			(proof
				(q1 #"ex_ord G x = ord_rlx → ex_ord G x = ord_sc → ord_rlx = ord_sc" Teqtr3)
				(od #"¬ ord_na = ord_rlx ∧ ¬ ord_na = ord_acq ∧ ¬ ord_na = ord_rel ∧ ¬ ord_na = ord_acqrel ∧ ¬ ord_na = ord_sc ∧ ¬ ord_rlx = ord_acq ∧ ¬ ord_rlx = ord_rel ∧ ¬ ord_rlx = ord_acqrel ∧ ¬ ord_rlx = ord_sc ∧ ¬ ord_acq = ord_rel ∧ ¬ ord_acq = ord_acqrel ∧ ¬ ord_acq = ord_sc ∧ ¬ ord_rel = ord_acqrel ∧ ¬ ord_rel = ord_sc ∧ ¬ ord_acqrel = ord_sc" orders_differ)
				(a1 #"x ∈ ex_E G → is_order (ex_ord G x) ∧ (x ∈ ex_access G → ¬ ex_ord G x = ord_sc)" (by taut h1 q1 od (is_order (ex_ord G x))))
				(!! ax_gen x a1)))
		(theorem F pub lg_plain_of ((G class) (bound x set) (hfin #"finite (ex_E G)") (hlab #"wf_labels G") (hpo #"wf_po G") (hinit #"wf_init G")
				(hrf #"wf_rf G") (hmo #"wf_mo G") (h9 #"ex_rmw G = empty_class") (h11 #"imm_data G = empty_class") (h12 #"imm_addr G = empty_class")
				(h13 #"imm_ctrl G = empty_class") (h14 #"imm_casdep G = empty_class") (h15 #"imm_Wstrong G = empty_class")
				(h1 #"x ∈ ex_E G → ((ex_ord G x = ord_rlx ∧ ex_excl G x = excl_no) ∧ ¬ x ∈ ex_F G)"))
			#"plain_graph G"
			(proof
				(r1 #"wf_rmw G" (!! lg_wf_rmw x h9 h1))
				(o1 #"wf_orders G" (!! lg_wf_orders x h1))
				(w1 #"ex_wf G" (iani (iani (iani (iani (iani (iani (iani hfin hlab) hpo) hinit) hrf) hmo) r1) o1))
				(g1 #"∀ x (x ∈ ex_E G → (ex_ord G x = ord_rlx ∧ ex_excl G x = excl_no) ∧ ¬ x ∈ ex_F G)" (!! ax_gen x h1))
				(d1 #"plain_graph G ↔ ex_wf G ∧ ((imm_data G = empty_class ∧ imm_addr G = empty_class) ∧ (imm_ctrl G = empty_class ∧ imm_casdep G = empty_class)) ∧ (imm_Wstrong G = empty_class ∧ ex_rmw G = empty_class) ∧ ∀ x (x ∈ ex_E G → (ex_ord G x = ord_rlx ∧ ex_excl G x = excl_no) ∧ ¬ x ∈ ex_F G)" Lbiid)
				(by taut d1 w1 g1 h9 h11 h12 h13 h14 h15)))
		(theorem F pub lg_complete ((G class) (bound x y set) (h1 #"x ∈ ex_E G → (¬ x ∈ ex_R G ∨ ∃ y related (ex_rf G) y x)")) #"ex_complete G"
			(proof
				(m1 #"x ∈ ex_R G ↔ x ∈ ex_E G ∧ ex_kind G x = kind_read" in_ex_R)
				(a1 #"x ∈ ex_R G → ∃ y related (ex_rf G) y x" (by taut h1 m1))
				(!! ax_gen x a1)))
		(theorem F pub lg_allowed ((G class) (bound x y set) (hp #"plain_graph G") (hc #"ex_complete G")
				(h1 #"related (ex_po G) x y → ¬ related (imm_eco G) y x"))
			#"raw_consistent G ∧ ¬ raw_ub G"
			(proof
				(g1 #"∀ x ∀ y (related (ex_po G) x y → ¬ related (imm_eco G) y x)" (!! ax_gen x (!! ax_gen y h1)))
				(k1 #"plain_graph G → ex_complete G → ∀ x ∀ y (related (ex_po G) x y → ¬ related (imm_eco G) y x) → raw_consistent G" (!! plain_consistent x y))
				(k2 #"plain_graph G → ¬ raw_ub G" plain_no_ub)
				(by taut k1 k2 hp hc g1)))

		# --The proofs of a litmus test, written from its description:
		# (NAME PREFIX EVENTS PO RF MO), NAME of the graph's definition and PREFIX of the theorems, both strings; EVENTS, each
		# (ID THREAD KIND LOCATION VALUE) of numbers, KIND r or w, and the pairs of ids of `po`, `rf` and `mo`, all in the order
		# of the definition, which puts the events, then `po`, `rf` and `mo`. All events are `rlx`

		(define (add-theorem u name binders stmt proof)
			(put u 'decls (cons (list 'theorem name 'local (assert-text "theorem" name binders stmt) (cons proof binders)) (get u 'decls '()))))
		(define (g-name g) (car g))
		(define (g-prefix g) (cadr g))
		(define (g-events g) (caddr g))
		(define (g-relation g f) (let ((i (if (< f 10) (- f 3) (- f 4)))) (if (< i (length g)) (list-ref g i) '())))
		(define (g-apart g) (if (> (length g) 10) (list-ref g 10) '()))
		# what a description of `litmus-graph` puts after all the rest, in the fields from 16 on, which no model reads: each
		# (FIELD MEMBER ..) in the order of the definition, a MEMBER a class (TEXT . PROOF) that it is a set
		(define (g-extra g) (if (> (length g) 11) (list-ref g 11) '()))
		# a description with more than `po`, `rf` and `mo` is one for `litmus-graph` of `eval.scm`
		(define (general? g) (> (length g) 6))
		(define (named g . parts) (string->symbol (fold string-append (g-prefix g) (map (λ (p) (if (number? p) (number->string p) p)) parts))))
		(define (app . xs) (string-append "(" (fold (λ (s x) (string-append s " " x)) (car xs) (cdr xs)) ")"))
		# a number as the numerals of `logic/word/widths` write it, and that it is a natural number
		(define (power2 n) (cond ((= n 1) 0) ((= (modulo n 2) 0) (let ((k (power2 (quotient n 2)))) (and k (+ k 1)))) (else #f)))
		(define (numeral n)
			(cond
				((= n 0) "mz")
				((power2 n) => (λ (k) (fold (λ (s i) (string-append s "0")) (string-append "u" (list-ref '("1" "2" "4" "8") (modulo k 4))) (iota 0 1 (quotient k 4)))))
				(else (app (if (= (modulo n 2) 0) "Tb0" "Tb1") (numeral (quotient n 2))))))
		(define (binary-nat n) (if (= n 0) 'pZeroNat (list (if (= (modulo n 2) 0) 'gd0 'gd1) (binary-nat (quotient n 2)))))
		(define (unary-nat n) (if (= n 0) 'pZeroNat `(ax_mp ,(unary-nat (- n 1)) pSuccNat)))
		(define (unary-set n) `(lg_nat_set ,(unary-nat n)))
		(define (unary-ne n m)
			(cond ((= n 0) `(lg_zero_ne ,(unary-nat (- m 1)))) ((= m 0) `(ax_mp ,(unary-nat (- n 1)) pPeano1))
				(else `(lg_succ_ne ,(unary-nat (- n 1)) ,(unary-nat (- m 1)) ,(unary-ne (- n 1) (- m 1))))))
		# a class: (TEXT . PROOF) that it is a set
		(define (number n) (cons (numeral n) `(lg_nat_set ,(binary-nat n))))
		(define (constant name n) (cons name (unary-set n)))
		(define (pair-of a b) (cons (app "pair" (car a) (car b)) `(pair_is_set ,(cdr a) ,(cdr b))))
		(define (event-id e) (number (car e)))
		(define (event-tid e) (if (= (cadr e) 0) (constant "tid_init" 0) (number (cadr e))))
		(define kinds '((r "kind_read" 0) (w "kind_write" 1) (f "kind_fence" 2)))
		(define orders '((na "ord_na" 0) (rlx "ord_rlx" 1) (acq "ord_acq" 2) (rel "ord_rel" 3) (acqrel "ord_acqrel" 4) (sc "ord_sc" 5)))
		(define (kind-of-event e) (caddr e))
		# an event of `litmus-graph` may go on with its order, `rlx` if none, and with `x` if it is exclusive
		(define (ord-of-event e) (if (> (length e) 5) (list-ref e 5) 'rlx))
		(define (exclusive-event? e) (and (> (length e) 6) (eq? (list-ref e 6) 'x)))
		(define (event-kind e) (apply constant (cdr (assq (kind-of-event e) kinds))))
		# a location or a value of `litmus-graph`: a number, or a class (TEXT . PROOF) that it is a set, TEXT in brackets if it is an application
		(define (term x) (if (number? x) (number x) x))
		(define (event-loc e) (term (list-ref e 3)))
		(define (event-val e) (term (list-ref e 4)))
		(define (event-ord e) (apply constant (cdr (assq (ord-of-event e) orders))))
		(define (event-excl e) (if (exclusive-event? e) (constant "excl_yes" 1) (constant "excl_no" 0)))
		# the label of an event in the field f
		(define (event-label e f)
			(cond ((= f 1) (event-tid e)) ((= f 2) (event-kind e)) ((= f 3) (event-loc e)) ((= f 4) (event-ord e)) ((= f 5) (event-val e))
				(else (event-excl e))))
		(define label-fields '(1 2 3 4 5 10))
		(define relation-fields '(0 6 7 8 9 11 12 13))
		# the members of the field f, the first one put first
		(define (members g f)
			(cond
				((= f 0) (map event-id (g-events g)))
				((memv f label-fields) (map (λ (e) (pair-of (event-id e) (event-label e f))) (g-events g)))
				((memv f '(6 7 8 9 11 12 13)) (map (λ (p) (pair-of (number (car p)) (number (cadr p)))) (g-relation g f)))
				((assv f (g-extra g)) => cdr)
				(else '())))
		(define (chain ms) (fold (λ (s m) (app "adjoin_class" s (car m))) "empty_class" ms))
		(define (unary n) (if (= n 0) "mz" (app "ms" (unary (- n 1)))))
		(define field-names
			'("ex_E" "ex_tids" "ex_kinds" "ex_locs" "ex_ords" "ex_vals" "ex_po" "ex_rf" "ex_mo" "ex_rmw" "ex_excls" "imm_data" "imm_addr" "imm_ctrl" "imm_casdep" "imm_Wstrong"))
		(define (field-text g f) (if (< f 16) (app (list-ref field-names f) (g-name g)) (app "field" (g-name g) (unary f))))
		(define (extra-fields g) (map car (g-extra g)))
		# all that is put, the last one first: (FIELD . PROOF) that the member is a set
		(define (puts g)
			(append
				(fold append '() (map (λ (f) (reverse (map (λ (m) (cons f (cdr m))) (members g f)))) (append (reverse (extra-fields g)) '(13 12 11 9 8 7 6))))
				(fold append '() (map (λ (i) (map (λ (f) (cons f (cdr (list-ref (members g f) i)))) '(10 5 4 3 2 1 0))) (reverse (iota 0 1 (length (g-events g))))))))
		(define (unique xs) (fold (λ (out x) (if (member x out) out (append out (list x)))) '() xs))
		# proofs that the number of a field is a set, and that 2 such numbers differ: the theorems PREFIX_fsN and PREFIX_fnN_M
		(define (field-set g n) (named g "_fs" n))
		(define (field-ne g n m) (named g "_fn" n "_" m))
		# a proof of `field G M = ..`
		(define (field-proof g m puts)
			(if (null? puts) 'field_empty
				(lets ((n (caar puts)) (set (cdar puts)) (rest (field-proof g m (cdr puts))))
					(if (= m n) `(Teqtr (put_field_same ,(field-set g m) ,set) (lg_adjoin_eq ,rest))
						`(Teqtr (put_field_other ,(field-set g n) ,(field-set g m) ,set ,(field-ne g n m)) ,rest)))))
		# PREFIX_fN for each field N: what the field is
		(define (add-fields u g)
			(lets ((ps (puts g)) (all (append (iota 0 1 16) (extra-fields g))) (used (unique (map car ps)))
					(u (fold (λ (u n) (add-theorem u (field-set g n) '() (string-append "is_set " (unary n)) (unary-set n))) u all))
					(u (fold
						(λ (u n)
							(fold (λ (u m) (if (= n m) u (add-theorem u (field-ne g n m) '() (string-append "¬ " (unary n) " = " (unary m)) (unary-ne n m))))
								u all))
						u used)))
				(fold (λ (u f) (add-theorem u (named g "_f" f) '() (string-append (field-text g f) " = " (chain (members g f))) (field-proof g f ps)))
					u all)))
		(define (position x xs) (let loop ((xs xs) (i 0)) (cond ((null? xs) #f) ((equal? (car xs) x) i) (else (loop (cdr xs) (+ i 1))))))
		# the numbers of the description, and the pairs of 2 of them
		(define (numbers g) (unique (filter number? (fold append '() (map (λ (e) (list (car e) (cadr e) (list-ref e 3) (list-ref e 4))) (g-events g))))))
		(define (differences g) (let ((ns (numbers g))) (fold append '() (map (λ (a) (map (λ (b) (list a b)) (filter (λ (b) (not (= a b))) ns))) ns))))
		# a proof of `¬ a = b` for 2 numbers: the theorem PREFIX_neA_B
		(define (ne g a b) (named g "_ne" a "_" b))
		(define (add-differences u g)
			(fold (λ (u d) (add-theorem u (ne g (car d) (cadr d)) '() (string-append "¬ " (numeral (car d)) " = " (numeral (cadr d))) '(:steps (by lia))))
				u (differences g)))
		# a proof that the member i of the field f is in it: the theorem PREFIX_mF_I
		(define (member-proof g f i) (named g "_m" f "_" i))
		(define (add-members u g)
			(fold
				(λ (u f)
					(lets ((ms (members g f)) (n (length ms)))
						(fold
							(λ (u i)
								(add-theorem u (member-proof g f i) '()
									(if (= f 0) (string-append (car (list-ref ms i)) " ∈ " (field-text g f))
										(let ((p (list-ref (g-relation g f) i))) (app "related" (field-text g f) (numeral (car p)) (numeral (cadr p)))))
									`(lg_member ,(named g "_f" f) ,(fold (λ (t j) `(lg_still ,t)) `(lg_last ,(cdr (list-ref ms i))) (iota 0 1 (- n (+ i 1)))))))
							u (iota 0 1 n))))
				u relation-fields))
		(define (related-proof g f a b) (member-proof g f (position (list a b) (g-relation g f))))
		# a proof of `related (ex_po G) a b` for a pair of the description, and likewise for its other relations
		(define (litmus-related g r a b)
			(let ((f (assq r '((po . 6) (rf . 7) (mo . 8) (rmw . 9) (data . 11) (addr . 12) (ctrl . 13)))))
				(if (and f (position (list a b) (g-relation g (cdr f)))) (related-proof g (cdr f) a b)
					(error "litmus-related: the description has no such pair of this relation: " (list (g-name g) r a b)))))
		(define (id-at g k) (event-id (list-ref (g-events g) k)))
		(define (label-at g f k) (event-label (list-ref (g-events g) k) f))
		(define (differ g k j) (ne g (car (list-ref (g-events g) k)) (car (list-ref (g-events g) j))))
		# a proof that the event k is none of those before it: the theorem PREFIX_newK
		(define (new-proof g k) (named g "_new" k))
		# a proof that the field f is a function on the events up to k: the theorem PREFIX_tF_K
		(define (table-ok g f k) (if (< k 0) 'label_empty (named g "_t" f "_" k)))
		(define (add-tables u g)
			(fold
				(λ (u k)
					(lets ((before (chain (take (members g 0) k))) (upto (chain (take (members g 0) (+ k 1))))
							(u (add-theorem u (new-proof g k) '() (string-append "¬ " (car (id-at g k)) " ∈ " before)
								(fold (λ (t j) `(lg_absent ,(cdr (id-at g k)) ,t ,(differ g k j))) 'lg_none (iota 0 1 k)))))
						(fold
							(λ (u f)
								(let ((table (chain (take (members g f) (+ k 1)))))
									(add-theorem u (table-ok g f k) '() (string-append "function_on " upto " " table " ∧ domain_in " upto " " table)
										`(label_put ,(cdr (id-at g k)) ,(cdr (label-at g f k)) ,(new-proof g k) ,(table-ok g f (- k 1))))))
							u label-fields)))
				u (iota 0 1 (length (g-events g)))))
		(define (table-proof g f) `(lg_label ,(named g "_f" 0) ,(named g "_f" f) ,(table-ok g f (- (length (g-events g)) 1))))
		# a proof that the label of the event i in the field f is what the description says
		(define (label-proof g f i)
			`(lg_value ,(named g "_f" f)
				,(fold (λ (t j) `(label_put_other ,(cdr (id-at g j)) ,(cdr (id-at g i)) ,(cdr (label-at g f j)) ,(differ g j i) ,t))
					`(label_put_same ,(cdr (id-at g i)) ,(cdr (label-at g f i)) ,(new-proof g i) ,(table-ok g f (- i 1)))
					(iota (+ i 1) 1 (length (g-events g))))))
		(define (event-text g e)
			(let ((labels (map (λ (f) (car (event-label e f))) '(1 2 3 4 5))))
				(if (general? g) (apply app (append (list "le_event" (g-name g) (car (event-id e))) labels (list (car (event-excl e)))))
					(apply app (append (list "lg_event" (g-name g) (car (event-id e))) labels)))))
		(define (event-name g e) (named g "_e" (car e)))
		# a lemma of `graph.mm0`, or the one of `eval.mm0` for the events of `litmus-graph`
		(define (lemma g name) (string->symbol (string-append (if (general? g) "le_" "lg_") name)))
		# what `litmus-graph` proves of the event ID and a class: the theorem PREFIX_cCLASS_ID, that `x = ID` is in it, or is not
		(define (lit g class id) (named g "_c" class "_" id))
		# PREFIX_eID for each event: all its labels
		(define (add-events u g)
			(fold
				(λ (u i)
					(let ((e (list-ref (g-events g) i)))
						(add-theorem u (event-name g e) '() (event-text g e)
							`(,(lemma g "event_of") ,(member-proof g 0 i) . ,(map (λ (f) (label-proof g f i)) label-fields)))))
				u (iota 0 1 (length (g-events g)))))
		# --The checks. A case that the graph fails is `lg_fails`, the name of no theorem, so its theorem is rejected
		(define (event-of g id) (find (λ (e) (= (car e) id)) (g-events g)))
		(define (ev g id) (event-name g (event-of g id)))
		(define (tid-of g id) (cadr (event-of g id)))
		(define (kind-of g id) (caddr (event-of g id)))
		(define (loc-of g id) (list-ref (event-of g id) 3))
		(define (loc-text l) (car (term l)))
		(define (same-loc? g a b) (equal? (loc-text (loc-of g a)) (loc-text (loc-of g b))))
		# a proof of `¬ L = M` for the locations of the events a and b: of 2 numbers the theorem of `ne`, else a proof of the description
		(define (loc-ne g a b)
			(lets ((l (loc-of g a)) (m (loc-of g b))
					(given (λ (l m) (find (λ (p) (and (equal? (loc-text (car p)) (loc-text l)) (equal? (loc-text (cadr p)) (loc-text m)))) (g-apart g))))
					(there (given l m)) (back (given m l)))
				(cond
					((and (number? l) (number? m)) (ne g l m))
					(there (cddr there))
					(back `(lg_ne_com ,(cddr back)))
					(else (error "litmus-graph: the description has no proof that these 2 locations differ: " (list (g-name g) (loc-text l) (loc-text m)))))))
		(define (set-of id) (cdr (number id)))
		(define (ids g) (map car (g-events g)))
		(define (in? g f a b) (position (list a b) (g-relation g f)))
		(define (relation-text g f) (field-text g f))
		# a proof of `x ∈ ex_E G → p` from (case ID) of `x = ID → p`
		(define (each-event g case)
			`(lg_each_eq ,(named g "_f" 0) ,(fold (λ (t id) `(lg_each_put ,t ,(case id))) 'lg_each_none (ids g))))
		# a proof of `related R x y → p` for the relation of the field f from (case A B) of `x = A ∧ y = B → p`
		(define (all-pairs g f case)
			`(lg_all_eq ,(named g "_f" f)
				,(fold (λ (t p) `(lg_all_put ,(set-of (car p)) ,(set-of (cadr p)) ,t ,(case (car p) (cadr p)))) 'lg_all_none (g-relation g f))))
		# the disjunct k of n, right nested
		(define (inject k n t) (fold (λ (t i) `(lg_inr ,t)) (if (= k (- n 1)) t `(lg_inl ,t)) (iota 0 1 k)))
		(define (irreflexive-proof g f) (all-pairs g f (λ (a b) (if (= a b) 'lg_fails `(lg_irr ,(ne g a b))))))
		(define (transitive-proof g f)
			(all-pairs g f
				(λ (a b)
					`(lg_com
						,(all-pairs g f
							(λ (c d)
								(cond
									((not (= b c)) `(lg_trans_no ,(ne g b c)))
									((in? g f a d) `(lg_trans_yes ,(related-proof g f a d)))
									(else 'lg_fails))))))))
		# a proof of `x ∈ ex_E G → y ∈ ex_E G → p` from (case A B) of `y = B → x = A → p`
		(define (each-two g case) (each-event g (λ (a) `(lg_com ,(each-event g (λ (b) (case a b)))))))
		(define (not-init g id) (if (general? g) (lit g "init" id) `(lg_not_init ,(ev g id) ,(ne g (tid-of g id) 0))))
		(define (is-init g id) (if (general? g) (lit g "init" id) `(lg_is_init ,(ev g id))))
		(define (is-write g id) (if (general? g) (lit g "W" id) `(lg_is_write ,(ev g id))))
		(define (not-write g id) (if (general? g) (lit g "W" id) `(lg_not_write ,(ev g id))))
		(define (not-read g id) (if (general? g) (lit g "R" id) `(lg_not_read ,(ev g id))))
		(define (total-case g a b)
			(cond
				((= a b) (inject 0 5 'lg_same))
				((not (= (tid-of g a) (tid-of g b))) (inject 1 5 `(,(lemma g "tid_ne") ,(ev g a) ,(ev g b) ,(ne g (tid-of g a) (tid-of g b)))))
				((= (tid-of g a) 0) (inject 2 5 `(lg_fx ,(is-init g a))))
				((in? g 6 a b) (inject 3 5 `(lg_rel ,(related-proof g 6 a b))))
				((in? g 6 b a) (inject 4 5 `(lg_rel_back ,(related-proof g 6 b a))))
				(else 'lg_fails)))
		(define (before-case g a b)
			(cond
				((not (= (tid-of g a) 0)) (inject 0 3 `(lg_fx ,(not-init g a))))
				((= (tid-of g b) 0) (inject 1 3 `(lg_fy ,(is-init g b))))
				((in? g 6 a b) (inject 2 3 `(lg_rel ,(related-proof g 6 a b))))
				(else 'lg_fails)))
		(define (threads-case g a b)
			`(lg_pair
				,(cond
					((= (tid-of g a) (tid-of g b)) `(lg_inr (,(lemma g "tid_eq") ,(ev g a) ,(ev g b))))
					((= (tid-of g a) 0) `(lg_inl (lg_and (lg_fx ,(is-init g a)) (lg_fy ,(not-init g b)))))
					(else 'lg_fails))))
		(define (init-write-case g a)
			(cond
				((not (= (tid-of g a) 0)) `(lg_inl1 ,(not-init g a)))
				((eq? (kind-of g a) 'w) `(lg_inr1 ,(is-write g a)))
				(else 'lg_fails)))
		(define (init-one-case g a b)
			(cond
				((= a b) (inject 0 4 'lg_same))
				((not (= (tid-of g a) 0)) (inject 1 4 `(lg_fx ,(not-init g a))))
				((not (= (tid-of g b) 0)) (inject 2 4 `(lg_fy ,(not-init g b))))
				((not (same-loc? g a b)) (inject 3 4 `(,(lemma g "loc_ne") ,(ev g a) ,(ev g b) ,(loc-ne g a b))))
				(else 'lg_fails)))
		(define (reads-case g a b)
			`(lg_pair
				(lg_and (,(lemma g "rf_pair") ,(ev g a) ,(ev g b))
					,(cond
						((not (= (tid-of g a) (tid-of g b))) `(lg_inl (,(lemma g "tid_ne") ,(ev g a) ,(ev g b) ,(ne g (tid-of g a) (tid-of g b)))))
						((in? g 6 a b) `(lg_inr (lg_rel ,(related-proof g 6 a b))))
						(else 'lg_fails)))))
		(define (one-write-proof g)
			(all-pairs g 7
				(λ (a c)
					`(lg_com
						,(all-pairs g 7
							(λ (b d)
								(cond
									((not (= c d)) `(lg_fun_no ,(ne g c d)))
									((= a b) 'lg_fun_same)
									(else 'lg_fails))))))))
		(define (mo-total-case g a b)
			(cond
				((= a b) (inject 0 6 'lg_same))
				((not (eq? (kind-of g a) 'w)) (inject 1 6 `(lg_fx ,(not-write g a))))
				((not (eq? (kind-of g b) 'w)) (inject 2 6 `(lg_fy ,(not-write g b))))
				((not (same-loc? g a b)) (inject 3 6 `(,(lemma g "loc_ne") ,(ev g a) ,(ev g b) ,(loc-ne g a b))))
				((in? g 8 a b) (inject 4 6 `(lg_rel ,(related-proof g 8 a b))))
				((in? g 8 b a) (inject 5 6 `(lg_rel_back ,(related-proof g 8 b a))))
				(else 'lg_fails)))
		(define (plain-case g a) (list (if (eq? (kind-of g a) 'r) 'lg_plain_read 'lg_plain_write) (ev g a)))
		(define (complete-case g a)
			(if (not (eq? (kind-of g a) 'r)) `(lg_inl1 ,(not-read g a))
				(let ((p (find (λ (p) (= (cadr p) a)) (g-relation g 7))))
					(if p `(lg_inr1 (!! lg_has y ,(set-of (car p)) ,(related-proof g 7 (car p) a))) 'lg_fails))))
		# a proof of `¬ related R a b` for the relation of the field f
		(define (not-related g f a b)
			`(lg_not_member ,(named g "_f" f)
				,(fold
					(λ (t p)
						(lets ((c (car p)) (d (cadr p)) (sets (λ (lemma n) `(,lemma ,(set-of a) ,(set-of b) ,(set-of c) ,(set-of d) ,n))))
							`(lg_absent (pair_is_set ,(set-of a) ,(set-of b)) ,t
								,(cond ((not (= a c)) (sets 'lg_pair_left (ne g a c))) ((not (= b d)) (sets 'lg_pair_right (ne g b d))) (else 'lg_fails)))))
					'lg_none (g-relation g f))))
		# a proof of `related (ex_mo G) b z → ¬ (z = a ∨ related (ex_rf G) z a)`
		(define (mo-from g b a)
			`(lg_from_eq ,(named g "_f" 8)
				,(fold
					(λ (t p)
						(lets ((c (car p)) (d (cadr p)))
							(cond
								((not (= b c)) `(lg_from_skip ,(set-of b) ,(set-of c) ,(set-of d) ,(ne g b c) ,t))
								((= d a) 'lg_fails)
								(else `(lg_from_put ,(set-of b) ,(set-of d) ,t (lg_stop ,(ne g d a) ,(not-related g 7 d a)))))))
					'lg_from_none (g-relation g 8))))
		# a proof of `related (ex_rf G) w b → related (ex_mo G) w z → ¬ (z = a ∨ related (ex_rf G) z a)`
		(define (fr-from g b a)
			`(lg_into_eq ,(named g "_f" 7)
				,(fold
					(λ (t p)
						(lets ((c (car p)) (d (cadr p)))
							(if (= b d) `(lg_into_put ,(set-of c) ,(set-of b) ,t (lg_via ,(mo-from g c a)))
								`(lg_into_skip ,(set-of b) ,(set-of c) ,(set-of d) ,(ne g b d) ,t))))
					'lg_into_none (g-relation g 7))))
		(define (coherent-case g a b) `(lg_pair (!! lg_no_eco z w ,(not-related g 7 b a) ,(mo-from g b a) ,(fr-from g b a))))
		# a proof that the graph is a set
		(define (set-proof g)
			(fold (λ (t p) `(ax_mp ,t (put_field_is_set ,(field-set g (car p)) ,(cdr p)))) 'empty_is_set (reverse (puts g))))
		(define (add-checks u g)
			(lets ((n (g-name g)) (e (app "ex_E" n)) (thm (λ parts (apply named (cons g parts))))
					(related (λ (f a b) (string-append "related " (relation-text g f) " " a " " b)))
					(on (λ (f in) (fold (λ (t p) `(relation_on_adjoin ,(set-of (car p)) ,(set-of (cadr p)) ,(in (car p)) ,(in (cadr p)) ,t)) 'relation_on_empty (g-relation g f))))
					(in-events (λ (id) (member-proof g 0 (position id (ids g)))))
					(two (λ (p) (string-append "x ∈ " e " → y ∈ " e " → " p)))
					(vx '((x set))) (vxy '((x y set))) (xyz '((x y z set)))
					(order
						(λ (u f)
							(pipe u
								(add-theorem (thm "_irr" f) vx (string-append (related f "x" "x") " → ¬ " (related f "x" "x")) (irreflexive-proof g f))
								(add-theorem (thm "_tr" f) xyz (string-append (related f "x" "y") " → " (related f "y" "z") " → " (related f "x" "z")) (transitive-proof g f)))))
					(tid (λ (v) (string-append "ex_tid " n " " v))) (loc (λ (v) (string-append "ex_loc " n " " v)))
					(init (λ (v) (string-append v " ∈ ex_init " n))) (write (λ (v) (string-append v " ∈ ex_W " n))))
				(pipe u
					(add-theorem (thm "_set") '() (string-append "is_set " n) (set-proof g))
					(add-theorem (thm "_finite") '() (string-append "finite " e)
						`(lg_finite ,(thm "_f" 0) ,(fold (λ (t m) `(finite_put ,(cdr m) ,t)) 'finite_empty (members g 0))))
					(add-theorem (thm "_labels") '() (string-append "wf_labels " n) `(lg_labels . ,(map (λ (f) (table-proof g f)) label-fields)))
					(add-theorem (thm "_on6") '() (string-append "relation_on " e " " (relation-text g 6)) `(lg_on ,(thm "_f" 6) ,(on 6 in-events)))
					(order 6)
					(add-theorem (thm "_total") vxy
						(two (string-append "(x = y ∨ (¬ " (tid "x") " = " (tid "y") " ∨ (" (init "x") " ∨ (" (related 6 "x" "y") " ∨ " (related 6 "y" "x") "))))"))
						(each-two g (λ (a b) (total-case g a b))))
					(add-theorem (thm "_before") vxy (two (string-append "(¬ " (init "x") " ∨ (" (init "y") " ∨ " (related 6 "x" "y") "))"))
						(each-two g (λ (a b) (before-case g a b))))
					(add-theorem (thm "_threads") vxy
						(string-append (related 6 "x" "y") " → ((" (init "x") " ∧ ¬ " (init "y") ") ∨ " (tid "x") " = " (tid "y") ")")
						(all-pairs g 6 (λ (a b) (threads-case g a b))))
					(add-theorem (thm "_wf_po") '() (string-append "wf_po " n)
						`(!! lg_wf_po x y z ,(thm "_on6") ,(thm "_irr6") ,(thm "_tr6") ,(thm "_total") ,(thm "_before") ,(thm "_threads")))
					(add-theorem (thm "_init_write") vx (string-append "x ∈ " e " → (¬ " (init "x") " ∨ " (write "x") ")")
						(each-event g (λ (a) (init-write-case g a))))
					(add-theorem (thm "_init_one") vxy (two (string-append "(x = y ∨ (¬ " (init "x") " ∨ (¬ " (init "y") " ∨ ¬ " (loc "x") " = " (loc "y") ")))"))
						(each-two g (λ (a b) (init-one-case g a b))))
					(add-theorem (thm "_wf_init") '() (string-append "wf_init " n) `(!! lg_wf_init x y ,(thm "_init_write") ,(thm "_init_one")))
					(add-theorem (thm "_on7") '() (string-append "relation_on " e " " (relation-text g 7)) `(lg_on ,(thm "_f" 7) ,(on 7 in-events)))
					(add-theorem (thm "_reads") vxy
						(string-append (related 7 "x" "y") " → (((" (write "x") " ∧ y ∈ ex_R " n ") ∧ (" (loc "x") " = " (loc "y") " ∧ ex_val " n " x = ex_val " n " y)) ∧ (¬ "
							(tid "x") " = " (tid "y") " ∨ " (related 6 "x" "y") "))")
						(all-pairs g 7 (λ (a b) (reads-case g a b))))
					(add-theorem (thm "_one_write") xyz (string-append (related 7 "x" "z") " → " (related 7 "y" "z") " → x = y") (one-write-proof g))
					(add-theorem (thm "_wf_rf") '() (string-append "wf_rf " n) `(!! lg_wf_rf x y z ,(thm "_on7") ,(thm "_reads") ,(thm "_one_write")))
					(add-theorem (thm "_on8") '() (string-append "relation_on (ex_W " n ") " (relation-text g 8))
						`(lg_on ,(thm "_f" 8) ,(on 8 (λ (id) `(,(lemma g "write") ,(ev g id))))))
					(order 8)
					(add-theorem (thm "_mo_loc") vxy (string-append (related 8 "x" "y") " → " (loc "x") " = " (loc "y"))
						(all-pairs g 8 (λ (a b) `(lg_pair (,(lemma g "loc_eq") ,(ev g a) ,(ev g b))))))
					(add-theorem (thm "_mo_total") vxy
						(two (string-append "(x = y ∨ (¬ " (write "x") " ∨ (¬ " (write "y") " ∨ (¬ " (loc "x") " = " (loc "y") " ∨ (" (related 8 "x" "y") " ∨ " (related 8 "y" "x") ")))))"))
						(each-two g (λ (a b) (mo-total-case g a b))))
					(add-theorem (thm "_wf_mo") '() (string-append "wf_mo " n)
						`(!! lg_wf_mo x y z ,(thm "_on8") ,(thm "_irr8") ,(thm "_tr8") ,(thm "_mo_loc") ,(thm "_mo_total")))
					(add-theorem (thm "_complete") '() (string-append "ex_complete " n) `(!! lg_complete x y ,(each-event g (λ (a) (complete-case g a)))))
					((λ (u) (if (general? g) u (pipe u
						(add-theorem (thm "_each") vx (string-append "x ∈ " e " → ((ex_ord " n " x = ord_rlx ∧ ex_excl " n " x = excl_no) ∧ ¬ x ∈ ex_F " n ")")
							(each-event g (λ (a) (plain-case g a))))
						(add-theorem (thm "_plain") '() (string-append "plain_graph " n)
							`(!! lg_plain_of x ,(thm "_finite") ,(thm "_labels") ,(thm "_wf_po") ,(thm "_wf_init") ,(thm "_wf_rf") ,(thm "_wf_mo")
								,(thm "_f" 9) ,(thm "_f" 11) ,(thm "_f" 12) ,(thm "_f" 13) ,(thm "_f" 14) ,(thm "_f" 15) ,(thm "_each")))
						(add-theorem (thm "_coherent") vxy (string-append (related 6 "x" "y") " → ¬ related (imm_eco " n ") y x")
							(all-pairs g 6 (λ (a b) (coherent-case g a b))))
						(add-theorem (thm "_allowed") '() (string-append "raw_consistent " n " ∧ ¬ raw_ub " n)
							`(!! lg_allowed x y ,(thm "_plain") ,(thm "_complete") ,(thm "_coherent"))))))))))
		# The theorems of the litmus test g, a graph that raw memory allows, in the unit u: PREFIX_set, that the graph is a set,
		# PREFIX_plain, that it is a `plain_graph`, PREFIX_allowed, that it is consistent with no undefined behaviour, and what these need
		(define (litmus-plain u g) (pipe (add-fields u g) (add-differences g) (add-members g) (add-tables g) (add-events g) (add-checks g)))))
