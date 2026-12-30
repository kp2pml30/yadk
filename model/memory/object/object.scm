(define-library (model memory object object)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(prefix (only (model memory exec derived) F) model/memory/exec/derived:)
		(prefix (only (logic nat peano graph) F) logic/nat/peano/graph:))
	(export F)
	(begin
		(define F (unit "model/memory/object/object"))
		(import-unit F model/memory/exec/derived:F)
		(import-unit F logic/nat/peano/graph:F)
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
		(def F loc_range ((O A N class)) class #"pair (ms (ms mz)) (pair O (pair A N))")
		(def F is_slot ((L class) (dummy o i set)) wff #"∃ o ∃ i L = loc_slot o i")
		(def F is_octet ((L class) (dummy o a set)) wff #"∃ o ∃ a L = loc_octet o a")
		(def F is_range ((L class) (dummy o a n set)) wff #"∃ o ∃ a ∃ n L = loc_range o a n")
		(def F loc_of ((O L class) (dummy i n set)) wff #"∃ i (L = loc_slot O i ∨ L = loc_octet O i ∨ ∃ n L = loc_range O i n)")
		(def F range_ok ((A N class) (dummy k set)) wff
			#"pNat A ∧ (N = ms mz ∨ N = ms (ms mz) ∨ N = ms (ms (ms (ms mz))) ∨ N = ms (ms (ms (ms (ms (ms (ms (ms mz)))))))) ∧ ∃ k (finiteNat k ∧ A = pMul N k)")
		(def F overlap ((L M class) (dummy o a n b m set)) wff
			#"∃ o ∃ a ∃ n ∃ b (((L = loc_octet o b ∧ M = loc_range o a n) ∨ (L = loc_range o a n ∧ M = loc_octet o b)) ∧ ((a = b ∨ paLT a b) ∧ paLT b (pAdd a n))) ∨ ∃ o ∃ a ∃ n ∃ b ∃ m ((L = loc_range o a n ∧ M = loc_range o b m) ∧ (¬ L = M ∧ (paLT a (pAdd b m) ∧ paLT b (pAdd a n))))")
		(def F val_word ((W class)) class #"pair mz W")
		(def F val_ref ((O class)) class #"pair (ms mz) O")
		(def F kind_new () class #"ms (ms (ms mz))")
		(def F ex_N ((G class) (dummy x set)) class #"{x | x ∈ ex_E G ∧ ex_kind G x = kind_new}")
		(def F makes ((G O N class)) wff #"N ∈ ex_N G ∧ ex_loc G N = O")
		(def F wf_new ((G class) (dummy x y o set)) wff
			#"∀ x ∀ y (x ∈ ex_N G ∧ y ∈ ex_N G ∧ ex_loc G x = ex_loc G y → x = y) ∧ ∀ x ∀ o (x ∈ ex_init G → ¬ loc_of o (ex_loc G x))")
		(def F typed ((G class) (dummy x p o a n set)) wff
			#"∀ x (x ∈ ex_access G → (∃ p loc_of p (ex_loc G x)) ∧ (is_octet (ex_loc G x) → ex_ord G x = ord_na) ∧ ∀ o ∀ a ∀ n (ex_loc G x = loc_range o a n → ¬ ex_ord G x = ord_na ∧ range_ok a n))")
		(def F mixed ((G class) (dummy x y set)) wff
			#"∃ x ∃ y ((x ∈ ex_access G ∧ y ∈ ex_access G) ∧ ((ex_loc G x = ex_loc G y ∧ (ex_ord G x = ord_na ∧ ¬ ex_ord G y = ord_na)) ∨ overlap (ex_loc G x) (ex_loc G y)))")
		(def F ex_porf ((G class)) class #"closure (union_class (ex_po G) (ex_rf G))")
		(def F mentions ((G O A class)) wff #"A ∈ ex_access G ∧ (loc_of O (ex_loc G A) ∨ ex_val G A = val_ref O)")
		(def F fresh ((G class) (dummy x o n set)) wff
			#"∀ x ∀ o (mentions G o x → ∃ n (makes G o n ∧ related (ex_porf G) n x ∧ ¬ related (ex_po G) x n))")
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
		(theorem F number_is_set ((A class)) #"pNat A → is_set A" '(!! eximi n anr))
		# The numbers of the 3 sorts are sets and differ
		(theorem F sort_tags () #"(is_set mz ∧ is_set (ms mz) ∧ is_set (ms (ms mz))) ∧ (¬ mz = ms mz ∧ ¬ mz = ms (ms mz) ∧ ¬ ms mz = ms (ms mz))"
			(proof
				(n0 #"pNat mz" pZeroNat)
				(n1 #"pNat (ms mz)" (ax_mp n0 pSuccNat))
				(n2 #"pNat (ms (ms mz))" (ax_mp n1 pSuccNat))
				(s0 #"pNat mz → is_set mz" number_is_set)
				(s1 #"pNat (ms mz) → is_set (ms mz)" number_is_set)
				(s2 #"pNat (ms (ms mz)) → is_set (ms (ms mz))" number_is_set)
				(nd #"¬ mz = ms mz ∧ ¬ mz = ms (ms mz) ∧ ¬ mz = ms (ms (ms mz)) ∧ ¬ mz = ms (ms (ms (ms mz))) ∧ ¬ mz = ms (ms (ms (ms (ms mz)))) ∧ ¬ ms mz = ms (ms mz) ∧ ¬ ms mz = ms (ms (ms mz)) ∧ ¬ ms mz = ms (ms (ms (ms mz))) ∧ ¬ ms mz = ms (ms (ms (ms (ms mz)))) ∧ ¬ ms (ms mz) = ms (ms (ms mz)) ∧ ¬ ms (ms mz) = ms (ms (ms (ms mz))) ∧ ¬ ms (ms mz) = ms (ms (ms (ms (ms mz)))) ∧ ¬ ms (ms (ms mz)) = ms (ms (ms (ms mz))) ∧ ¬ ms (ms (ms mz)) = ms (ms (ms (ms (ms mz)))) ∧ ¬ ms (ms (ms (ms mz))) = ms (ms (ms (ms (ms mz))))"
					numerals_differ)
				(by taut n0 n1 n2 s0 s1 s2 nd)))
		(theorem F pub slot_not_octet ((o i p a set)) #"¬ loc_slot o i = loc_octet p a"
			(proof
				(tg #"(is_set mz ∧ is_set (ms mz) ∧ is_set (ms (ms mz))) ∧ (¬ mz = ms mz ∧ ¬ mz = ms (ms mz) ∧ ¬ ms mz = ms (ms mz))" sort_tags)
				(p1 #"is_set (pair o i)" (pair_is_set set_is_set set_is_set))
				(p2 #"is_set (pair p a)" (pair_is_set set_is_set set_is_set))
				(j #"is_set mz → is_set (pair o i) → is_set (ms mz) → is_set (pair p a) → pair mz (pair o i) = pair (ms mz) (pair p a) → mz = ms mz ∧ pair o i = pair p a" pair_inj)
				(u #"loc_slot o i = loc_octet p a ↔ pair mz (pair o i) = pair (ms mz) (pair p a)" Lbiid)
				(by taut tg p1 p2 j u)))
		(theorem F pub slot_not_range ((o i p a n set)) #"¬ loc_slot o i = loc_range p a n"
			(proof
				(tg #"(is_set mz ∧ is_set (ms mz) ∧ is_set (ms (ms mz))) ∧ (¬ mz = ms mz ∧ ¬ mz = ms (ms mz) ∧ ¬ ms mz = ms (ms mz))" sort_tags)
				(p1 #"is_set (pair o i)" (pair_is_set set_is_set set_is_set))
				(p2 #"is_set (pair p (pair a n))" (pair_is_set set_is_set (pair_is_set set_is_set set_is_set)))
				(j #"is_set mz → is_set (pair o i) → is_set (ms (ms mz)) → is_set (pair p (pair a n)) → pair mz (pair o i) = pair (ms (ms mz)) (pair p (pair a n)) → mz = ms (ms mz) ∧ pair o i = pair p (pair a n)" pair_inj)
				(u #"loc_slot o i = loc_range p a n ↔ pair mz (pair o i) = pair (ms (ms mz)) (pair p (pair a n))" Lbiid)
				(by taut tg p1 p2 j u)))
		(theorem F pub octet_not_range ((o b p a n set)) #"¬ loc_octet o b = loc_range p a n"
			(proof
				(tg #"(is_set mz ∧ is_set (ms mz) ∧ is_set (ms (ms mz))) ∧ (¬ mz = ms mz ∧ ¬ mz = ms (ms mz) ∧ ¬ ms mz = ms (ms mz))" sort_tags)
				(p1 #"is_set (pair o b)" (pair_is_set set_is_set set_is_set))
				(p2 #"is_set (pair p (pair a n))" (pair_is_set set_is_set (pair_is_set set_is_set set_is_set)))
				(j #"is_set (ms mz) → is_set (pair o b) → is_set (ms (ms mz)) → is_set (pair p (pair a n)) → pair (ms mz) (pair o b) = pair (ms (ms mz)) (pair p (pair a n)) → ms mz = ms (ms mz) ∧ pair o b = pair p (pair a n)" pair_inj)
				(u #"loc_octet o b = loc_range p a n ↔ pair (ms mz) (pair o b) = pair (ms (ms mz)) (pair p (pair a n))" Lbiid)
				(by taut tg p1 p2 j u)))
		(theorem F pub sorts_disjoint ((L class)) #"¬ (is_slot L ∧ is_octet L) ∧ ¬ (is_slot L ∧ is_range L) ∧ ¬ (is_octet L ∧ is_range L)"
			(proof
				(ds #"is_slot L ↔ ∃ o ∃ i L = loc_slot o i" Lbiid)
				(dc #"is_octet L ↔ ∃ p ∃ a L = loc_octet p a" Lbiid)
				(dr #"is_range L ↔ ∃ q ∃ c ∃ n L = loc_range q c n" Lbiid)
				(a1 #"¬ loc_slot o i = loc_octet p a" slot_not_octet)
				(t1 #"L = loc_slot o i → L = loc_octet p a → loc_slot o i = loc_octet p a" Teqtr3)
				(k1 #"L = loc_octet p a → ¬ L = loc_slot o i" (by taut a1 t1))
				(x1 #"(∃ p ∃ a L = loc_octet p a) → ¬ L = loc_slot o i" (!! eex p (!! eex a k1)))
				(y1 #"L = loc_slot o i → ¬ is_octet L" (by taut x1 dc))
				(z1 #"(∃ o ∃ i L = loc_slot o i) → ¬ is_octet L" (!! eex o (!! eex i y1)))
				(a2 #"¬ loc_slot o i = loc_range q c n" slot_not_range)
				(t2 #"L = loc_slot o i → L = loc_range q c n → loc_slot o i = loc_range q c n" Teqtr3)
				(k2 #"L = loc_range q c n → ¬ L = loc_slot o i" (by taut a2 t2))
				(x2 #"(∃ q ∃ c ∃ n L = loc_range q c n) → ¬ L = loc_slot o i" (!! eex q (!! eex c (!! eex n k2))))
				(y2 #"L = loc_slot o i → ¬ is_range L" (by taut x2 dr))
				(z2 #"(∃ o ∃ i L = loc_slot o i) → ¬ is_range L" (!! eex o (!! eex i y2)))
				(a3 #"¬ loc_octet p a = loc_range q c n" octet_not_range)
				(t3 #"L = loc_octet p a → L = loc_range q c n → loc_octet p a = loc_range q c n" Teqtr3)
				(k3 #"L = loc_range q c n → ¬ L = loc_octet p a" (by taut a3 t3))
				(x3 #"(∃ q ∃ c ∃ n L = loc_range q c n) → ¬ L = loc_octet p a" (!! eex q (!! eex c (!! eex n k3))))
				(y3 #"L = loc_octet p a → ¬ is_range L" (by taut x3 dr))
				(z3 #"(∃ p ∃ a L = loc_octet p a) → ¬ is_range L" (!! eex p (!! eex a y3)))
				(by taut ds dc dr z1 z2 z3)))
		(theorem F pub loc_range_injective ((o a n p b m set)) #"loc_range o a n = loc_range p b m ↔ o = p ∧ a = b ∧ n = m"
			(proof
				(tg #"(is_set mz ∧ is_set (ms mz) ∧ is_set (ms (ms mz))) ∧ (¬ mz = ms mz ∧ ¬ mz = ms (ms mz) ∧ ¬ ms mz = ms (ms mz))" sort_tags)
				(p1 #"is_set (pair o (pair a n))" (pair_is_set set_is_set (pair_is_set set_is_set set_is_set)))
				(p2 #"is_set (pair p (pair b m))" (pair_is_set set_is_set (pair_is_set set_is_set set_is_set)))
				(j1 #"is_set (ms (ms mz)) → is_set (pair o (pair a n)) → is_set (ms (ms mz)) → is_set (pair p (pair b m)) → pair (ms (ms mz)) (pair o (pair a n)) = pair (ms (ms mz)) (pair p (pair b m)) → ms (ms mz) = ms (ms mz) ∧ pair o (pair a n) = pair p (pair b m)" pair_inj)
				(so #"is_set o" set_is_set)
				(sp #"is_set p" set_is_set)
				(q1 #"is_set (pair a n)" (pair_is_set set_is_set set_is_set))
				(q2 #"is_set (pair b m)" (pair_is_set set_is_set set_is_set))
				(j2 #"is_set o → is_set (pair a n) → is_set p → is_set (pair b m) → pair o (pair a n) = pair p (pair b m) → o = p ∧ pair a n = pair b m" pair_inj)
				(j3 #"pair a n = pair b m → a = b ∧ n = m" pair_inj_set)
				(u #"loc_range o a n = loc_range p b m ↔ pair (ms (ms mz)) (pair o (pair a n)) = pair (ms (ms mz)) (pair p (pair b m))" Lbiid)
				(c #"o = p ∧ a = b ∧ n = m → (loc_range o a n = loc_range o a n ↔ loc_range o a n = loc_range p b m)" (by congr))
				(e #"loc_range o a n = loc_range o a n" mEqId)
				(by taut tg p1 p2 j1 so sp q1 q2 j2 j3 u c e)))
		(theorem F pub is_range_at ((o a n set)) #"is_range (loc_range o a n)"
			(proof
				(e #"loc_range o a n = loc_range o a n" mEqId)
				(k1 #"T. → loc_range o a n = loc_range o a n" (by taut e))
				(k2 #"T. → ∃ p ∃ c ∃ m loc_range o a n = loc_range p c m" (by exi k1 o a n))
				(d #"is_range (loc_range o a n) ↔ ∃ p ∃ c ∃ m loc_range o a n = loc_range p c m" Lbiid)
				(by taut k2 d)))
		(theorem F pub loc_of_range ((o a n set)) #"loc_of o (loc_range o a n)"
			(proof
				(e #"loc_range o a n = loc_range o a n" mEqId)
				(k1 #"T. → loc_range o a n = loc_range o a n" (by taut e))
				(k2 #"T. → ∃ m loc_range o a n = loc_range o a m" (by exi k1 n))
				(k3 #"T. → loc_range o a n = loc_slot o a ∨ loc_range o a n = loc_octet o a ∨ ∃ m loc_range o a n = loc_range o a m" (by taut k2))
				(k4 #"T. → ∃ c (loc_range o a n = loc_slot o c ∨ loc_range o a n = loc_octet o c ∨ ∃ m loc_range o a n = loc_range o c m)" (by exi k3 a))
				(d #"loc_of o (loc_range o a n) ↔ ∃ c (loc_range o a n = loc_slot o c ∨ loc_range o a n = loc_octet o c ∨ ∃ m loc_range o a n = loc_range o c m)" Lbiid)
				(by taut k4 d)))
		(theorem F pub range_ok_is ((A N class) (bound k set))
			#"range_ok A N ↔ pNat A ∧ (N = ms mz ∨ N = ms (ms mz) ∨ N = ms (ms (ms (ms mz))) ∨ N = ms (ms (ms (ms (ms (ms (ms (ms mz)))))))) ∧ ∃ k (finiteNat k ∧ A = pMul N k)"
			'Lbiid)
		# What `typed` says of 1 access
		(theorem F typed_at ((G class) (a set) (bound q p c m set))
			#"typed G → (a ∈ ex_access G → (∃ q loc_of q (ex_loc G a)) ∧ (is_octet (ex_loc G a) → ex_ord G a = ord_na) ∧ ∀ p ∀ c ∀ m (ex_loc G a = loc_range p c m → ¬ ex_ord G a = ord_na ∧ range_ok c m))"
			(proof
				(h #"typed G → ∀ x (x ∈ ex_access G → (∃ q loc_of q (ex_loc G x)) ∧ (is_octet (ex_loc G x) → ex_ord G x = ord_na) ∧ ∀ p ∀ c ∀ m (ex_loc G x = loc_range p c m → ¬ ex_ord G x = ord_na ∧ range_ok c m))" Lid)
				(by inst h a)))
		(theorem F pub typed_located ((G class) (a set) (bound o set)) #"typed G → a ∈ ex_access G → ∃ o loc_of o (ex_loc G a)"
			(proof
				(i #"typed G → (a ∈ ex_access G → (∃ o loc_of o (ex_loc G a)) ∧ (is_octet (ex_loc G a) → ex_ord G a = ord_na) ∧ ∀ p ∀ c ∀ m (ex_loc G a = loc_range p c m → ¬ ex_ord G a = ord_na ∧ range_ok c m))" typed_at)
				(by taut i)))
		(theorem F pub typed_octet ((G class) (a set)) #"typed G → a ∈ ex_access G ∧ is_octet (ex_loc G a) → ex_ord G a = ord_na"
			(proof
				(i #"typed G → (a ∈ ex_access G → (∃ q loc_of q (ex_loc G a)) ∧ (is_octet (ex_loc G a) → ex_ord G a = ord_na) ∧ ∀ p ∀ c ∀ m (ex_loc G a = loc_range p c m → ¬ ex_ord G a = ord_na ∧ range_ok c m))" typed_at)
				(by taut i)))
		(theorem F pub typed_range ((G class) (a o b n set))
			#"typed G → a ∈ ex_access G ∧ ex_loc G a = loc_range o b n → ¬ ex_ord G a = ord_na ∧ range_ok b n"
			(proof
				(i #"typed G → (a ∈ ex_access G → (∃ q loc_of q (ex_loc G a)) ∧ (is_octet (ex_loc G a) → ex_ord G a = ord_na) ∧ ∀ p ∀ c ∀ m (ex_loc G a = loc_range p c m → ¬ ex_ord G a = ord_na ∧ range_ok c m))" typed_at)
				(j #"typed G ∧ a ∈ ex_access G → ∀ p ∀ c ∀ m (ex_loc G a = loc_range p c m → ¬ ex_ord G a = ord_na ∧ range_ok c m)" (by taut i))
				(k #"typed G ∧ a ∈ ex_access G → (ex_loc G a = loc_range o b n → ¬ ex_ord G a = ord_na ∧ range_ok b n)" (by inst j o b n))
				(by taut k)))
		(theorem F pub overlap_octet_range ((o a n b set)) #"(a = b ∨ paLT a b) ∧ paLT b (pAdd a n) → overlap (loc_octet o b) (loc_range o a n)"
			(proof
				(e1 #"loc_octet o b = loc_octet o b" mEqId)
				(e2 #"loc_range o a n = loc_range o a n" mEqId)
				(k #"(a = b ∨ paLT a b) ∧ paLT b (pAdd a n) → ((loc_octet o b = loc_octet o b ∧ loc_range o a n = loc_range o a n) ∨ (loc_octet o b = loc_range o a n ∧ loc_range o a n = loc_octet o b)) ∧ ((a = b ∨ paLT a b) ∧ paLT b (pAdd a n))" (by taut e1 e2))
				(x #"(a = b ∨ paLT a b) ∧ paLT b (pAdd a n) → ∃ p ∃ c ∃ r ∃ d (((loc_octet o b = loc_octet p d ∧ loc_range o a n = loc_range p c r) ∨ (loc_octet o b = loc_range p c r ∧ loc_range o a n = loc_octet p d)) ∧ ((c = d ∨ paLT c d) ∧ paLT d (pAdd c r)))" (by exi k o a n b))
				(u #"overlap (loc_octet o b) (loc_range o a n) ↔ (∃ p ∃ c ∃ r ∃ d (((loc_octet o b = loc_octet p d ∧ loc_range o a n = loc_range p c r) ∨ (loc_octet o b = loc_range p c r ∧ loc_range o a n = loc_octet p d)) ∧ ((c = d ∨ paLT c d) ∧ paLT d (pAdd c r)))) ∨ (∃ p ∃ c ∃ r ∃ d ∃ t ((loc_octet o b = loc_range p c r ∧ loc_range o a n = loc_range p d t) ∧ (¬ loc_octet o b = loc_range o a n ∧ (paLT c (pAdd d t) ∧ paLT d (pAdd c r)))))" Lbiid)
				(by taut x u)))
		(theorem F pub overlap_ranges ((o a n b m set))
			#"¬ loc_range o a n = loc_range o b m ∧ (paLT a (pAdd b m) ∧ paLT b (pAdd a n)) → overlap (loc_range o a n) (loc_range o b m)"
			(proof
				(e1 #"loc_range o a n = loc_range o a n" mEqId)
				(e2 #"loc_range o b m = loc_range o b m" mEqId)
				(k #"¬ loc_range o a n = loc_range o b m ∧ (paLT a (pAdd b m) ∧ paLT b (pAdd a n)) → (loc_range o a n = loc_range o a n ∧ loc_range o b m = loc_range o b m) ∧ (¬ loc_range o a n = loc_range o b m ∧ (paLT a (pAdd b m) ∧ paLT b (pAdd a n)))" (by taut e1 e2))
				(x #"¬ loc_range o a n = loc_range o b m ∧ (paLT a (pAdd b m) ∧ paLT b (pAdd a n)) → ∃ p ∃ c ∃ r ∃ d ∃ t ((loc_range o a n = loc_range p c r ∧ loc_range o b m = loc_range p d t) ∧ (¬ loc_range o a n = loc_range o b m ∧ (paLT c (pAdd d t) ∧ paLT d (pAdd c r))))" (by exi k o a n b m))
				(u #"overlap (loc_range o a n) (loc_range o b m) ↔ (∃ p ∃ c ∃ r ∃ d (((loc_range o a n = loc_octet p d ∧ loc_range o b m = loc_range p c r) ∨ (loc_range o a n = loc_range p c r ∧ loc_range o b m = loc_octet p d)) ∧ ((c = d ∨ paLT c d) ∧ paLT d (pAdd c r)))) ∨ (∃ p ∃ c ∃ r ∃ d ∃ t ((loc_range o a n = loc_range p c r ∧ loc_range o b m = loc_range p d t) ∧ (¬ loc_range o a n = loc_range o b m ∧ (paLT c (pAdd d t) ∧ paLT d (pAdd c r)))))" Lbiid)
				(by taut x u)))
		(theorem F pub overlap_symmetric ((L M class)) #"overlap L M → overlap M L"
			(proof
				(s1 #"((L = loc_octet o b ∧ M = loc_range o a n) ∨ (L = loc_range o a n ∧ M = loc_octet o b)) ∧ ((a = b ∨ paLT a b) ∧ paLT b (pAdd a n)) → ((M = loc_octet o b ∧ L = loc_range o a n) ∨ (M = loc_range o a n ∧ L = loc_octet o b)) ∧ ((a = b ∨ paLT a b) ∧ paLT b (pAdd a n))" (by taut))
				(x1 #"((L = loc_octet o b ∧ M = loc_range o a n) ∨ (L = loc_range o a n ∧ M = loc_octet o b)) ∧ ((a = b ∨ paLT a b) ∧ paLT b (pAdd a n)) → ∃ p ∃ c ∃ r ∃ d (((M = loc_octet p d ∧ L = loc_range p c r) ∨ (M = loc_range p c r ∧ L = loc_octet p d)) ∧ ((c = d ∨ paLT c d) ∧ paLT d (pAdd c r)))" (by exi s1 o a n b))
				(y1 #"(∃ o ∃ a ∃ n ∃ b (((L = loc_octet o b ∧ M = loc_range o a n) ∨ (L = loc_range o a n ∧ M = loc_octet o b)) ∧ ((a = b ∨ paLT a b) ∧ paLT b (pAdd a n)))) → ∃ p ∃ c ∃ r ∃ d (((M = loc_octet p d ∧ L = loc_range p c r) ∨ (M = loc_range p c r ∧ L = loc_octet p d)) ∧ ((c = d ∨ paLT c d) ∧ paLT d (pAdd c r)))" (!! eex o (!! eex a (!! eex n (!! eex b x1)))))
				(q #"M = L → L = M" Teqcom)
				(s2 #"(L = loc_range o a n ∧ M = loc_range o b m) ∧ (¬ L = M ∧ (paLT a (pAdd b m) ∧ paLT b (pAdd a n))) → (M = loc_range o b m ∧ L = loc_range o a n) ∧ (¬ M = L ∧ (paLT b (pAdd a n) ∧ paLT a (pAdd b m)))" (by taut q))
				(x2 #"(L = loc_range o a n ∧ M = loc_range o b m) ∧ (¬ L = M ∧ (paLT a (pAdd b m) ∧ paLT b (pAdd a n))) → ∃ p ∃ c ∃ r ∃ d ∃ t ((M = loc_range p c r ∧ L = loc_range p d t) ∧ (¬ M = L ∧ (paLT c (pAdd d t) ∧ paLT d (pAdd c r))))" (by exi s2 o b m a n))
				(y2 #"(∃ o ∃ a ∃ n ∃ b ∃ m ((L = loc_range o a n ∧ M = loc_range o b m) ∧ (¬ L = M ∧ (paLT a (pAdd b m) ∧ paLT b (pAdd a n))))) → ∃ p ∃ c ∃ r ∃ d ∃ t ((M = loc_range p c r ∧ L = loc_range p d t) ∧ (¬ M = L ∧ (paLT c (pAdd d t) ∧ paLT d (pAdd c r))))" (!! eex o (!! eex a (!! eex n (!! eex b (!! eex m x2))))))
				(u1 #"overlap L M ↔ (∃ o ∃ a ∃ n ∃ b (((L = loc_octet o b ∧ M = loc_range o a n) ∨ (L = loc_range o a n ∧ M = loc_octet o b)) ∧ ((a = b ∨ paLT a b) ∧ paLT b (pAdd a n)))) ∨ (∃ o ∃ a ∃ n ∃ b ∃ m ((L = loc_range o a n ∧ M = loc_range o b m) ∧ (¬ L = M ∧ (paLT a (pAdd b m) ∧ paLT b (pAdd a n)))))" Lbiid)
				(u2 #"overlap M L ↔ (∃ p ∃ c ∃ r ∃ d (((M = loc_octet p d ∧ L = loc_range p c r) ∨ (M = loc_range p c r ∧ L = loc_octet p d)) ∧ ((c = d ∨ paLT c d) ∧ paLT d (pAdd c r)))) ∨ (∃ p ∃ c ∃ r ∃ d ∃ t ((M = loc_range p c r ∧ L = loc_range p d t) ∧ (¬ M = L ∧ (paLT c (pAdd d t) ∧ paLT d (pAdd c r)))))" Lbiid)
				(by taut y1 y2 u1 u2)))
		(theorem F pub overlap_irreflexive ((L class)) #"¬ overlap L L"
			(proof
				(d #"¬ loc_octet o b = loc_range o a n" octet_not_range)
				(t #"L = loc_octet o b → L = loc_range o a n → loc_octet o b = loc_range o a n" Teqtr3)
				(e #"L = L" mEqId)
				(k1 #"((L = loc_octet o b ∧ L = loc_range o a n) ∨ (L = loc_range o a n ∧ L = loc_octet o b)) ∧ ((a = b ∨ paLT a b) ∧ paLT b (pAdd a n)) → ¬ overlap L L" (by taut d t))
				(y1 #"(∃ o ∃ a ∃ n ∃ b (((L = loc_octet o b ∧ L = loc_range o a n) ∨ (L = loc_range o a n ∧ L = loc_octet o b)) ∧ ((a = b ∨ paLT a b) ∧ paLT b (pAdd a n)))) → ¬ overlap L L" (!! eex o (!! eex a (!! eex n (!! eex b k1)))))
				(k2 #"(L = loc_range o a n ∧ L = loc_range o b m) ∧ (¬ L = L ∧ (paLT a (pAdd b m) ∧ paLT b (pAdd a n))) → ¬ overlap L L" (by taut e))
				(y2 #"(∃ o ∃ a ∃ n ∃ b ∃ m ((L = loc_range o a n ∧ L = loc_range o b m) ∧ (¬ L = L ∧ (paLT a (pAdd b m) ∧ paLT b (pAdd a n))))) → ¬ overlap L L" (!! eex o (!! eex a (!! eex n (!! eex b (!! eex m k2))))))
				(u #"overlap L L ↔ (∃ o ∃ a ∃ n ∃ b (((L = loc_octet o b ∧ L = loc_range o a n) ∨ (L = loc_range o a n ∧ L = loc_octet o b)) ∧ ((a = b ∨ paLT a b) ∧ paLT b (pAdd a n)))) ∨ (∃ o ∃ a ∃ n ∃ b ∃ m ((L = loc_range o a n ∧ L = loc_range o b m) ∧ (¬ L = L ∧ (paLT a (pAdd b m) ∧ paLT b (pAdd a n)))))" Lbiid)
				(by taut y1 y2 u)))
		(theorem F pub mixed_at ((G class) (a b set))
			#"(a ∈ ex_access G ∧ b ∈ ex_access G) ∧ ((ex_loc G a = ex_loc G b ∧ (ex_ord G a = ord_na ∧ ¬ ex_ord G b = ord_na)) ∨ overlap (ex_loc G a) (ex_loc G b)) → mixed G"
			(proof
				(k #"(a ∈ ex_access G ∧ b ∈ ex_access G) ∧ ((ex_loc G a = ex_loc G b ∧ (ex_ord G a = ord_na ∧ ¬ ex_ord G b = ord_na)) ∨ overlap (ex_loc G a) (ex_loc G b)) → (a ∈ ex_access G ∧ b ∈ ex_access G) ∧ ((ex_loc G a = ex_loc G b ∧ (ex_ord G a = ord_na ∧ ¬ ex_ord G b = ord_na)) ∨ overlap (ex_loc G a) (ex_loc G b))" Lid)
				(by exi k a b)))
		(theorem F pub fresh_at ((G class) (o a set) (bound n set))
			#"fresh G → mentions G o a → ∃ n (makes G o n ∧ related (ex_porf G) n a ∧ ¬ related (ex_po G) a n)"
			(proof
				(h #"fresh G → ∀ x ∀ p (mentions G p x → ∃ n (makes G p n ∧ related (ex_porf G) n x ∧ ¬ related (ex_po G) x n))" Lid)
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
				(h #"¬ x ∈ ex_access empty_class" access_none)
				(k #"x ∈ ex_access empty_class → (∃ p loc_of p (ex_loc empty_class x)) ∧ (is_octet (ex_loc empty_class x) → ex_ord empty_class x = ord_na) ∧ ∀ o ∀ a ∀ n (ex_loc empty_class x = loc_range o a n → ¬ ex_ord empty_class x = ord_na ∧ range_ok a n)" (by taut h))
				(!! ax_gen x k)))
		(theorem F pub mixed_empty () #"¬ mixed empty_class"
			(proof
				(n #"¬ x ∈ ex_access empty_class" access_none)
				(k #"(x ∈ ex_access empty_class ∧ y ∈ ex_access empty_class) ∧ ((ex_loc empty_class x = ex_loc empty_class y ∧ (ex_ord empty_class x = ord_na ∧ ¬ ex_ord empty_class y = ord_na)) ∨ overlap (ex_loc empty_class x) (ex_loc empty_class y)) → ¬ mixed empty_class" (by taut n))
				(e #"(∃ x ∃ y ((x ∈ ex_access empty_class ∧ y ∈ ex_access empty_class) ∧ ((ex_loc empty_class x = ex_loc empty_class y ∧ (ex_ord empty_class x = ord_na ∧ ¬ ex_ord empty_class y = ord_na)) ∨ overlap (ex_loc empty_class x) (ex_loc empty_class y)))) → ¬ mixed empty_class" (!! eex x (!! eex y k)))
				(d #"mixed empty_class ↔ ∃ x ∃ y ((x ∈ ex_access empty_class ∧ y ∈ ex_access empty_class) ∧ ((ex_loc empty_class x = ex_loc empty_class y ∧ (ex_ord empty_class x = ord_na ∧ ¬ ex_ord empty_class y = ord_na)) ∨ overlap (ex_loc empty_class x) (ex_loc empty_class y)))" Lbiid)
				(by taut e d)))
		(theorem F pub fresh_empty () #"fresh empty_class"
			(proof
				(m #"mentions empty_class p x ↔ x ∈ ex_access empty_class ∧ (loc_of p (ex_loc empty_class x) ∨ ex_val empty_class x = val_ref p)" Lbiid)
				(na #"¬ x ∈ ex_access empty_class" access_none)
				(k #"mentions empty_class p x → ∃ n (makes empty_class p n ∧ related (ex_porf empty_class) n x ∧ ¬ related (ex_po empty_class) x n)" (by taut m na))
				(!! ax_gen x (!! ax_gen p k))))))
