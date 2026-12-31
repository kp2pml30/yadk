(define-library (backend baseline proof raw-elf-intedge)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-rwpre) F) backend/baseline/proof/raw-elf-rwpre:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-intedge"))
		(import-unit F backend/baseline/proof/raw-elf-rwpre:F)
		(def F rbe_intFx ((A G D V H class) (dummy j a set)) wff
			#"yb_int A G V ∧ H = {j | ∃ a (ym_int_name A a ∧ pair a j ∈ D)}")
		(theorem F rbe_intFxIs ((A G D V H class) (bound j a set))
			#"rbe_intFx A G D V H ↔ yb_int A G V ∧ H = {j | ∃ a (ym_int_name A a ∧ pair a j ∈ D)}" 'biid)
		(theorem F pub rbe_intValue ((A G D V H class)) #"rbe_intFx A G D V H → yb_int A G V" '(Lsyl anl (bi1i (!! rbe_intFxIs j a))))

		(theorem F rbe_intPure ((W L Z class) (g d v h set) (hz #"is_set Z"))
			#"ym_pure W L (pr u1 Z) g d v h → rbe_intFx (pr u1 Z) g d v h"
			(proof
				(ptr #"code_ptr_op W L (pr u1 Z) g v → u1 = Tb1 u1" (yi_head_ptr yi_set1 hz))
				(ne #"¬ u1 = Tb1 u1" yi_ne13)
				(no #"code_ptr_op W L (pr u1 Z) g v → rbe_intFx (pr u1 Z) g d v h" (by taut ptr ne))
				(fx #"yb_int (pr u1 Z) g v ∧ h = {j | ∃ a (ym_int_name (pr u1 Z) a ∧ pair a j ∈ d)} → rbe_intFx (pr u1 Z) g d v h" Lid)
				(parts #"(∃ n ∃ x ((pr u1 Z) = yb_const n x ∧ (yb_bits n x ∧ v = pr (yb_bv n) x)) ∧ h = empty_class) ∨
    (∃ b ∃ s ∃ k ∃ w ((pr u1 Z) = yb_addr b ∧ ((pr b (pr s k) ∈ W ∧ pr b w ∈ L) ∧ v = pr (yb_code s) w)) ∧ h = empty_class) ∨
    (yb_int (pr u1 Z) g v ∧ h = {j | ∃ a (ym_int_name (pr u1 Z) a ∧ pair a j ∈ d)}) ∨
    (code_ptr_op W L (pr u1 Z) g v ∧ h = {j | ∃ a (ym_ptr_name (pr u1 Z) a ∧ pair a j ∈ d)}) → rbe_intFx (pr u1 Z) g d v h" (by cases no fx))
				(Lsyl parts (bi1i (!! yi_pure_is n x b s k w j a)))))

		(theorem F rbe_intFalse ((W L T Y B class) (g v set) (Q wff)
				(ht #"is_set T") (h9 #"¬ T = Tb1 u4") (h10 #"¬ T = Tb0 (Tb1 u2)") (h18 #"¬ T = Tb0 (Tb1 u4)") (h19 #"¬ T = Tb1 (Tb1 u4)"))
			#"ym_false W L (pr u1 (pr T (pr Y B))) g v → Q"
			(proof
				(n9 #"T = Tb1 u4 → Q" (by taut h9))
				(n10 #"T = Tb0 (Tb1 u2) → Q" (by taut h10))
				(n18 #"T = Tb0 (Tb1 u4) → Q" (by taut h18))
				(n19 #"T = Tb1 (Tb1 u4) → Q" (by taut h19))
				(by cases (open ym_false) n9 n10 n18 n19)))
		(theorem F rbe_intUse ((W L M T Y B class) (u g d c e t n x b set) (bound v h set) (Q wff)
				(ht #"is_set T") (h9 #"¬ T = Tb1 u4") (h10 #"¬ T = Tb0 (Tb1 u2)") (h18 #"¬ T = Tb0 (Tb1 u4)") (h19 #"¬ T = Tb1 (Tb1 u4)")
				(hp #"ym_pure W L (pr u1 (pr T (pr Y B))) g d v h ∧ u = ym_state (yb_set g x v) (ym_deps_set d x h) c e t n b → Q"))
			#"ym_let_step W L M g d c e t n x (pr u1 (pr T (pr Y B))) b u → Q"
			(proof
				(no #"ym_false W L (pr u1 (pr T (pr Y B))) g v → Q" (rbe_intFalse ht h9 h10 h18 h19))
				(by cases (open ym_let_step) hp no)))
		(theorem F rbe_intPack ((W L T Y B class) (u g d c e t n x b v1 h1 set) (bound v h set))
			#"ym_pure W L (pr u1 (pr T (pr Y B))) g d v1 h1 ∧ u = ym_state (yb_set g x v1) (ym_deps_set d x h1) c e t n b → ∃ v ∃ h (u = ym_state (yb_set g x v) (ym_deps_set d x h) c e t n b ∧ rbe_intFx (pr u1 (pr T (pr Y B))) g d v h)"
			(proof
				(fx #"ym_pure W L (pr u1 (pr T (pr Y B))) g d v1 h1 ∧ u = ym_state (yb_set g x v1) (ym_deps_set d x h1) c e t n b → u = ym_state (yb_set g x v1) (ym_deps_set d x h1) c e t n b ∧ rbe_intFx (pr u1 (pr T (pr Y B))) g d v1 h1" (iand anr (Lsyl (rbe_intPure ym_pair_set) anl)))
				(by exi fx v1 h1)))

		(theorem F pub rbe_invertInt ((W L M T Y B class) (s u g d c e t n i x b set) (bound v h set)
				(ht #"is_set T") (h9 #"¬ T = Tb1 u4") (h10 #"¬ T = Tb0 (Tb1 u2)") (h18 #"¬ T = Tb0 (Tb1 u4)") (h19 #"¬ T = Tb1 (Tb1 u4)"))
			#"(s = ym_state g d c e t n i ∧ related (ym_step W L M) s u) ∧ i = yb_let x (pr u1 (pr T (pr Y B))) b → ∃ v ∃ h (u = ym_state (yb_set g x v) (ym_deps_set d x h) c e t n b ∧ rbe_intFx (pr u1 (pr T (pr Y B))) g d v h)"
			(proof
				(edge #"s = ym_state g d c e t n i ∧ i = yb_let x (pr u1 (pr T (pr Y B))) b → (related (ym_step W L M) s u ↔ yi_lets W L M g d c e t n x (pr u1 (pr T (pr Y B))) b u)" (rbe_letEdge ym_pair_set))
				(op #"yi_lets W L M g d c e t n x (pr u1 (pr T (pr Y B))) b u → ym_let_step W L M g d c e t n x (pr u1 (pr T (pr Y B))) b u" (yi_only_let yi_set1 ym_pair_set yi_ne12 yi_ne14))
				(post #"ym_let_step W L M g d c e t n x (pr u1 (pr T (pr Y B))) b u → ∃ v ∃ h (u = ym_state (yb_set g x v) (ym_deps_set d x h) c e t n b ∧ rbe_intFx (pr u1 (pr T (pr Y B))) g d v h)" (!! rbe_intUse v1 h1 ht h9 h10 h18 h19 (!! rbe_intPack v h)))
				(by taut edge op post)))
	))
