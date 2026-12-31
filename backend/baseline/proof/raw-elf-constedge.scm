(define-library (backend baseline proof raw-elf-constedge)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-rwpre) F) backend/baseline/proof/raw-elf-rwpre:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-constedge"))
		(import-unit F backend/baseline/proof/raw-elf-rwpre:F)

		(theorem F rbe_constPure ((W L class) (g d k w v r set))
			#"ym_pure W L (yb_const k w) g d v r → yb_bits k w ∧ (v = pr (yb_bv k) w ∧ r = empty_class)"
			(proof
				(a0 #"yb_int (pr mz (pr mz (pr k w))) g v → mz = u1" (yi_head_int yi_set0 ym_pair_set))
				(b0 #"code_ptr_op W L (pr mz (pr mz (pr k w))) g v → mz = Tb1 u1" (yi_head_ptr yi_set0 ym_pair_set))
				(n1 #"¬ mz = u1" yi_ne01)
				(n3 #"¬ mz = Tb1 u1" yi_ne03)
				(a1 #"yb_int (pr mz (pr mz (pr k w))) g v → yb_bits k w ∧ (v = pr (yb_bv k) w ∧ r = empty_class)" (by taut a0 n1))
				(b1 #"code_ptr_op W L (pr mz (pr mz (pr k w))) g v → yb_bits k w ∧ (v = pr (yb_bv k) w ∧ r = empty_class)" (by taut b0 n3))
				(a2 #"yb_int (yb_const k w) g v → yb_bits k w ∧ (v = pr (yb_bv k) w ∧ r = empty_class)" a1)
				(b2 #"code_ptr_op W L (yb_const k w) g v → yb_bits k w ∧ (v = pr (yb_bv k) w ∧ r = empty_class)" b1)
				(by cases (open ym_pure) a2 b2)))

		# The tag rules out a load or a false obligation
		(theorem F rbe_constUse ((W L M class) (Q wff) (u g d c e t n x k w j set) (bound v r set)
				(h #"ym_pure W L (yb_const k w) g d v r ∧ u = ym_state (yb_set g x v) (ym_deps_set d x r) c e t n j → Q"))
			#"ym_let_step W L M g d c e t n x (yb_const k w) j u → Q"
			(proof
				(f0 #"ym_false W L (pr mz (pr mz (pr k w))) g v → mz = u1 ∨ mz = Tb1 u1" (yi_head_false yi_set0 ym_pair_set))
				(n1 #"¬ mz = u1" yi_ne01)
				(n3 #"¬ mz = Tb1 u1" yi_ne03)
				(f1 #"ym_false W L (pr mz (pr mz (pr k w))) g v → Q" (by taut f0 n1 n3))
				(f2 #"ym_false W L (yb_const k w) g v → Q" f1)
				(by cases (open ym_let_step) h f2)))
		(theorem F rbe_constPost ((W L class) (u g d c e t n x k w j v r set))
			#"ym_pure W L (yb_const k w) g d v r ∧ u = ym_state (yb_set g x v) (ym_deps_set d x r) c e t n j → yb_bits k w ∧ u = ym_state (yb_set g x (pr (yb_bv k) w)) (ym_deps_set d x empty_class) c e t n j"
			(proof
				(pure #"ym_pure W L (yb_const k w) g d v r → yb_bits k w ∧ (v = pr (yb_bv k) w ∧ r = empty_class)" rbe_constPure)
				(eq #"v = pr (yb_bv k) w ∧ r = empty_class → (u = ym_state (yb_set g x v) (ym_deps_set d x r) c e t n j ↔ u = ym_state (yb_set g x (pr (yb_bv k) w)) (ym_deps_set d x empty_class) c e t n j)" (by congr))
				(by taut pure eq)))

		(theorem F pub rbe_invertConst ((W L M class) (s u g d c e t n i x k w j set))
			#"(s = ym_state g d c e t n i ∧ related (ym_step W L M) s u) ∧ i = yb_let x (yb_const k w) j → yb_bits k w ∧ u = ym_state (yb_set g x (pr (yb_bv k) w)) (ym_deps_set d x empty_class) c e t n j"
			(proof
				(edge #"s = ym_state g d c e t n i ∧ i = yb_let x (yb_const k w) j → (related (ym_step W L M) s u ↔ yi_lets W L M g d c e t n x (yb_const k w) j u)" (rbe_letEdge ym_pair_set))
				(op0 #"yi_lets W L M g d c e t n x (pr mz (pr mz (pr k w))) j u → ym_let_step W L M g d c e t n x (pr mz (pr mz (pr k w))) j u" (yi_only_let yi_set0 ym_pair_set yi_ne02 yi_ne04))
				(op #"yi_lets W L M g d c e t n x (yb_const k w) j u → ym_let_step W L M g d c e t n x (yb_const k w) j u" op0)
				(post #"ym_let_step W L M g d c e t n x (yb_const k w) j u → yb_bits k w ∧ u = ym_state (yb_set g x (pr (yb_bv k) w)) (ym_deps_set d x empty_class) c e t n j" (!! rbe_constUse v r rbe_constPost))
				(by taut edge op post)))
	))
