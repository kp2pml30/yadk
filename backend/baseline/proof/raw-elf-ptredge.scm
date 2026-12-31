(define-library (backend baseline proof raw-elf-ptredge)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-rwpre) F) backend/baseline/proof/raw-elf-rwpre:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-ptredge"))
		(import-unit F backend/baseline/proof/raw-elf-rwpre:F)

		# A pure let with no wrong outcome keeps the very same successor
		(theorem F rbe_ptrEdge ((W L M T Y class) (Q wff) (s u g d c e t n i x b set) (bound v r set)
				(ht #"is_set T") (hy #"is_set Y") (n2 #"¬ T = u2") (n4 #"¬ T = u4")
				(nf #"ym_false W L (pr T Y) g v → ¬ T.")
				(h #"ym_pure W L (pr T Y) g d v r ∧ u = ym_state (yb_set g x v) (ym_deps_set d x r) c e t n b → Q"))
			#"(s = ym_state g d c e t n i ∧ related (ym_step W L M) s u) ∧ i = yb_let x (pr T Y) b → Q"
			(proof
				(edge #"s = ym_state g d c e t n i ∧ i = yb_let x (pr T Y) b → (related (ym_step W L M) s u ↔ yi_lets W L M g d c e t n x (pr T Y) b u)" (rbe_letEdge ym_pair_set))
				(op #"yi_lets W L M g d c e t n x (pr T Y) b u → ym_let_step W L M g d c e t n x (pr T Y) b u" (yi_only_let ht hy n2 n4))
				(no #"ym_false W L (pr T Y) g v → Q" (by taut nf))
				(load #"T = u2 → Q" (by taut n2))
				(post #"ym_let_step W L M g d c e t n x (pr T Y) b u → Q" (by cases (open ym_let_step) h no load))
				(by taut edge op post)))

		(def F rbe_wordFx ((G D A Z W H class) (dummy j l set)) wff
			#"yb_at G A (yb_code Z) W ∧ H = {j | ∃ l (ym_ptr_name (code_ptr_word A) l ∧ pair l j ∈ D)}")
		(theorem F rbe_wordDeps ((W L class) (g d v r a set) (bound j l set))
			#"ym_pure W L (code_ptr_word a) g d v r → r = {j | ∃ l (ym_ptr_name (code_ptr_word a) l ∧ pair l j ∈ d)}"
			(proof
				(int #"yb_int (pr (Tb1 u1) (pr mz a)) g v → Tb1 u1 = u1" (yi_head_int yi_set3 ym_pair_set))
				(ne #"¬ Tb1 u1 = u1" yi_ne31)
				(no0 #"yb_int (pr (Tb1 u1) (pr mz a)) g v → r = {j | ∃ l (ym_ptr_name (code_ptr_word a) l ∧ pair l j ∈ d)}" (by taut int ne))
				(no #"yb_int (code_ptr_word a) g v → r = {j | ∃ l (ym_ptr_name (code_ptr_word a) l ∧ pair l j ∈ d)}" no0)
				(deps #"r = {j | ∃ l (ym_ptr_name (code_ptr_word a) l ∧ pair l j ∈ d)} → r = {j | ∃ l (ym_ptr_name (code_ptr_word a) l ∧ pair l j ∈ d)}" Lid)
				(parts #"(∃ n ∃ x (code_ptr_word a = yb_const n x ∧ (yb_bits n x ∧ v = pr (yb_bv n) x)) ∧ r = empty_class) ∨
    (∃ b ∃ s ∃ k ∃ w (code_ptr_word a = yb_addr b ∧ ((pr b (pr s k) ∈ W ∧ pr b w ∈ L) ∧ v = pr (yb_code s) w)) ∧ r = empty_class) ∨
    (yb_int (code_ptr_word a) g v ∧ r = {j | ∃ l (ym_int_name (code_ptr_word a) l ∧ pair l j ∈ d)}) ∨
    (code_ptr_op W L (code_ptr_word a) g v ∧ r = {j | ∃ l (ym_ptr_name (code_ptr_word a) l ∧ pair l j ∈ d)}) → r = {j | ∃ l (ym_ptr_name (code_ptr_word a) l ∧ pair l j ∈ d)}" (by cases no deps))
				(Lsyl parts (bi1i (!! yi_pure_is n x b s k w j l)))))
		(theorem F rbe_wordPack ((W L class) (u g d c e t n x a b v r set) (bound z w h set))
			#"ym_pure W L (code_ptr_word a) g d v r ∧ u = ym_state (yb_set g x v) (ym_deps_set d x r) c e t n b → ∃ z ∃ w ∃ h (u = ym_state (yb_set g x (pr (yb_bv u40) w)) (ym_deps_set d x h) c e t n b ∧ rbe_wordFx g d a z w h)"
			(proof
				(eq #"v = pr (yb_bv u40) w1 → (u = ym_state (yb_set g x v) (ym_deps_set d x r) c e t n b ↔ u = ym_state (yb_set g x (pr (yb_bv u40) w1)) (ym_deps_set d x r) c e t n b)" (by congr))
				(fx #"ym_pure W L (code_ptr_word a) g d v r ∧ yb_at g a (yb_code z1) w1 → rbe_wordFx g d a z1 w1 r" (iand anr (Lsyl (!! rbe_wordDeps j l) anl)))
				(got #"(ym_pure W L (code_ptr_word a) g d v r ∧ u = ym_state (yb_set g x v) (ym_deps_set d x r) c e t n b) ∧ (yb_at g a (yb_code z1) w1 ∧ v = pr (yb_bv u40) w1) → u = ym_state (yb_set g x (pr (yb_bv u40) w1)) (ym_deps_set d x r) c e t n b ∧ rbe_wordFx g d a z1 w1 r" (by taut eq fx))
				(pack #"(ym_pure W L (code_ptr_word a) g d v r ∧ u = ym_state (yb_set g x v) (ym_deps_set d x r) c e t n b) ∧ (yb_at g a (yb_code z1) w1 ∧ v = pr (yb_bv u40) w1) → ∃ z ∃ w ∃ h (u = ym_state (yb_set g x (pr (yb_bv u40) w)) (ym_deps_set d x h) c e t n b ∧ rbe_wordFx g d a z w h)" (by exi got z1 w1 r))
				(Lmpd Lid (Lsyl (!! yi_pure_word z1 w1 (Lcom12 (exp pack))) anl))))
		(theorem F pub rbe_invertWord ((W L M class) (s u g d c e t n i x a b set) (bound z w h set))
			#"(s = ym_state g d c e t n i ∧ related (ym_step W L M) s u) ∧ i = yb_let x (code_ptr_word a) b → ∃ z ∃ w ∃ h (u = ym_state (yb_set g x (pr (yb_bv u40) w)) (ym_deps_set d x h) c e t n b ∧ rbe_wordFx g d a z w h)"
			'(!! rbe_ptrEdge v r yi_set3 ym_pair_set yi_ne32 yi_ne34 yi_false_word (!! rbe_wordPack z w h)))

		(def F rbe_addrFx ((W L A Z F U class)) wff #"pr A (pr Z F) ∈ W ∧ pr A U ∈ L")
		(theorem F rbe_addrTrue ((W L class) (a g v set)) #"ym_false W L (yb_addr a) g v → ¬ T." (proof (by cases (open ym_false))))
		(theorem F rbe_addrPure ((W L class) (g d v r a set) (bound z f w set) (Q wff)
				(h #"(pr a (pr z f) ∈ W ∧ pr a w ∈ L) ∧ (v = pr (yb_code z) w ∧ r = empty_class) → Q"))
			#"ym_pure W L (yb_addr a) g d v r → Q"
			(proof
				(i0 #"yb_int (pr mz (pr u1 a)) g v → mz = u1" (yi_head_int yi_set0 ym_pair_set))
				(p0 #"code_ptr_op W L (pr mz (pr u1 a)) g v → mz = Tb1 u1" (yi_head_ptr yi_set0 ym_pair_set))
				(n1 #"¬ mz = u1" yi_ne01)
				(n3 #"¬ mz = Tb1 u1" yi_ne03)
				(i1 #"yb_int (pr mz (pr u1 a)) g v → Q" (by taut i0 n1))
				(p1 #"code_ptr_op W L (pr mz (pr u1 a)) g v → Q" (by taut p0 n3))
				(i2 #"yb_int (yb_addr a) g v → Q" i1)
				(p2 #"code_ptr_op W L (yb_addr a) g v → Q" p1)
				(by cases (open ym_pure) i2 p2 h)))
		(theorem F rbe_addrPack ((W L class) (u g d c e t n x a b v r set) (bound z f w set))
			#"ym_pure W L (yb_addr a) g d v r ∧ u = ym_state (yb_set g x v) (ym_deps_set d x r) c e t n b → ∃ z ∃ f ∃ w (u = ym_state (yb_set g x (pr (yb_code z) w)) (ym_deps_set d x empty_class) c e t n b ∧ rbe_addrFx W L a z f w)"
			(proof
				(eq #"v = pr (yb_code z1) w1 ∧ r = empty_class → (u = ym_state (yb_set g x v) (ym_deps_set d x r) c e t n b ↔ u = ym_state (yb_set g x (pr (yb_code z1) w1)) (ym_deps_set d x empty_class) c e t n b)" (by congr))
				(got #"((pr a (pr z1 f1) ∈ W ∧ pr a w1 ∈ L) ∧ (v = pr (yb_code z1) w1 ∧ r = empty_class)) ∧ u = ym_state (yb_set g x v) (ym_deps_set d x r) c e t n b → u = ym_state (yb_set g x (pr (yb_code z1) w1)) (ym_deps_set d x empty_class) c e t n b ∧ rbe_addrFx W L a z1 f1 w1" (iand (mpbid (Lsyl eq anlr) anr) anll))
				(pack #"((pr a (pr z1 f1) ∈ W ∧ pr a w1 ∈ L) ∧ (v = pr (yb_code z1) w1 ∧ r = empty_class)) ∧ u = ym_state (yb_set g x v) (ym_deps_set d x r) c e t n b → ∃ z ∃ f ∃ w (u = ym_state (yb_set g x (pr (yb_code z) w)) (ym_deps_set d x empty_class) c e t n b ∧ rbe_addrFx W L a z f w)" (by exi got z1 f1 w1))
				(imp (!! rbe_addrPure z1 f1 w1 (exp pack)))))
		(theorem F pub rbe_invertAddr ((W L M class) (s u g d c e t n i x a b set) (bound z f w set))
			#"(s = ym_state g d c e t n i ∧ related (ym_step W L M) s u) ∧ i = yb_let x (yb_addr a) b → ∃ z ∃ f ∃ w (u = ym_state (yb_set g x (pr (yb_code z) w)) (ym_deps_set d x empty_class) c e t n b ∧ rbe_addrFx W L a z f w)"
			'(!! rbe_ptrEdge v r yi_set0 ym_pair_set yi_ne02 yi_ne04 rbe_addrTrue (!! rbe_addrPack z f w)))
	))
