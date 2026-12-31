(define-library (backend baseline proof raw-elf-castedge)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-rwpre) F) backend/baseline/proof/raw-elf-rwpre:)
		(prefix (only (backend baseline proof raw-elf-wrong) F) backend/baseline/proof/raw-elf-wrong:)
		(prefix (only (model yair raw composeops) F) model/yair/raw/composeops:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-castedge"))
		(import-unit F backend/baseline/proof/raw-elf-rwpre:F)
		(import-unit F backend/baseline/proof/raw-elf-wrong:F)
		(import-unit F model/yair/raw/composeops:F)
		(def F rbe_castFx ((W L A Y G D U H class) (dummy j l set)) wff
			#"(yb_at G Y (yb_bv u40) U ∧ yi_block W L A U) ∧ H = {j | ∃ l (ym_ptr_name (code_ptr_code A Y) l ∧ pair l j ∈ D)}")

		(theorem F rbe_castDeps ((W L class) (A a g d v r set) (bound j l set))
			#"ym_pure W L (code_ptr_code A a) g d v r → r = {j | ∃ l (ym_ptr_name (code_ptr_code A a) l ∧ pair l j ∈ d)}"
			(proof
				(int #"yb_int (pr (Tb1 u1) (pr u1 (pr A a))) g v → Tb1 u1 = u1" (yi_head_int yi_set3 ym_pair_set))
				(no #"yb_int (code_ptr_code A a) g v → r = {j | ∃ l (ym_ptr_name (code_ptr_code A a) l ∧ pair l j ∈ d)}" (sylc absurd (La1i yi_ne31) int))
				(deps #"r = {j | ∃ l (ym_ptr_name (code_ptr_code A a) l ∧ pair l j ∈ d)} → r = {j | ∃ l (ym_ptr_name (code_ptr_code A a) l ∧ pair l j ∈ d)}" Lid)
				(parts #"(∃ n ∃ x (code_ptr_code A a = yb_const n x ∧ (yb_bits n x ∧ v = pr (yb_bv n) x)) ∧ r = empty_class) ∨
    (∃ b ∃ s ∃ k ∃ w (code_ptr_code A a = yb_addr b ∧ ((pr b (pr s k) ∈ W ∧ pr b w ∈ L) ∧ v = pr (yb_code s) w)) ∧ r = empty_class) ∨
    (yb_int (code_ptr_code A a) g v ∧ r = {j | ∃ l (ym_int_name (code_ptr_code A a) l ∧ pair l j ∈ d)}) ∨
    (code_ptr_op W L (code_ptr_code A a) g v ∧ r = {j | ∃ l (ym_ptr_name (code_ptr_code A a) l ∧ pair l j ∈ d)}) → r = {j | ∃ l (ym_ptr_name (code_ptr_code A a) l ∧ pair l j ∈ d)}" (by cases no deps))
				(Lsyl parts (bi1i (!! yi_pure_is n x b s k w j l)))))

		(theorem F rbe_castPack ((W L class) (u g d c e t n x A a b v r set) (bound w h set))
			#"ym_pure W L (code_ptr_code A a) g d v r ∧ u = ym_state (yb_set g x v) (ym_deps_set d x r) c e t n b → ∃ w ∃ h (u = ym_state (yb_set g x (pr (yb_code A) w)) (ym_deps_set d x h) c e t n b ∧ rbe_castFx W L A a g d w h)"
			(proof
				(eq #"v = pr (yb_code A) w1 → (u = ym_state (yb_set g x v) (ym_deps_set d x r) c e t n b ↔ u = ym_state (yb_set g x (pr (yb_code A) w1)) (ym_deps_set d x r) c e t n b)" (by congr))
				(fx #"ym_pure W L (code_ptr_code A a) g d v r ∧ (yb_at g a (yb_bv u40) w1 ∧ yb_blockAt W L A w1 k) → rbe_castFx W L A a g d w1 r" (iand (iand anrl (Lsyl yk_block_of anrr)) (Lsyl (!! rbe_castDeps j l) anl)))
				(got #"(ym_pure W L (code_ptr_code A a) g d v r ∧ u = ym_state (yb_set g x v) (ym_deps_set d x r) c e t n b) ∧ ((yb_at g a (yb_bv u40) w1 ∧ yb_blockAt W L A w1 k) ∧ v = pr (yb_code A) w1) → u = ym_state (yb_set g x (pr (yb_code A) w1)) (ym_deps_set d x r) c e t n b ∧ rbe_castFx W L A a g d w1 r" (iand (mpbid (Lsyl eq anrr) anlr) (Lsyl fx (iand anll anrl))))
				(pack #"(ym_pure W L (code_ptr_code A a) g d v r ∧ u = ym_state (yb_set g x v) (ym_deps_set d x r) c e t n b) ∧ ((yb_at g a (yb_bv u40) w1 ∧ yb_blockAt W L A w1 k) ∧ v = pr (yb_code A) w1) → ∃ w ∃ h (u = ym_state (yb_set g x (pr (yb_code A) w)) (ym_deps_set d x h) c e t n b ∧ rbe_castFx W L A a g d w h)" (by exi got w1 r))
				(Lmpd Lid (Lsyl (!! yk_pure_code w1 k (Lcom12 (exp pack))) anl))))

		(theorem F rbe_castUse ((W L M class) (u g d c e t n x A a b set) (bound v h set) (Q wff)
				(hp #"ym_pure W L (code_ptr_code A a) g d v h ∧ u = ym_state (yb_set g x v) (ym_deps_set d x h) c e t n b → Q")
				(hf #"rbe_falseFx W L (code_ptr_code A a) g d v h ∧ u = ym_state (yb_set g x v) (ym_deps_set d x h) c u1 t n b → Q"))
			#"ym_let_step W L M g d c e t n x (code_ptr_code A a) b u → Q"
			(with-dummies (y w m i)
				'(eori (eori (!! eex v (!! eex h hp)) (!! eex v (!! eex h hf)))
					(!! eex a1 @ !! eex k @ !! eex l @ !! eex o @ !! eex p @ sylc absurd (La1i yi_ne32)
						@ Lsyl anl @ pair_injd (La1i yi_set3) (La1i ym_pair_set) (La1i yi_set2) (La1i ym_pair_set) (Lsyl anl anll)))))
		(theorem F rbe_castFalse ((W L class) (u g d c t n x A a b y z set) (bound v r set))
			#"rbe_falseFx W L (code_ptr_code A a) g d y z ∧ u = ym_state (yb_set g x y) (ym_deps_set d x z) c u1 t n b → ∃ v ∃ r ((rbe_falseFx W L (code_ptr_code A a) g d v r ∧ u = ym_state (yb_set g x v) (ym_deps_set d x r) c u1 t n b) ∧ ym_wrong u)"
			(proof
				(fx #"rbe_falseFx W L (code_ptr_code A a) g d y z ∧ u = ym_state (yb_set g x y) (ym_deps_set d x z) c u1 t n b → (rbe_falseFx W L (code_ptr_code A a) g d y z ∧ u = ym_state (yb_set g x y) (ym_deps_set d x z) c u1 t n b) ∧ ym_wrong u" (iand Lid rbe_falseWrong))
				(by exi fx y z)))
		(theorem F pub rbe_invertCast ((W L M class) (s u g d c e t n i x A a b set) (bound w h v r set))
			#"(s = ym_state g d c e t n i ∧ related (ym_step W L M) s u) ∧ i = yb_let x (code_ptr_code A a) b →
    (∃ w ∃ h (u = ym_state (yb_set g x (pr (yb_code A) w)) (ym_deps_set d x h) c e t n b ∧ rbe_castFx W L A a g d w h)) ∨
    ∃ v ∃ r ((rbe_falseFx W L (code_ptr_code A a) g d v r ∧ u = ym_state (yb_set g x v) (ym_deps_set d x r) c u1 t n b) ∧ ym_wrong u)"
			'(Lsyl (!! rbe_castUse y z (orld (!! rbe_castPack w h)) (orrd (!! rbe_castFalse v r)))
				@ Lsyl (yi_only_let yi_set3 ym_pair_set yi_ne32 yi_ne34)
				@ mpbid (Lsyl (rbe_letEdge ym_pair_set) (iand anll anr)) anlr))
	))
