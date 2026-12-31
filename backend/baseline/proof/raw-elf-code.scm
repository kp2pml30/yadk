(define-library (backend baseline proof raw-elf-code)
	(import (owl toplevel)
		(core file)
		(prefix (only (backend amd64-baseline proof rel) F) backend/amd64-baseline/proof/rel:)
		(prefix (only (model yair raw thread) F) model/yair/raw/thread:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-code"))
		(import-unit F backend/amd64-baseline/proof/rel:F)
		(import-unit F model/yair/raw/thread:F)

		(def F rbe_name ((X class)) wff
			#"sx_isNat X ∧ paLT (natv X) u1000")
		(def F rbe_queue ((Q class) (dummy i j s t d set)) wff
			#"natv (list_len Q) = Tb0 (Tb0 (Tb1 u1)) ∧ (∀ i ∀ s (pr i s ∈ sxd_elems Q → paLT (natv (sx_arg2 s)) u1000 ∧ ∀ j ∀ t (pr j t ∈ sxd_elems Q ∧ natv (sx_arg1 s) = natv (sx_arg1 t) → i = j))) ∧ ∀ i ∀ d (pr i d ∈ sxd_elems bl_order → ∃ j ∃ s (pr j s ∈ sxd_elems Q ∧ sx_arg1 s = d))")
		(def F rbe_Regs ((S class)) wff
			#"abl_regsOk S ∧ rbe_queue (sx_arg2 S)")

		(def F rbe_Chunk ((E Ls I J H class)) wff
			#"((pNat I ∧ pNat H) ∧ (¬ paLT H I ∧ ¬ paLT (x_len E) H) ∧ paLT (x_addr H) elf_codeEnd) ∧ (sx_isList abs_ins J ∧ abl_text E H (ab_puts J Ls sx_Nil) I mz)")
		(def F rbe_Rel ((E P M T class) (dummy q c set)) wff
			#"cpu_four E P M ∧ ∃ q ∃ c ( (q = pAdd P (pAdd M u4) ∧ ¬ paLT (x_addr (x_len E)) q ∧ paLT (cpu_d4 E P M) u100000000) ∧ (((pNat q ∧ pNat T) ∧ (pNat (cpu_d4 E P M) ∧ pNat c)) ∧ ((paLT q elf_codeEnd ∧ paLT T elf_codeEnd) ∧ pAdd (pAdd (cpu_d4 E P M) (pMul u100000000 c)) q = pAdd T u100000000)))")
		(def F rbe_target ((W L Ls Z X T class) (dummy b set)) wff
			#"((sx_isNat X ∧ paLT (natv X) (natv Z)) ∧ (∃ b pr (natv X) b ∈ W) ∧ pr (natv X) T ∈ L) ∧ (natv (bl_address (ab_quad_at Ls X)) = T ∧ abl_fourI Ls (sx_iLab X) T)")

		(def F rbe_fit ((Z D F class)) wff
			#"sx_isBOp F ∧ ab_fits_op F Z D = sx_True")
		(def F rbe_plain ((H class)) wff
			#"(H = sym_bConst ∨ H = sym_bAdd ∨ H = sym_bSub ∨ H = sym_bEq ∨ H = sym_bLtu ∨ H = sym_bZext ∨ H = sym_bTrunc) ∨ (H = sym_bShl ∨ H = sym_bLshr ∨ H = sym_bMul ∨ H = sym_bDivu ∨ H = sym_bRemu ∨ H = sym_bAnd ∨ H = sym_bOr ∨ H = sym_bXor) ∨ (H = sym_bShlBy ∨ H = sym_bLshrBy ∨ H = sym_bAshrBy ∨ H = sym_bAshr ∨ H = sym_bLts ∨ H = sym_bSext ∨ H = sym_bDivs ∨ H = sym_bRems) ∨ (H = sym_bWord ∨ H = sym_bRead ∨ H = sym_bWrite ∨ H = sym_bList ∨ H = sym_bMmap)")
		(def F rbe_access ((K A class)) wff
			#"(natv K = u1 ∨ natv K = u8) ∧ ym_size A")
		(def F rbe_letOp ((W L Ls Z D F G class) (dummy t a k l o s set)) wff
			#"rbe_fit Z D F ∧ ( (G = sxd_op F ∧ (rbe_plain (sx_head F) ∨ (sx_head F = sym_bAddr ∧ ∃ t rbe_target W L Ls Z (sx_arg1 F) t))) ∨ ∃ a ∃ k ∃ l ∃ o ((F = sx_bLoad a k ∧ G = ym_load (natv a) (natv k) l o) ∧ (rbe_access k l ∧ ym_load_order o)) ∨ ∃ t ∃ a ∃ s (F = sx_bCode t a ∧ G = code_ptr_code s (natv a)))")
		(def F rbe_doOp ((Z D F G class) (dummy a k v l o set)) wff
			#"rbe_fit Z D F ∧ ( ∃ a ∃ k ∃ v ∃ l ∃ o ((F = sx_bStore a k v ∧ G = ym_store (natv a) (natv k) l (natv v) o) ∧ (rbe_access k l ∧ ym_store_order o)) ∨ ∃ a ∃ v (F = sx_bForget a v ∧ G = ym_forget (natv a) (natv v)))")

		(def F rbe_node ((K S D I class)) class
			#"pair K (pair S (pair D I))")
		(def F rbe_let ((W E L Ls Z R K S D I class) (dummy x f g b j set)) wff
			#"∃ x ∃ f ∃ g ∃ b ∃ j ( ((K = yb_let (natv x) g b ∧ rbe_name x) ∧ rbe_letOp W L Ls Z D f g) ∧ (rbe_Chunk E Ls I (bl_op S f) j ∧ rbe_node b (bl_after S x f) (sx_Cons (sx_bind x (ab_ty f D)) D) j ∈ R))")
		(def F rbe_do ((E Ls Z R K S D I class) (dummy f g b j set)) wff
			#"∃ f ∃ g ∃ b ∃ j ( (K = yb_do g b ∧ rbe_doOp Z D f g) ∧ (rbe_Chunk E Ls I (bl_op S f) j ∧ rbe_node b S D j ∈ R))")

		(def F rbe_arms ((E Ls R S I F O U V A B D class) (dummy j k set)) wff
			#"∃ j ∃ k ( (rbe_Chunk E Ls I (bl_test S F) j ∧ pNat k) ∧ ((a64_at E (x_addr j) mz x_escape ∧ a64_at E (x_addr j) u1 O) ∧ rbe_Rel E (x_addr j) u2 (x_addr k)) ∧ (rbe_node U A D (pAdd j (Tb0 (Tb1 u1))) ∈ R ∧ rbe_node V B D k ∈ R))")
		(def F rbe_branch ((E Ls R K S D I class) (dummy x u v set)) wff
			#"∃ x ∃ u ∃ v ( (K = yb_branch (natv x) u v ∧ rbe_name x) ∧ rbe_arms E Ls R S I (sx_bWord x) cpu_x84 u v S S D)")
		(def F rbe_fused ((W E L Ls Z R K S D I class) (dummy x f g o u v set)) wff
			#"∃ x ∃ f ∃ g ∃ o ∃ u ∃ v ( ((K = yb_let (natv x) g (yb_branch (natv x) u v) ∧ rbe_name x) ∧ rbe_letOp W L Ls Z D f g) ∧ ((sx_head f = sym_bEq ∧ o = cpu_x85) ∨ (sx_head f = sym_bLtu ∧ o = cpu_x83)) ∧ rbe_arms E Ls R S I f o u v (bl_set S x (sx_pConst (sx_B1 sx_Z))) (bl_set S x (sx_pConst sx_Z)) (sx_Cons (sx_bind x (sx_B1 sx_Z)) D))")

		(def F rbe_jump ((W E L Ls Z K S I class) (dummy xs x t j set)) wff
			#"∃ xs ∃ x ∃ j ( (sx_isList sxt_Nat xs ∧ ab_args xs = sx_True) ∧ ( ∃ t ((K = yb_jump (natv x) (sxd_from1 (sxd_nats xs)) ∧ rbe_target W L Ls Z x t) ∧ (rbe_Chunk E Ls I (bl_args (sx_arg1 S) xs sx_Nil) j ∧ (a64_at E (x_addr j) mz cpu_xE9 ∧ rbe_Rel E (x_addr j) u1 t))) ∨ ((K = yb_jumpInd (natv x) (sxd_from1 (sxd_nats xs)) ∧ rbe_name x) ∧ rbe_Chunk E Ls I (bl_mov (sx_arg1 S) (sx_B1 sx_Z) x (bl_args (sx_arg1 S) xs sx_Nil)) j ∧ ((a64_at E (x_addr j) mz cpu_xFF ∧ a64_at E (x_addr j) u1 cpu_xE1) ∧ (¬ paLT (x_len E) (pAdd j u2) ∧ paLT (x_addr (pAdd j u2)) elf_codeEnd)))))")
		(def F rbe_exit ((E Ls K S I class) (dummy x j set)) wff
			#"∃ x ∃ j ((K = linux_amd64_exit (natv x) ∧ rbe_name x) ∧ rbe_Chunk E Ls I (bl_mov (sx_arg1 S) (sx_B1 (sx_B1 (sx_B1 sx_Z))) x (bl_low sx_Z (sx_iQuad (sx_B0 (sx_B0 (sx_B1 (sx_B1 (sx_B1 (sx_B1 sx_Z))))))) (ab_raw (sx_Cons (sx_B1 (sx_B1 (sx_B1 (sx_B1 sx_Z)))) (sx_Cons (sx_B1 (sx_B0 (sx_B1 sx_Z))) sx_Nil)) sx_Nil))) j)")

		(def F rbe_Rules ((W E L Ls Z class) (dummy r y k s d i set)) class
			#"relationClass r y (∃ k ∃ s ∃ d ∃ i ( (y = rbe_node k s d i ∧ (rbe_Regs s ∧ sx_isList sxt_Bind d) ∧ (pNat i ∧ paLT i (x_len E) ∧ paLT (x_addr i) elf_codeEnd)) ∧ ((rbe_let W E L Ls Z r k s d i ∨ rbe_do E Ls Z r k s d i) ∨ (rbe_branch E Ls r k s d i ∨ rbe_fused W E L Ls Z r k s d i) ∨ (rbe_jump W E L Ls Z k s i ∨ rbe_exit E Ls k s i))))")
		(def F rbe_Code ((W E L Ls Z K S D I class)) wff
			#"sx_ind (rbe_Rules W E L Ls Z) (rbe_node K S D I)")))
