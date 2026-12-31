(define-library (backend baseline proof raw-elf)
	(import (owl toplevel)
		(core file)
		(prefix (only (backend baseline proof raw-elf-code) F) backend/baseline/proof/raw-elf-code:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf"))
		(import-unit F backend/baseline/proof/raw-elf-code:F)
		(def F rbe_kind ((H V class) (dummy w u s set)) wff
			#"(∃ w (H = sx_bBv w ∧ V = yb_bv (natv w))) ∨ ∃ u ∃ s (H = sx_bCodeOf u ∧ V = yb_code s)")
		(def F rbe_sig ((U T class) (dummy r j h v w set)) wff
			#"sx_isList sxt_BTy U ∧ (∀ r (r ∈ T → ∃ j ∃ h ∃ v (pr j h ∈ sxd_elems U ∧ r = pr (ms j) v ∧ rbe_kind h v))) ∧ ∀ j ∀ h (pr j h ∈ sxd_elems U → ∃ v (rbe_kind h v ∧ ∀ w (pr (ms j) w ∈ T ↔ w = v)))")
		(def F rbe_row ((W E L Ls Z R class) (dummy l u t k i set)) wff
			#"∃ l ∃ u ∃ t ∃ k ∃ i ( (((sx_isNat l ∧ paLT (natv l) (natv Z)) ∧ (rbe_sig u t ∧ (natv l = mz → u = sx_Nil))) ∧ R = pr (natv l) (pr t k)) ∧ ((((pNat i ∧ paLT (x_addr i) elf_codeEnd) ∧ pr (natv l) (x_addr i) ∈ L) ∧ (natv (bl_address (ab_quad_at Ls l)) = x_addr i ∧ abl_fourI Ls (sx_iLab l) (x_addr i))) ∧ rbe_Code W E L Ls Z k (bl_enter u) (ab_params u (sx_B1 sx_Z)) i))")
		(def F rbe_rows ((W E L Ls Z class) (dummy r b d set)) wff
			#"(∀ r (r ∈ W → rbe_row W E L Ls Z r)) ∧ ∀ b (word_below (natv Z) b → ∃ d pr b d ∈ W)")
		(def F rbe_entry ((W E L class) (dummy k set)) wff
			#"abp_kPro E elf_entry ∧ ((∃ k pr mz (pr mz k) ∈ W) ∧ pr mz (pAdd elf_entry (Tb0 (Tb1 u2))) ∈ L)")
		(def F rawFile ((W E class) (dummy l ls z set)) wff
			#"elf_file E ∧ ∃ l ∃ ls ∃ z ( ((yb_layout W l ∧ sx_isNat z) ∧ (sx_isLabels ls ∧ abs_lb ls)) ∧ (rbe_rows W E l ls z ∧ rbe_entry W E l))")))
