(define-library (backend baseline proof loop-state)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof labels-end) F) backend/baseline/proof/labels-end:)
		(prefix (only (backend baseline proof raw-elf) F) backend/baseline/proof/raw-elf:)
		(prefix (only (backend baseline proof raw-elf-intro) F) backend/baseline/proof/raw-elf-intro:)
		(prefix (only (backend baseline proof records) F) backend/baseline/proof/records:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-state"))
		(import-unit F backend/baseline/proof/labels-end:F)
		(import-unit F backend/baseline/proof/raw-elf:F)
		(import-unit F backend/baseline/proof/raw-elf-intro:F)
		(import-unit F backend/baseline/proof/records:F)
		(def F lc_derives ((O W X class)) wff
			#"sx_ind (br_rule O W) X")
		(def F lc_arm ((K G R X P D class)) class
			#"pair (pair K G) (pair (pair R X) (pair P D))")
		(def F lc_waiting ((V N class) (dummy i y z k g r x p d set)) wff
			#"(is_set V ∧ pNat N) ∧ (∀ i ∀ y (pair i y ∈ V → word_below N i ∧ ∀ z (pair i z ∈ V → z = y)) ∧ ∀ i (word_below N i → ∃ k ∃ g ∃ r ∃ x ∃ p ∃ d pair i (lc_arm k g r x p d) ∈ V))")
		(def F lc_after ((O W Y F V N P D class) (dummy i k g r x p d set)) wff
			#"(N = mz ∧ lc_derives O W (br_is_blocks P D Y F)) ∨ ∃ i ∃ k ∃ g ∃ r ∃ x ∃ p ∃ d ((N = ms i ∧ pair i (lc_arm k g r x p d) ∈ V) ∧ lc_derives O W (br_is_blocks P D p d))")
		(def F lc_body ((O W Y F V N K G P D class) (dummy q e set)) wff
			#"∃ q ∃ e (lc_derives O W (br_is_body P D G K q e) ∧ lc_after O W Y F V N q e)")
		(def F lc_arms_read ((O W Y F V class) (dummy i k g r x p d set)) wff
			#"∀ i ∀ k ∀ g ∀ r ∀ x ∀ p ∀ d (pair i (lc_arm k g r x p d) ∈ V → lc_body O W Y F V i k g p d)")
		(def F lc_labels ((Ls Z class) (dummy t l set)) class
			#"{t | ∃ l ((sx_isNat l ∧ paLT (natv l) (natv Z)) ∧ t = pair (natv l) (natv (bl_address (ab_quad_at Ls l))))}")
		(def F lc_layout ((Ls Z class) (dummy t l set)) class
			#"{t | ∃ l ((sx_isNat l ∧ paLT (natv l) (natv Z)) ∧ t = pr (natv l) (natv (bl_address (ab_quad_at Ls l))))}")
		(def F lc_sizes ((I class)) wff
			#"¬ paLT I blf_elf_code_size ∧ paLT I blf_elf_code_align")
		(def F lc_loaded ((E H X class) (dummy i b set)) wff
			#"∀ i ∀ b (pNat i ∧ ¬ lc_sizes i → (pr (pAdd H i) b ∈ X ↔ pr i b ∈ E))")
		(def F lc_file ((M A H B C Z S E Ls class) (dummy l v x t set)) wff
			#"((x_seq E ∧ (¬ paLT (pAdd H (x_len E)) (yp_field M A blf_pos) ∧ paLT (x_addr (x_len E)) elf_codeEnd)) ∧ ((sx_isLabels Ls ∧ abs_lb Ls) ∧ ∀ l ∀ v (pair l v ∈ lc_labels Ls Z → paLT v elf_codeEnd))) ∧ ∃ x ∃ t ((lc_loaded E H x ∧ t = lc_labels Ls Z) ∧ ll_fits M H (yp_field M A blf_pos) B C (natv Z) S x t)")
		(def F lc_head ((E class)) wff
			#"(elf_header E ∧ abp_kPro E elf_entry) ∧ (elf_segment E u40 (Tb0 (Tb1 u1)) elf_cells mz u10000 ∧ (((x_elfWord E x_elf78 = u1 ∧ x_elfWord E (pAdd x_elf78 u4) = Tb1 u2) ∧ (x_elfQuad E (pAdd x_elf78 u8) = mz ∧ x_elfQuad E (pAdd x_elf78 u10) = u400000)) ∧ (x_elfQuad E (pAdd x_elf78 (pAdd u10 u8)) = u400000 ∧ x_elfQuad E (pAdd x_elf78 (pAdd u20 u10)) = u1000)))")
		(def F lc_nodes ((W E Ls Z class)) class
			#"rbe_Derived W E (lc_layout Ls Z) Ls Z")
		(def F lc_arm_code ((W M H Z T K R X E Ls class) (dummy j k set)) wff
			#"∀ j (pNat j ∧ yw_get M (pAdd T blf_branch_quad) = pAdd H (pAdd j u2) → ∃ k (pNat k ∧ (rbe_Rel E (x_addr j) u2 (x_addr k) ∧ rbe_node K R X k ∈ lc_nodes W E Ls Z)))")
		(def F lc_record_at ((U I class)) class
			#"pAdd U (pMul I blc_size_branch)")
		(def F lc_arms_code ((W M H U Z V E Ls class) (dummy i k g r x p d set)) wff
			#"∀ i ∀ k ∀ g ∀ r ∀ x ∀ p ∀ d (pair i (lc_arm k g r x p d) ∈ V → lc_arm_code W M H Z (lc_record_at U i) k r x E Ls)")
		(def F lc_rows ((W E Ls Z D class) (dummy b x set)) wff
			#"∀ b ∀ x (pr b x ∈ W ∧ pr b mz ∈ D → rbe_row W E (lc_layout Ls Z) Ls Z (pr b x))")
		(def F lc_open ((W M A H B C U Z S V D T class) (dummy e l set)) wff
			#"∀ e ∀ l (lc_file M A H B C Z S e l → lc_head e ∧ (T ⊆ lc_nodes W e l Z ∧ lc_arms_code W M H U Z V e l → lc_rows W e l Z D))")
		(def F lc_types ((G X class) (dummy n t s set)) wff
			#"sx_isList sxt_Bind X ∧ ∀ n ∀ t (sx_isNat n ∧ pr (natv n) t ∈ G → t = yb_bv (natv (ab_width X n)) ∨ (∃ s t = yb_code s ∧ natv (ab_width X n) = mz))")
		(def F lc_change ((T N R class)) wff
			#"yl_div blc_size_change T R ∧ paLT R N")
		(def F lc_was ((M T N R K L class) (dummy e f set)) wff
			#"∃ e (((lc_change T N e ∧ yw_get M e = R) ∧ (yw_get M (pAdd e blf_change_what) = K ∧ yw_get M (pAdd e blf_change_value) = L)) ∧ ∀ f (lc_change T N f ∧ yw_get M f = R → ¬ paLT f e)) ∨ (∀ f (lc_change T N f → ¬ yw_get M f = R) ∧ (yw_get M R = K ∧ yw_get M (pAdd R u8) = L))")
		(def F lc_places ((M A T N L X class) (dummy x k v set)) wff
			#"(sx_isPlaces X ∧ paLT L u1000000000000) ∧ ∀ x ∀ k ∀ v ((sx_isNat x ∧ paLT (natv x) u1000) ∧ lc_was M T N (yp_place_of A (natv x)) k v → rl_place (ws_if (yw_lshr u40 u10 k = L) (yw_trunc u40 u10 k) mz) v (bl_place X x))")
		(def F lc_ring ((M T Q class) (dummy i s set)) wff
			#"natv (list_len Q) = Tb0 (Tb0 (Tb1 u1)) ∧ ∀ i ∀ s (pr i s ∈ sxd_elems Q → rl_slot (yw_get M (pAdd (pAdd T blf_branch_ring) (pMul i u8))) s)")
		(def F lc_record ((M A T R class) (dummy r x set)) wff
			#"∃ r ( (rbe_Regs r ∧ (lc_places M A (yw_get M T) (yp_field M A blf_change) (yw_get M (pAdd T blf_branch_gen)) (sx_arg1 r) ∧ lc_ring M T (sx_arg2 r))) ∧ ((yw_get M (pAdd T blf_branch_fused) = mz ∧ R = r) ∨ ∃ x (rbe_name x ∧ (yw_get M (pAdd T blf_branch_fused) = ms (natv x) ∧ R = bl_set r x (sx_pConst sx_Z)))))")
		(def F lc_records ((M A U V class) (dummy i k g r x p d set)) wff
			#"∀ i ∀ k ∀ g ∀ r ∀ x ∀ p ∀ d (pair i (lc_arm k g r x p d) ∈ V → lc_record M A (lc_record_at U i) r ∧ lc_types g x)")
		(def F lc_aged ((M A J G class) (dummy x e set)) wff
			#"∀ x (word_below u1000 x → ¬ paLT G (yw_lshr u40 u10 (yw_get M (yp_place_of A x)))) ∧ ∀ e (lc_change J (yp_field M A blf_change) e → ¬ paLT G (yw_lshr u40 u10 (yw_get M (pAdd e blf_change_what))))")
		(def F lc_gens ((M A U J N P class) (dummy i set)) wff
			#"(¬ paLT P (pMul blc_size_record (yp_field M A blf_last_block)) ∧ ¬ paLT (yp_field M A blf_last_block) (yp_field M A blf_gen)) ∧ (lc_aged M A J (yp_field M A blf_last_block) ∧ ∀ i (word_below N i → ¬ paLT (yp_field M A blf_last_block) (yw_get M (pAdd (lc_record_at U i) blf_branch_gen))))")
		(def F lc_sites ((M U Z S N class) (dummy p l k i set)) wff
			#"∀ p ∀ l ∀ k (pair p (pair l k) ∈ S → paLT l (natv Z) ∨ ∃ i (word_below N i ∧ (l = pAdd (natv Z) i ∧ p = yw_get M (pAdd (lc_record_at U i) blf_branch_quad)))) ∧ ∀ i (word_below N i → pair (yw_get M (pAdd (lc_record_at U i) blf_branch_quad)) (pair (pAdd (natv Z) i) mz) ∈ S)")
		(def F lc_known ((W M C Z D I K class) (dummy l m v x set)) wff
			#"∀ l (pr l mz ∈ D → (∃ x pr l x ∈ W ∧ ∃ v ll_set (ll_entry M C l) v)) ∧ ∀ l ∀ v (word_below (natv Z) l ∧ ll_set (ll_entry M C l) v → (¬ paLT (x_addr I) v ∧ (K = mz → paLT v (x_addr I))) ∧ ∀ m (word_below (natv Z) m ∧ ll_set (ll_entry M C m) v → l = m))")
		(def F lc_first ((M A C D P I K class)) wff
			#"((K = mz ∧ D = empty_class) ∧ ((P = u40 ∧ I = blc_head_size) ∧ yp_field M A blf_blocks_seen = mz)) ∨ (pr mz mz ∈ D ∧ ll_set (ll_entry M C mz) (pAdd elf_entry (Tb0 (Tb1 u2))))")
		(def F lc_run ((O W Y F Z G Stop H B Source class) (dummy i b k w v q set)) wff
			#"((bytes_seq O Y ∧ ∃ q br_record O u40 (br_put mz mz mz mz mz mz mz) mz q) ∧ ((sx_isNat Z ∧ ∀ w (w ∈ W → ∃ k ∃ v (w = pr k v ∧ word_below (natv Z) k))) ∧ ∀ k (pr k mz ∈ F ↔ word_below (natv Z) k))) ∧ ((∀ i ∀ b (pr i b ∈ O → pr (pAdd G i) b ∈ Source) ∧ Stop = pAdd G Y) ∧ yw_add u40 H B = u400000)")
		(def F lc_rest ((O W Y F Z A C U J M V N S D P I K class)) wff
			#"((yp_field M A blf_open = lc_record_at U N ∧ yp_field M A blf_body = K) ∧ (yp_field M A blf_entry_count = mz ∧ yp_field M A blf_longest = blc_most)) ∧ (((lc_waiting V N ∧ lc_arms_read O W Y F V) ∧ (lc_records M A U V ∧ lc_gens M A U J N P)) ∧ (lc_sites M U Z S N ∧ (lc_known W M C Z D I K ∧ lc_first M A C D P I K)))")
		(def F lc_state ((O W Y F Z G A H B C U J M V N S D P I K class)) wff
			#"((pNat P ∧ yp_field M A blf_next = pAdd G P) ∧ (pNat I ∧ yp_field M A blf_pos = pAdd H I)) ∧ (ll_state M A H B C (natv Z) S ∧ lc_rest O W Y F Z A C U J M V N S D P I K)")
		(def F lc_between ((O W Y F Z G A H B C U J M V N S D P I class)) wff
			#"lc_state O W Y F Z G A H B C U J M V N S D P I mz ∧ (yp_field M A blf_held = mz ∧ (lc_after O W Y F V N P D ∧ lc_open W M A H B C U Z S V D empty_class))")
		(def F lc_held ((M A K G L X class) (dummy x y z f set)) wff
			#"(yp_field M A blf_held = mz ∧ (L = K ∧ lc_types G X)) ∨ ∃ x ∃ y ∃ z ∃ f ((((rbe_name x ∧ rbe_name y) ∧ rbe_name z) ∧ ((yp_field M A blf_held_x = natv x ∧ yp_field M A blf_held_y = natv y) ∧ yp_field M A blf_held_z = natv z)) ∧ (((yp_field M A blf_held = Tb1 u2 ∧ f = sx_bEq y z) ∨ (yp_field M A blf_held = Tb0 (Tb1 u1) ∧ f = sx_bLtu y z)) ∧ ((L = yb_let (natv x) (sxd_op f) K ∧ sx_isList sxt_Bind X) ∧ lc_types G (sx_Cons (sx_bind x (sx_B1 sx_Z)) X))))")
		(def F lc_inside ((O W Y F Z G A H B C U J M V N S D P I class) (dummy k g l r x set)) wff
			#"lc_state O W Y F Z G A H B C U J M V N S D P I u1 ∧ ∃ k ∃ g ∃ l ∃ r ∃ x ((lc_body O W Y F V N k g P D ∧ lc_held M A k g l x) ∧ ((rl_regs M A r ∧ rbe_Regs r) ∧ lc_open W M A H B C U Z S V D (single_class (rbe_node l r x I))))")
		(def F lc_next ((O W Y F Z G A H B C U J M class) (dummy v n s d p i set)) wff
			#"∃ v ∃ n ∃ s ∃ d ∃ p ∃ i ( lc_between O W Y F Z G A H B C U J M v n s d p i ∨ lc_inside O W Y F Z G A H B C U J M v n s d p i)")))
