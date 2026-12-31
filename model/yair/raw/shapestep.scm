(define-library (model yair raw shapestep)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw shapestepsys) F) model/yair/raw/shapestepsys:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/shapestep"))
		(import-unit F model/yair/raw/shapestepsys:F)
		(theorem F yc_shape_lets ((P L M class) (g d c e t i x f l u s j set))
			#"yc_shape_from t i u s j → ym_lets P L M g d c e t i x f l u → yc_shape s j"
			'(eord
				(eord (eord yc_shape_let_step yc_shape_update_step) (eord yc_shape_mmap_step yc_shape_munmap_step))
				(eord yc_shape_read_step yc_shape_write_step)))
		(theorem F yc_shape_dos ((M class) (g d c e t i f l u s j set))
			#"yc_shape_from t i u s j → ym_dos M g d c e t i f l u → yc_shape s j"
			'(eord (eord yc_shape_do_step yc_shape_fence_step) yc_shape_forget_step))
		(theorem F yc_shape_branch ((i u s j g d c e t k set))
			#"yc_shape_from t i u s j → yq_branch g d c e t i k u → yc_shape s j"
			(proof
				(q #"yc_shape_from t i u s j → u = ym_state g d (union_class c (ym_deps d x)) e t i z → yc_shape s j" (yc_shape_quiet set_is_set))
				(b #"yc_shape_from t i u s j → k = yb_branch x r l ∧ ∃ z ((yb_at g x (yb_bv u1) u1 ∧ z = r ∨ yb_at g x (yb_bv u1) mz ∧ z = l) ∧ u = ym_state g d (union_class c (ym_deps d x)) e t i z) → yc_shape s j" (syl5 anr (!! opsElim z (syl5 anr q))))
				(!! opsElim x (!! opsElim r (!! opsElim l b)))))
		(theorem F yc_shape_jump ((P L class) (i u s j g d c e t k set))
			#"yc_shape_from t i u s j → yq_jump P L g d c e t i k u → yc_shape s j"
			(proof
				(q #"yc_shape_from t i u s j → u = ym_state (yb_args g a) (ym_deps_args d a) c e t i l → yc_shape s j" (yc_shape_quiet set_is_set))
				(r #"yc_shape_from t i u s j → u = ym_state (yb_args g a) (ym_deps_args d a) (union_class c (ym_deps d x)) e t i l → yc_shape s j" (yc_shape_quiet set_is_set))
				(both #"yc_shape_from t i u s j → yb_argsOk g a ∧ (∃ b (k = yb_jump b a ∧ pr b (pr (yb_types (yb_args g a)) l) ∈ P ∧ u = ym_state (yb_args g a) (ym_deps_args d a) c e t i l) ∨ ∃ x ∃ w (k = yb_jumpInd x a ∧ (yb_at g x (yb_code (yb_types (yb_args g a))) w ∧ yb_blockAt P L (yb_types (yb_args g a)) w l) ∧ u = ym_state (yb_args g a) (ym_deps_args d a) (union_class c (ym_deps d x)) e t i l)) → yc_shape s j"
					(syl5 anr (eord (!! opsElim b (syl5 anr q)) (!! opsElim x (!! opsElim w (syl5 anr r))))))
				(!! opsElim a (!! opsElim l both))))
		(theorem F yc_shape_cases ((P L M class) (i u s j g d c e t k set))
			#"yc_shape_from t i u s j → q_cases P L M g d c e t i k u → yc_shape s j"
			(proof
				(lets #"yc_shape_from t i u s j → ∃ x ∃ f ∃ l (k = yb_let x f l ∧ ym_lets P L M g d c e t i x f l u) → yc_shape s j"
					(!! opsElim x (!! opsElim f (!! opsElim l (syl5 anr yc_shape_lets)))))
				(dos #"yc_shape_from t i u s j → ∃ f ∃ l (k = yb_do f l ∧ ym_dos M g d c e t i f l u) → yc_shape s j"
					(!! opsElim f (!! opsElim l (syl5 anr yc_shape_dos))))
				(all #"yc_shape_from t i u s j → ∃ x ∃ f ∃ l (k = yb_let x f l ∧ ym_lets P L M g d c e t i x f l u) ∨ ym_exit_step g d c e t i k u ∨ ∃ f ∃ l (k = yb_do f l ∧ ym_dos M g d c e t i f l u) ∨ yq_branch g d c e t i k u ∨ yq_jump P L g d c e t i k u → yc_shape s j"
					(eord (eord (eord (eord lets yc_shape_exit_step) dos) yc_shape_branch) yc_shape_jump))
				all))
		(theorem F yc_shape_step ((P L M class) (s w n u v k set))
			#"yq_target s w n → yq_target u v k → yc_shape w n → related (ym_step P L M) s u → yc_shape v k"
			(proof
				(st #"related (ym_step P L M) s u ↔ ∃ g ∃ d ∃ c ∃ e ∃ t ∃ i ∃ l (s = ym_state g d c e t i l ∧ q_cases P L M g d c e t i l u)" (!! yq_raw_step_is g d c e t i l))
				(a #"yq_target s w n → s = ym_state g d c e t i l → t = w ∧ i = n" (yq_target_align set_is_set))
				(b #"t = w ∧ i = n → (yc_shape t i ↔ yc_shape w n)" (by congr))
				(go #"yc_shape_from t i u v k → q_cases P L M g d c e t i l u → yc_shape v k" yc_shape_cases)
				(h #"yq_target s w n ∧ yq_target u v k ∧ yc_shape w n → s = ym_state g d c e t i l ∧ q_cases P L M g d c e t i l u → yc_shape v k" (by taut a b go (yc_shape_from t i u v k)))
				(all #"yq_target s w n ∧ yq_target u v k ∧ yc_shape w n → ∃ g ∃ d ∃ c ∃ e ∃ t ∃ i ∃ l (s = ym_state g d c e t i l ∧ q_cases P L M g d c e t i l u) → yc_shape v k"
					(!! opsElim g (!! opsElim d (!! opsElim c (!! opsElim e (!! opsElim t (!! opsElim i (!! opsElim l h))))))))
				(by taut st all)))
	))
