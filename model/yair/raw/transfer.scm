(define-library (model yair raw transfer)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw mapstep) F) model/yair/raw/mapstep:)
		(prefix (only (model yair raw iostep) F) model/yair/raw/iostep:)
		(prefix (only (model yair raw loadstep) F) model/yair/raw/loadstep:)
		(prefix (only (model yair raw updatestep) F) model/yair/raw/updatestep:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/transfer"))
		(import-unit F model/yair/raw/mapstep:F)
		(import-unit F model/yair/raw/iostep:F)
		(import-unit F model/yair/raw/loadstep:F)
		(import-unit F model/yair/raw/updatestep:F)
		(theorem F yq_raw_step_is ((P L R class) (v u set) (bound g d c e t i k set))
			#"related (ym_step P L R) v u ↔ ∃ g ∃ d ∃ c ∃ e ∃ t ∃ i ∃ k (v = ym_state g d c e t i k ∧ q_cases P L R g d c e t i k u)"
			(proof
				(r #"p = v ∧ q = u → (∃ g ∃ d ∃ c ∃ e ∃ t ∃ i ∃ k (p = ym_state g d c e t i k ∧ q_cases P L R g d c e t i k q) ↔ ∃ g ∃ d ∃ c ∃ e ∃ t ∃ i ∃ k (v = ym_state g d c e t i k ∧ q_cases P L R g d c e t i k u))" (by subst))
				(st #"related (relation p q (∃ g ∃ d ∃ c ∃ e ∃ t ∃ i ∃ k (p = ym_state g d c e t i k ∧ q_cases P L R g d c e t i k q))) v u ↔ ∃ g ∃ d ∃ c ∃ e ∃ t ∃ i ∃ k (v = ym_state g d c e t i k ∧ q_cases P L R g d c e t i k u)" (!! related_relation p q r))
				st))
		(theorem F yq_step_source ((P L R class) (v u set) (bound t i set))
			#"related (ym_step P L R) v u → ∃ t ∃ i yq_target v t i"
			(proof
				(st #"related (ym_step P L R) v u ↔ ∃ g ∃ d ∃ c ∃ e ∃ w ∃ n ∃ k (v = ym_state g d c e w n k ∧ q_cases P L R g d c e w n k u)" (!! yq_raw_step_is g d c e w n k))
				(a #"v = ym_state g d c e w n k → yq_target v w n" yq_target_of)
				(b #"v = ym_state g d c e w n k → ∃ t ∃ i yq_target v t i" (by exi a w n))
				(Lsyl (!! eex g (!! eex d (!! eex c (!! eex e (!! eex w (!! eex n (!! eex k (anwl b)))))))) (bi1i st))))
		# A step that does not mention the memory, and one with a guard that stays the same
		(theorem F yq_step_fixed ((C A D wff) (h #"C → A → D")) #"C → A → A ∧ D"
			'(exp (iand anr (imp h))))
		(theorem F yq_step_guard ((C A B D E wff) (h #"C → A → B ∧ D")) #"C → E ∧ A → (E ∧ B) ∧ D"
			(proof (by taut h)))
		(theorem F yq_from_lets ((G M W N F P L R class) (i m h u s j g d c e t x f l set))
			#"yq_from G M W N F i m h u s j → ym_lets P L R g d c e t i x f l u → ym_lets P L m g d c e t i x f l u ∧ yq_done G F s i m h j"
			'(yq_step_or
				(yq_step_or
					(yq_step_or yq_from_let yq_from_update)
					(yq_step_or (yq_step_fixed yq_from_mmap) (yq_step_fixed yq_from_munmap)))
				(yq_step_or yq_from_read yq_from_write)))
		(theorem F yq_from_dos ((G M W N F R class) (i m h u s j g d c e t f l set))
			#"yq_from G M W N F i m h u s j → ym_dos R g d c e t i f l u → ym_dos m g d c e t i f l u ∧ yq_done G F s i m h j"
			'(yq_step_or (yq_step_or yq_from_do (yq_step_fixed yq_from_fence)) yq_from_forget))
		# Neither way of a branch or a jump adds an action
		(def F local yq_branch ((g d c e t i k u set) (dummy x r l z set)) wff
			#"∃ x ∃ r ∃ l (k = yb_branch x r l ∧ ∃ z ((yb_at g x (yb_bv u1) u1 ∧ z = r ∨ yb_at g x (yb_bv u1) mz ∧ z = l) ∧ u = ym_state g d (union_class c (ym_deps d x)) e t i z))")
		(def F local yq_jump ((P L class) (g d c e t i k u set) (dummy a l b x w set)) wff
			#"∃ a ∃ l (yb_argsOk g a ∧ (∃ b (k = yb_jump b a ∧ pr b (pr (yb_types (yb_args g a)) l) ∈ P ∧ u = ym_state (yb_args g a) (ym_deps_args d a) c e t i l) ∨ ∃ x ∃ w (k = yb_jumpInd x a ∧ (yb_at g x (yb_code (yb_types (yb_args g a))) w ∧ yb_blockAt P L (yb_types (yb_args g a)) w l) ∧ u = ym_state (yb_args g a) (ym_deps_args d a) (union_class c (ym_deps d x)) e t i l)))")
		(theorem F yq_from_branch ((G M W N F class) (i m h u s j g d c e t k set))
			#"yq_from G M W N F i m h u s j → yq_branch g d c e t i k u → yq_done G F s i m h j"
			(proof
				(q #"yq_from G M W N F i m h u s j → u = ym_state g d (union_class c (ym_deps d x)) e t i z → yq_done G F s i m h j" (yq_from_quiet set_is_set))
				(b #"yq_from G M W N F i m h u s j → k = yb_branch x r l ∧ ∃ z ((yb_at g x (yb_bv u1) u1 ∧ z = r ∨ yb_at g x (yb_bv u1) mz ∧ z = l) ∧ u = ym_state g d (union_class c (ym_deps d x)) e t i z) → yq_done G F s i m h j" (syl5 anr (!! opsElim z (syl5 anr q))))
				(!! opsElim x (!! opsElim r (!! opsElim l b)))))
		(theorem F yq_from_jump ((G M W N F P L class) (i m h u s j g d c e t k set))
			#"yq_from G M W N F i m h u s j → yq_jump P L g d c e t i k u → yq_done G F s i m h j"
			(proof
				(q #"yq_from G M W N F i m h u s j → u = ym_state (yb_args g a) (ym_deps_args d a) c e t i l → yq_done G F s i m h j" (yq_from_quiet set_is_set))
				(r #"yq_from G M W N F i m h u s j → u = ym_state (yb_args g a) (ym_deps_args d a) (union_class c (ym_deps d x)) e t i l → yq_done G F s i m h j" (yq_from_quiet set_is_set))
				(both #"yq_from G M W N F i m h u s j → yb_argsOk g a ∧ (∃ b (k = yb_jump b a ∧ pr b (pr (yb_types (yb_args g a)) l) ∈ P ∧ u = ym_state (yb_args g a) (ym_deps_args d a) c e t i l) ∨ ∃ x ∃ w (k = yb_jumpInd x a ∧ (yb_at g x (yb_code (yb_types (yb_args g a))) w ∧ yb_blockAt P L (yb_types (yb_args g a)) w l) ∧ u = ym_state (yb_args g a) (ym_deps_args d a) (union_class c (ym_deps d x)) e t i l)) → yq_done G F s i m h j"
					(syl5 anr (eord (!! opsElim b (syl5 anr q)) (!! opsElim x (!! opsElim w (syl5 anr r))))))
				(!! opsElim a (!! opsElim l both))))
		(theorem F yq_from_cases ((G M W N F P L R class) (i m h u s j g d c e t k set))
			#"yq_from G M W N F i m h u s j → q_cases P L R g d c e t i k u → q_cases P L m g d c e t i k u ∧ yq_done G F s i m h j"
			(proof
				(lets #"yq_from G M W N F i m h u s j → ∃ x ∃ f ∃ l (k = yb_let x f l ∧ ym_lets P L R g d c e t i x f l u) → (∃ x ∃ f ∃ l (k = yb_let x f l ∧ ym_lets P L m g d c e t i x f l u)) ∧ yq_done G F s i m h j"
					(!! yq_step_ex x (!! yq_step_ex f (!! yq_step_ex l (yq_step_guard yq_from_lets)))))
				(dos #"yq_from G M W N F i m h u s j → ∃ f ∃ l (k = yb_do f l ∧ ym_dos R g d c e t i f l u) → (∃ f ∃ l (k = yb_do f l ∧ ym_dos m g d c e t i f l u)) ∧ yq_done G F s i m h j"
					(!! yq_step_ex f (!! yq_step_ex l (yq_step_guard yq_from_dos))))
				(all #"yq_from G M W N F i m h u s j → ∃ x ∃ f ∃ l (k = yb_let x f l ∧ ym_lets P L R g d c e t i x f l u) ∨ ym_exit_step g d c e t i k u ∨ ∃ f ∃ l (k = yb_do f l ∧ ym_dos R g d c e t i f l u) ∨ yq_branch g d c e t i k u ∨ yq_jump P L g d c e t i k u → (∃ x ∃ f ∃ l (k = yb_let x f l ∧ ym_lets P L m g d c e t i x f l u) ∨ ym_exit_step g d c e t i k u ∨ ∃ f ∃ l (k = yb_do f l ∧ ym_dos m g d c e t i f l u) ∨ yq_branch g d c e t i k u ∨ yq_jump P L g d c e t i k u) ∧ yq_done G F s i m h j"
					(yq_step_or (yq_step_or (yq_step_or (yq_step_or lets (yq_step_fixed yq_from_exit)) dos) (yq_step_fixed yq_from_branch)) (yq_step_fixed yq_from_jump)))
				all))
		# The source of the step has i actions, even when it is written with another number n
		(theorem F yq_from_step ((G M W N F P L R class) (v t i m h u s j set))
			#"yq_target v t i → yq_from G M W N F i m h u s j → related (ym_step P L R) v u → related (ym_step P L m) v u ∧ yq_done G F s i m h j"
			(proof
				(src #"related (ym_step P L R) v u ↔ ∃ g ∃ d ∃ c ∃ e ∃ w ∃ n ∃ k (v = ym_state g d c e w n k ∧ q_cases P L R g d c e w n k u)" (!! yq_raw_step_is g d c e w n k))
				(dst #"related (ym_step P L m) v u ↔ ∃ g ∃ d ∃ c ∃ e ∃ w ∃ n ∃ k (v = ym_state g d c e w n k ∧ q_cases P L m g d c e w n k u)" (!! yq_raw_step_is g d c e w n k))
				(a #"yq_target v t i → v = ym_state g d c e w n k → w = t ∧ n = i" (yq_target_align set_is_set))
				(b #"n = i → (yq_from G M W N F n m h u s j ↔ yq_from G M W N F i m h u s j)" (by subst))
				(done #"n = i → (yq_done G F s n m h j ↔ yq_done G F s i m h j)" (by congr))
				(go #"yq_from G M W N F n m h u s j → q_cases P L R g d c e w n k u → q_cases P L m g d c e w n k u ∧ yq_done G F s n m h j" yq_from_cases)
				(one #"yq_target v t i ∧ yq_from G M W N F i m h u s j → v = ym_state g d c e w n k ∧ q_cases P L R g d c e w n k u → (v = ym_state g d c e w n k ∧ q_cases P L m g d c e w n k u) ∧ yq_done G F s i m h j" (by taut a b done go))
				(all #"yq_target v t i ∧ yq_from G M W N F i m h u s j → ∃ g ∃ d ∃ c ∃ e ∃ w ∃ n ∃ k (v = ym_state g d c e w n k ∧ q_cases P L R g d c e w n k u) → (∃ g ∃ d ∃ c ∃ e ∃ w ∃ n ∃ k (v = ym_state g d c e w n k ∧ q_cases P L m g d c e w n k u)) ∧ yq_done G F s i m h j"
					(!! yq_step_ex g (!! yq_step_ex d (!! yq_step_ex c (!! yq_step_ex e (!! yq_step_ex w (!! yq_step_ex n (!! yq_step_ex k one))))))))
				(by taut src dst all)))
	))
