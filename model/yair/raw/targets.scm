(define-library (model yair raw targets)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw windows) F) model/yair/raw/windows:)
		(prefix (only (model yair raw buffers) F) model/yair/raw/buffers:)
		(prefix (only (model yair raw accesses) F) model/yair/raw/accesses:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/targets"))
		(import-unit F model/yair/raw/windows:F)
		(import-unit F model/yair/raw/buffers:F)
		(import-unit F model/yair/raw/accesses:F)
		# At the end of the step, u has the j actions s
		(def F local yq_target ((u s j set) (dummy g d c e k set)) wff #"∃ g ∃ d ∃ c ∃ e ∃ k u = ym_state g d c e s j k")
		(theorem F yq_target_of ((u s j g d c e k set)) #"u = ym_state g d c e s j k → yq_target u s j"
			(proof
				(h #"u = ym_state g d c e s j k → u = ym_state g d c e s j k" Lid)
				(by exi h g d c e k)))
		(theorem F yq_target_elim ((bound g d c e k set) (C D wff) (u s j set) (h #"C → u = ym_state g d c e s j k → D"))
			#"C → yq_target u s j → D" '(!! opsElim g (!! opsElim d (!! opsElim c (!! opsElim e (!! opsElim k h))))))
		(theorem F yq_target_align ((A D C E S J K class) (u s j set) (hk #"is_set K"))
			#"yq_target u s j → u = ym_state A D C E S J K → S = s ∧ J = j"
			(proof
				(t #"u = ym_state A D C E S J K → u = ym_state g d c e s j k → ym_state A D C E S J K = ym_state g d c e s j k" Teqtr3)
				(p #"ym_state A D C E S J K = ym_state g d c e s j k → ((D = d ∧ C = c) ∧ (S = s ∧ J = j)) ∧ K = k" (ym_state_sets hk))
				(b #"u = ym_state A D C E S J K → u = ym_state g d c e s j k → S = s ∧ J = j" (by taut t p))
				(Lcom12 (!! yq_target_elim g d c e k b))))
		# The actions from i to j use the memory m and trace h at i
		(def F local yq_from ((G M W N F class) (i m h u s j set)) wff #"yq_ready G M W N F s i m h ∧ yq_target u s j")
		(theorem F yq_from_intro ((G M W N F class) (i m h u s j set))
			#"yq_ready G M W N F s i m h → yq_target u s j → yq_from G M W N F i m h u s j" '(exp Lid))
		(theorem F yq_from_of ((G M W N F class) (i m h u s j g d c e k set))
			#"yq_ready G M W N F s i m h → u = ym_state g d c e s j k → yq_from G M W N F i m h u s j"
			'(exp (iand anl (anwr yq_target_of))))
		(theorem F yq_from_ready ((G M W N F class) (i m h u s j set))
			#"yq_from G M W N F i m h u s j → yq_ready G M W N F s i m h" 'anl)
		(theorem F yq_from_target ((G M W N F class) (i m h u s j set))
			#"yq_from G M W N F i m h u s j → yq_target u s j" 'anr)
		(theorem F yq_from_cat ((G M W N F A D C E T B R K class) (i m h u s j set) (hk #"is_set K"))
			#"yq_from G M W N F i m h u s j → u = ym_state A D C E (bytes_cat T i B) (pAdd i R) K → yq_part s i B ∧ pAdd i R = j"
			(proof
				(a #"yq_from G M W N F i m h u s j → u = ym_state A D C E (bytes_cat T i B) (pAdd i R) K → bytes_cat T i B = s ∧ pAdd i R = j" (Lsyl (yq_target_align hk) yq_from_target))
				(p #"yq_part (bytes_cat T i B) i B" yq_part_cat)
				(c #"bytes_cat T i B = s → (yq_part (bytes_cat T i B) i B ↔ yq_part s i B)" (by congr))
				(by taut a p c)))
		(theorem F yq_done_eq ((G F J class) (s i m h j set))
			#"J = j → yq_done G F s i m h J → yq_done G F s i m h j"
			(proof
				(c #"J = j → (yq_done G F s i m h J ↔ yq_done G F s i m h j)" (by congr))
				(bi1d c)))
		(theorem F yq_same_done_eq ((G F J class) (s i m h j set))
			#"J = j → yq_same G F s i m h J → yq_done G F s i m h j"
			'(Lcom12 (Lsyl (Lcom12 yq_done_eq) yq_same_done)))
		(theorem F yq_from_quiet ((G M W N F A D C E S K class) (i m h u s j set) (hk #"is_set K"))
			#"yq_from G M W N F i m h u s j → u = ym_state A D C E S i K → yq_done G F s i m h j"
			(proof
				(a #"yq_from G M W N F i m h u s j → u = ym_state A D C E S i K → S = s ∧ i = j" (Lsyl (yq_target_align hk) yq_from_target))
				(p #"yq_from G M W N F i m h u s j → yq_done G F s i m h i" (Lsyl yq_done_empty (Lsyl yq_ready_inv yq_from_ready)))
				(d #"i = j → yq_done G F s i m h i → yq_done G F s i m h j" yq_done_eq)
				(by taut a p d)))
		(theorem F yq_from_fence ((G M W N F class) (i m h u s j g d c e t f l set))
			#"yq_from G M W N F i m h u s j → ym_fence_step g d c e t i f l u → yq_done G F s i m h j"
			(proof
				(r #"yq_from G M W N F i m h u s j → yq_ready G M W N F s i m h" yq_from_ready)
				(p #"yq_from G M W N F i m h u s j → u = ym_state g d c e (bytes_cat t i (bytes_one (ym_action (ym_label_fence o) empty_class empty_class c))) (pAdd i u1) l → yq_part s i (bytes_one (ym_action (ym_label_fence o) empty_class empty_class c)) ∧ pAdd i u1 = j" (yq_from_cat set_is_set))
				(a #"yq_ready G M W N F s i m h → yq_part s i (bytes_one (ym_action (ym_label_fence o) empty_class empty_class c)) → yq_same G F s i m h (pAdd i u1)" yq_fenced)
				(q #"pAdd i u1 = j → yq_same G F s i m h (pAdd i u1) → yq_done G F s i m h j" yq_same_done_eq)
				(b #"yq_from G M W N F i m h u s j → (f = ym_fence o ∧ ym_fence_order o) ∧ u = ym_state g d c e (bytes_cat t i (bytes_one (ym_action (ym_label_fence o) empty_class empty_class c))) (pAdd i u1) l → yq_done G F s i m h j" (by taut r p a q))
				(!! opsElim o b)))
		(theorem F yq_from_exit ((G M W N F class) (i m h u s j g d c e t k set))
			#"yq_from G M W N F i m h u s j → ym_exit_step g d c e t i k u → yq_done G F s i m h j"
			(proof
				(r #"yq_from G M W N F i m h u s j → yq_ready G M W N F s i m h" yq_from_ready)
				(p #"yq_from G M W N F i m h u s j → u = ym_state g d c e (bytes_cat t i (ym_emit y (linux_amd64_exitEvent x) (ym_deps d a) c)) (pAdd i u2) mz → yq_part s i (ym_emit y (linux_amd64_exitEvent x) (ym_deps d a) c) ∧ pAdd i u2 = j" (yq_from_cat ym_no_set))
				(w #"yq_ready G M W N F s i m h → yq_part s i (ym_emit y (linux_amd64_exitEvent x) (ym_deps d a) c) → yq_same G F s i m h (pAdd i u2)" yq_emit)
				(q #"pAdd i u2 = j → yq_same G F s i m h (pAdd i u2) → yq_done G F s i m h j" yq_same_done_eq)
				(b #"yq_from G M W N F i m h u s j → (k = linux_amd64_exit a ∧ yb_at g a (yb_bv u40) x) ∧ ym_running y ∧ u = ym_state g d c e (bytes_cat t i (ym_emit y (linux_amd64_exitEvent x) (ym_deps d a) c)) (pAdd i u2) mz → yq_done G F s i m h j" (by taut r p w q))
				(!! opsElim a (!! opsElim x (!! opsElim y b)))))
	))
