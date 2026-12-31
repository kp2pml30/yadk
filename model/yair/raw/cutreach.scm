(define-library (model yair raw cutreach)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw cutstep) F) model/yair/raw/cutstep:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/cutreach"))
		(import-unit F model/yair/raw/cutstep:F)
		# A sequential configuration and the cut at its state
		(def F local yc_reached ((P class) (l set) (M class) (b x set) (dummy s m h w n set)) wff
			#"∃ s ∃ m ∃ h ∃ w ∃ n (x = pair s (pair m h) ∧ yq_at P l b M s m h ∧ yc_cut P l M b s w n)")
		(theorem F yc_reached_intro ((P M class) (l b x s m h w n set))
			#"x = pair s (pair m h) ∧ yq_at P l b M s m h ∧ yc_cut P l M b s w n → yc_reached P l M b x"
			(proof
				(a #"x = pair s (pair m h) ∧ yq_at P l b M s m h ∧ yc_cut P l M b s w n → x = pair s (pair m h) ∧ yq_at P l b M s m h ∧ yc_cut P l M b s w n" Lid)
				(by exi a s m h w n)))
		(theorem F yc_reached_elim ((P M class) (l b x set) (bound s m h w n set))
			#"yc_reached P l M b x → ∃ s ∃ m ∃ h ∃ w ∃ n (x = pair s (pair m h) ∧ yq_at P l b M s m h ∧ yc_cut P l M b s w n)" 'Lid)
		(theorem F yc_reached_at ((P M class) (l b x y s m h u a r set))
			#"x = pair s (pair m h) → y = pair u (pair a r) → related (yq_step P l) x y → yq_at P l b M s m h → yq_at P l b M u a r"
			(proof
				(c #"x = pair s (pair m h) ∧ y = pair u (pair a r) → (related (yq_step P l) x y ↔ related (yq_step P l) (pair s (pair m h)) (pair u (pair a r)))" (by congr))
				(q #"yq_at P l b M s m h ∧ related (yq_step P l) (pair s (pair m h)) (pair u (pair a r)) → yq_at P l b M u a r" (!! q_at_step x1 y1 z k k1 x2 y2))
				(by taut c q)))
		# The source of the step has the same cut index as the source of the path
		(theorem F yc_reached_index ((s w n d j set))
			#"yq_target s w n → yq_target s d j → j = n"
			(proof
				(a #"yq_target s w n → s = ym_state g f c e d j k → d = w ∧ j = n" (yq_target_align set_is_set))
				(!! yq_target_elim g f c e k (syl6 anr a))))
		(theorem F yc_reached_cut ((P M class) (l t b x s m h w n p q z d j u v k set) (hm #"is_set M"))
			#"yc_safe P l M t b → x = pair s (pair m h) ∧ yq_at P l b M s m h ∧ yc_cut P l M b s w n → x = pair p (pair q z) ∧ related (ym_step P l q) p u → yq_target p d j → yq_target u v k → yc_path v j q z k → yc_cut P l M b u v k"
			(proof
				(same #"x = pair p (pair q z) → x = pair s (pair m h) → p = s ∧ q = m ∧ z = h" yd_same_source)
				(step #"q = m → ym_step P l q = ym_step P l m" (Lsyl yc_step_congr (iand (La1i mEqId) Lid)))
				(raw #"p = s ∧ ym_step P l q = ym_step P l m → (related (ym_step P l q) p u ↔ related (ym_step P l m) s u)" (by congr))
				(src #"p = s → (yq_target p d j ↔ yq_target s d j)" (by congr))
				(old #"yc_cut P l M b s w n → yq_target s w n" yc_cut_target)
				(idx #"yq_target s w n → yq_target s d j → j = n" yc_reached_index)
				(path #"j = n ∧ q = m ∧ z = h → (yc_path v j q z k ↔ yc_path v n m h k)" (by congr))
				(cut #"yc_safe P l M t b → yc_cut P l M b s w n → yq_at P l b M s m h → yq_target u v k → related (ym_step P l m) s u → yc_path v n m h k → yc_cut P l M b u v k" (yc_cut_step hm))
				(by taut same step raw src old idx path cut)))
		(theorem F yc_reached_edge ((P M class) (l t b x y p q z u a r d j v k set) (hm #"is_set M"))
			#"((x = pair p (pair q z) ∧ y = pair u (pair a r)) ∧ related (ym_step P l q) p u) → yq_target p d j → yq_target u v k → yc_path v j q z k → yc_safe P l M t b → yc_reached P l M b x → related (yq_step P l) x y → yc_reached P l M b y"
			(proof
				(at #"x = pair s (pair m h) → y = pair u (pair a r) → related (yq_step P l) x y → yq_at P l b M s m h → yq_at P l b M u a r" yc_reached_at)
				(cut #"yc_safe P l M t b → x = pair s (pair m h) ∧ yq_at P l b M s m h ∧ yc_cut P l M b s w n → x = pair p (pair q z) ∧ related (ym_step P l q) p u → yq_target p d j → yq_target u v k → yc_path v j q z k → yc_cut P l M b u v k" (yc_reached_cut hm))
				(next #"y = pair u (pair a r) ∧ yq_at P l b M u a r ∧ yc_cut P l M b u v k → yc_reached P l M b y" yc_reached_intro)
				(one #"x = pair s (pair m h) ∧ yq_at P l b M s m h ∧ yc_cut P l M b s w n → ((x = pair p (pair q z) ∧ y = pair u (pair a r)) ∧ related (ym_step P l q) p u) → yq_target p d j → yq_target u v k → yc_path v j q z k → yc_safe P l M t b → related (yq_step P l) x y → yc_reached P l M b y" (by taut at cut next))
				(all #"yc_reached P l M b x → ((x = pair p (pair q z) ∧ y = pair u (pair a r)) ∧ related (ym_step P l q) p u) → yq_target p d j → yq_target u v k → yc_path v j q z k → yc_safe P l M t b → related (yq_step P l) x y → yc_reached P l M b y" (Lsyl (!! eex s (!! eex m (!! eex h (!! eex w (!! eex n one))))) (!! yc_reached_elim s m h w n)))
				(by taut all)))
		(theorem F yc_reached_step ((P M class) (l t b x y set) (hm #"is_set M"))
			#"yc_safe P l M t b → yc_reached P l M b x → related (yq_step P l) x y → yc_reached P l M b y"
			(proof
				(e #"related (yq_step P l) x y → yc_safe P l M t b → yc_reached P l M b x → related (yq_step P l) x y → yc_reached P l M b y" (!! yc_step_elim p q z u a r d j v k (yc_reached_edge hm)))
				(by taut e)))
	))
