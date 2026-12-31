(define-library (backend baseline proof raw-elf-exclude)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-realize) F) backend/baseline/proof/raw-elf-realize:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-exclude"))
		(import-unit F backend/baseline/proof/raw-elf-realize:F)

		(def F local rbe_fault ((P T M class) (l g t b s set)) wff
			#"(yb_layout P l ∧ ym_runs P l T M g) ∧ ((pair t b ∈ T ∧ ym_thread_at P l (ym_ever g M) g t b s) ∧ (ym_stuck P l (ym_ever g M) s ∨ ym_wrong s))")
		(theorem F rbe_faultUB ((P T M class) (bound l g t b s set))
			#"∃ l ∃ g ∃ t ∃ b ∃ s rbe_fault P T M l g t b s → ym_ub P T M"
			'(!! eximi l @ !! eximi g @ iand (!! eex t @ !! eex b @ !! eex s anl) @ orrd @ !! eximi t @ !! eximi b @ !! eximi s anr))
		(theorem F rbe_faultMove ((P T M class) (l g t b s x y u v z set))
			#"rbe_fault P T M l g t b s ∧ x = l ∧ y = g ∧ u = t ∧ v = b ∧ z = s → rbe_fault P T M x y u v z"
			(proof
				(i #"x = l → (yb_layout P x ↔ yb_layout P l)" (by congr))
				(j #"x = l ∧ y = g → (ym_runs P x T M y ↔ ym_runs P l T M g)" yc_runs_congr)
				(k #"u = t ∧ v = b → (pair u v ∈ T ↔ pair t b ∈ T)" (by congr))
				(e #"y = g → ym_ever y M = ym_ever g M" (by congr))
				(q #"x = l ∧ ym_ever y M = ym_ever g M → ym_step P x (ym_ever y M) = ym_step P l (ym_ever g M)" yc_step_congr)
				(m #"x = l ∧ y = g ∧ u = t ∧ v = b ∧ ym_ever y M = ym_ever g M ∧ ym_step P x (ym_ever y M) = ym_step P l (ym_ever g M) → (ym_thread_at P x (ym_ever y M) y u v z ↔ ym_thread_at P l (ym_ever g M) g t b z)" (by congr))
				(o #"z = s → (ym_thread_at P l (ym_ever g M) g t b z ↔ ym_thread_at P l (ym_ever g M) g t b s)" (by subst))
				(n #"ym_step P x (ym_ever y M) = ym_step P l (ym_ever g M) ∧ z = s → (ym_stuck P x (ym_ever y M) z ↔ ym_stuck P l (ym_ever g M) s)" (by congr))
				(w #"z = s → (ym_wrong z ↔ ym_wrong s)" (by congr))
				(by taut i j k e q m o n w (rbe_fault P T M l g t b s) (rbe_fault P T M x y u v z))))
		(theorem F rbe_badThread ((P T M class) (l g t b s set))
			#"(yb_layout P l ∧ ym_runs P l T M g) ∧ ((pair t b ∈ T ∧ ym_thread_at P l (ym_ever g M) g t b s) ∧ (ym_stuck P l (ym_ever g M) s ∨ ym_wrong s)) → ym_ub P T M"
			'(Lsyl (!! rbe_faultUB x y u v z) @ !! xPut x set_is_set @ !! xPut y set_is_set
				@ !! xPut u set_is_set @ !! xPut v set_is_set @ !! xPut z set_is_set rbe_faultMove))
		(theorem F pub rbe_threadSafe ((P T M class) (l g t b s set))
			#"(yb_layout P l ∧ ¬ ym_ub P T M) ∧ pair t b ∈ T → ym_runs P l T M g ∧ ym_thread_at P l (ym_ever g M) g t b s → ¬ ym_stuck P l (ym_ever g M) s ∧ ¬ ym_wrong s"
			(proof
				(u #"(yb_layout P l ∧ ym_runs P l T M g) ∧ ((pair t b ∈ T ∧ ym_thread_at P l (ym_ever g M) g t b s) ∧ (ym_stuck P l (ym_ever g M) s ∨ ym_wrong s)) → ym_ub P T M" rbe_badThread)
				(by taut u)))
		(theorem F rbe_soloSafe ((P M class) (l g t b s set))
			#"yc_safe P l M t b → ym_runs P l (adjoin_class empty_class (pair t b)) M g ∧ ym_thread_at P l (ym_ever g M) g t b s → ¬ ym_stuck P l (ym_ever g M) s ∧ ¬ ym_wrong s"
			'(Lsyl rbe_threadSafe (iand (iand yc_safe_layout yc_safe_no_ub) (La1i (mpbir yq_only_pair mEqId)))))
		(theorem F pub rbe_notWrong ((P M class) (l t b s m h set) (hm #"is_set M"))
			#"ym_wf P (adjoin_class empty_class (pair t b)) M ∧ yb_layout P l ∧ ¬ ym_ub P (adjoin_class empty_class (pair t b)) M → yq_at P l b M s m h → ¬ ym_wrong s"
			'(Lsyl (exp @ Lmpd (sylc (!! rbe_endpoint w n hm) anl anr)
				@ !! opsElim w @ !! opsElim n @ exp @ Lmpd (Lsyl (!! rbe_cutBase g f) (iand anll anr))
				@ !! opsElim g @ !! opsElim f @ exp @ Lsyl anr @ sylc rbe_soloSafe (Lsyl anll anl) (Lsyl anrl anr)) yc_safe_of))
	))
