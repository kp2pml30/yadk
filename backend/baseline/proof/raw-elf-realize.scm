(define-library (backend baseline proof raw-elf-realize)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-endpoint) F) backend/baseline/proof/raw-elf-endpoint:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-realize"))
		(import-unit F backend/baseline/proof/raw-elf-endpoint:F)

		# Keep the graph construction alongside the run for later reasoning about its events
		(theorem F rbe_cutBase ((P M class) (l t b s w n set) (bound g f set))
			#"yc_safe P l M t b ∧ yc_cut P l M b s w n → ∃ g ∃ f (yg_base g t M w n ∧ (ym_runs P l (adjoin_class empty_class (pair t b)) M g ∧ ym_thread_at P l (ym_ever g M) g t b s ∧ ym_fits g t w n f))"
			(let* ((wf '(Lsyl yc_safe_wf anl))
					(base `(Lsyl (!! yg_solo_base g) (iand (iand ,wf (Lsyl yc_cut_shape anr)) (Lsyl yc_cut_canonical anr))))
					(ready `(iand (iand (iand ,wf (Lsyl yc_cut_target anr)) (Lsyl yc_cut_inv anr)) (Lsyl yc_cut_replay anr))))
				`(Lmpd ,base @ !! eximd g @ exp @ Lmpd (sylc (!! yc_realize_base f) (anwl ,ready) anr)
					@ !! eximd f @ exp @ iand anlr anr)))
		(theorem F rbe_cutAlign ((P M class) (l b s a d c e w n k v j set))
			#"s = ym_state a d c e w n k → yc_cut P l M b s v j → yc_cut P l M b s w n"
			(proof
				(eq #"yq_target s v j → s = ym_state a d c e w n k → w = v ∧ n = j" (yq_target_align set_is_set))
				(cg #"w = v ∧ n = j → (yc_cut P l M b s w n ↔ yc_cut P l M b s v j)" (by congr))
				(exp (mpbird (Lsyl cg (sylc eq (Lsyl yc_cut_target anr) anl)) anr))))
		(theorem F rbe_realizeBase ((P M class) (l t b s m h a d c e w n k set) (bound g f set) (hm #"is_set M"))
			#"yc_safe P l M t b → yq_at P l b M s m h ∧ s = ym_state a d c e w n k → ∃ g ∃ f (yg_base g t M w n ∧ (ym_runs P l (adjoin_class empty_class (pair t b)) M g ∧ ym_thread_at P l (ym_ever g M) g t b s ∧ ym_fits g t w n f))"
			'(exp @ Lsyl (!! rbe_cutBase g f) @ iand anl @ Lmpd (sylc (!! rbe_endpoint v j hm) anl anrl)
				@ !! opsElim v @ !! opsElim j @ Lsyl rbe_cutAlign anrr))
		(theorem F pub rbe_realize ((P M class) (l t b s m h a d c e w n k set) (bound g f set) (hm #"is_set M"))
			#"ym_wf P (adjoin_class empty_class (pair t b)) M ∧ yb_layout P l ∧ ¬ ym_ub P (adjoin_class empty_class (pair t b)) M → yq_at P l b M s m h ∧ s = ym_state a d c e w n k → ∃ g ∃ f (ym_runs P l (adjoin_class empty_class (pair t b)) M g ∧ ym_thread_at P l (ym_ever g M) g t b s ∧ ym_fits g t w n f)"
			'(syl6 (!! eximi g (!! eximi f anr)) (Lsyl (!! rbe_realizeBase g f hm) yc_safe_of)))
	))
