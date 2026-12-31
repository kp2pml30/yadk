(define-library (model yair raw probecut)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw probesafe) F) model/yair/raw/probesafe:)
		(prefix (only (model yair raw realize) F) model/yair/raw/realize:)
		(prefix (only (model yair raw shapestep) F) model/yair/raw/shapestep:)
		(prefix (only (model yair raw speciallast) F) model/yair/raw/speciallast:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/probecut"))
		(import-unit F model/yair/raw/probesafe:F)
		(import-unit F model/yair/raw/realize:F)
		(import-unit F model/yair/raw/shapestep:F)
		(import-unit F model/yair/raw/speciallast:F)
		# The actions w of the state s admit a graph of their own
		(def F local yc_cut ((P class) (l set) (M class) (b s w n set)) wff
			#"yq_target s w n ∧ ym_inv s ∧ yc_shape w n ∧ yc_replay P l M b s w ∧ yc_canonical M w n")
		(theorem F yc_cut_of ((P M class) (l b s w n set))
			#"yq_target s w n ∧ ym_inv s ∧ yc_shape w n ∧ yc_replay P l M b s w ∧ yc_canonical M w n → yc_cut P l M b s w n" 'Lid)
		(theorem F yc_cut_target ((P M class) (l b s w n set)) #"yc_cut P l M b s w n → yq_target s w n" 'an4l)
		(theorem F yc_cut_inv ((P M class) (l b s w n set)) #"yc_cut P l M b s w n → ym_inv s" 'an3lr)
		(theorem F yc_cut_shape ((P M class) (l b s w n set)) #"yc_cut P l M b s w n → yc_shape w n" 'anllr)
		(theorem F yc_cut_replay ((P M class) (l b s w n set)) #"yc_cut P l M b s w n → yc_replay P l M b s w" 'anlr)
		(theorem F yc_cut_canonical ((P M class) (l b s w n set)) #"yc_cut P l M b s w n → yc_canonical M w n" 'anr)
		(theorem F yc_cut_seq ((P M class) (l b s w n set)) #"yc_cut P l M b s w n → seq_of w n seq_univ" '(Lsyl yc_shape_seq yc_cut_shape))
		(theorem F yc_cut_run ((P M class) (l t b s w n g f set))
			#"yc_safe P l M t b ∧ yc_cut P l M b s w n → ym_runs P l (adjoin_class empty_class (pair t b)) M g ∧ ym_thread_at P l (ym_ever g M) g t b s ∧ ym_fits g t w n f → ym_runs P l (adjoin_class empty_class (pair t b)) M g ∧ ym_at P l (ym_ever g M) b s ∧ yq_graph g M w n f"
			(proof
				(a #"ym_thread_at P l (ym_ever g M) g t b s → ym_at P l (ym_ever g M) b s ∧ ∃ x ∃ d ∃ c ∃ e ∃ v ∃ i ∃ k ∃ j (s = ym_state x d c e v i k ∧ ym_fits g t v i j)" Lid)
				(q #"yc_cut P l M b s w n → seq_of w n seq_univ" yc_cut_seq)
				(u #"yc_safe P l M t b → ym_runs P l (adjoin_class empty_class (pair t b)) M g → ¬ raw_reuse g ym_shared ∧ ¬ ym_loose g M" yc_safe_run)
				(r #"ym_runs P l (adjoin_class empty_class (pair t b)) M g → ¬ raw_reuse g ym_shared → ¬ ym_loose g M → ym_fits g t w n f → seq_of w n seq_univ → yq_graph g M w n f" yq_runs_graph)
				(by taut a q u r)))
		(theorem F yc_cut_graph ((P M class) (l t b s w n set) (bound g f set))
			#"yc_safe P l M t b → yc_cut P l M b s w n → ∃ g ∃ f (ym_runs P l (adjoin_class empty_class (pair t b)) M g ∧ ym_at P l (ym_ever g M) b s ∧ yq_graph g M w n f)"
			(proof
				(y #"yc_safe P l M t b → ym_wf P (adjoin_class empty_class (pair t b)) M" yc_safe_wf)
				(r #"ym_wf P (adjoin_class empty_class (pair t b)) M → yq_target s w n → ym_inv s → yc_shape w n → yc_canonical M w n → yc_replay P l M b s w → ∃ g ∃ f (ym_runs P l (adjoin_class empty_class (pair t b)) M g ∧ ym_thread_at P l (ym_ever g M) g t b s ∧ ym_fits g t w n f)" (!! yc_realize g f))
				(h #"yc_safe P l M t b ∧ yc_cut P l M b s w n → ∃ g ∃ f (ym_runs P l (adjoin_class empty_class (pair t b)) M g ∧ ym_thread_at P l (ym_ever g M) g t b s ∧ ym_fits g t w n f)" (by taut y r (yc_cut P l M b s w n)))
				(exp (Lmpd h (!! eximd g (!! eximd f yc_cut_run))))))
		(theorem F yc_cut_special ((P M class) (l t b s w n m h set) (hm #"is_set M"))
			#"yc_safe P l M t b → yc_cut P l M b s w n → yq_at P l b M s m h → yc_special M w n m h"
			(proof
				(y #"yc_safe P l M t b → ym_wf P (adjoin_class empty_class (pair t b)) M" yc_safe_wf)
				(x #"ym_wf P (adjoin_class empty_class (pair t b)) M → yq_target s w n → yc_shape w n → yq_at P l b M s m h → yc_special M w n m h" (yc_special_at hm))
				(by taut y x (yc_cut P l M b s w n))))
		# The last space value suffices for replay even at a different target a
		(theorem F yc_cut_next ((P M class) (l t b s w n m h a z p set) (hm #"is_set M"))
			#"yc_safe P l M t b → yc_cut P l M b s w n → yq_at P l b M s m h → yq_target a z p → related (ym_step P l m) s a → yc_canonical M z p → yc_cut P l M b a z p"
			(proof
				(f #"yc_safe P l M t b → yq_functional M" (Lsyl yq_wf_functional yc_safe_wf))
				(q #"yc_cut P l M b s w n → seq_of w n seq_univ" yc_cut_seq)
				(x #"yc_safe P l M t b → yc_cut P l M b s w n → yq_at P l b M s m h → yc_special M w n m h" (yc_cut_special hm))
				(d #"yc_special M w n m h → yc_last M w n ym_space (ym_domain m)" yc_special_space)
				(i #"ym_inv s ∧ related (ym_step P l m) s a → ym_inv a" ym_inv_step)
				(c #"yq_target s w n → yq_target a z p → yc_shape w n → related (ym_step P l m) s a → yc_shape z p" yc_shape_step)
				(r #"yq_functional M → yq_target s w n → yq_target a z p → seq_of w n seq_univ → yc_last M w n ym_space (ym_domain m) → yc_replay P l M b s w → related (ym_step P l m) s a → yc_replay P l M b a z" yc_replay_step)
				(by taut f q x d i c r (yc_cut P l M b s w n) (yc_cut P l M b a z p))))
	))
