(define-library (model yair raw realize)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw batchrun) F) model/yair/raw/batchrun:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/realize"))
		(import-unit F model/yair/raw/batchrun:F)
		(theorem F yg_target_thread ((P L R G T B class) (s w n f set))
			#"ym_at P L R B s ∧ ym_fits G T w n f → yq_target s w n → ym_thread_at P L R G T B s"
			(proof
				(h #"ym_at P L R B s ∧ ym_fits G T w n f ∧ s = ym_state a d c e w n k → s = ym_state a d c e w n k ∧ ym_fits G T w n f" (iand anr anlr))
				(x #"ym_at P L R B s ∧ ym_fits G T w n f ∧ s = ym_state a d c e w n k → ∃ a1 ∃ d1 ∃ c1 ∃ e1 ∃ w1 ∃ n1 ∃ k1 ∃ f1 (s = ym_state a1 d1 c1 e1 w1 n1 k1 ∧ ym_fits G T w1 n1 f1)" (by exi h a d c e w n k f))
				(r #"ym_at P L R B s ∧ ∃ a1 ∃ d1 ∃ c1 ∃ e1 ∃ w1 ∃ n1 ∃ k1 ∃ f1 (s = ym_state a1 d1 c1 e1 w1 n1 k1 ∧ ym_fits G T w1 n1 f1) → ym_thread_at P L R G T B s" Lid)
				(!! yq_target_elim a d c e k (exp (Lsyl r (iand anll x))))))
		# The same dependencies make the graph well formed and its numbering fit
		(theorem F yg_target_imm_fits ((G M class) (t s w n set))
			#"yg_base G t M w n ∧ ym_inv s → yq_target s w n → imm_wf G ∧ ym_fits G t w n (yg_number t n)"
			(proof
				(d1 #"yg_base G t M w n ∧ ym_inv s ∧ s = ym_state a d c e w n k → ym_deps_ok d c w n" (sylc ym_inv_at anlr anr))
				(!! yq_target_elim a d c e k (exp (iand (sylc yg_base_imm anll d1) (sylc yg_base_fits anll d1))))))
		(theorem F yc_realize_base ((P L M class) (t b s w n g set) (bound f set))
			#"ym_wf P (adjoin_class empty_class (pair t b)) M ∧ yq_target s w n ∧ ym_inv s ∧ yc_replay P L M b s w → yg_base g t M w n → ∃ f (ym_runs P L (adjoin_class empty_class (pair t b)) M g ∧ ym_thread_at P L (ym_ever g M) g t b s ∧ ym_fits g t w n f)"
			(proof
				(a #"yc_replay P L M b s w → yg_base g t M w n → ym_at P L (ym_ever g M) b s" (syl5 yg_base_covers yc_replay_at))
				(d #"yg_base g t M w n ∧ ym_inv s → yq_target s w n → imm_wf g ∧ ym_fits g t w n (yg_number t n)" yg_target_imm_fits)
				(c #"f = yg_number t n → (ym_fits g t w n f ↔ ym_fits g t w n (yg_number t n))" (by congr))
				(h #"ym_at P L (ym_ever g M) b s ∧ ym_fits g t w n f → yq_target s w n → ym_thread_at P L (ym_ever g M) g t b s" yg_target_thread)
				(r #"yg_base g t M w n → ym_wf P (adjoin_class empty_class (pair t b)) M → imm_wf g → ym_thread_at P L (ym_ever g M) g t b s → ym_runs P L (adjoin_class empty_class (pair t b)) M g" yg_solo_runs)
				(k #"ym_wf P (adjoin_class empty_class (pair t b)) M ∧ yq_target s w n ∧ ym_inv s ∧ yc_replay P L M b s w ∧ yg_base g t M w n → f = yg_number t n → ym_runs P L (adjoin_class empty_class (pair t b)) M g ∧ ym_thread_at P L (ym_ever g M) g t b s ∧ ym_fits g t w n f" (by taut a d c h r))
				(z #"yg_base g t M w n → is_set (yg_number t n)" (Lsyl yg_number_isset yg_base_nat))
				(exp (Lmpd (anwr z) (!! eximd f k)))))
		(theorem F yc_realize ((P L M class) (t b s w n set) (bound g f set))
			#"ym_wf P (adjoin_class empty_class (pair t b)) M → yq_target s w n → ym_inv s → yc_shape w n → yc_canonical M w n → yc_replay P L M b s w → ∃ g ∃ f (ym_runs P L (adjoin_class empty_class (pair t b)) M g ∧ ym_thread_at P L (ym_ever g M) g t b s ∧ ym_fits g t w n f)"
			(proof
				(e #"ym_wf P (adjoin_class empty_class (pair t b)) M ∧ yc_shape w n ∧ yc_canonical M w n → ∃ g yg_base g t M w n" (!! yg_solo_base g))
				(r #"ym_wf P (adjoin_class empty_class (pair t b)) M ∧ yq_target s w n ∧ ym_inv s ∧ yc_replay P L M b s w → ∃ g yg_base g t M w n → ∃ g ∃ f (ym_runs P L (adjoin_class empty_class (pair t b)) M g ∧ ym_thread_at P L (ym_ever g M) g t b s ∧ ym_fits g t w n f)" (!! eximd g (!! yc_realize_base f)))
				(by taut e r)))
	))
