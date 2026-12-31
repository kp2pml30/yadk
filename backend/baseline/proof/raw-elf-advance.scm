(define-library (backend baseline proof raw-elf-advance)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-exclude) F) backend/baseline/proof/raw-elf-exclude:)
		(prefix (only (model yair raw pack) F) model/yair/raw/pack:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-advance"))
		(import-unit F backend/baseline/proof/raw-elf-exclude:F)
		(import-unit F model/yair/raw/pack:F)

		(theorem F pub rbe_advance ((P L B M class) (v m h u n r a d c e w i k f j o p y l b q z set))
			#"(yq_at P L B M v m h ∧ related (ym_step P L m) v u) ∧ (v = ym_state a d c e w i k ∧ u = ym_state f j o p y l b) → q = pair i (pair m h) ∧ z = pair l (pair n r) ∧ reaches (yq_acts y) q z → yq_at P L B M u n r"
			'(exp @ Lsyl (!! q_at_step x x1 x2 x3 x4 x5 x6) @ iand (Lsyl anll anl)
				@ Lmpd (Lsyl anlr anl) @ Lmpd (Lsyl anrr anl) @ sylc yq_pack_states anr (Lsyl anrl anl)))
		(theorem F pub rbe_quiet ((P L B M class) (v m h u a d c e w i k f j o p b set))
			#"(yq_at P L B M v m h ∧ related (ym_step P L m) v u) ∧ (v = ym_state a d c e w i k ∧ u = ym_state f j o p w i b) → yq_at P L B M u m h"
			'(!! opsUse q (La1i ym_pair_set) @ Lmpd (iand (iand anr anr) (La1i reaches_refl)) (Lsyl rbe_advance anl)))
		(theorem F pub rbe_quietSafe ((P M class) (l t r v m h u a d c e w i k f j o p b set) (hm #"is_set M"))
			#"ym_wf P (adjoin_class empty_class (pair t r)) M ∧ yb_layout P l ∧ ¬ ym_ub P (adjoin_class empty_class (pair t r)) M → (yq_at P l r M v m h ∧ related (ym_step P l m) v u) ∧ (v = ym_state a d c e w i k ∧ u = ym_state f j o p w i b) → ¬ ym_wrong u"
			'(syl5 rbe_quiet (rbe_notWrong hm)))
	))
