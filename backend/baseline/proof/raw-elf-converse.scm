(define-library (backend baseline proof raw-elf-converse)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-ready) F) backend/baseline/proof/raw-elf-ready:)
		(prefix (only (model yair raw sequential) F) model/yair/raw/sequential:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-converse"))
		(import-unit F backend/baseline/proof/raw-elf-ready:F)
		(import-unit F model/yair/raw/sequential:F)

		(theorem F rbe_converseAt ((W class) (l h t b s m set))
			#"ym_wf W (adjoin_class empty_class (pair t b)) empty_class ∧ yb_layout W l ∧ ¬ ym_ub W (adjoin_class empty_class (pair t b)) empty_class → yq_at W l b empty_class s m h → h ∈ ym_traces W (adjoin_class empty_class (pair t b)) empty_class"
			(proof
				(c #"ym_wf W (adjoin_class empty_class (pair t b)) empty_class ∧ yb_layout W l → yq_at W l b empty_class s m h → h ∈ ym_traces W (adjoin_class empty_class (pair t b)) empty_class ∨ ym_ub W (adjoin_class empty_class (pair t b)) empty_class" (yq_converse empty_is_set))
				(by taut c)))
		(theorem F rbe_converseOne ((W class) (l h s m set))
			#"ym_wf W (adjoin_class empty_class (pair u1 mz)) empty_class ∧ yb_layout W l ∧ ¬ ym_ub W (adjoin_class empty_class (pair u1 mz)) empty_class → yq_at W l mz empty_class s m h → h ∈ ym_traces W (adjoin_class empty_class (pair u1 mz)) empty_class"
			(proof
				(safe #"t = u1 ∧ b = mz → ((ym_wf W (adjoin_class empty_class (pair t b)) empty_class ∧ yb_layout W l ∧ ¬ ym_ub W (adjoin_class empty_class (pair t b)) empty_class) ↔ (ym_wf W (adjoin_class empty_class (pair u1 mz)) empty_class ∧ yb_layout W l ∧ ¬ ym_ub W (adjoin_class empty_class (pair u1 mz)) empty_class))" (by congr))
				(at #"b = mz → (yq_at W l b empty_class s m h ↔ yq_at W l mz empty_class s m h)" (by congr))
				(tr #"t = u1 ∧ b = mz → (h ∈ ym_traces W (adjoin_class empty_class (pair t b)) empty_class ↔ h ∈ ym_traces W (adjoin_class empty_class (pair u1 mz)) empty_class)" (by congr))
				(exp @ !! opsUse t (La1i (xSetN tu1)) @ !! opsUse b (La1i ym_no_set)
					@ mpbid (Lsyl tr (iand anlr anr)) @ sylc rbe_converseAt
					(mpbird (Lsyl safe (iand anlr anr)) an3l) (mpbird (Lsyl at anr) anllr))))
		(theorem F pub rbe_reachedTrace ((W class) (l h set))
			#"(ym_wf W (adjoin_class empty_class (pair u1 mz)) empty_class ∧ yb_layout W l ∧ ¬ ym_ub W (adjoin_class empty_class (pair u1 mz)) empty_class) ∧ rbe_Reached W l h → h ∈ ym_traces W (adjoin_class empty_class (pair u1 mz)) empty_class"
			'(sylc (!! opsElim s (!! opsElim m rbe_converseOne)) anl (Lsyl (!! rbe_reachedAt s m) anr)))
	))
