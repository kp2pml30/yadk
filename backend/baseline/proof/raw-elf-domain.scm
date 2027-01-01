(define-library (backend baseline proof raw-elf-domain)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-maps) F) backend/baseline/proof/raw-elf-maps:)
		(prefix (only (backend baseline proof raw-elf-realize) F) backend/baseline/proof/raw-elf-realize:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-domain"))
		(import-unit F backend/baseline/proof/raw-elf-maps:F)
		(import-unit F backend/baseline/proof/raw-elf-realize:F)

		(theorem F rbe_everMaps ((G class) (i set) (bound x set))
			#"i ∈ ym_domain (ym_ever G empty_class) → ∃ x ym_maps G i x"
			(proof
				(d #"i ∈ ym_domain (ym_ever G empty_class) → ∃ v bytes_at (ym_ever G empty_class) i v" (Lsyl (!! yq_defined_some v) (bi1i yq_domain_at)))
				(a #"bytes_at (ym_ever G empty_class) i v → pair i v ∈ ym_ever G empty_class" (bi1i xEdge))
				(m #"pair i v ∈ ym_ever G empty_class ↔ pair i v ∈ empty_class ∨ (v = mz ∧ ¬ value_defined empty_class i ∧ ∃ x ym_maps G i x)" (!! ym_ever_at x))
				(e #"¬ pair i v ∈ empty_class" not_in_empty)
				(p #"bytes_at (ym_ever G empty_class) i v → ∃ x ym_maps G i x" (by taut a m e))
				(Lsyl (!! eex v p) d)))
		(theorem F rbe_baseDomain ((G D C W N M class) (t set))
			#"yg_base G t empty_class W N ∧ (ym_deps_ok D C W N ∧ rbe_Past W M) → ym_domain (ym_ever G empty_class) ⊆ ym_domain M"
			'(!! iald i @ syl5 (!! rbe_everMaps x) @ !! opsElim x rbe_baseMaps))
		(theorem F pub rbe_realizeDomain ((P class) (l t b s m h a d c e w n k set) (bound g f set))
			#"ym_wf P (adjoin_class empty_class (pair t b)) empty_class ∧ yb_layout P l ∧ ¬ ym_ub P (adjoin_class empty_class (pair t b)) empty_class → (yq_at P l b empty_class s m h ∧ s = ym_state a d c e w n k) ∧ rbe_Past w m → ∃ g ∃ f ((ym_runs P l (adjoin_class empty_class (pair t b)) empty_class g ∧ ym_thread_at P l (ym_ever g empty_class) g t b s ∧ ym_fits g t w n f) ∧ ym_domain (ym_ever g empty_class) ⊆ ym_domain m)"
			(let* ((inv '(sylc (rbe_endpointInv empty_is_set) anl (Lsyl anll anr)))
					(deps `(sylc ym_inv_at ,inv (Lsyl anlr anr)))
					(graph '(sylc (!! rbe_realizeBase g f empty_is_set) (Lsyl yc_safe_of anl) anrl)))
				`(exp @ Lmpd ,graph @ !! eximd g @ !! eximd f @ exp @ iand anrr
					@ Lsyl rbe_baseDomain (iand anrl (anwl (iand ,deps anrr))))))
	))
