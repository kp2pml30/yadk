(define-library (backend baseline proof raw-elf-support)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-selected) F) backend/baseline/proof/raw-elf-selected:)
		(prefix (only (backend baseline proof raw-elf-refinement) F) backend/baseline/proof/raw-elf-refinement:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-support"))
		(import-unit F backend/baseline/proof/raw-elf-selected:F)
		(import-unit F backend/baseline/proof/raw-elf-refinement:F)

		(theorem F pub rbe_induct ((W E L Ls Z X class) (bound r s g d c t n k m h S D I a R K set)
				(step #"(r ⊆ rbe_Good W E L Ls Z ∧ (rbe_head E S D I ∧ rbe_cases W E L Ls Z r k S D I)) ∧ (rbe_Basis W E L Ls Z ∧ rbe_Live W E L Ls Z s g d c t n k m h S D I a R K) → abp_simSure (elf_regStep (x_len E)) (rbe_Cut W E L Ls Z h) a"))
			#"sx_ind (rbe_Rules W E L Ls Z) X → X ∈ rbe_Good W E L Ls Z"
			'(!! sx_indInd2 r y z (!! rbe_selected r y z s g d c t n k m h S D I a R K step)))
		(define root '(s0 g0 d0 c0 t0 n0 k0 m0 h0 S0 D0 I0 a0 R0 K0))
		(theorem F rbe_root ((W E L Ls Z class) (bound r s g d c t n k m h S D I a R K s0 g0 d0 c0 t0 n0 k0 m0 h0 S0 D0 I0 a0 R0 K0 set)
				(step #"(r ⊆ rbe_Good W E L Ls Z ∧ (rbe_head E S D I ∧ rbe_cases W E L Ls Z r k S D I)) ∧ (rbe_Basis W E L Ls Z ∧ rbe_Live W E L Ls Z s g d c t n k m h S D I a R K) → abp_simSure (elf_regStep (x_len E)) (rbe_Cut W E L Ls Z h) a"))
			#"rbe_Basis W E L Ls Z ∧ rbe_Live W E L Ls Z s0 g0 d0 c0 t0 n0 k0 m0 h0 S0 D0 I0 a0 R0 K0 → abp_simSure (elf_regStep (x_len E)) (rbe_Cut W E L Ls Z h0) a0"
			`(sylc (!! rbe_goodAt ,@root) (Lsyl (!! rbe_induct r s g d c t n k m h S D I a R K step)
				(anld (Lsyl rbe_headCode (Lsyl rbe_liveHead anr)))) Lid))
		(theorem F pub rbe_support ((W E set) (bound l ls Z r s g d c t n k m h S D I a R K set)
				(step #"(r ⊆ rbe_Good W E l ls Z ∧ (rbe_head E S D I ∧ rbe_cases W E l ls Z r k S D I)) ∧ (rbe_Basis W E l ls Z ∧ rbe_Live W E l ls Z s g d c t n k m h S D I a R K) → abp_simSure (elf_regStep (x_len E)) (rbe_Cut W E l ls Z h) a"))
			#"ym_wf W (adjoin_class empty_class (pair u1 mz)) empty_class ∧ ¬ ym_ub W (adjoin_class empty_class (pair u1 mz)) empty_class ∧ rawFile W E → refines (elf_regTraces E) (ym_traces W (adjoin_class empty_class (pair u1 mz)) empty_class)"
			`(!! rbe_refinement l ls Z ,@root (!! rbe_root r s g d c t n k m h S D I a R K ,@root step)))
	))
