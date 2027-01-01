(define-library (backend baseline proof raw-elf-traces)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-run) F) backend/baseline/proof/raw-elf-run:)
		(prefix (only (backend baseline proof raw-elf-converse) F) backend/baseline/proof/raw-elf-converse:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-traces"))
		(import-unit F backend/baseline/proof/raw-elf-run:F)
		(import-unit F backend/baseline/proof/raw-elf-converse:F)

		(theorem F pub rbe_emptyTrace ((E class) (bound v set))
			#"(∃ v v ∈ elf_start E) → mz ∈ elf_regTraces E"
			'(!! eex v @ Lsyl (bi2i (!! df_clel x)) @ !! xPut x ym_no_set
				@ iand anr (Lsyl xTrace0 (iand (Lsyl (bi1i set_mem) anl) anr))))
		(theorem F rbe_traceInv ((W E L Ls Z class) (z s set) (bound a set))
			#"(∀ a (a ∈ elf_start E → rbe_Inv W E L Ls Z a z)) ∧ s ∈_class elf_start E → rbe_Inv W E L Ls Z s z"
			(proof
				(i #"(∀ a (a ∈ elf_start E → rbe_Inv W E L Ls Z a z)) ∧ s ∈_class elf_start E → ∀ a (a ∈ elf_start E → rbe_Inv W E L Ls Z a z)" anl)
				(b #"(∀ a (a ∈ elf_start E → rbe_Inv W E L Ls Z a z)) ∧ s ∈_class elf_start E → s ∈ elf_start E → rbe_Inv W E L Ls Z s z" (by inst i s))
				(Lmpd (Lsyl (bi2i set_mem) anr) b)))
		(theorem F pub rbe_traceReached ((W E L Ls Z class) (z h set) (bound a set))
			#"(rbe_Closed W E L Ls Z ∧ (z = mz ∧ ∀ a (a ∈ elf_start E → rbe_Inv W E L Ls Z a z))) ∧ h ∈_class elf_regTraces E → rbe_Reached W L h"
			'(sylc (!! opsElim s @ !! opsElim t @ !! opsElim x @ !! opsElim y @ !! opsElim n @ exp
					@ Lsyl rbe_runHistory (iand (iand anll (iand (anld anlr) (Lsyl (!! rbe_traceInv a) (iand (anrd anlr) (anld anrl))))) (iand (anrd anrl) anrr)))
				anl (Lsyl (bi1i (!! xTracesAt s t x y n)) anr)))
		(theorem F pub rbe_inclusion ((W E Ls Z class) (l z set) (bound a h set))
			#"(ym_wf W (adjoin_class empty_class (pair u1 mz)) empty_class ∧ yb_layout W l ∧ ¬ ym_ub W (adjoin_class empty_class (pair u1 mz)) empty_class) ∧ (rbe_Closed W E l Ls Z ∧ (z = mz ∧ ∀ a (a ∈ elf_start E → rbe_Inv W E l Ls Z a z))) → ∀ h (h ∈_class elf_regTraces E → h ∈_class ym_traces W (adjoin_class empty_class (pair u1 mz)) empty_class)"
			'(!! iald h @ exp @ Lsyl (bi1i set_mem) @ Lsyl rbe_reachedTrace (iand anll (Lsyl (!! rbe_traceReached a) (iand anlr anr)))))
	))
