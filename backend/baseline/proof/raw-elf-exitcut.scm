(define-library (backend baseline proof raw-elf-exitcut)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) num)
		(prefix (only (backend baseline proof raw-elf-exitoutcome) F) backend/baseline/proof/raw-elf-exitoutcome:)
		(prefix (only (backend baseline proof raw-elf-actual) F) backend/baseline/proof/raw-elf-actual:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-exitcut"))
		(import-unit F backend/baseline/proof/raw-elf-exitoutcome:F)
		(import-unit F backend/baseline/proof/raw-elf-actual:F)

		(theorem F pub rbe_exitCut ((G wff) (W E L Ls Z X class) (s g d c t n k m h w p q K set) (bound o set)
				(hs #"G → rbe_Raw W L s g d c t n k m h ∧ (k = linux_amd64_exit (natv X) ∧ yb_at g (natv X) (yb_bv u40) w)")
				(hm #"G → pr (elf_state p q K) (pr (linux_amd64_exitEvent w) mz) ∈ elf_regStep (x_len E) ∧ ∀ o (pr (elf_state p q K) o ∈ elf_regStep (x_len E) → o = pr (linux_amd64_exitEvent w) mz)"))
			#"G → elf_state p q K ∈ rbe_Cut W E L Ls Z h"
			`(!! rbe_uniqueCut o f b (xSetP xSetS (xSetP xSetS xSetS)) (xSetP ,(num 60) xSetS) ym_no_set hm
				(Lsyl rbe_exitOutcome (iand (anwl hs) anr))))
	))
