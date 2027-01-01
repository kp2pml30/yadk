(define-library (backend baseline proof raw-elf-exitstep)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) up at snd pth)
		(prefix (only (backend baseline proof raw-elf-source) F) backend/baseline/proof/raw-elf-source:)
		(prefix (only (backend baseline proof raw-elf-exit) F) backend/baseline/proof/raw-elf-exit:)
		(prefix (only (backend baseline proof raw-elf-exitcut) F) backend/baseline/proof/raw-elf-exitcut:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-exitstep"))
		(import-unit F backend/baseline/proof/raw-elf-source:F)
		(import-unit F backend/baseline/proof/raw-elf-exit:F)
		(import-unit F backend/baseline/proof/raw-elf-exitcut:F)

		(def F local rbe_exitTransferAt ((E class) (p q K w set) (dummy o set)) wff
			#"pr (elf_state p q K) (pr (linux_amd64_exitEvent w) mz) ∈ elf_regStep (x_len E) ∧ ∀ o (pr (elf_state p q K) o ∈ elf_regStep (x_len E) → o = pr (linux_amd64_exitEvent w) mz)")
		(theorem F rbe_exitAt ((W E L Ls Z X class) (s g d c t n k m h w p q K set) (bound o set))
			#"(rbe_Raw W L s g d c t n k m h ∧ (k = linux_amd64_exit (natv X) ∧ yb_at g (natv X) (yb_bv u40) w)) ∧ rbe_exitTransferAt E p q K w → elf_state p q K ∈ rbe_Cut W E L Ls Z h"
			'(!! rbe_exitCut o anl anr))

		(theorem F pub rbe_stepExit ((W E set) (bound l ls Z r s g d c t n k m h S D I a R K set))
			#"(r ⊆ rbe_Good W E l ls Z ∧ (rbe_head E S D I ∧ rbe_exit E ls k S I)) ∧ (rbe_Basis W E l ls Z ∧ rbe_Live W E l ls Z s g d c t n k m h S D I a R K) → abp_simSure (elf_regStep (x_len E)) (rbe_Cut W E l ls Z h) a"
			(let* ((edge '(Lsyl (!! rbe_sourceEdge e u0) anr)) (live (snd 'anlr))
					(machine `(Lsyl rbe_sourceMachine (iand ,(pth 'anll 'anrl) ,live)))
					(now (pth machine 'anll 'anr)) (raw `(anld (Lsyl rbe_liveRaw ,live)))
					(arg `(iand ,(pth (at 7 1) 'anll) ,(pth (at 7 2) 'anll)))
					(cut `(Lsyl (!! rbe_exitAt o) (iand (iand (Lsyl ,raw ,(up 7)) ,arg) anr)))
					(go `(!! rbe_goExit x j w y a1 q i p o anrr ,(pth 'anll 'anrr)
						,(pth now 'anll) ,(snd machine) ,(pth now 'anr 'anlr) ,cut)))
				`(Lmpd ,edge @ !! opsElim e @ !! opsElim u0 @ exp @ Lsyl rbe_sourceSure (iand ,live ,go))))
	))
