(define-library (backend baseline proof raw-elf-writecut)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) up at)
		(prefix (only (backend baseline proof raw-elf-writeoutcome) F) backend/baseline/proof/raw-elf-writeoutcome:)
		(prefix (only (backend baseline proof raw-elf-actual) F) backend/baseline/proof/raw-elf-actual:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-writecut"))
		(import-unit F backend/baseline/proof/raw-elf-writeoutcome:F)
		(import-unit F backend/baseline/proof/raw-elf-actual:F)

		(theorem F pub rbe_writeCut ((G wff) (W E L Ls Z P D X Y A B J class)
				(s g d c e t n i0 m h j H x f a b v p k q i pc R K set) (bound o l c2 s2 k2 r z h1 w u set)
				(hs #"G → rbe_Raw W L s g d c t n i0 m h ∧ e = mz")
				(ht #"G → xSet P ∧ xSet D")
				(hc #"G → rbe_ioCut W L (x_len E) E Ls Z H P X J R K g D i pc j")
				(ha #"G → rbe_ioArgs m g d X Y A B x f a b v p k q")
				(hm #"G → (∃ o pr (elf_state pc R K) o ∈ elf_regStep (x_len E)) ∧ ∀ o (pr (elf_state pc R K) o ∈ elf_regStep (x_len E) → ∃ l ∃ c2 (o = pr l c2 ∧ ∃ s2 ∃ k2 (abl_back (x_len E) E pc R K c2 s2 k2 m ∧ ∃ r (r = x_reg s2 x_rax ∧ (linux_amd64_writeRel m v p k r l ∧ ∃ z ∃ h1 ∃ w ∃ u (related (ym_step W L m) s u ∧ rbe_writeEffect g d c e t n x j f v p k q h r l m z h1 w u))))))"))
			#"G → elf_state pc R K ∈ rbe_Cut W E L Ls Z h"
			(let* ((base (up 4)) (back (at 4 1)) (rel `(iand ,(at 4 2) anlr)))
				`(!! rbe_matchCut o l c2 (xSetP xSetS (xSetP xSetS xSetS)) hm
					@ imp @ !! opsElim s2 @ !! opsElim k2 @ impd @ exp
					@ !! opsElim r @ impd @ exp @ impd @ exp
					@ !! opsElim z @ !! opsElim h1 @ !! opsElim w @ !! opsElim u @ exp
					@ rbe_writeOutcome (Lsyl hs ,base) (Lsyl ht ,base) (Lsyl hc ,base) (Lsyl ha ,base) ,back ,rel anr)))
	))
