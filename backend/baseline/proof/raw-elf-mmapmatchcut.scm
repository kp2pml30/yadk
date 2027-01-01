(define-library (backend baseline proof raw-elf-mmapmatchcut)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) up at)
		(prefix (only (backend baseline proof raw-elf-mmapoutcome) F) backend/baseline/proof/raw-elf-mmapoutcome:)
		(prefix (only (backend baseline proof raw-elf-actual) F) backend/baseline/proof/raw-elf-actual:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-mmapmatchcut"))
		(import-unit F backend/baseline/proof/raw-elf-mmapoutcome:F)
		(import-unit F backend/baseline/proof/raw-elf-actual:F)

		(theorem F pub rbe_mmapCut ((G wff) (W E L Ls Z P D X Y J class)
				(s g d c e t n i0 m h j H x a k i pc R K set) (bound o l c2 s2 k2 m2 r u set)
				(hs #"G → rbe_Raw W L s g d c t n i0 m h ∧ e = mz")
				(ht #"G → xSet P ∧ xSet D")
				(hc #"G → rbe_ioCut W L (x_len E) E Ls Z H P X J R K g D i pc j")
				(ha #"G → rbe_mmapArgs g X Y x a k")
				(hm #"G → (∃ o pr (elf_state pc R K) o ∈ elf_regStep (x_len E)) ∧ ∀ o (pr (elf_state pc R K) o ∈ elf_regStep (x_len E) → ∃ l ∃ c2 (o = pr l c2 ∧ ∃ s2 ∃ k2 ∃ m2 (abl_back (x_len E) E pc R K c2 s2 k2 m2 ∧ (l = mz ∧ ∃ r (r = x_reg s2 x_rax ∧ (linux_amd64_mmapRel m k r m2 ∧ ∃ u (related (ym_step W L m) s u ∧ rbe_mmapEffect g d c e t n x j a k r m m2 u)))))))"))
			#"G → elf_state pc R K ∈ rbe_Cut W E L Ls Z h"
			(let* ((base (up 5)) (back (at 5 1)) (silent (at 5 2)) (rel `(iand ,(at 5 3) anlr)))
				`(!! rbe_matchCut o l c2 (xSetP xSetS (xSetP xSetS xSetS)) hm
					@ imp @ !! opsElim s2 @ !! opsElim k2 @ !! opsElim m2 @ impd @ exp @ impd @ exp
					@ !! opsElim r @ impd @ exp @ impd @ exp @ !! opsElim u @ exp
					@ rbe_mmapOutcome (Lsyl hs ,base) (Lsyl ht ,base) (Lsyl hc ,base) (Lsyl ha ,base) ,back ,silent ,rel anr)))
	))
