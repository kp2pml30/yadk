(define-library (backend baseline proof raw-elf-readlistcut)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) up at)
		(prefix (only (backend baseline proof raw-elf-readlistoutcome) F) backend/baseline/proof/raw-elf-readlistoutcome:)
		(prefix (only (backend baseline proof raw-elf-actual) F) backend/baseline/proof/raw-elf-actual:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-readlistcut"))
		(import-unit F backend/baseline/proof/raw-elf-readlistoutcome:F)
		(import-unit F backend/baseline/proof/raw-elf-actual:F)

		(define (cut outcome)
			(let* ((base (up 4)) (back (at 4 1)) (rel `(iand ,(at 4 2) anlr)))
				`(!! rbe_matchCut o l c2 (xSetP xSetS (xSetP xSetS xSetS)) hm
					@ imp @ !! opsElim s2 @ !! opsElim k2 @ !! opsElim m2 @ impd @ exp
					@ !! opsElim r @ impd @ exp @ impd @ exp
					@ !! opsElim z @ !! opsElim z1 @ !! opsElim h1 @ !! opsElim w @ !! opsElim u @ exp
					@ ,outcome (Lsyl hs ,base) (Lsyl ht ,base) (Lsyl hc ,base) (Lsyl ha ,base) ,back ,rel anr)))
		(theorem F pub rbe_readCut ((G wff) (W E L Ls Z P D X Y A B J class)
				(s g d c e t n i0 m h j H x f a b v p k q i pc R K set) (bound o l c2 s2 k2 m2 r z z1 h1 w u set)
				(hs #"G → rbe_Raw W L s g d c t n i0 m h ∧ e = mz")
				(ht #"G → xSet P ∧ xSet D")
				(hc #"G → rbe_ioCut W L (x_len E) E Ls Z H P X J R K g D i pc j")
				(ha #"G → rbe_ioArgs m g d X Y A B x f a b v p k q")
				(hm #"G → (∃ o pr (elf_state pc R K) o ∈ elf_regStep (x_len E)) ∧ ∀ o (pr (elf_state pc R K) o ∈ elf_regStep (x_len E) → ∃ l ∃ c2 (o = pr l c2 ∧ ∃ s2 ∃ k2 ∃ m2 (abl_back (x_len E) E pc R K c2 s2 k2 m2 ∧ ∃ r (r = x_reg s2 x_rax ∧ (linux_amd64_readRel m v p k r m2 l ∧ ∃ z ∃ z1 ∃ h1 ∃ w ∃ u (related (ym_step W L m) s u ∧ rbe_readEffect g d c e t n x j f v p k q h r l m m2 z z1 h1 w u))))))"))
			#"G → elf_state pc R K ∈ rbe_Cut W E L Ls Z h"
			(cut 'rbe_readOutcome))
		(theorem F pub rbe_listCut ((G wff) (W E L Ls Z P D X Y A B J class)
				(s g d c e t n i0 m h j H x f a b v p k q i pc R K set) (bound o l c2 s2 k2 m2 r z z1 h1 w u set)
				(hs #"G → rbe_Raw W L s g d c t n i0 m h ∧ e = mz")
				(ht #"G → xSet P ∧ xSet D")
				(hc #"G → rbe_ioCut W L (x_len E) E Ls Z H P X J R K g D i pc j")
				(ha #"G → rbe_ioArgs m g d X Y A B x f a b v p k q")
				(hm #"G → (∃ o pr (elf_state pc R K) o ∈ elf_regStep (x_len E)) ∧ ∀ o (pr (elf_state pc R K) o ∈ elf_regStep (x_len E) → ∃ l ∃ c2 (o = pr l c2 ∧ ∃ s2 ∃ k2 ∃ m2 (abl_back (x_len E) E pc R K c2 s2 k2 m2 ∧ ∃ r (r = x_reg s2 x_rax ∧ (linux_amd64_listRel m v p k r m2 l ∧ ∃ z ∃ z1 ∃ h1 ∃ w ∃ u (related (ym_step W L m) s u ∧ rbe_listEffect g d c e t n x j f v p k q h r l m m2 z z1 h1 w u))))))"))
			#"G → elf_state pc R K ∈ rbe_Cut W E L Ls Z h"
			(cut 'rbe_listOutcome))
	))
