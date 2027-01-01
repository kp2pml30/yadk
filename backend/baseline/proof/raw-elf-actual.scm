(define-library (backend baseline proof raw-elf-actual)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-landing) F) backend/baseline/proof/raw-elf-landing:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-actual"))
		(import-unit F backend/baseline/proof/raw-elf-landing:F)

		(theorem F pub rbe_actualCut ((G wff) (W E L Ls Z A class) (h set) (bound o e c set)
				(ha #"xSet A") (hp #"G → ∃ o pr A o ∈ elf_regStep (x_len E)")
				(ho #"G ∧ pr A (pr e c) ∈ elf_regStep (x_len E) → rbe_Outcome W E L Ls Z h e c"))
			#"G → A ∈ rbe_Cut W E L Ls Z h"
			'(!! opsUse a (La1i ha) @ sylc xElL anr @ !! rbe_cutI o e c
				(Lmpd (anwl hp) (!! eximd o (Lsyl xElL (Lsyl xEq1 (opsSym anr)))))
				(Lsyl ho (iand anll (sylc xElL (Lsyl xEq1 anlr) anr)))))

		(theorem F pub rbe_matchCut ((G wff) (W E L Ls Z A class) (h set) (bound o f b set) (P (wff f b))
				(ha #"xSet A")
				(hm #"G → (∃ o pr A o ∈ elf_regStep (x_len E)) ∧ ∀ o (pr A o ∈ elf_regStep (x_len E) → ∃ f ∃ b (o = pr f b ∧ P))")
				(ho #"G ∧ P → rbe_Outcome W E L Ls Z h f b"))
			#"G → A ∈ rbe_Cut W E L Ls Z h"
			(let* ((step '(sylc xElL (Lsyl xEq2 (opsSym anr)) anlr))
					(match `(Lmpd ,step (Lsyl (!! eal o) (anwll (anrd hm)))))
					(pair '(xInjD xSetS xSetS xSetS xSetS (mEqTrd (opsSym anlr) anrl))))
				`(!! rbe_actualCut o e c ha (anld hm) @ !! opsUse o (La1i (xSetP xSetS xSetS)) @ Lmpd ,match
					(!! opsElim f @ !! opsElim b @ exp @ Lsyl rbe_moveOutcome (iand ,pair (Lsyl ho (iand an3l anrr)))))))

		(theorem F pub rbe_uniqueCut ((G wff) (W E L Ls Z A F B class) (h set) (bound o f b set)
				(ha #"xSet A") (hf #"xSet F") (hb #"xSet B")
				(hm #"G → pr A (pr F B) ∈ elf_regStep (x_len E) ∧ ∀ o (pr A o ∈ elf_regStep (x_len E) → o = pr F B)")
				(ho #"G ∧ (f = F ∧ b = B) → rbe_Outcome W E L Ls Z h f b"))
			#"G → A ∈ rbe_Cut W E L Ls Z h"
			(let ((has '(!! xPut o (xSetP hf hb) (sylc xElL (Lsyl xEq2 (opsSym anr)) (anwl (anld hm)))))
					(only '(Lmpd anr (anwl (Lsyl (!! eal o) (anrd hm))))))
				`(!! rbe_matchCut o f b ha (iand ,has @ !! ialda o @ !! xPut f hf @ !! xPut b hb
					@ iand (sylc Teqtr4 (anwll ,only) (sylc xPairEq anlr anr)) (iand anlr anr)) ho)))
	))
