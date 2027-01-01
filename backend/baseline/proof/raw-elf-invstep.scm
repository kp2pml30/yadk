(define-library (backend baseline proof raw-elf-invstep)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-cutinv) F) backend/baseline/proof/raw-elf-cutinv:)
		(prefix (only (backend amd64-baseline proof old) F) backend/amd64-baseline/proof/old:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-invstep"))
		(import-unit F backend/baseline/proof/raw-elf-cutinv:F)
		(import-unit F backend/amd64-baseline/proof/old:F)

		(theorem F rbe_atHist ((W L class) (s m h r set))
			#"h = r → (yq_at W L mz empty_class s m h ↔ yq_at W L mz empty_class s m r)"
			'(!! exeqd k @ !! exeqd x @ !! exeqd y @ aneq2d @ aneq1d @ Lsyl Teqeq2 (Lsyl pair_eq2 pair_eq2)))
		(theorem F rbe_reachedHist ((W L class) (h r set))
			#"h = r → (rbe_Reached W L h ↔ rbe_Reached W L r)" '(!! exeqd s @ !! exeqd m rbe_atHist))
		(theorem F rbe_endedHist ((W L class) (h r set))
			#"h = r → (rbe_Ended W L h ↔ rbe_Ended W L r)"
			'(!! exeqd s @ !! exeqd m @ !! exeqd g @ !! exeqd d @ !! exeqd c @ !! exeqd e @ !! exeqd t @ !! exeqd n @ aneq1d rbe_atHist))
		(theorem F rbe_cutHist ((W E L Ls Z class) (a h r set))
			#"h = r → (a ∈ rbe_Cut W E L Ls Z h ↔ a ∈ rbe_Cut W E L Ls Z r)"
			(let* ((update '(oreqd (aneq2d Teqeq2) (aneq2d (Lsyl Teqeq2 xEq2))))
					(body `(oreqd (aneq2d rbe_endedHist) (aneq2d (!! aleqd e @ !! aleqd c @ imeq2d @ !! aleqd x @ imeq1d ,update)))))
				`(bitrd (La1i (!! rbe_cutIs p e c)) (bitrd ,body (bicomd (La1i (!! rbe_cutIs p e c)))))))
		(theorem F pub rbe_moveInv ((W E L Ls Z class) (a h b r set))
			#"(b = a ∧ r = h) ∧ rbe_Inv W E L Ls Z a h → rbe_Inv W E L Ls Z b r"
			'(iand (mpbird (Lsyl rbe_reachedHist anlr) anrl)
				(!! abl_sureVia c (mpbird (Lsyl ahhSureC (Lsyl (bi1i mSetEq) anll)) anrr)
					(Lsyl abl_sureNow (Lsyl (bi1i set_mem) (mpbird (Lsyl rbe_cutHist anllr) (Lsyl (bi2i set_mem) anr)))))))

		(theorem F rbe_cutSafe ((W E L Ls Z class) (a h set))
			#"a ∈ rbe_Cut W E L Ls Z h → ¬ run_ub (elf_regStep (x_len E)) a"
			(proof
				(c #"a ∈ rbe_Cut W E L Ls Z h ↔ (a = mz ∧ rbe_Ended W L h) ∨ ((∃ p pr a p ∈ elf_regStep (x_len E)) ∧ ∀ x ∀ y (pr a (pr x y) ∈ elf_regStep (x_len E) → rbe_Outcome W E L Ls Z h x y))" (!! rbe_cutIs p x y))
				(u #"run_ub (elf_regStep (x_len E)) a → ¬ a = mz ∧ ¬ ∃ p pr a p ∈ elf_regStep (x_len E)" Lid)
				(by taut c u)))
		(theorem F pub rbe_invSafe ((W E L Ls Z class) (a h set))
			#"rbe_Inv W E L Ls Z a h → ¬ run_ub (elf_regStep (x_len E)) a"
			'(Lsyl (eor (Lsyl rbe_cutSafe (bi2i set_mem)) abl_liveOk) (Lsyl ahhNow anr)))
		(theorem F rbe_cutOutcome ((W E L Ls Z class) (a h e c set))
			#"a ∈ rbe_Cut W E L Ls Z h ∧ pr a (pr e c) ∈ elf_regStep (x_len E) → rbe_Outcome W E L Ls Z h e c"
			(proof
				(b #"a ∈ rbe_Cut W E L Ls Z h ↔ (a = mz ∧ rbe_Ended W L h) ∨ ((∃ p pr a p ∈ elf_regStep (x_len E)) ∧ ∀ x ∀ y (pr a (pr x y) ∈ elf_regStep (x_len E) → rbe_Outcome W E L Ls Z h x y))" (!! rbe_cutIs p x y))
				(n #"pr a (pr e c) ∈ elf_regStep (x_len E) → ¬ a = mz" (abl_state (xSetP xSetS xSetS)))
				(i #"a ∈ rbe_Cut W E L Ls Z h ∧ pr a (pr e c) ∈ elf_regStep (x_len E) → ∀ x ∀ y (pr a (pr x y) ∈ elf_regStep (x_len E) → rbe_Outcome W E L Ls Z h x y)" (by taut b n))
				(o #"a ∈ rbe_Cut W E L Ls Z h ∧ pr a (pr e c) ∈ elf_regStep (x_len E) → pr a (pr e c) ∈ elf_regStep (x_len E) → rbe_Outcome W E L Ls Z h e c" (by inst i e c))
				(Lmpd anr o)))
		(theorem F rbe_pending ((W E L Ls Z class) (a h e c r set))
			#"(rbe_Inv W E L Ls Z a h ∧ ¬ a ∈ rbe_Cut W E L Ls Z h) ∧ (pr a (pr e c) ∈ elf_regStep (x_len E) ∧ rbe_Update h e r) → rbe_Inv W E L Ls Z c r"
			(proof
				(u #"rbe_Update h e r → (e = mz ∧ r = h) ∨ (¬ e = mz ∧ r = pr e h)" Lid)
				(q #"e = mz ∧ rbe_Update h e r → r = h" (by taut u))
				(n #"(rbe_Inv W E L Ls Z a h ∧ ¬ a ∈ rbe_Cut W E L Ls Z h) ∧ (pr a (pr e c) ∈ elf_regStep (x_len E) ∧ rbe_Update h e r) → e = mz ∧ abp_simSure (elf_regStep (x_len E)) (rbe_Cut W E L Ls Z h) c" (Lsyl abl_sureNext (iand (iand anllr (mpbid (noteqd (La1i set_mem)) anlr)) anrl)))
				(Lsyl rbe_moveInv (iand (iand (La1i mEqId) (Lsyl q (iand (anld n) anrr))) (iand an3l (anrd n))))))
		(theorem F pub rbe_invStep ((W E L Ls Z class) (a h e c r set))
			#"(rbe_Closed W E L Ls Z ∧ rbe_Inv W E L Ls Z a h) ∧ (pr a (pr e c) ∈ elf_regStep (x_len E) ∧ rbe_Update h e r) → rbe_Inv W E L Ls Z c r"
			(proof
				(i #"(rbe_Closed W E L Ls Z ∧ a ∈ rbe_Cut W E L Ls Z h) ∧ (pr a (pr e c) ∈ elf_regStep (x_len E) ∧ rbe_Update h e r) → rbe_Inv W E L Ls Z c r" (Lsyl rbe_viaReady (iand anll (Lsyl rbe_outcomeAt (iand (Lsyl rbe_cutOutcome (iand anlr anrl)) anrr)))))
				(o #"(rbe_Inv W E L Ls Z a h ∧ ¬ a ∈ rbe_Cut W E L Ls Z h) ∧ (pr a (pr e c) ∈ elf_regStep (x_len E) ∧ rbe_Update h e r) → rbe_Inv W E L Ls Z c r" rbe_pending)
				(by taut i o)))
	))
