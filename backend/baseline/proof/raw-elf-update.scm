(define-library (backend baseline proof raw-elf-update)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-cutinv) F) backend/baseline/proof/raw-elf-cutinv:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-update"))
		(import-unit F backend/baseline/proof/raw-elf-cutinv:F)

		(theorem F pub rbe_updateUnique ((h e r z set)) #"rbe_Update h e r ∧ rbe_Update h e z → r = z"
			(proof
				(s #"r = h → z = h → r = z" Teqtr4)
				(t #"r = pr e h → z = pr e h → r = z" Teqtr4)
				(by taut s t (rbe_Update h e r) (rbe_Update h e z))))
		(theorem F rbe_updateHist ((W E L Ls Z class) (r z c set))
			#"r = z → (rbe_Reached W L r ∧ abp_simSure (elf_regStep (x_len E)) (rbe_Ready W E L Ls Z r) c ↔ rbe_Reached W L z ∧ abp_simSure (elf_regStep (x_len E)) (rbe_Ready W E L Ls Z z) c)"
			(proof (by subst)))
		(theorem F pub rbe_outcomeI ((W E L Ls Z class) (h e c r set))
			#"rbe_Update h e r ∧ (rbe_Reached W L r ∧ abp_simSure (elf_regStep (x_len E)) (rbe_Ready W E L Ls Z r) c) → rbe_Outcome W E L Ls Z h e c"
			'(!! ialda z @ mpbid (Lsyl rbe_updateHist (Lsyl rbe_updateUnique (iand anll anr))) anlr))
		(theorem F pub rbe_silentOutcome ((W E L Ls Z class) (h e c set))
			#"e = mz ∧ (rbe_Reached W L h ∧ abp_simSure (elf_regStep (x_len E)) (rbe_Ready W E L Ls Z h) c) → rbe_Outcome W E L Ls Z h e c"
			'(Lsyl rbe_outcomeI (iand (orld (iand anl (La1i mEqId))) anr)))
		(theorem F pub rbe_eventOutcome ((W E L Ls Z class) (h e c r set))
			#"(¬ e = mz ∧ r = pr e h) ∧ (rbe_Reached W L r ∧ abp_simSure (elf_regStep (x_len E)) (rbe_Ready W E L Ls Z r) c) → rbe_Outcome W E L Ls Z h e c"
			'(Lsyl rbe_outcomeI (iand (orrd anl) anr)))
		(theorem F pub rbe_moveOutcome ((W E L Ls Z class) (h e c f b set))
			#"(e = f ∧ c = b) ∧ rbe_Outcome W E L Ls Z h f b → rbe_Outcome W E L Ls Z h e c"
			(proof
				(eq #"e = f ∧ c = b → (rbe_Outcome W E L Ls Z h e c ↔ rbe_Outcome W E L Ls Z h f b)" (by subst))
				(mpbird (Lsyl eq anl) anr)))
	))
