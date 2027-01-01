(define-library (backend baseline proof raw-elf-landing)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-update) F) backend/baseline/proof/raw-elf-update:)
		(prefix (only (backend baseline proof raw-elf-exithistory) F) backend/baseline/proof/raw-elf-exithistory:)
		(prefix (only (backend amd64-baseline proof goes) F) backend/amd64-baseline/proof/goes:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-landing"))
		(import-unit F backend/baseline/proof/raw-elf-update:F)
		(import-unit F backend/baseline/proof/raw-elf-exithistory:F)
		(import-unit F backend/amd64-baseline/proof/goes:F)

		(theorem F pub rbe_landReady ((W E L Ls Z class) (a h set))
			#"a ∈ rbe_Ready W E L Ls Z h → rbe_Reached W L h ∧ abp_simSure (elf_regStep (x_len E)) (rbe_Ready W E L Ls Z h) a"
			'(iand rbe_readyReached (Lsyl abl_sureNow (bi1i set_mem))))
		(theorem F pub rbe_landLive ((W E L Ls Z class) (s g d c t n k m h S D I a R K set))
			#"rbe_Raw W L s g d c t n k m h ∧ rbe_Head W E L Ls Z k S D I g m a R K → rbe_Reached W L h ∧ abp_simSure (elf_regStep (x_len E)) (rbe_Ready W E L Ls Z h) a"
			'(Lsyl rbe_landReady (Lsyl rbe_liveReady rbe_Join)))
		(theorem F pub rbe_landGo ((W E L Ls Z class) (s g d c t n k m h S D I p R K set))
			#"(rbe_Raw W L s g d c t n k m h ∧ rbe_Code W E L Ls Z k S D I) ∧ ((p = x_addr I ∧ abl_set (x_len E) E Ls sx_Nil K) ∧ (abl_now (x_len E) E Ls (sx_arg1 S) g m R K ∧ abl_widths D g)) → abl_go (x_len E) (rbe_Ready W E L Ls Z h) p R K"
			(let ((pc '(mEqTrd anr (Lsyl xEq1 (Lsyl anll anlr))))
					(now '(Lsyl anl (anrd anlr))) (widths '(Lsyl anr (anrd anlr))) (frame '(Lsyl anlr anlr)))
				`(!! ialda a @ anrd @ Lsyl rbe_landLive (iand an3l (rbe_headI ,pc anllr ,widths ,now ,frame)))))
		(theorem F pub rbe_landExit ((W E L Ls Z V B class) (s g d c t n k m h u r a set))
			#"(a = mz ∧ rbe_Raw W L s g d c t n k m h) ∧ (u = ym_state g d c mz (bytes_cat t n (ym_emit h V B c)) (pAdd n u2) mz ∧ yq_at W L mz empty_class u m r) → rbe_Reached W L r ∧ abp_simSure (elf_regStep (x_len E)) (rbe_Ready W E L Ls Z r) a"
			(proof
				(eq #"(e = mz ∧ w = bytes_cat t n (ym_emit h V B c)) ∧ j = pAdd n u2 → (u = ym_state g d c e w j mz ↔ u = ym_state g d c mz (bytes_cat t n (ym_emit h V B c)) (pAdd n u2) mz)" (by congr))
				(log #"rbe_Raw W L s g d c t n k m h → seq_of (bytes_cat t n (ym_emit h V B c)) (pAdd n u2) seq_univ" (rbe_exitLog (ym_two_seq ym_pair_set ym_pair_set)))
				(!! opsUse e (La1i ym_no_set) @ !! opsUse w (Lsyl (!! seq_materialize w) (anwl (Lsyl log anlr)))
					@ !! opsUse j (Lsyl (!! eximi j anr) (Lsyl seq_nat (anwll (Lsyl log anlr))))
					@ Lsyl rbe_landReady @ Lsyl rbe_endedReady @ iand (anw3l anll)
					(Lsyl rbe_endedI (iand (anw3l anrr) (mpbird (Lsyl eq (iand (iand anllr anlr) anr)) (anw3l anrl)))))))
	))
