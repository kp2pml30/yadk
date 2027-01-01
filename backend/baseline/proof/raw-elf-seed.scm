(define-library (backend baseline proof raw-elf-seed)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) fst snd)
		(prefix (only (backend baseline proof raw-elf-live) F) backend/baseline/proof/raw-elf-live:)
		(prefix (only (backend baseline proof raw-elf-nullary) F) backend/baseline/proof/raw-elf-nullary:)
		(prefix (only (backend amd64-baseline proof starts) F) backend/amd64-baseline/proof/starts:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-seed"))
		(import-unit F backend/baseline/proof/raw-elf-live:F)
		(import-unit F backend/baseline/proof/raw-elf-nullary:F)
		(import-unit F backend/amd64-baseline/proof/starts:F)

		(theorem F pub rbe_emptyPlaces ((Ls S D G R K class))
			#"S = bl_enter sx_Nil ∧ G = mz → abl_widths D G ∧ (abl_known Ls (sx_arg1 S) R K G ∧ abl_words (sx_arg1 S) R)"
			(proof
				(eq #"S = bl_enter sx_Nil ∧ G = mz → ((abl_widths D G ∧ (abl_known Ls (sx_arg1 S) R K G ∧ abl_words (sx_arg1 S) R)) ↔ (abl_widths D mz ∧ (abl_known Ls (sx_arg1 (bl_enter sx_Nil)) R K mz ∧ abl_words (sx_arg1 (bl_enter sx_Nil)) R)))" (by congr))
				(mpbird eq (iand (La1i (!! abj_noWidths y t v n)) (iand (Lsyl (bi1i abl_knownNames) (La1i (!! abj_noNames y t v n))) (La1i (!! abj_noWords y t)))))))
		(theorem F pub rbe_seedAt ((W E L Ls Z class) (k i S D s z h a R K set))
			#"(rbe_Static W E L Ls Z ∧ rbe_Nullary W E L Ls Z k i S D s z h) ∧ ((K = elf_memory E ∧ pNat (x_reg R x_rax)) ∧ a = elf_state (x_addr i) R K) → rbe_Live W E L Ls Z s z z z z h k z h S D i a R K"
			(let* ((zero '(mEqTrd (Lsyl anrl (Lsyl rbe_nullaryStart anlr)) (opsSym (La1i yi_empty_mz))))
					(body '(Lsyl rbe_nullaryBody anlr))
					(names `(Lsyl (! rbe_emptyPlaces Ls S D z R K) (iand (Lsyl anrl (Lsyl rbe_nullaryRow anlr)) ,zero)))
					(frame `(Lsyl rbe_startFrame (iand anll (iand (Lsyl anll anr) ,zero))))
					(mem `(Lsyl abj_memI (iand ,(fst frame) (Lsyl anlr anr)))))
				`(Lsyl rbe_Join (iand ,(fst body) (rbe_headI anrr ,(snd body) ,(fst names) (iand ,(snd names) ,mem) ,(snd frame))))))
	))
