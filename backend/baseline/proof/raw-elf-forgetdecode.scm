(define-library (backend baseline proof raw-elf-forgetdecode)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) fst snd)
		(prefix (only (backend baseline proof raw-elf-dosite) F) backend/baseline/proof/raw-elf-dosite:)
		(prefix (only (backend baseline proof raw-elf-loaddecode) F) backend/baseline/proof/raw-elf-loaddecode:)
		(prefix (only (backend baseline proof raw-elf-rowshape) F) backend/baseline/proof/raw-elf-rowshape:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-forgetdecode"))
		(import-unit F backend/baseline/proof/raw-elf-dosite:F)
		(import-unit F backend/baseline/proof/raw-elf-loaddecode:F)
		(import-unit F backend/baseline/proof/raw-elf-rowshape:F)

		(theorem F rbe_forgetTypes ((Y H class)) #"sx_isBOp (sx_bForget Y H) → sx_isNat Y ∧ sx_isNat H"
			(let ((args '(anld (Lsyl (rbe_rowDecode2 rbe_rowTagForget) (iand Lid (La1i sx_headNode))))))
				`(iand (mpbid (Lsyl sx_indCong (La1i sx_arg1Node)) ,(fst args))
					(mpbid (Lsyl sx_indCong (La1i sx_arg2Node)) ,(snd args)))))
		(theorem F pub rbe_decodeForget ((E Ls Z P K S D I F V B J Y H class))
			#"rbe_DoSite E Ls P K S D I F V B J ∧ (rbe_fit Z D F ∧ (F = sx_bForget Y H ∧ V = ym_forget (natv Y) (natv H))) → (sx_isNat Y ∧ sx_isNat H) ∧ (rbe_DoSite E Ls P K S D I (sx_bForget Y H) (ym_forget (natv Y) (natv H)) B J ∧ ab_fits_op (sx_bForget Y H) Z D = sx_True)"
			(let ((fit `(Lsyl rbe_replaceFit (iand anrl ,(fst 'anrr)))))
				`(iand (Lsyl rbe_forgetTypes ,(fst fit)) (iand (mpbid (Lsyl rbe_doSiteEq anrr) anl) ,(snd fit)))))
	))
