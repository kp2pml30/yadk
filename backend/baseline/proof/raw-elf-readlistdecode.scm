(define-library (backend baseline proof raw-elf-readlistdecode)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) fst snd pth)
		(prefix (only (backend baseline proof raw-elf-constdecode) F) backend/baseline/proof/raw-elf-constdecode:)
		(prefix (only (backend baseline proof raw-elf-rowshape) F) backend/baseline/proof/raw-elf-rowshape:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-readlistdecode"))
		(import-unit F backend/baseline/proof/raw-elf-constdecode:F)
		(import-unit F backend/baseline/proof/raw-elf-rowshape:F)

		# Both cuts group the first two operand types together.
		(define (decode tag)
			(let* ((form `(Lsyl (rbe_rowDecode3 ,tag) (iand ,(fst 'anrl) ,(snd 'anrr))))
					(types (fst form)) (args `(iand (iand ,(fst types) ,(pth types 'anrl)) ,(pth types 'anrr))))
				`(iand ,args (Lsyl rbe_plainSite (iand anl (iand anrl (iand ,(fst 'anrr) ,(snd form))))))))
		(theorem F pub rbe_decodeRead ((E Ls Z P K S D I X F V B J class))
			#"rbe_LetSite E Ls P K S D I X F V B J ∧ (rbe_fit Z D F ∧ (V = sxd_op F ∧ sx_head F = sym_bRead)) → (sx_isNat (sx_arg1 F) ∧ sx_isNat (sx_arg2 F) ∧ sx_isNat (sx_arg3 F)) ∧ (rbe_LetSite E Ls P K S D I X (sx_bRead (sx_arg1 F) (sx_arg2 F) (sx_arg3 F)) (sxd_op (sx_bRead (sx_arg1 F) (sx_arg2 F) (sx_arg3 F))) B J ∧ ab_fits_op (sx_bRead (sx_arg1 F) (sx_arg2 F) (sx_arg3 F)) Z D = sx_True)"
			(decode 'rbe_rowTagRead))
		(theorem F pub rbe_decodeList ((E Ls Z P K S D I X F V B J class))
			#"rbe_LetSite E Ls P K S D I X F V B J ∧ (rbe_fit Z D F ∧ (V = sxd_op F ∧ sx_head F = sym_bList)) → (sx_isNat (sx_arg1 F) ∧ sx_isNat (sx_arg2 F) ∧ sx_isNat (sx_arg3 F)) ∧ (rbe_LetSite E Ls P K S D I X (sx_bList (sx_arg1 F) (sx_arg2 F) (sx_arg3 F)) (sxd_op (sx_bList (sx_arg1 F) (sx_arg2 F) (sx_arg3 F))) B J ∧ ab_fits_op (sx_bList (sx_arg1 F) (sx_arg2 F) (sx_arg3 F)) Z D = sx_True)"
			(decode 'rbe_rowTagList))
	))
