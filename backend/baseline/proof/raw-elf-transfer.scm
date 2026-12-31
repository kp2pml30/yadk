(define-library (backend baseline proof raw-elf-transfer)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-code) F) backend/baseline/proof/raw-elf-code:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-transfer"))
		(import-unit F backend/baseline/proof/raw-elf-code:F)

		(theorem F rbe_only ((N V class) (p q t w u set))
			#"abl_jumps N V p q t w → pr (elf_state p q t) u ∈ elf_regStep N → u = pr mz (elf_state w q t)"
			(let ((state '(sylc xPairEq anl (sylc xPairEq anrl anrr)))
					(to '(Lmpd (Lsyl anl anrr) (Lsyl (!! abl_jumpsTo a b c) anl))))
				`(syld (Lsyl (!! abl_newOnly a b c) (Lsyl (iand anlr anrl) abl_jumpsE))
					(!! opsElim a @ !! opsElim b @ !! opsElim c @ exp @ mEqTrd anrl (Lsyl xEq2 (Lsyl ,state ,to))))))

		(theorem F pub rbe_transfer ((N V class) (p q t w set) (bound u set))
			#"abl_jumps N V p q t w → pr (elf_state p q t) (pr mz (elf_state w q t)) ∈ elf_regStep N ∧ ∀ u (pr (elf_state p q t) u ∈ elf_regStep N → u = pr mz (elf_state w q t))"
			'(iand
				(Lmpd (Lsyl (!! abl_jumpsHas u) (iand Lid (La1i xSetS)))
					(!! opsElim u (exp (sylc xElL (Lsyl xEq2 (imp rbe_only)) anr))))
				(!! iald u rbe_only)))
	))
