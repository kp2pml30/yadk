(define-library (backend baseline proof raw-elf-bind)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-node) F) backend/baseline/proof/raw-elf-node:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-bind"))
		(import-unit F backend/baseline/proof/raw-elf-node:F)

		(define suffix
			'(!! opsElim f @ !! opsElim g @ !! opsElim b @ !! opsElim j @ exp
				@ Lsyl h @ iand anl @ iand anrl (iand (Lsyl anl anrr) (Lsyl (bi1i rbe_derivedAt) (Lsyl anr anrr)))))

		(theorem F pub rbe_letE ((G A wff) (W E L Ls Z K S D I class) (bound x f g b j set)
				(hs #"G → rbe_let W E L Ls Z (rbe_Derived W E L Ls Z) K S D I")
				(h #"G ∧ (((K = yb_let (natv x) g b ∧ rbe_name x) ∧ rbe_letOp W L Ls Z D f g) ∧ (rbe_Chunk E Ls I (bl_op S f) j ∧ rbe_Code W E L Ls Z b (bl_after S x f) (sx_Cons (sx_bind x (ab_ty f D)) D) j)) → A"))
			#"G → A"
			`(Lmpd hs (!! opsElim x ,suffix)))

		(theorem F pub rbe_doE ((G A wff) (W E L Ls Z K S D I class) (bound f g b j set)
				(hs #"G → rbe_do E Ls Z (rbe_Derived W E L Ls Z) K S D I")
				(h #"G ∧ ((K = yb_do g b ∧ rbe_doOp Z D f g) ∧ (rbe_Chunk E Ls I (bl_op S f) j ∧ rbe_Code W E L Ls Z b S D j)) → A"))
			#"G → A"
			`(Lmpd hs ,suffix))
	))
