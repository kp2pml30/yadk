(define-library (backend baseline proof raw-elf-letsite)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-ih) F) backend/baseline/proof/raw-elf-ih:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-letsite"))
		(import-unit F backend/baseline/proof/raw-elf-ih:F)

		(def F rbe_LetSite ((E Ls P K S D I X F V B J class)) wff
			#"(K = yb_let (natv X) V B ∧ rbe_name X) ∧ (rbe_Chunk E Ls I (bl_op S F) J ∧ rbe_node B (bl_after S X F) (sx_Cons (sx_bind X (ab_ty F D)) D) J ∈ P)")
		(theorem F pub rbe_openLet ((G A wff) (W E L Ls Z P K S D I class) (bound x f v b j set)
				(hs #"G → rbe_let W E L Ls Z P K S D I")
				(h #"G ∧ (rbe_LetSite E Ls P K S D I x f v b j ∧ rbe_letOp W L Ls Z D f v) → A"))
			#"G → A"
			'(Lmpd hs (!! opsElim x @ !! opsElim f @ !! opsElim v @ !! opsElim b @ !! opsElim j @ exp
				@ Lsyl h (iand anl (iand (iand (anld anrl) anrr) (anrd anrl))))))
		(theorem F rbe_siteOp ((X V T B class)) #"V = T → yb_let X V B = yb_let X T B" (proof (by congr)))
		(theorem F pub rbe_siteEq ((E Ls P K S D I X F V B J U T class))
			#"F = U ∧ V = T → (rbe_LetSite E Ls P K S D I X F V B J ↔ rbe_LetSite E Ls P K S D I X U T B J)"
			(let* ((same '(La1i mEqId))
					(chunk `(Lsyl rbe_chunkEq (iand ,same (sylc bl_opEq ,same anl))))
					(regs `(sxn_syl3 bl_afterEq ,same ,same anl))
					(widths `(sylc sx_Cons_eq (sylc sx_bind_eq ,same (sylc ab_tyEq anl ,same)) ,same)))
				`(aneqd (aneq1d (Lsyl Teqeq2 (Lsyl rbe_siteOp anr))) (aneqd ,chunk (Lsyl rbe_childEq (iand ,regs ,widths))))))
		(theorem F pub rbe_siteBody ((E Ls P K S D I X F V B J class))
			#"rbe_LetSite E Ls P K S D I X F V B J → K = yb_let (natv X) V B ∧ rbe_name X" 'anl)
		(theorem F pub rbe_siteNode ((E Ls P K S D I X F V B J class))
			#"rbe_LetSite E Ls P K S D I X F V B J → rbe_node B (bl_after S X F) (sx_Cons (sx_bind X (ab_ty F D)) D) J ∈ P" 'anrr)
		(theorem F pub rbe_siteCode ((W E L Ls Z P K S D I X F V B J class))
			#"P ⊆ rbe_Good W E L Ls Z ∧ rbe_LetSite E Ls P K S D I X F V B J → rbe_Chunk E Ls I (bl_op S F) J ∧ rbe_Code W E L Ls Z B (bl_after S X F) (sx_Cons (sx_bind X (ab_ty F D)) D) J"
			'(iand (Lsyl anrl anr) (Lsyl rbe_ihCode (iand anl (Lsyl rbe_siteNode anr)))))
	))
