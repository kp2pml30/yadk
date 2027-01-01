(define-library (backend baseline proof raw-elf-dosite)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-ih) F) backend/baseline/proof/raw-elf-ih:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-dosite"))
		(import-unit F backend/baseline/proof/raw-elf-ih:F)

		(def F rbe_DoSite ((E Ls P K S D I F V B J class)) wff
			#"K = yb_do V B ∧ (rbe_Chunk E Ls I (bl_op S F) J ∧ rbe_node B S D J ∈ P)")
		(theorem F pub rbe_openDo ((G A wff) (E Ls Z P K S D I class) (bound f v b j set)
				(hs #"G → rbe_do E Ls Z P K S D I")
				(h #"G ∧ (rbe_DoSite E Ls P K S D I f v b j ∧ rbe_doOp Z D f v) → A"))
			#"G → A"
			'(Lmpd hs (!! opsElim f @ !! opsElim v @ !! opsElim b @ !! opsElim j @ exp
				@ Lsyl h (iand anl (iand (iand (anld anrl) anrr) (anrd anrl))))))
		(theorem F rbe_doSiteOp ((V T B class)) #"V = T → yb_do V B = yb_do T B" (proof (by congr)))
		(theorem F pub rbe_doSiteEq ((E Ls P K S D I F V B J U T class))
			#"F = U ∧ V = T → (rbe_DoSite E Ls P K S D I F V B J ↔ rbe_DoSite E Ls P K S D I U T B J)"
			(let ((chunk '(Lsyl rbe_chunkEq (iand (La1i mEqId) (sylc bl_opEq (La1i mEqId) anl)))))
				`(aneqd (Lsyl Teqeq2 (Lsyl rbe_doSiteOp anr)) (aneq1d ,chunk))))
		(theorem F pub rbe_doBody ((E Ls P K S D I F V B J class))
			#"rbe_DoSite E Ls P K S D I F V B J → K = yb_do V B" 'anl)
		(theorem F pub rbe_doNode ((E Ls P K S D I F V B J class))
			#"rbe_DoSite E Ls P K S D I F V B J → rbe_node B S D J ∈ P" 'anrr)
		(theorem F pub rbe_doCode ((W E L Ls Z P K S D I F V B J class))
			#"P ⊆ rbe_Good W E L Ls Z ∧ rbe_DoSite E Ls P K S D I F V B J → rbe_Chunk E Ls I (bl_op S F) J ∧ rbe_Code W E L Ls Z B S D J"
			'(iand (Lsyl anrl anr) (Lsyl rbe_ihCode (iand anl (Lsyl rbe_doNode anr)))))
	))
