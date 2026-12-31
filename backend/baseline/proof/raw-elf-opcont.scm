(define-library (backend baseline proof raw-elf-opcont)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-terminal) F) backend/baseline/proof/raw-elf-terminal:)
		(prefix (only (backend amd64-baseline proof opstate) F) backend/amd64-baseline/proof/opstate:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-opcont"))
		(import-unit F backend/baseline/proof/raw-elf-terminal:F)
		(import-unit F backend/amd64-baseline/proof/opstate:F)

		(theorem F pub rbe_opCont ((G Fx wff) (W L M N C V Ls Z J P D A O d c e t n class) (s u b set) (bound r k p set)
				(hsrc #"G → related (ym_step W L M) s u ∧ Fx")
				(hpost #"G → u = ym_state A d c e t n b ∧ rbe_Code W V L Ls Z b P D J")
				(hinv #"G → abl_regsOk P ∧ (sx_isList sxt_Bind D ∧ abl_widths D A)")
				(hchild #"(G ∧ (((related (ym_step W L M) s u ∧ Fx) ∧ (u = ym_state A d c e t n b ∧ rbe_Code W V L Ls Z b P D J)) ∧ (abl_regsOk P ∧ (sx_isList sxt_Bind D ∧ abl_widths D A)))) ∧ (abl_now N V Ls (sx_arg1 P) A O r k ∧ (abl_set N V Ls sx_Nil k ∧ (pNat p ∧ p = x_addr J))) → abl_go N C p r k"))
			#"G → abl_cont N C V J Ls sx_Nil (sx_arg1 P) A O"
			'(Lsyl (bi2i (!! abl_contIs r k)) @ !! iald r @ !! ialda k @ !! rbe_terminal p
				@ Lsyl hchild @ iand (iand anll (Lsyl (iand (iand hsrc hpost) hinv) anll)) (iand anlr anr)))

		(theorem F pub rbe_opChunk ((G Fx wff) (W L M N C V Ls Z J P D A O d c e t n I B R K class) (s u b set) (bound r k p set)
				(hsrc #"G → related (ym_step W L M) s u ∧ Fx")
				(hpost #"G → u = ym_state A d c e t n b ∧ rbe_Code W V L Ls Z b P D J")
				(hinv #"G → abl_regsOk P ∧ (sx_isList sxt_Bind D ∧ abl_widths D A)")
				(hframe #"G → rbe_Chunk V Ls I B J ∧ abl_set N V Ls sx_Nil K")
				(hleaf #"G ∧ abl_cont N C V J Ls sx_Nil (sx_arg1 P) A O → abl_does N C V J Ls sx_Nil B R K")
				(hchild #"(G ∧ (((related (ym_step W L M) s u ∧ Fx) ∧ (u = ym_state A d c e t n b ∧ rbe_Code W V L Ls Z b P D J)) ∧ (abl_regsOk P ∧ (sx_isList sxt_Bind D ∧ abl_widths D A)))) ∧ (abl_now N V Ls (sx_arg1 P) A O r k ∧ (abl_set N V Ls sx_Nil k ∧ (pNat p ∧ p = x_addr J))) → abl_go N C p r k"))
			#"G → abl_go N C (x_addr I) R K"
			'(Lsyl rbe_chunkGo (iand hframe (Lsyl hleaf (iand Lid (!! rbe_opCont r k p hsrc hpost hinv hchild))))))
	))
