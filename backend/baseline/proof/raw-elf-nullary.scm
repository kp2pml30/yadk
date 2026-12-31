(define-library (backend baseline proof raw-elf-nullary)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up)
		(prefix (only (backend baseline proof raw-elf-static) F) backend/baseline/proof/raw-elf-static:)
		(prefix (only (backend baseline proof raw-elf-rows) F) backend/baseline/proof/raw-elf-rows:)
		(prefix (only (backend baseline proof raw-elf-raw) F) backend/baseline/proof/raw-elf-raw:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-nullary"))
		(import-unit F backend/baseline/proof/raw-elf-static:F)
		(import-unit F backend/baseline/proof/raw-elf-rows:F)
		(import-unit F backend/baseline/proof/raw-elf-raw:F)

		(def F rbe_Nullary ((W E L Ls Z class) (k i S D s z h set)) wff
			#"((pr mz (pr mz k) ∈ W ∧ (pNat i ∧ pAdd elf_entry (Tb0 (Tb1 u2)) = x_addr i)) ∧ (S = bl_enter sx_Nil ∧ D = ab_params sx_Nil (sx_B1 sx_Z))) ∧ ((s = ym_start k ∧ (z = empty_class ∧ h = mz)) ∧ (rbe_Raw W L s z z z z h k z h ∧ rbe_Code W E L Ls Z k S D i))")
		(theorem F pub rbe_nullaryRow ((W E L Ls Z class) (k i S D s z h set))
			#"rbe_Nullary W E L Ls Z k i S D s z h → (pr mz (pr mz k) ∈ W ∧ (pNat i ∧ pAdd elf_entry (Tb0 (Tb1 u2)) = x_addr i)) ∧ (S = bl_enter sx_Nil ∧ D = ab_params sx_Nil (sx_B1 sx_Z))" 'anl)
		(theorem F pub rbe_nullaryStart ((W E L Ls Z class) (k i S D s z h set))
			#"rbe_Nullary W E L Ls Z k i S D s z h → s = ym_start k ∧ (z = empty_class ∧ h = mz)" 'anrl)
		(theorem F pub rbe_nullaryBody ((W E L Ls Z class) (k i S D s z h set))
			#"rbe_Nullary W E L Ls Z k i S D s z h → rbe_Raw W L s z z z z h k z h ∧ rbe_Code W E L Ls Z k S D i" 'anrr)

		(theorem F rbe_nullaryEq ((W E L Ls Z K I S D class))
			#"S = bl_enter sx_Nil ∧ D = ab_params sx_Nil (sx_B1 sx_Z) → (rbe_Code W E L Ls Z K S D I ↔ rbe_Code W E L Ls Z K (bl_enter sx_Nil) (ab_params sx_Nil (sx_B1 sx_Z)) I)"
			(proof (by congr)))
		(theorem F pub rbe_nullaryAt ((W E L Ls Z class) (k i set) (bound S D s z h set))
			#"(pr mz (pr mz k) ∈ W ∧ (pNat i ∧ pAdd elf_entry (Tb0 (Tb1 u2)) = x_addr i)) ∧ rbe_Code W E L Ls Z k (bl_enter sx_Nil) (ab_params sx_Nil (sx_B1 sx_Z)) i → ∃ S ∃ D ∃ s ∃ z ∃ h rbe_Nullary W E L Ls Z k i S D s z h"
			(let ((regs '(ax_mp (ax_mp sx_isList_Nil bl_enterTy) sx_indSet))
					(binds '(ax_mp (ax_mp (ax_mp sx_isNat_Z sx_isNat_B1) (ax_mp sx_isList_Nil ab_paramsTy)) sx_indSet))
					(names `(iand ,(at 5 1) ,(at 5 2))) (state (at 5 3)) (empty '(iand anlr anr)))
				`(!! xPut S ,regs @ !! xPut D ,binds @ !! xPut s ym_pair_set @ !! xPut z empty_is_set @ !! xPut h (xSetN pZeroNat)
					@ iand (iand (Lsyl anl ,(up 5)) ,names) @ iand (iand ,state ,empty) @ iand
					(Lsyl rbe_rawStart (iand (iand (Lsyl anll ,(up 5)) ,state) ,empty))
					(mpbird (Lsyl rbe_nullaryEq ,names) (Lsyl anr ,(up 5))))))
		(theorem F pub rbe_nullary ((W E L Ls Z class) (bound k i S D s z h set))
			#"rbe_Static W E L Ls Z → ∃ k ∃ i ∃ S ∃ D ∃ s ∃ z ∃ h rbe_Nullary W E L Ls Z k i S D s z h"
			'(Lsyl (!! eximi k @ !! eximi i @ !! rbe_nullaryAt S D s z h) (Lsyl (!! rbe_entryAt k i) rbe_staticTable)))
	))
