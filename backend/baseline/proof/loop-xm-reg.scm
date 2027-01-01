# Fetch returns the register of the place, or the scratch register for every other kind.
(define-library (backend baseline proof loop-xm-reg)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend baseline proof regs-labels) kinds-of)
		(prefix (only (backend baseline proof regs-fetch) F) backend/baseline/proof/regs-fetch:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-xm-reg"))
		(import-unit F backend/baseline/proof/regs-fetch:F)
		(theorem F lco_fetch_num ((Q wff) (M A S Y R class) (r "Q → rl_regs M A S") (y #"Q → sx_isNat Y ∧ paLT (natv Y) u1000") (x "Q → abl_num R"))
			"Q → abl_num (bl_reg (sx_arg1 S) Y R)"
			`(:steps
				(k ,(string-append "Q → " (kinds-of "(rl_about M A (natv Y))" "(rl_value M A (natv Y))" "(bl_place (sx_arg1 S) Y)")) (rl_kinds_at r y))
				(a "sx_head (bl_place (sx_arg1 S) Y) = sym_pReg → bl_reg (sx_arg1 S) Y R = sx_arg1 (bl_place (sx_arg1 S) Y)" rl_reg_pReg)
				(b "sx_head (bl_place (sx_arg1 S) Y) = sym_pCell → bl_reg (sx_arg1 S) Y R = R" rl_reg_pCell)
				(c "sx_head (bl_place (sx_arg1 S) Y) = sym_pConst → bl_reg (sx_arg1 S) Y R = R" rl_reg_pConst)
				(d "sx_head (bl_place (sx_arg1 S) Y) = sym_pLab → bl_reg (sx_arg1 S) Y R = R" rl_reg_pLab)
				(e "bl_reg (sx_arg1 S) Y R = sx_arg1 (bl_place (sx_arg1 S) Y) → (abl_num (bl_reg (sx_arg1 S) Y R) ↔ abl_num (sx_arg1 (bl_place (sx_arg1 S) Y)))" (by congr))
				(f "bl_reg (sx_arg1 S) Y R = R → (abl_num (bl_reg (sx_arg1 S) Y R) ↔ abl_num R)" (by congr))
				(by taut k x a b c d e f)))
		))
