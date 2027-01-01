(define-library (backend baseline proof raw-elf-castcopy)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend amd64-bootstrap proof sx lits) nat)
		(only (backend amd64-baseline proof letops) word-type)
		(prefix (only (backend baseline proof raw-elf-noncall) F) backend/baseline/proof/raw-elf-noncall:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-castcopy"))
		(import-unit F backend/baseline/proof/raw-elf-noncall:F)

		(define code-type `(xSetP (xSetN ,(nat 1)) xSetS))
		(theorem F pub rbe_castValue ((D T Y class) (A w set))
			#"abl_named (sx_bCode T Y) D (pr (yb_code A) w) mz ∧ abp_narrow (pr (yb_code A) w)"
			`(ax_mp tru @ iand
				(Lsyl (!! abl_namedI t u) (iand (La1i mEqId) (iand (iand (La1i ,code-type) (La1i xSetS))
					(iand (La1i mEqId) (mpbird (Lsyl abl_widthOf (iand (La1i mEqId) (La1i abl_tyCode))) (La1i abl_noWidth))))))
				(Lsyl abp_narrowCode (iand Lid (La1i mEqId)))))

		(theorem F pub rbe_castCopy ((N C V J Ls S X Z D g M T Y class) (A w R K set))
			#"((sx_isList sxt_BTy T ∧ sx_isNat Y) ∧ yb_at g (natv Y) (yb_bv u40) w) ∧
    (abl_atOp N V Ls S X Z D g M (sx_bCode T Y) R K ∧
      abl_cont N C V J Ls sx_Nil (sx_arg1 (bl_after S X (sx_bCode T Y))) (yb_set g (natv X) (pr (yb_code A) w)) M) →
    abl_does N C V J Ls sx_Nil (bl_op S (sx_bCode T Y)) R K"
			`(!! abl_copyStep v m (La1i abl_opCode) (La1i abl_afterCode) (Lsyl anl anrl)
				(iand (iand (Lsyl anr anll) (iand (La1i ,word-type) (La1i xSetS))) anlr)
				(iand (La1i ,code-type) (Lsyl (!! abl_copiesCode i) (Lsyl sx_indSet (Lsyl anl anll)))) anrr))
	))
