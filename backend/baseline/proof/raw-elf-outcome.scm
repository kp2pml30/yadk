(define-library (backend baseline proof raw-elf-outcome)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx lib context) an)
		(prefix (only (logic zf symbols) F) logic/zf/symbols:)
		(prefix (only (backend amd64-baseline proof sysop) F) backend/amd64-baseline/proof/sysop:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-outcome"))
		(import-unit F backend/amd64-baseline/proof/sysop:F)
		(import-unit F logic/zf/symbols:F)
		(theorem F pub rbe_outcome ((N S class) (o set) (bound e z set) (hs #"xSet S"))
			#"pr S o ∈ elf_regStep N → ∃ e ∃ z o = pr e z"
			(with-dummies (q r2 k2 d)
				`(rsyl (!! xRelE s t hs xSetS) @ !! eex s @ !! eex t @ imp
					(!! opsElim p @ !! opsElim r @ !! opsElim k @ !! eximd e @ !! eximd z @ !! opsElim v @ exp
						(mEqTrd (opsSym anlr) ,(an 'r 'l 'l 'r))))))

		(theorem F rbe_exitReady ((N V M class) (p r k w set))
			#"abl_atSys N V M p k ∧ (x_reg r x_rax = x_exitNr ∧ x_reg r x_rdi = w) → abl_atSys N V M p k ∧ (x_reg r x_rax = x_exitNr ∧ xSet (x_reg r x_rdi))"
			'(iand anl (iand anrl (mpbird (Lsyl (!! exeqd a Teqeq2) anrr) (La1i xSetS)))))
		(theorem F rbe_exitOnly ((N V M class) (p r k w o set))
			#"abl_atSys N V M p k ∧ (x_reg r x_rax = x_exitNr ∧ x_reg r x_rdi = w) → pr (elf_state p r k) o ∈ elf_regStep N → o = pr (linux_amd64_exitEvent w) mz"
			(let* ((edge '(sylc xElL (Lsyl xEq2 anr) anlr))
					(pair `(sylc abl_exitStep (Lsyl rbe_exitReady anll) ,edge)))
				`(exp @ Lmpd (Lsyl (!! rbe_outcome e z (xSetP xSetS (xSetP xSetS xSetS))) anr)
					(!! opsElim e @ !! opsElim z @ exp @ mEqTrd anr @ sylc xPairEq
						(mEqTrd (Lsyl anl ,pair) (Lsyl xEq2 (Lsyl anrr anll))) (Lsyl anr ,pair)))))
		(theorem F pub rbe_exitTransfer ((N V M class) (p r k w set) (bound o set))
			#"abl_atSys N V M p k ∧ (x_reg r x_rax = x_exitNr ∧ x_reg r x_rdi = w) → pr (elf_state p r k) (pr (linux_amd64_exitEvent w) mz) ∈ elf_regStep N ∧ ∀ o (pr (elf_state p r k) o ∈ elf_regStep N → o = pr (linux_amd64_exitEvent w) mz)"
			'(iand (Lmpd (Lsyl (!! abl_exitHas o) rbe_exitReady)
				(!! opsElim o @ exp @ sylc xElL (Lsyl xEq2 (imp rbe_exitOnly)) anr))
				(!! iald o rbe_exitOnly)))
	))
