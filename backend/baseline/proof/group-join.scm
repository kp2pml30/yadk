# The row of a group, both halves: the items behind it write the closures of its lambdas
(define-library (backend baseline proof group-join)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof cutjoins) cut-join few name-values split-items)
		(only (backend baseline proof groups) many)
		(prefix (only (backend baseline proof cutjoins) F) backend/baseline/proof/cutjoins:)
		(prefix (only (backend baseline proof group-row) F) backend/baseline/proof/group-row:)
		(prefix (only (backend baseline proof groupings) F) backend/baseline/proof/groupings:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/group-join"))
		(import-unit F backend/baseline/proof/cutjoins:F)
		(import-unit F backend/baseline/proof/group-row:F)
		(import-unit F backend/baseline/proof/groupings:F)
		(define F (cut-join F
			`((row "group") (op "op-group") (numbers (Ln Gn)) (limits ((Gn Nn) (Nn ,few) (Ln ,many))) (fields (Gn Cv Ln)) (made (Gn Ln))
				(items ,(append (split-items 'l (+ (expt 2 31) 11)) '(("any-const" 64 x 0 0 0 0) ("op-set" 0 0 1 x e 0) ("any-to-any" 0 x 1 0 0 0))))
				(values ,(append (name-values '((e . Gn))) (list (list 'l 'blm_addSet "(pAdd u1 (natv Ln))" "(ms (natv Ln))" (λ (at) `(Lsyl blz_cutOne ,(at 'Ln)))))))
				(steps (41 320)) (group ("u1" "(pAdd u1 (natv Ln))")) (own (Lm "lz_lams Lm (natv Ln)")) (term "(ll_rec Lm (natv Gn))")
				(rest ,(string-append "blz_groups Rr En Ui Ii Ti Ai Oi Wi Yi Ci Li Hk (pr u1 (pr (natv (nat_inc Nn)) (blr_lispTyped Xt (ms (ms (natv Nn))) blc_any_type))) "
					"(natv Nn) (yod_ty Sn) Lm (natv Ln) mz Is Ki Re")))))
	))
