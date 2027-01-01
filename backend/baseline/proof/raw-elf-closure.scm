(define-library (backend baseline proof raw-elf-closure)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-cutinv) F) backend/baseline/proof/raw-elf-cutinv:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-closure"))
		(import-unit F backend/baseline/proof/raw-elf-cutinv:F)

		(theorem F pub rbe_closeLive ((G wff) (W E L Ls Z class) (bound s g d c t n k m h S D I a R K set)
				(go #"G ∧ rbe_Live W E L Ls Z s g d c t n k m h S D I a R K → abp_simSure (elf_regStep (x_len E)) (rbe_Cut W E L Ls Z h) a"))
			#"G → rbe_Closed W E L Ls Z"
			(let* ((names '(s g d c t n k m S D I R K))
					(live (foldr (λ (x p) `(!! opsElim ,x ,p)) '(exp go) names))
					(ended '(La1i (Lsyl abl_sureNow (Lsyl (bi1i set_mem) rbe_endedCut)))))
				`(!! rbe_closedI h a @ sylc (eord ,ended ,live) anl (Lsyl (bi1i (!! rbe_readyIs ,@names)) anr))))
	))
