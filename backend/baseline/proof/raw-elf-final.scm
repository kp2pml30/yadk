(define-library (backend baseline proof raw-elf-final)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-casestep) F) backend/baseline/proof/raw-elf-casestep:)
		(prefix (only (backend baseline proof raw-elf-support) F) backend/baseline/proof/raw-elf-support:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-final"))
		(import-unit F backend/baseline/proof/raw-elf-casestep:F)
		(import-unit F backend/baseline/proof/raw-elf-support:F)

		(theorem F pub rbe_rawFileRefines ((W E set))
			#"ym_wf W (adjoin_class empty_class (pair u1 mz)) empty_class ∧ ¬ ym_ub W (adjoin_class empty_class (pair u1 mz)) empty_class ∧ rawFile W E → refines (elf_regTraces E) (ym_traces W (adjoin_class empty_class (pair u1 mz)) empty_class)"
			(let ((names '(l ls Z r s g d c t n k m h S D I a R K)))
				`(!! rbe_support ,@names (!! rbe_stepCases ,@names))))
	))
