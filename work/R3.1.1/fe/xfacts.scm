# Transpiled once from R3.1.1/fe/xfacts.mm1 at 2b1af38; this is the source
(define-library (R3.1.1 fe xfacts)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.1 fe valid) F) R3.1.1/fe/valid:)
		(prefix (only (R3.1.1 fe xcompile) F) R3.1.1/fe/xcompile:)
		(prefix (only (R3.1.1 fe xblocks) F) R3.1.1/fe/xblocks:))
	(export F)
	(begin
		(define F (unit "R3.1.1/fe/xfacts"))
		(import-unit F R3.1.1/fe/valid:F)
		(import-unit F R3.1.1/fe/xcompile:F)
		(import-unit F R3.1.1/fe/xblocks:F)
		# The written-out example program passes validation
		(theorem F pub fe_xValid () #"ir_valid fe_xProg"
			'(fe_valid fe_xCompile))))
