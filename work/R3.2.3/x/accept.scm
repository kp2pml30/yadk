# Transpiled once from R3.2.3/x/accept.mm1 at e2fee3e7400c; this is the source
(define-library (R3.2.3 x accept)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.3 x prog) F) R3.2.3/x/prog:)
		(prefix (only (R3.2.3 x xsGen) F) R3.2.3/x/xsGen:))
	(export F)
	(begin
		(define F (unit "R3.2.3/x/accept"))
		(import-unit F R3.2.3/x/prog:F)
		(import-unit F R3.2.3/x/xsGen:F)
		# `xc_L` is `fe_xProg`, and it is in the fragment with both data
		(theorem F pub xc_prog () #"bk_prog xc_L = fe_xProg"
			'xs_prog)
		(theorem F pub xc_src8 () #"bk_src xc_L xc_D8"
			'(xs_src8 (mpbir (fev_validP xs_prog) fe_xValid)))
		(theorem F pub xc_src7 () #"bk_src xc_L xc_D7"
			'(xs_src7 (mpbir (fev_validP xs_prog) fe_xValid)))))
