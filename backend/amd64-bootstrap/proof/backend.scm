# The backend is correct: its code simulates each program that has a code map, and each program it takes has one
(define-library (backend amd64-bootstrap proof backend)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64-bootstrap proof codesites) F) backend/amd64-bootstrap/proof/codesites:)
		(prefix (only (backend amd64-bootstrap proof sx fin) F) backend/amd64-bootstrap/proof/sx/fin:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/backend"))
		(import-unit F backend/amd64-bootstrap/proof/codesites:F)
		(import-unit F backend/amd64-bootstrap/proof/sx/fin:F)
		(theorem F pub abp_elfBackend () #"yb_elfBackend abs_B"
			(with-dummies (b0 o0 p1 x1 b s k w d j t q y u v e a z j1 r1 h1 h2 y1 x2 y2 k9 h9 c3 y3 i1 i2 i3 i4 f g r n)
				'(abp_backend (!! ax_gen p (!! ax_gen l (!! ax_gen x (!! ax_gen c abp_codeOp)))) abs_sxCode)))))
