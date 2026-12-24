# The export of the baseline backend's image: sx-bl-image
(define-library (backend amd64-baseline proof export image)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (backend amd64-baseline image) sx-bl-image)
		(prefix (only (backend amd64-bootstrap proof export image) F) backend/amd64-bootstrap/proof/export/image:)
		(prefix (only (backend amd64-baseline proof export select) F) backend/amd64-baseline/proof/export/select:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/export/image"))
		(import-unit F backend/amd64-bootstrap/proof/export/image:F)
		(import-unit F backend/amd64-baseline/proof/export/select:F)
		(generate F (sx-export sx-bl-image "" '()))))
