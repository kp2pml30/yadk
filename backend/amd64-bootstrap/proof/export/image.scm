# The export of the backend's layout and ELF: sx-ab-image
(define-library (backend amd64-bootstrap proof export image)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (backend amd64-bootstrap image) sx-ab-image)
		(prefix (only (backend amd64-bootstrap proof export select) F) backend/amd64-bootstrap/proof/export/select:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/export/image"))
		(import-unit F backend/amd64-bootstrap/proof/export/select:F)
		(generate F (sx-export sx-ab-image "" '()))))
