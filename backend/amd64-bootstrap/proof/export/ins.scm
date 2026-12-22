# The export of the backend's instructions: sx-ab-ins
(define-library (backend amd64-bootstrap proof export ins)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (backend amd64-bootstrap ins) sx-ab-ins)
		(prefix (only (backend amd64-bootstrap proof export syntax) F) backend/amd64-bootstrap/proof/export/syntax:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/export/ins"))
		(import-unit F backend/amd64-bootstrap/proof/export/syntax:F)
		(generate F (sx-export sx-ab-ins "" '()))))
