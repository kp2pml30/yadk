# The export of the code sites of a program: sx-ab-sites
(define-library (backend amd64-bootstrap proof export sites)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (backend amd64-bootstrap proof sites) sx-ab-sites)
		(prefix (only (backend amd64-bootstrap proof export image) F) backend/amd64-bootstrap/proof/export/image:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/export/sites"))
		(import-unit F backend/amd64-bootstrap/proof/export/image:F)
		(generate F (sx-export sx-ab-sites "" '()))))
