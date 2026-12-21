# The export of the backend's instruction selection: sx-ab-select
(define-library (backend amd64-bootstrap proof export select)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (backend amd64-bootstrap select) sx-ab-select)
		(prefix (only (backend amd64-bootstrap proof export ins) F) backend/amd64-bootstrap/proof/export/ins:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/export/select"))
		(import-unit F backend/amd64-bootstrap/proof/export/ins:F)
		(generate F (sx-export sx-ab-select "" '()))))
