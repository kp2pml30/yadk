# The export of the baseline backend's instruction selection: sx-bl-select
(define-library (backend amd64-baseline proof export select)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (backend amd64-baseline select) sx-bl-select)
		(prefix (only (backend amd64-bootstrap proof export select) F) backend/amd64-bootstrap/proof/export/select:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/export/select"))
		(import-unit F backend/amd64-bootstrap/proof/export/select:F)
		(generate F (sx-export sx-bl-select "" '()))))
