# The export of the syntax with objects: sx-yair-object
(define-library (backend object proof export syntax)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (model yair object syntax) sx-yair-object)
		(prefix (only (backend amd64-bootstrap proof export syntax) F) backend/amd64-bootstrap/proof/export/syntax:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/export/syntax"))
		(import-unit F backend/amd64-bootstrap/proof/export/syntax:F)
		(generate F (sx-export sx-yair-object "" '()))))
