# The export of the reader of YAIR's programs: sx-yair-program
(define-library (frontend yair text export program)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (frontend yair text program) sx-yair-program)
		(prefix (only (frontend sx text export datum) F) frontend/sx/text/export/datum:)
		(prefix (only (backend amd64-bootstrap proof export syntax) F) backend/amd64-bootstrap/proof/export/syntax:))
	(export F)
	(begin
		(define F (unit "frontend/yair/text/export/program"))
		(import-unit F frontend/sx/text/export/datum:F)
		(import-unit F backend/amd64-bootstrap/proof/export/syntax:F)
		(generate F (sx-export sx-yair-program "" '()))))
