# The export of the bottom subset's syntax: sx-yair-bottom
(define-library (backend amd64-bootstrap proof export syntax)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (model yair bottom syntax) sx-yair-bottom)
		(prefix (only (bootstrap sx-compiler export base) F) bootstrap/sx-compiler/export/base:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/export/syntax"))
		(import-unit F bootstrap/sx-compiler/export/base:F)
		(generate F (sx-export sx-yair-bottom "" '()))))
