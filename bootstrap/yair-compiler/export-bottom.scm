# The export of sx-yair-lower, the pass to the bottom
(define-library (bootstrap yair-compiler export-bottom)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (bootstrap yair-compiler bottom) sx-yair-lower)
		(prefix (only (frontend yair text export bottom) F) frontend/yair/text/export/bottom:)
		(prefix (only (backend object proof export lower) F) backend/object/proof/export/lower:))
	(export F)
	(begin
		(define F (unit "bootstrap/yair-compiler/export-bottom"))
		(import-unit F frontend/yair/text/export/bottom:F)
		(import-unit F backend/object/proof/export/lower:F)
		(generate F (sx-export sx-yair-lower "" '()))))
