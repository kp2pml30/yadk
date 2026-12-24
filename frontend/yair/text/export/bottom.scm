# The export of the pass from programs without objects to the bottom: sx-yair-low
(define-library (frontend yair text export bottom)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (frontend yair text bottom) sx-yair-low)
		(prefix (only (backend object proof export syntax) F) backend/object/proof/export/syntax:))
	(export F)
	(begin
		(define F (unit "frontend/yair/text/export/bottom"))
		(import-unit F backend/object/proof/export/syntax:F)
		(generate F (sx-export sx-yair-low "" '()))))
