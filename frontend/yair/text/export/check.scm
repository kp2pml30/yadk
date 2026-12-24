# The export of the check of types: sx-yair-check
(define-library (frontend yair text export check)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (frontend yair text check) sx-yair-check)
		(prefix (only (frontend yair text export program) F) frontend/yair/text/export/program:))
	(export F)
	(begin
		(define F (unit "frontend/yair/text/export/check"))
		(import-unit F frontend/yair/text/export/program:F)
		(generate F (sx-export sx-yair-check "" '()))))
