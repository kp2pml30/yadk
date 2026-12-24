# The export of the reader of YAIR's programs: sx-yair-program
(define-library (frontend yair text export program)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (frontend yair text program) sx-yair-program)
		(prefix (only (frontend sx text export datum) F) frontend/sx/text/export/datum:)
		(prefix (only (frontend yair text export bottom) F) frontend/yair/text/export/bottom:))
	(export F)
	(begin
		(define F (unit "frontend/yair/text/export/program"))
		(import-unit F frontend/sx/text/export/datum:F)
		(import-unit F frontend/yair/text/export/bottom:F)
		(generate F (sx-export sx-yair-program "" '()))))
