# The export of the datums of a text: sx-datum
(define-library (frontend sx text export datum)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (frontend sx text datum) sx-datum)
		(prefix (only (bootstrap sx-compiler export base) F) bootstrap/sx-compiler/export/base:))
	(export F)
	(begin
		(define F (unit "frontend/sx/text/export/datum"))
		(import-unit F bootstrap/sx-compiler/export/base:F)
		(generate F (sx-export sx-datum "" '()))))
