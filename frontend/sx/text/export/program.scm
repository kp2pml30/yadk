# The export of the reader of programs: sx-text-program
(define-library (frontend sx text export program)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (frontend sx text program) sx-text-program)
		(prefix (only (frontend sx text export datum) F) frontend/sx/text/export/datum:)
		(prefix (only (frontend sx text export source) F) frontend/sx/text/export/source:))
	(export F)
	(begin
		(define F (unit "frontend/sx/text/export/program"))
		(import-unit F frontend/sx/text/export/datum:F)
		(import-unit F frontend/sx/text/export/source:F)
		(generate F (sx-export sx-text-program "" '()))))
