# The export of the reader of datums: sx-text-read
(define-library (frontend sx text export read)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (frontend sx text read) sx-text-read)
		(prefix (only (frontend sx text export datum) F) frontend/sx/text/export/datum:))
	(export F)
	(begin
		(define F (unit "frontend/sx/text/export/read"))
		(import-unit F frontend/sx/text/export/datum:F)
		(generate F (sx-export sx-text-read "" '()))))
