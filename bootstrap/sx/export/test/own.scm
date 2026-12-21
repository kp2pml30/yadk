# The test programs over the encoding's base only: every type made by the export
(define-library (bootstrap sx export test own)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (bootstrap sx export test prog) sx-export-test)
		(prefix (only (bootstrap sx export base) F) bootstrap/sx/export/base:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx/export/test/own"))
		(import-unit F bootstrap/sx/export/base:F)
		(generate F (sx-export sx-export-test))))
