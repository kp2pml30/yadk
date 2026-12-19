# The test programs over the encoding's base only: every type made by the export
(define-library (SX export test own)
	(import (owl toplevel)
		(core file)
		(only (SX export export) sx-export)
		(only (SX export test prog) sx-export-test)
		(prefix (only (SX export base) F) SX/export/base:))
	(export F)
	(begin
		(define F (unit "SX/export/test/own"))
		(import-unit F SX/export/base:F)
		(generate F (sx-export sx-export-test))))
