# sx-cc-wr with its recursive functions, over the cut export
(define-library (SX cc export rec wr)
	(import (owl toplevel)
		(core file)
		(only (SX export export) sx-export)
		(only (SX cc wr) sx-cc-wr)
		(prefix (only (SX cc export wr) F) SX/cc/export/wr:)
		(prefix (only (SX cc export rec x86) F) SX/cc/export/rec/x86:))
	(export F)
	(begin
		(define F (unit "SX/cc/export/rec/wr"))
		(import-unit F SX/cc/export/wr:F)
		(import-unit F SX/cc/export/rec/x86:F)
		(generate F (sx-export sx-cc-wr "" '() 'best))))
