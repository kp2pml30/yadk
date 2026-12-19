# sx-cc-x86 with its recursive functions, over the cut export
(define-library (SX cc export rec x86)
	(import (owl toplevel)
		(core file)
		(only (SX export export) sx-export)
		(only (SX cc x86) sx-cc-x86)
		(prefix (only (SX cc export x86) F) SX/cc/export/x86:)
		(prefix (only (SX cc export rec base) F) SX/cc/export/rec/base:))
	(export F)
	(begin
		(define F (unit "SX/cc/export/rec/x86"))
		(import-unit F SX/cc/export/x86:F)
		(import-unit F SX/cc/export/rec/base:F)
		(generate F (sx-export sx-cc-x86 "" '() 'best))))
