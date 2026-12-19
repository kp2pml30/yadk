# sx-cc-yair with its recursive functions, over the cut export
(define-library (SX cc export rec yair)
	(import (owl toplevel)
		(core file)
		(only (SX export export) sx-export)
		(only (SX cc yair) sx-cc-yair)
		(prefix (only (SX cc export yair) F) SX/cc/export/yair:)
		(prefix (only (SX cc export rec base) F) SX/cc/export/rec/base:))
	(export F)
	(begin
		(define F (unit "SX/cc/export/rec/yair"))
		(import-unit F SX/cc/export/yair:F)
		(import-unit F SX/cc/export/rec/base:F)
		(generate F (sx-export sx-cc-yair "c_" '() 'best))))
