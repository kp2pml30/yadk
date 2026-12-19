# sx-cc-base with its recursive functions, over the cut export
(define-library (SX cc export rec base)
	(import (owl toplevel)
		(core file)
		(only (SX export export) sx-export)
		(only (SX cc base) sx-cc-base)
		(prefix (only (SX cc export base) F) SX/cc/export/base:)
		(prefix (only (SX cc export rec nat) F) SX/cc/export/rec/nat:))
	(export F)
	(begin
		(define F (unit "SX/cc/export/rec/base"))
		(import-unit F SX/cc/export/base:F)
		(import-unit F SX/cc/export/rec/nat:F)
		(generate F (sx-export sx-cc-base "" '() 'best))))
