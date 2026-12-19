# sx-nat with its recursive functions, over the cut export
(define-library (SX cc export rec nat)
	(import (owl toplevel)
		(core file)
		(only (SX export export) sx-export)
		(only (SX lisp nat) sx-nat)
		(prefix (only (SX cc export nat) F) SX/cc/export/nat:)
		(prefix (only (SX export rec) F) SX/export/rec:))
	(export F)
	(begin
		(define F (unit "SX/cc/export/rec/nat"))
		(import-unit F SX/cc/export/nat:F)
		(import-unit F SX/export/rec:F)
		(generate F (sx-export sx-nat "" '() 'best))))
