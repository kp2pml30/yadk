# sx-cc-bk-emit with its recursive functions, over the cut export
(define-library (SX cc export rec bk emit)
	(import (owl toplevel)
		(core file)
		(only (SX export export) sx-export)
		(only (SX cc bk emit) sx-cc-bk-emit)
		(prefix (only (SX cc export bk emit) F) SX/cc/export/bk/emit:)
		(prefix (only (SX cc export rec wr) F) SX/cc/export/rec/wr:))
	(export F)
	(begin
		(define F (unit "SX/cc/export/rec/bk/emit"))
		(import-unit F SX/cc/export/bk/emit:F)
		(import-unit F SX/cc/export/rec/wr:F)
		(generate F (sx-export sx-cc-bk-emit "" '() 'best))))
