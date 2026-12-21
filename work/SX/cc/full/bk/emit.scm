# The whole compiler's export: sx-cc-bk-emit
(define-library (SX cc full bk emit)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (SX cc bk emit) sx-cc-bk-emit)
		(prefix (only (SX cc full wr) F) SX/cc/full/wr:))
	(export F)
	(begin
		(define F (unit "SX/cc/full/bk/emit"))
		(import-unit F SX/cc/full/wr:F)
		(generate F (sx-export sx-cc-bk-emit "" '()))))
