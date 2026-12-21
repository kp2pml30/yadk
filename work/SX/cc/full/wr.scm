# The whole compiler's export: sx-cc-wr
(define-library (SX cc full wr)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (SX cc wr) sx-cc-wr)
		(prefix (only (SX cc full x86) F) SX/cc/full/x86:))
	(export F)
	(begin
		(define F (unit "SX/cc/full/wr"))
		(import-unit F SX/cc/full/x86:F)
		(generate F (sx-export sx-cc-wr "" '()))))
