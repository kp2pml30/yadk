# The whole compiler's export: sx-cc-yair
(define-library (SX cc full yair)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (SX cc yair) sx-cc-yair)
		(prefix (only (SX cc full base) F) SX/cc/full/base:))
	(export F)
	(begin
		(define F (unit "SX/cc/full/yair"))
		(import-unit F SX/cc/full/base:F)
		(generate F (sx-export sx-cc-yair "c_" '()))))
