# The whole compiler's export: sx-cc-x86
(define-library (SX cc full x86)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (SX cc x86) sx-cc-x86)
		(prefix (only (SX cc full base) F) SX/cc/full/base:))
	(export F)
	(begin
		(define F (unit "SX/cc/full/x86"))
		(import-unit F SX/cc/full/base:F)
		(generate F (sx-export sx-cc-x86 "" '()))))
