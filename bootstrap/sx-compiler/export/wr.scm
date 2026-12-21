# The whole compiler's export: sx-cc-wr
(define-library (bootstrap sx-compiler export wr)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (bootstrap sx-compiler src wr) sx-cc-wr)
		(prefix (only (bootstrap sx-compiler export x86) F) bootstrap/sx-compiler/export/x86:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/export/wr"))
		(import-unit F bootstrap/sx-compiler/export/x86:F)
		(generate F (sx-export sx-cc-wr "" '()))))
