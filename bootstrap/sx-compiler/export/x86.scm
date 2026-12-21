# The whole compiler's export: sx-cc-x86
(define-library (bootstrap sx-compiler export x86)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (bootstrap sx-compiler src x86) sx-cc-x86)
		(prefix (only (bootstrap sx-compiler export base) F) bootstrap/sx-compiler/export/base:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/export/x86"))
		(import-unit F bootstrap/sx-compiler/export/base:F)
		(generate F (sx-export sx-cc-x86 "" '()))))
