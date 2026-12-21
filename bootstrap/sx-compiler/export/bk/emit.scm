# The whole compiler's export: sx-cc-bk-emit
(define-library (bootstrap sx-compiler export bk emit)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (bootstrap sx-compiler src bk emit) sx-cc-bk-emit)
		(prefix (only (bootstrap sx-compiler export wr) F) bootstrap/sx-compiler/export/wr:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/export/bk/emit"))
		(import-unit F bootstrap/sx-compiler/export/wr:F)
		(generate F (sx-export sx-cc-bk-emit "" '()))))
