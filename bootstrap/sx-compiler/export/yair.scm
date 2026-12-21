# The whole compiler's export: sx-cc-yair
(define-library (bootstrap sx-compiler export yair)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (bootstrap sx-compiler src yair) sx-cc-yair)
		(prefix (only (bootstrap sx-compiler export base) F) bootstrap/sx-compiler/export/base:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/export/yair"))
		(import-unit F bootstrap/sx-compiler/export/base:F)
		(generate F (sx-export sx-cc-yair "c_" '()))))
