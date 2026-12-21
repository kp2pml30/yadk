# The whole compiler's export: sx-cc-bk-image
(define-library (bootstrap sx-compiler export bk image)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (bootstrap sx-compiler src bk image) sx-cc-bk-image)
		(only (bootstrap sx-compiler src yair) sx-cc-yair)
		(prefix (only (bootstrap sx-compiler export bk layout) F) bootstrap/sx-compiler/export/bk/layout:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/export/bk/image"))
		(import-unit F bootstrap/sx-compiler/export/bk/layout:F)
		(generate F (sx-export sx-cc-bk-image "" (list (cons sx-cc-yair "c_"))))))
