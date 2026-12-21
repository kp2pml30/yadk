# The export of the backend for big programs: sx-cc-bk-fast
(define-library (bootstrap sx-compiler export bk fast)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (bootstrap sx-compiler src bk fast) sx-cc-bk-fast)
		(only (bootstrap sx-compiler src yair) sx-cc-yair)
		(prefix (only (bootstrap sx-compiler export bk image) F) bootstrap/sx-compiler/export/bk/image:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/export/bk/fast"))
		(import-unit F bootstrap/sx-compiler/export/bk/image:F)
		(generate F (sx-export sx-cc-bk-fast "" (list (cons sx-cc-yair "c_"))))))
