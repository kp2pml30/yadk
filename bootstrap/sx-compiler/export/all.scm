# The whole compiler's export, up to c_r34_compile
(define-library (bootstrap sx-compiler export all)
	(import (owl toplevel)
		(core file)
		(prefix (only (bootstrap sx-compiler export top compile) F) bootstrap/sx-compiler/export/top/compile:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/export/all"))
		(import-unit F bootstrap/sx-compiler/export/top/compile:F)))
