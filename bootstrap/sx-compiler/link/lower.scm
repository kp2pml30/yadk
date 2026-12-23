# The calls of the bottom layer
(define-library (bootstrap sx-compiler link lower)
	(import (owl toplevel)
		(core file)
		(only (backend object lower) sx-object-lower)
		(only (bootstrap sx-compiler link gen) verified-link)
		(prefix (only (bootstrap sx-compiler link base) F) bootstrap/sx-compiler/link/base:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/link/lower"))
		(import-unit F bootstrap/sx-compiler/link/base:F)
		(generate F (verified-link sx-object-lower))))
