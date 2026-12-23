# The calls of the lowering of objects
(define-library (bootstrap yair-compiler link lower)
	(import (owl toplevel)
		(core file)
		(only (backend object lower) sx-object-lower)
		(only (bootstrap yair-compiler link gen) yair-link)
		(prefix (only (bootstrap yair-compiler link base) F) bootstrap/yair-compiler/link/base:))
	(export F)
	(begin
		(define F (unit "bootstrap/yair-compiler/link/lower"))
		(import-unit F bootstrap/yair-compiler/link/base:F)
		(generate F (yair-link sx-object-lower))))
