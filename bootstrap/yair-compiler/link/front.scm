# The calls of the reader of datums
(define-library (bootstrap yair-compiler link front)
	(import (owl toplevel)
		(core file)
		(only (frontend sx text datum) sx-datum)
		(only (frontend sx text read) sx-text-read)
		(only (bootstrap yair-compiler link gen) yair-link)
		(prefix (only (bootstrap yair-compiler link base) F) bootstrap/yair-compiler/link/base:))
	(export F)
	(begin
		(define F (unit "bootstrap/yair-compiler/link/front"))
		(import-unit F bootstrap/yair-compiler/link/base:F)
		(generate F (yair-link sx-datum))
		(generate F (yair-link sx-text-read))))
