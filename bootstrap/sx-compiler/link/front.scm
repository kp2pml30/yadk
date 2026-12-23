# The calls of the reader's 1st step
(define-library (bootstrap sx-compiler link front)
	(import (owl toplevel)
		(core file)
		(only (frontend sx text datum) sx-datum)
		(only (frontend sx text read) sx-text-read)
		(only (bootstrap sx-compiler link gen) verified-link)
		(prefix (only (bootstrap sx-compiler link base) F) bootstrap/sx-compiler/link/base:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/link/front"))
		(import-unit F bootstrap/sx-compiler/link/base:F)
		(generate F (verified-link sx-datum))
		(generate F (verified-link sx-text-read))))
