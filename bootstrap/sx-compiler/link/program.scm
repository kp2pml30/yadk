# The calls of the reader's 2nd step
(define-library (bootstrap sx-compiler link program)
	(import (owl toplevel)
		(core file)
		(only (frontend sx source syntax) sx-source)
		(only (frontend sx text program) sx-text-program)
		(only (bootstrap sx-compiler link gen) verified-link)
		(prefix (only (bootstrap sx-compiler link base) F) bootstrap/sx-compiler/link/base:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/link/program"))
		(import-unit F bootstrap/sx-compiler/link/base:F)
		(generate F (verified-link sx-source))
		(generate F (verified-link sx-text-program))))
