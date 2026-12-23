# The calls of the baseline compiler
(define-library (bootstrap sx-compiler link stack)
	(import (owl toplevel)
		(core file)
		(only (frontend sx baseline stack) sx-stack)
		(only (bootstrap sx-compiler link gen) verified-link)
		(prefix (only (bootstrap sx-compiler link io) F) bootstrap/sx-compiler/link/io:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/link/stack"))
		(import-unit F bootstrap/sx-compiler/link/io:F)
		(generate F (verified-link sx-stack))))
