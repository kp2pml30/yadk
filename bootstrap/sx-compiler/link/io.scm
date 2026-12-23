# The calls of the baseline compiler's input and output
(define-library (bootstrap sx-compiler link io)
	(import (owl toplevel)
		(core file)
		(only (frontend sx baseline io) sx-baseline-io)
		(only (frontend sx baseline stack-io) sx-baseline-stack-io)
		(only (bootstrap sx-compiler link gen) verified-link)
		(prefix (only (bootstrap sx-compiler link base) F) bootstrap/sx-compiler/link/base:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/link/io"))
		(import-unit F bootstrap/sx-compiler/link/base:F)
		(generate F (verified-link sx-baseline-io))
		(generate F (verified-link sx-baseline-stack-io))))
