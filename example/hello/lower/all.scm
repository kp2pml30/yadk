# Transpiled once from R3.2.1/r321.mm1 at 970aedb02225; this is the source
(define-library (example hello lower all)
	(import (owl toplevel)
		(core file)
		(prefix (only (example hello lower main) F) example/hello/lower/main:)
		(prefix (only (example hello lower size) F) example/hello/lower/size:)
		(prefix (only (example hello lower complete) F) example/hello/lower/complete:))
	(export F)
	(begin
		(define F (unit "example/hello/lower/all"))
		(import-unit F example/hello/lower/main:F)
		(import-unit F example/hello/lower/size:F)
		(import-unit F example/hello/lower/complete:F)))
