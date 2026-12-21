# Transpiled once from R2.5.1/quote/quote.mm1 at 484fc8db0e75; this is the source
(define-library (example hello quote quote)
	(import (owl toplevel)
		(core file)
		(prefix (only (example hello quote link) F) example/hello/quote/link:))
	(export F)
	(begin
		(define F (unit "example/hello/quote/quote"))
		(import-unit F example/hello/quote/link:F)))
