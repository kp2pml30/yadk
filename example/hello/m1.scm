# Transpiled once from M-hello.1/compose/m1.mm1 at f3f4c4f670f9; this is the source
(define-library (example hello m1)
	(import (owl toplevel)
		(core file)
		(prefix (only (example hello stdout) F) example/hello/stdout:))
	(export F)
	(begin
		(define F (unit "example/hello/m1"))
		(import-unit F example/hello/stdout:F)))
