# Transpiled once from M-hello.1/compose/m1.mm1 at f3f4c4f670f9; this is the source
(define-library (M-hello.1 compose m1)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (M-hello.1 compose stdout) F) M-hello.1/compose/stdout:))
	(export F)
	(begin
		(define F (unit "M-hello.1/compose/m1"))
		(import-unit F M-hello.1/compose/stdout:F)))
