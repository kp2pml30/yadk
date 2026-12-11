# Transpiled once from R2.2-zf.1b/zf1b.mm1 at b4bcc39179ce; this is the source
(define-library (R2.2-zf.1b zf1b)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.2-zf.1b run milestone) F) R2.2-zf.1b/run/milestone:)
		(prefix (only (R2.2-zf.1b tests tests) F) R2.2-zf.1b/tests/tests:)
		(prefix (only (R2.2-zf.1b tests control) F) R2.2-zf.1b/tests/control:))
	(export F)
	(begin
		(define F (unit "R2.2-zf.1b/zf1b"))
		(import-unit F R2.2-zf.1b/run/milestone:F)
		(import-unit F R2.2-zf.1b/tests/tests:F)
		(import-unit F R2.2-zf.1b/tests/control:F)))
