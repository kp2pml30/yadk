# Transpiled once from R3.1.1/stage/R2.2-zf.1b/zf1b.mm1 at 2b1af38; this is the source
(define-library (R3.1.1 stage R2.2-zf.1b zf1b)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.1 stage R2.2-zf.1b run milestone) F) R3.1.1/stage/R2.2-zf.1b/run/milestone:)
		(prefix (only (R3.1.1 stage R2.2-zf.1b tests tests) F) R3.1.1/stage/R2.2-zf.1b/tests/tests:)
		(prefix (only (R3.1.1 stage R2.2-zf.1b tests control) F) R3.1.1/stage/R2.2-zf.1b/tests/control:))
	(export F)
	(begin
		(define F (unit "R3.1.1/stage/R2.2-zf.1b/zf1b"))
		(import-unit F R3.1.1/stage/R2.2-zf.1b/run/milestone:F)
		(import-unit F R3.1.1/stage/R2.2-zf.1b/tests/tests:F)
		(import-unit F R3.1.1/stage/R2.2-zf.1b/tests/control:F)))
