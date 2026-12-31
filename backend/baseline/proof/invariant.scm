# What holds at the start of each block, as definitions made from the tables of shape.scm
(define-library (backend baseline proof invariant)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof safe) invariant-defs decls-text)
		(prefix (only (backend baseline proof state) F) backend/baseline/proof/state:))
	(export F mm0)
	(begin
		(define F (unit "backend/baseline/proof/invariant"))
		(import-unit F backend/baseline/proof/state:F)
		(define F (invariant-defs F '(ended next enter)))
		(define mm0 (decls-text F '("state.mm0") "Written by `../tests/safe.sh` from the tables of shape.scm: what holds at the start of each block"))))
