# The blocks between 2 items need nothing but the state
(define-library (backend baseline proof safe-next)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof safe) safe-blocks decls-text)
		(prefix (only (backend baseline proof invariant) F) backend/baseline/proof/invariant:)
		(prefix (only (backend baseline proof walk-next) F) backend/baseline/proof/walk-next:))
	(export F mm0)
	(begin
		(define F (unit "backend/baseline/proof/safe-next"))
		(import-unit F backend/baseline/proof/invariant:F)
		(import-unit F backend/baseline/proof/walk-next:F)
		(define F (safe-blocks F (get backend/baseline/proof/walk-next:F 'decls '()) '(ended)))
		(define mm0 (decls-text F '("invariant.mm0" "walk-next.mm0") "Written by `../tests/safe.sh`: these blocks need nothing but the state"))))
