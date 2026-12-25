# The blocks of the runtime that call WASIp1
(define-library (frontend lisp lower proof wasip1ops)
	(import (owl toplevel)
		(core file)
		(only (frontend lisp lower proof blocks) types)
		(prefix (only (frontend lisp lower proof platform) F) frontend/lisp/lower/proof/platform:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/wasip1ops"))
		(import-unit F frontend/lisp/lower/proof/platform:F)
		(def F lz_hasWasip1 ((P class)) wff
			(str "skv_is P (Tb1 (Tb0 (Tb1 (Tb1 u2)))) (pr " (types 45) " (lz_getBlock (wasip1_read u4 (Tb1 u2) u1))) /\\ "
				"skv_is P (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 u1))))) (pr " (types 49) " (lz_putBlock (wasip1_write u1 u2 (Tb1 u1))))"))))
