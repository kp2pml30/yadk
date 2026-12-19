# c-bk-hi and c-bk-lo over the Nat functions: the compiler's emit export itself, so they are declared once
(define-library (SX bridge nat lohi)
	(import (owl toplevel)
		(core file)
		(prefix (only (SX bridge nat arith) F) SX/bridge/nat/arith:)
		(prefix (only (SX cc full bk emit) F) SX/cc/full/bk/emit:))
	(export F)
	(begin
		(define F (unit "SX/bridge/nat/lohi"))
		(import-unit F SX/bridge/nat/arith:F)
		(import-unit F SX/cc/full/bk/emit:F)))
