# c-bk-hi and c-bk-lo exported over the Nat functions
(define-library (SX bridge nat lohi)
	(import (owl toplevel)
		(core file)
		(only (SX export export) sx-export)
		(only (SX bridge nat prog) sx-bk-lohi)
		(prefix (only (SX bridge nat arith) F) SX/bridge/nat/arith:))
	(export F)
	(begin
		(define F (unit "SX/bridge/nat/lohi"))
		(import-unit F SX/bridge/nat/arith:F)
		(generate F (sx-export sx-bk-lohi))))
