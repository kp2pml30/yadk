# The SX pilot: sx-sqrt exported over the pilot's sx-nat
(define-library (bootstrap sx pilot sqrt)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (bootstrap sx lang sqrt) sx-sqrt)
		(prefix (only (bootstrap sx pilot nat) F) bootstrap/sx/pilot/nat:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx/pilot/sqrt"))
		(import-unit F bootstrap/sx/pilot/nat:F)
		(generate F (sx-export sx-sqrt))))
