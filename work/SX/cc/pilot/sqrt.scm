# The SX pilot: sx-sqrt exported over the pilot's sx-nat
(define-library (SX cc pilot sqrt)
	(import (owl toplevel)
		(core file)
		(only (SX export export) sx-export)
		(only (SX lisp sqrt) sx-sqrt)
		(prefix (only (SX cc pilot nat) F) SX/cc/pilot/nat:))
	(export F)
	(begin
		(define F (unit "SX/cc/pilot/sqrt"))
		(import-unit F SX/cc/pilot/nat:F)
		(generate F (sx-export sx-sqrt))))
