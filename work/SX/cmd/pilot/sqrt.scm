# The export of sx-sqrt over that of sx-nat, for `ya-prove sx`
(define-library (SX cmd pilot sqrt)
	(import (owl toplevel)
		(core file)
		(only (SX export export) sx-export)
		(only (SX lisp sqrt) sx-sqrt)
		(prefix (only (SX cmd pilot nat) F) SX/cmd/pilot/nat:))
	(export F)
	(begin
		(define F (unit "SX/cmd/pilot/sqrt"))
		(import-unit F SX/cmd/pilot/nat:F)
		(generate F (sx-export sx-sqrt))))
