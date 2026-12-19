# The export of sx-nat over the encoding's types, for `ya-prove sx`
(define-library (SX cmd pilot nat)
	(import (owl toplevel)
		(core file)
		(only (SX export export) sx-export)
		(only (SX lisp nat) sx-nat)
		(prefix (only (SX enc types) F) SX/enc/types:)
		(prefix (only (SX export base) F) SX/export/base:))
	(export F)
	(begin
		(define F (unit "SX/cmd/pilot/nat"))
		(import-unit F SX/enc/types:F)
		(import-unit F SX/export/base:F)
		(generate F (sx-export sx-nat))))
