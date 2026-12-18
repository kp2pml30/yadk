# The MM0 encoding of SX values: nodes, the pilot's symbols, types as least classes, `natv`
(define-library (SX enc enc)
	(import (owl toplevel)
		(core file)
		(prefix (only (SX enc natv) F) SX/enc/natv:))
	(export F)
	(begin
		(define F (unit "SX/enc/enc"))
		(import-unit F SX/enc/natv:F)))
