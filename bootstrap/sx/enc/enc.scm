# The MM0 encoding of SX values: nodes, the pilot's symbols, types as least classes, `natv`
(define-library (bootstrap sx enc enc)
	(import (owl toplevel)
		(core file)
		(prefix (only (bootstrap sx enc natv) F) bootstrap/sx/enc/natv:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx/enc/enc"))
		(import-unit F bootstrap/sx/enc/natv:F)))
