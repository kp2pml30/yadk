# The whole compiler's export, a unit per SX program: sx-cc-base, its recursion included
(define-library (SX cc full base)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (SX cc base) sx-cc-base)
		(prefix (only (bootstrap sx pilot nat) F) bootstrap/sx/pilot/nat:))
	(export F)
	(begin
		(define F (unit "SX/cc/full/base"))
		(import-unit F bootstrap/sx/pilot/nat:F)
		(generate F (sx-export sx-cc-base "" '()))))
