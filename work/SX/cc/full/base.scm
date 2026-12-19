# The whole compiler's export, a unit per SX program: sx-cc-base, its recursion included
(define-library (SX cc full base)
	(import (owl toplevel)
		(core file)
		(only (SX export export) sx-export)
		(only (SX cc base) sx-cc-base)
		(prefix (only (SX cc pilot nat) F) SX/cc/pilot/nat:))
	(export F)
	(begin
		(define F (unit "SX/cc/full/base"))
		(import-unit F SX/cc/pilot/nat:F)
		(generate F (sx-export sx-cc-base "" '() 'best))))
