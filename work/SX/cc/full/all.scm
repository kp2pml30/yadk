# The whole compiler's export, up to c_r34_compile
(define-library (SX cc full all)
	(import (owl toplevel)
		(core file)
		(prefix (only (SX cc full top compile) F) SX/cc/full/top/compile:))
	(export F)
	(begin
		(define F (unit "SX/cc/full/all"))
		(import-unit F SX/cc/full/top/compile:F)))
