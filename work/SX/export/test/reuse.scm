# The test programs over the encoding's types: Nat, Option and List are the encoding's
(define-library (SX export test reuse)
	(import (owl toplevel)
		(core file)
		(only (SX export export) sx-export)
		(only (SX export test prog) sx-export-test)
		(prefix (only (SX enc types) F) SX/enc/types:)
		(prefix (only (SX export base) F) SX/export/base:))
	(export F)
	(begin
		(define F (unit "SX/export/test/reuse"))
		(import-unit F SX/enc/types:F)
		(import-unit F SX/export/base:F)
		(generate F (sx-export sx-export-test))))
