# The test programs over the encoding's types: Nat, Option and List are the encoding's
(define-library (bootstrap sx export test reuse)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (bootstrap sx export test prog) sx-export-test)
		(prefix (only (bootstrap sx enc types) F) bootstrap/sx/enc/types:)
		(prefix (only (bootstrap sx export base) F) bootstrap/sx/export/base:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx/export/test/reuse"))
		(import-unit F bootstrap/sx/enc/types:F)
		(import-unit F bootstrap/sx/export/base:F)
		(generate F (sx-export sx-export-test))))
