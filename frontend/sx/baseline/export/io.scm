# The export of the blocks of a compiled program that make its system calls: sx-baseline-io
(define-library (frontend sx baseline export io)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (frontend sx baseline io) sx-baseline-io)
		(prefix (only (backend object proof export syntax) F) backend/object/proof/export/syntax:))
	(export F)
	(begin
		(define F (unit "frontend/sx/baseline/export/io"))
		(import-unit F backend/object/proof/export/syntax:F)
		# model/linux/io has names io_
		(generate F (sx-export sx-baseline-io "k_" '()))))
