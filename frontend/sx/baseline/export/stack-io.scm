# The export of the first blocks of a compiled program: sx-baseline-stack-io
(define-library (frontend sx baseline export stack-io)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (frontend sx baseline io) sx-baseline-io)
		(only (frontend sx baseline stack-io) sx-baseline-stack-io)
		(prefix (only (frontend sx baseline export io) F) frontend/sx/baseline/export/io:))
	(export F)
	(begin
		(define F (unit "frontend/sx/baseline/export/stack-io"))
		(import-unit F frontend/sx/baseline/export/io:F)
		(generate F (sx-export sx-baseline-stack-io "" (list (cons sx-baseline-io "k_"))))))
