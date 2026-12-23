# The export of the baseline compiler: sx-stack
(define-library (frontend sx baseline export stack)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (frontend sx baseline io) sx-baseline-io)
		(only (frontend sx baseline stack) sx-stack)
		(prefix (only (frontend sx text export source) F) frontend/sx/text/export/source:)
		(prefix (only (frontend sx baseline export stack-io) F) frontend/sx/baseline/export/stack-io:)
		(prefix (only (bootstrap sx-compiler rec pred) F) bootstrap/sx-compiler/rec/pred:))
	(export F)
	(begin
		(define F (unit "frontend/sx/baseline/export/stack"))
		(import-unit F frontend/sx/text/export/source:F)
		(import-unit F frontend/sx/baseline/export/stack-io:F)
		# the decreases by nat-pred of sk-seq and sk-loop
		(import-unit F bootstrap/sx-compiler/rec/pred:F)
		(generate F (sx-export sx-stack "" (list (cons sx-baseline-io "k_"))))))
