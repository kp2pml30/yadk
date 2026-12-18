# The gate's own instances of the generators: long names sharing a prefix, arities 3 and 8
(define-library (SX enc check)
	(import (owl toplevel)
		(core file)
		(only (SX enc gen) sx-symbol-decls sx-sym-ne-decls)
		(prefix (only (SX enc enc) F) SX/enc/enc:))
	(export F)
	(begin
		(define F (unit "SX/enc/check"))
		(import-unit F SX/enc/enc:F)
		(generate F (λ (env param) (sx-symbol-decls '((c-bk-abcdefghijklmnopqrstuvwxy 0) (c-bk-abcdefghijklmnopqrstuvwxz 0)))))
		(generate F (λ (env param) (sx-sym-ne-decls '((c-bk-abcdefghijklmnopqrstuvwxy c-bk-abcdefghijklmnopqrstuvwxz)))))))
