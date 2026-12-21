# The gate's own instances of the generators: long names sharing a prefix, arities 3 and 8, escaped names
(define-library (bootstrap sx enc check)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx enc gen) sx-symbol-decls sx-sym-ne-decls)
		(prefix (only (bootstrap sx enc enc) F) bootstrap/sx/enc/enc:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx/enc/check"))
		(import-unit F bootstrap/sx/enc/enc:F)
		(generate F (λ (env param) (sx-symbol-decls '((c-bk-abcdefghijklmnopqrstuvwxy 0) (c-bk-abcdefghijklmnopqrstuvwxz 0) (t3 3) (t8 8) (foo? 0) (foo-p 0) (a->b 0) (a-to-b 0)))))
		(generate F (λ (env param) (sx-sym-ne-decls '((c-bk-abcdefghijklmnopqrstuvwxy c-bk-abcdefghijklmnopqrstuvwxz) (foo? foo-p) (a->b a-to-b)))))))
