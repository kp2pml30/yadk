# The symbols of the pilot's types, made by (bootstrap sx enc gen): numerals, constructors, distinct heads per type
(define-library (bootstrap sx enc syms)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx enc gen) sx-symbol-decls sx-sym-ne-decls)
		(prefix (only (bootstrap sx enc node) F) bootstrap/sx/enc/node:))
	(export F pilot-symbols)
	(begin
		(define F (unit "bootstrap/sx/enc/syms"))
		(import-unit F bootstrap/sx/enc/node:F)
		(define pilot-symbols '((Z 0) (B0 1) (B1 1) (Some 1) (None 0) (True 0) (False 0) (Cons 2) (Nil 0) (pair 2)))
		(generate F (λ (env param) (sx-symbol-decls pilot-symbols)))
		(generate F (λ (env param) (sx-sym-ne-decls '((Z B0) (Z B1) (B0 B1) (Some None) (True False) (Cons Nil)))))))
