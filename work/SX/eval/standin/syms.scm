# The symbols of the pilot's types, made by (SX enc gen): numerals, constructors, distinct heads per type
(define-library (SX eval standin syms)
	(import (owl toplevel)
		(core file)
		(only (SX eval standin gen) sx-symbol-decls sx-sym-ne-decls)
		(prefix (only (SX eval standin node) F) SX/eval/standin/node:))
	(export F pilot-symbols)
	(begin
		(define F (unit "SX/eval/standin/syms"))
		(import-unit F SX/eval/standin/node:F)
		(define pilot-symbols '((Z 0) (B0 1) (B1 1) (Some 1) (None 0) (True 0) (False 0) (Cons 2) (Nil 0) (pair 2)))
		(generate F (λ (env param) (sx-symbol-decls pilot-symbols)))
		(generate F (λ (env param) (sx-sym-ne-decls '((Z B0) (Z B1) (B0 B1) (Some None) (True False) (Cons Nil)))))))
