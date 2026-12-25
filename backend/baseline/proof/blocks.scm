# Blocks of the compiler as terms, from code.scm. backend/baseline/tests/blocks.scm writes that and blocks.mm0
(define-library (backend baseline proof blocks)
	(import (owl toplevel)
		(core file)
		(only (frontend sx baseline proof blocks) body-text)
		(only (backend baseline proof code) baseline-code)
		(prefix (only (frontend sx baseline proof blocks) F) frontend/sx/baseline/proof/blocks:))
	(export F baseline-statements)
	(begin
		# `next-record` as `blb_next_record`, `a+1` as `blb_a_1`
		(define (term-name s) (string-append "blb_" (list->string (map (λ (c) (if (memq c '(#\- #\+)) #\_ c)) (string->list s)))))
		# (NAME FORMULA) of the body of each block of BS
		(define (baseline-statements bs) (map (λ (b) (list (term-name (car b)) (body-text (cadr b) (cadddr b) #false))) bs))
		(define F (unit "backend/baseline/proof/blocks"))
		(import-unit F frontend/sx/baseline/proof/blocks:F)
		(define (add u d) (put u 'decls (cons (list 'def (string->symbol (car d)) 'pub (string-append "def " (car d) ": class = $ " (cadr d) " $;") #false) (get u 'decls '()))))
		(define F (fold add F (baseline-statements baseline-code)))
))
