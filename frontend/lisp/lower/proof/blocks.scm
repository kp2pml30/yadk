# The blocks of runtime.yair but the last one, `program`, as terms. frontend/lisp/tests/blocks.scm writes code.scm and blocks.mm0
(define-library (frontend lisp lower proof blocks)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core form) def-text assert-text)
		(only (frontend sx baseline proof blocks) after number-text types-text body-text)
		(only (frontend lisp lower proof code) runtime-code)
		(prefix (only (frontend sx baseline proof blocks) F) frontend/sx/baseline/proof/blocks:))
	(export F block-of after types body body-text number-text runtime-statements)
	(begin
		(define (name n) (string->symbol (str "lzb_" n)))
		# the definitions for the blocks BS, each `(NAME BINDERS SORT FORMULA)`
		(define (runtime-statements bs)
			(let ((ns (iota 0 1 (length bs))))
				(append
					(zip (λ (n b) (list (name n) '() 'class (body-text n (cadr b) #false))) ns bs)
					(list (list 'lz_hasRuntime '((P class)) 'wff
						(let loop ((ns ns) (bs bs))
							(let ((here (str "skv_is P " (number-text (car ns)) " (pr " (types-text (car (car bs))) " " (name (car ns)) ")")))
								(if (null? (cdr ns)) here (str here " /\\ (" (loop (cdr ns) (cdr bs)) ")")))))))))
		(define (add kind name vis text proof) (λ (u) (put u 'decls (cons (list kind name vis text proof) (get u 'decls '())))))
		# (TYPES BODY) of block N, on the host, and their texts
		(define (block-of n) (list-ref runtime-code n))
		(define (types n) (types-text (car (block-of n))))
		(define (body n) (body-text n (cadr (block-of n)) #false))
		(define count (length runtime-code))

		(define F (unit "frontend/lisp/lower/proof/blocks"))
		(import-unit F frontend/sx/baseline/proof/blocks:F)
		(define F (fold (λ (u d) ((add 'def (car d) 'pub (apply def-text d) #false) u)) F (runtime-statements runtime-code)))
		# `lzHas_N`: a program with the runtime has block N
		(define F
			(fold
				(λ (u n)
					(let ((binders '((P class))) (rest (fold (λ (p _) `(Lsyl anr ,p)) 'Lid (iota 0 1 n))))
						((add 'theorem (string->symbol (str "lzHas_" n)) 'local
							(assert-text "theorem" (str "lzHas_" n) binders
								(str "lz_hasRuntime P -> skv_is P " (number-text n) " (pr " (types n) " " (name n) ")"))
							(cons (if (= n (- count 1)) rest `(Lsyl anl ,rest)) binders)) u)))
				F (iota 0 1 count)))
))
