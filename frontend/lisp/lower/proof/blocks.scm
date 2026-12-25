# The blocks of runtime.yair but the last one, `program`, as terms. frontend/lisp/tests/blocks.scm writes code.scm and blocks.mm0
(define-library (frontend lisp lower proof blocks)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core form) def-text assert-text)
		(only (frontend sx baseline proof blocks) after number-text types-text body-text)
		(only (frontend lisp lower proof code) runtime-code)
		(prefix (only (frontend sx baseline proof blocks) F) frontend/sx/baseline/proof/blocks:))
	(export F block-of after types body body-text number-text sx-number runtime-statements platform-blocks shared-blocks)
	(begin
		(define (name n) (string->symbol (str "lzb_" n)))
		# the number N of SX
		(define (sx-number n) (if (= n 0) '(sx_Z) (list (if (even? n) 'sx_B0 'sx_B1) (sx-number (quotient n 2)))))
		# `get` and `put`, the blocks with an op of the platform, and the others of COUNT blocks
		(define platform-blocks '(45 49))
		(define (shared-blocks count) (filter (λ (n) (not (memq n platform-blocks))) (iota 0 1 count)))
		# the definitions for the blocks BS, each `(NAME BINDERS SORT FORMULA)`
		(define (runtime-statements bs)
			(let
				((has (λ (what ns)
					(list what '((P class)) 'wff
						(let loop ((ns ns))
							(let ((here (str "skv_is P " (number-text (car ns)) " (pr " (types-text (car (list-ref bs (car ns)))) " " (name (car ns)) ")")))
								(if (null? (cdr ns)) here (str here " /\\ (" (loop (cdr ns)) ")"))))))))
				(append
					(zip (λ (n b) (list (name n) '() 'class (body-text n (cadr b) #false))) (iota 0 1 (length bs)) bs)
					(list (list 'lz_runtimeBlocks '() 'class (number-text (length bs))) (list 'lz_runtimeLen '() 'class (str (sx-number (length bs))))
						(has 'lz_hasRuntime (shared-blocks (length bs))) (has 'lz_hasLinux platform-blocks)))))
		(define (add kind name vis text proof) (λ (u) (put u 'decls (cons (list kind name vis text proof) (get u 'decls '())))))
		# (TYPES BODY) of block N, on the host, and their texts
		(define (block-of n) (list-ref runtime-code n))
		(define (types n) (types-text (car (block-of n))))
		(define (body n) (body-text n (cadr (block-of n)) #false))
		(define count (length runtime-code))

		(define F (unit "frontend/lisp/lower/proof/blocks"))
		(import-unit F frontend/sx/baseline/proof/blocks:F)
		(define F (fold (λ (u d) ((add 'def (car d) 'pub (apply def-text d) #false) u)) F (runtime-statements runtime-code)))
		# `lzHas_N`: a program with the runtime has block N, or one with the runtime of Linux
		(define (with-has u has ns)
			(let loop ((u u) (ns ns) (rest 'Lid))
				(if (null? ns) u
					(let ((n (car ns)) (binders '((P class))))
						(loop
							((add 'theorem (string->symbol (str "lzHas_" n)) 'local
								(assert-text "theorem" (str "lzHas_" n) binders
									(str has " P -> skv_is P " (number-text n) " (pr " (types n) " " (name n) ")"))
								(cons (if (null? (cdr ns)) rest `(Lsyl anl ,rest)) binders)) u)
							(cdr ns) `(Lsyl anr ,rest))))))
		(define F (with-has (with-has F "lz_hasRuntime" (shared-blocks count)) "lz_hasLinux" platform-blocks))
))
