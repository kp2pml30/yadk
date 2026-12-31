# Whether the facts of ../proof/shape-facts.scm hold at the start of each block, by ../proof/shape.scm; called by shape.sh, which gives FACTS the table or #false to infer it
(define-library (backend baseline tests shape)
	(import (owl toplevel) (ya sys)
		(backend baseline proof facts)
		(backend baseline proof shape))
	(export check-shape infer-shape write-calls)
	(begin
		(define str string-append)
		(define units '("next" "places" "numbers" "control"))
		(define (blocks sys) (foldr (λ (u r) (append (walked (read-file-string (sys-fs sys) (str "backend/baseline/proof/walk-" u ".mm0"))) r)) '() units))

		(define (sum->text s)
			(define (atom->text a)
				(cond
					((symbol? a) (symbol->string a))
					((word-atom? a) (str "[" (sum->text (cdr a)) "]"))
					(else (str "(" (symbol->string (car a)) (if (cadr a) (str ":" (number->string (cadr a))) "") (foldr (λ (s r) (str " " (sum->text s) r)) ")" (cddr a))))))
			(foldr
				(λ (p r) (str (if (= 1 (cdr p)) "" (str (number->string (cdr p)) "*")) (atom->text (car p)) (if (equal? r "") "" " + ") r))
				(if (and (= 0 (car s)) (pair? (cdr s))) "" (number->string (car s))) (cdr s)))
		(define (fact->text f)
			(foldr (λ (x r) (str " " (cond ((number? x) (number->string x)) ((not (pair? x)) "?") ((number? (car x)) (sum->text x)) (else (fact->text x))) r)) "" (cons '(0) (cdr f))))
		(define (failures->text names failures)
			(foldr
				(λ (n r) (foldr (λ (f r) (str "shape: " (symbol->string n) ": " (cadr f) ": " (symbol->string (caar f)) (fact->text (car f)) "\n" r)) r (get failures n '())))
				"" names))

		(define (given-of table) (fold (λ (ff b) (put ff (car b) (cdr b))) empty table))
		(define (write-calls sys table)
			(write-stdout sys
				(str "# The procedures, by shape.scm: (NAME OFFSET (BLOCK ...) ((RETURN FACT ...) ...)), see `called` there. **Written by ../tests/shape.sh YA-ELAB --write**\n"
					"(define-library (backend baseline proof shape-calls)\n\t(import (owl toplevel))\n\t(export shape-calls)\n\t(begin\n\t\t(define shape-calls\n\t\t\t'("))
			(for-each (λ (p) (write-stdout sys (str (list->string (render p '())) "\n\t\t\t"))) (cadddr (shape-of (blocks sys) '(next) (given-of table))))
			(write-stdout sys "))))\n")
			0)

		# TABLE is a list of (NAME FACT ...), and CALLS what `write-calls` wrote
		(define (check-shape sys table procedures)
			(lets
				((given (given-of table)) (r (shape-of (blocks sys) '(next) given)) (names (car r)) (bad (failures->text names (caddr r))))
				(write-stdout sys bad)
				(cond
					((not (by-hand-in? given)) (write-stdout sys "shape: the facts by hand are others\n") 1)
					((not (equal? bad "")) 1)
					((not (equal? (render procedures '()) (render (cadddr r) '()))) (write-stdout sys "shape: the procedures are others\n") 1)
					(else
						(write-stdout sys
							(str "shape: " (number->string (length names)) " blocks from the first record to the end, OK. Believed: "
								(foldr (λ (n r) (str n " " r)) "" (append (map car believed) (map symbol->string completes))) "\nshape: rows without a walk:"
								(foldr (λ (n r) (str " " (symbol->string n) r)) "\n" not-walked)))
						0))))
		(define (infer-shape sys)
			(lets ((r (shape-of (blocks sys) '(next) #false)))
				(write-stdout sys
					(str "# What holds at the start of each block, inferred by shape.scm. **Written by ../tests/shape.sh YA-ELAB --write**\n"
						"(define-library (backend baseline proof shape-facts)\n\t(import (owl toplevel))\n\t(export shape-facts)\n\t(begin\n\t\t(define shape-facts\n\t\t\t'("))
				(for-each
					(λ (n)
						(write-stdout sys (str "(" (symbol->string n)))
						(for-each (λ (f) (write-stdout sys (str "\n\t\t\t\t" (list->string (render f '()))))) (get (cadr r) n '()))
						(write-stdout sys ")\n\t\t\t"))
					(car r))
				(write-stdout sys "))))\n")
				0))
))
