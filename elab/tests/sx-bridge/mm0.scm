# ya-elab -I work -I . -I elab elab/tests/sx-bridge/mm0.scm [--write]: the .mm0 of the bridge's generated units
# against their items, or written
(import (owl toplevel) (ya sys)
	(only (bootstrap sx export mm0) items-mm0)
	(only (bootstrap sx-compiler decode nat eqs) sxn-cases sxl-cases))

(define (one gens) (map (λ (g) (λ (env) (list (g env)))) gens))

(define units
	(list
		(cons "bootstrap/sx-compiler/decode/nat/case.mm0" (λ (sys p) (items-mm0 sys p (one sxn-cases))))
		(cons "bootstrap/sx-compiler/decode/nat/lcase.mm0" (λ (sys p) (items-mm0 sys p (one sxl-cases))))))

(define (main sys)
	(let ((write? (member "--write" (cdr (command-line sys)))) (fs (sys-fs sys)))
		(let loop ((us units) (bad 0))
			(if (null? us)
				(begin (write-stdout sys (string-append "sx-bridge mm0: " (number->string (length units) 10) " units, " (number->string bad 10) " differ\n")) (if (= bad 0) 0 1))
				(let ((text ((cdr (car us)) sys (car (car us)))))
					(cond
						((not text) (loop (cdr us) (+ bad 1)))
						(write? (write-file-string fs (car (car us)) text) (loop (cdr us) bad))
						((equal? text (read-file-string fs (car (car us)))) (loop (cdr us) bad))
						(else (write-stderr sys (string-append (car (car us)) ": differs from the items\n")) (loop (cdr us) (+ bad 1)))))))))
