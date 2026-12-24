# ya-elab -I . -I elab backend/wasm/proof/export/mm0.scm [--write]: each export unit's .mm0 against the one the export
# prints, or written
(import (owl toplevel) (ya sys)
	(bootstrap sx export mm0)
	(only (backend wasm code) sx-bw-code)
	(only (backend wasm module) sx-bw-module)
	(only (backend wasm select) sx-bw-select)
	(only (backend wasm image) sx-bw-image))

(define units
	(list
		(list "backend/wasm/proof/export/code.mm0" (list sx-bw-code "" '()))
		(list "backend/wasm/proof/export/module.mm0" (list sx-bw-module "" '()))
		(list "backend/wasm/proof/export/select.mm0" (list sx-bw-select "" '()))
		(list "backend/wasm/proof/export/image.mm0" (list sx-bw-image "" '()))))

(define (main sys)
	(let ((write? (member "--write" (cdr (command-line sys)))) (fs (sys-fs sys)))
		(let loop ((us units) (bad 0))
			(if (null? us)
				(begin (write-stdout sys (string-append "wasm export mm0: " (number->string bad 10) " differ\n")) (if (= bad 0) 0 1))
				(let ((text (sx-export-mm0 sys (car (car us)) (cdr (car us)))))
					(cond
						((not text) (loop (cdr us) (+ bad 1)))
						(write? (write-file-string fs (car (car us)) text) (loop (cdr us) bad))
						((equal? text (read-file-string fs (car (car us)))) (loop (cdr us) bad))
						(else (write-stderr sys (string-append (car (car us)) ": differs from the export\n")) (loop (cdr us) (+ bad 1)))))))))
