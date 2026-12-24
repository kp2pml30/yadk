# ya-elab -I . -I elab bootstrap/yair-compiler/mm0.scm [--write]: the .mm0 of each unit of exports and links against what its
# generators print, or written
(import (owl toplevel) (ya sys) (only (bootstrap sx export mm0) items-mm0) (only (bootstrap sx export export) sx-export)
	(only (frontend yair text bottom) sx-yair-low) (only (frontend yair text program) sx-yair-program)
	(only (frontend yair text check) sx-yair-check) (only (bootstrap yair-compiler bottom) sx-yair-lower)
	(only (bootstrap yair-compiler main) sx-yair-compiler) (only (bootstrap yair-compiler link gen) link-yair yair-main yair-link))

(define units
	(list (list "frontend/yair/text/export/bottom.mm0" (sx-export sx-yair-low "" '()))
		(list "frontend/yair/text/export/program.mm0" (sx-export sx-yair-program "" '()))
		(list "frontend/yair/text/export/check.mm0" (sx-export sx-yair-check "" '()))
		(list "bootstrap/yair-compiler/export-bottom.mm0" (sx-export sx-yair-lower "" '()))
		(list "bootstrap/yair-compiler/export.mm0"(sx-export sx-yair-compiler "" '()))
		# the units between these have no public statements
		(list "bootstrap/yair-compiler/link/base.mm0" yair-main (yair-link 'base))
		(list "bootstrap/yair-compiler/link/main.mm0" (yair-link sx-yair-lower) (yair-link sx-yair-compiler) (yair-link link-yair) (yair-link 'main))))

(define (main sys)
	(let ((write? (member "--write" (cdr (command-line sys)))) (fs (sys-fs sys)))
		(let loop ((us units) (bad 0))
			(if (null? us)
				(begin (write-stdout sys (string-append "yair mm0: " (number->string bad 10) " differ\n")) (if (= bad 0) 0 1))
				(let ((text (items-mm0 sys (car (car us)) (map (λ (g) (λ (env) (g env #f))) (cdr (car us))))))
					(cond
						((not text) (loop (cdr us) (+ bad 1)))
						(write? (write-file-string fs (car (car us)) text) (loop (cdr us) bad))
						((equal? text (read-file-string fs (car (car us)))) (loop (cdr us) bad))
						(else (write-stderr sys (string-append (car (car us)) ": differs from its generators\n")) (loop (cdr us) (+ bad 1)))))))))
