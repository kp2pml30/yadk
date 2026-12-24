# The M-YAIR text FILE as YAIR text on stdout
# Usage: main.scm FILE
(import (owl toplevel) (ya sys) (only (frontend lisp expand read) read-datums) (only (frontend myair expand) expand-program blocks-of strip)
	(only (frontend myair print) print-blocks))

(define (main sys)
	(let ((names (cdr (command-line sys))))
		(if (not (= (length names) 1)) (error "usage: main.scm FILE"))
		(let ((text (read-file-string (sys-fs sys) (car names))))
			(if (not text) (error (str "cannot read as UTF-8: " (car names))))
			(lets ((ds (read-datums (car names) (string->bytes text))) (blocks (blocks-of (expand-program ds)))
					(dialects (filter (λ (d) (and (pair? d) (eq? (car d) 'dialect))) (map strip ds))))
				(if (write-stdout sys (string-append (foldr (λ (d r) (string-append (str d) "\n" r)) "" dialects) (print-blocks blocks))) 0 1)))))
