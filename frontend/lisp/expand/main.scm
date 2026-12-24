# The program in the last FILE, which sees the definitions of those before it, as core text on stdout
# Usage: main.scm FILE ...
(import (owl toplevel) (ya sys) (only (frontend lisp expand program) expand-files) (only (frontend lisp expand print) print-program))

(define (main sys)
	(let ((fs (sys-fs sys)) (names (cdr (command-line sys))))
		(define (load name)
			(let ((text (read-file-string fs name))) (if text (cons name (string->bytes text)) (error (str "cannot read as UTF-8: " name)))))
		(if (null? names) (error "usage: main.scm FILE ..."))
		(if (write-stdout sys (print-program (expand-files (map load names)))) 0 1)))
