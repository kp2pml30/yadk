# The program in the last FILE, which sees the definitions of those before it, as core text on stdout
# Usage: main.scm [--called-lambdas] FILE ..., where the option writes no `#let` but the call of a lambda, for the pass in SX (../push)
(import (owl toplevel) (ya sys) (only (frontend lisp expand program) expand-files) (only (frontend lisp expand print) print-program))

(define (main sys)
	(let* ((fs (sys-fs sys)) (args (cdr (command-line sys))) (called? (and (pair? args) (equal? (car args) "--called-lambdas"))) (names (if called? (cdr args) args)))
		(define (load name)
			(let ((text (read-file-string fs name))) (if text (cons name (string->bytes text)) (error (str "cannot read as UTF-8: " name)))))
		(if (null? names) (error "usage: main.scm [--called-lambdas] FILE ..."))
		(if (write-stdout sys (print-program (expand-files (map load names)) called?)) 0 1)))
