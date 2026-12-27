# ya-elab -I . -I elab frontend/lisp/tests/front.scm OCTETS [--write]: whether ../compiler/frontoctets.mm0 has the records of the runtime as they are in the file
# OCTETS, which ../reader/runtime.scm writes, or writes the definitions
(import (owl toplevel) (ya sys) (only (backend baseline tests records) words) (only (frontend lisp compiler frontoctets) all-words statements-text))

(define path "frontend/lisp/compiler/frontoctets.mm0")
(define text
	(str "import \"frontwords.mm0\";\n"
		"--| Written by `frontend/lisp/tests/front.scm`: `lct_from_N R` is the records of the blocks of `../lower/runtime.yair` from `N` on, and then `R`;\n"
		"--| `lct_file` all of them behind the header, the octets that the compiler gets in front of a text, and `lct_blocks` the program\n"
		statements-text))
(define (main sys)
	(let* ((fs (sys-fs sys)) (args (cdr (command-line sys))) (same? (equal? (words all-words '()) (bytevector->list (read-file fs (car args))))))
		(if (member "--write" args) (write-file-string fs path text))
		(let ((right? (equal? text (read-file-string fs path))))
			(write-stdout sys (str "lisp runtime as octets: " (if same? "the same" "NOT the same") ", as terms: " (if right? "the same" "NOT the same") "\n"))
			(if (and same? right?) 0 1))))
main
