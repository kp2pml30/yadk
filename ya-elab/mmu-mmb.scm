# ya-lisp ya-elab/mmu-mmb.scm IN.mmu OUT.mmb [--strip]
# The MMB of an MMU file (out link), for mm0-c: what `mm0-rs compile -s` makes of it up to the index,
# which --strip leaves out. Exit status 1 on an error, 2 on a usage error

(import (mm0 lex) (out mmu) (out link))

(define usage "usage: ya-lisp ya-elab/mmu-mmb.scm IN.mmu OUT.mmb [--strip]\n")

(define (main sys)
	(let ((args (cdr (command-line sys))))
		(if (not (or (= (length args) 2) (and (= (length args) 3) (equal? (caddr args) "--strip"))))
			(begin (write-stderr sys usage) 2)
			(lets ((fs (sys-fs sys)) (in (car args)) (chunks (read-file-chunks fs in))
					(items atoms (if chunks (mmu-read-chunks chunks empty-atoms) (values (string-append "cannot read " in) empty-atoms)))
					(mmb atoms (if (string? items) (values items atoms) (mmb-chunks items atoms (pair? (cddr args))))))
				(cond
					((string? mmb) (write-stderr sys (string-append "error: mmu-mmb: " in ": " mmb "\n")) 1)
					((not (write-file fs (cadr args) mmb)) (delete-file fs (cadr args)) (write-stderr sys (string-append "error: mmu-mmb: cannot write " (cadr args) "\n")) 1)
					(else 0))))))
