# The text of a `define-sx` program with its deps, for cmd/sxv.sh: written to OUT, with F as its `main` if given
# Usage: ya-elab -I elab -I . cmd/sxtext.scm FILE.scm NAME OUT [F]
(import (owl toplevel) (ya sys) (frontend sx text join))

(define (main sys)
	(lets ((fs (sys-fs sys)) (args (cdr (command-line sys))))
		(if (not (memv (length args) '(3 4))) (error "usage: sxtext FILE.scm NAME OUT [F]:" args))
		(lets ((file (car args)) (name (string->symbol (cadr args)))
				(text (if (= (length args) 4) (sx-join-main fs '(".") file name (string->symbol (cadddr args))) (sx-join fs '(".") file name))))
			(if (write-file fs (caddr args) text) 0 (error "sxtext: cannot write" (caddr args))))))
