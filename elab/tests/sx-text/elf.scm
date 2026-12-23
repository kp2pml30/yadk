# The compiler of texts (bootstrap/sx-compiler/src/sx/verified.scm) in ya-lisp: writes OUT.sx, the text of a program with its
# deps and a `main` that is F, and OUT.elf, what the compiler makes of it
# Usage: ya-elab -I . THIS FILE NAME F OUT [text]: NAME is a `define-sx` in FILE; `text` for no ELF

(import (owl toplevel) (ya sys) (bootstrap sx lang sx) (bootstrap sx-compiler src sx verified) (frontend sx source eval)
	(frontend sx text join))

(define (main sys)
	(lets ((args (cdr (command-line sys))) (out (list-ref args 3))
			(text (sx-join-main (sys-fs sys) '(".") (car args) (string->symbol (cadr args)) (string->symbol (caddr args)))))
		(write-file (sys-fs sys) (string-append out ".sx") text)
		(if (= (length args) 5) 0
			(let ((r (sxv-main (foldr (λ (x r) (list 'Cons (number->nat x) r)) 'Nil text))))
				(if (eq? r 'err) (error "sx-text: refused:" (cadr args)))
				(write-file (sys-fs sys) (string-append out ".elf") (map nat->number (from-list (cadr r))))
				0))))
