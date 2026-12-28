# The ELFs of a text of YAIR by the 2 backends for amd64: DIR/NAME-bootstrap.elf and DIR/NAME-baseline.elf
# Usage: ya-elab -I . THIS TEXT DIR NAME
(import (owl toplevel) (ya sys) (bootstrap sx lang sx) (only (frontend sx source eval) from-list) (only (frontend sx text read) rd-text)
	(only (frontend yair text program) yr-program) (only (frontend yair text check) yk-program) (only (backend object lower) ol-program)
	(only (backend amd64-bootstrap image) ab-image) (only (backend amd64-baseline image) bl-image))

(define (made what r) (if (memq (car r) '(Some yIs)) (cadr r) (error what r)))
(define (main sys)
	(let* ((args (cdr (command-line sys))) (fs (sys-fs sys))
			(text (foldr (λ (c l) (list 'Cons (number->nat c) l)) 'Nil (string->bytes (read-file-string fs (car args)))))
			(p (made "the reader:" (yr-program (made "no datums:" (rd-text text))))) (bs (made "the lowering:" (ol-program p))))
		(if (not (eq? (yk-program p) 'ykOk)) (error "a type:" (yk-program p)))
		(for-each
			(λ (b)
				(write-file fs (string-append (cadr args) "/" (caddr args) "-" (car b) ".elf")
					(map nat->number (from-list (made "the backend:" ((cdr b) bs))))))
			(list (cons "bootstrap" ab-image) (cons "baseline" bl-image)))
		0))
