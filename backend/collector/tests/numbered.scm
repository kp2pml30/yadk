# A program is refused if its blocks, numbered from 10, have no words below C
# Usage: numbered.scm TEXT, a text of YAIR
(import (owl toplevel) (ya sys) (bootstrap sx lang sx) (only (frontend sx text read) rd-text) (only (frontend yair text program) yr-program)
	(only (frontend lisp tests runtime) nats) (only (backend collector lower) cg-program))

(define (main sys)
	(let* ((p (cadr (yr-program (cadr (rd-text (nats (bytevector->list (read-file (sys-fs sys) (cadr (command-line sys))))))))))
			(made (λ (c) (cg-program (cons 'room (map number->nat (list c 1048576 65536 1))) p)))
			(blocks (let loop ((l (cadr (made #x10000000))) (n 0)) (if (eq? l 'Nil) n (loop (caddr l) (+ n 1))))))
		(if (and (eq? (made (+ blocks 9)) 'None) (not (eq? (made (+ blocks 10)) 'None))) 0 1)))
