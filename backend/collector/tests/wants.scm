# What a text of YAIR writes on the machine with objects for each input DIR/N.in, to DIR/N.want
# Usage: wants.scm TEXT DIR COUNT
(import (owl toplevel) (ya sys) (only (frontend sx text read) rd-text) (only (frontend yair text program) yr-program)
	(only (frontend sx baseline run) yo-run) (only (frontend lisp tests runtime) nats))

(define (main sys)
	(lets ((args (cdr (command-line sys))) (fs (sys-fs sys)) (dir (cadr args))
			(p (cadr (yr-program (cadr (rd-text (nats (bytevector->list (read-file fs (car args))))))))))
		(for-each
			(λ (n)
				(let ((x (yo-run p (bytevector->list (read-file fs (str dir "/" n ".in"))) 4096 (expt 2 40) 0)))
					(if (not (= (car x) 0)) (error "wants: it ends with" (car x)))
					(write-file fs (str dir "/" n ".want") (cadr x))))
			(iota 0 1 (string->number (caddr args) 10)))
		0))
