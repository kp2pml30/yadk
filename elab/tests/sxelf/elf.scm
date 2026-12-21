# The ELFs of programs of the bottom subset (model/yair/bottom/syntax.scm), for cpu.py: each datum of LIST is `(OUT BLOCKS)`,
# numbers for Nats. Exit 0 all written, 1 at the first failure
# Usage: ya-elab -I . THIS LIST

(import (owl toplevel) (ya sys) (bootstrap sx lang sx) (backend amd64-bootstrap image))

(define (nats x) (cond ((integer? x) (number->nat x)) ((pair? x) (cons (nats (car x)) (nats (cdr x)))) (else x)))
(define (octets l)
	(let loop ((l l) (out '())) (if (eq? l 'Nil) (reverse out) (loop (caddr l) (cons (nat->number (cadr l)) out)))))

(define (main sys)
	(let loop ((jobs (force-ll (read-ll (read-file-string (sys-fs sys) (cadr (command-line sys)))))))
		(if (null? jobs) 0
			(let ((r (ab-image (nats (cadr (car jobs))))))
				(if (and (pair? r) (write-file (sys-fs sys) (car (car jobs)) (octets (cadr r))))
					(loop (cdr jobs))
					(begin (write-stderr sys (string-append "elf: refused or not written: " (car (car jobs)) "\n")) 1))))))
