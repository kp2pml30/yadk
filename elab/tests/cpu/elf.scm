# The ELFs of programs of the bottom subset (model/yair/bottom/syntax.scm), for cpu.py: each datum of LIST is `(OUT BLOCKS)`,
# numbers for Nats, or `(refused BLOCKS)` for one that the backend has to refuse. Exit 0 all done, 1 at the first failure
# Usage: ya-elab -I . THIS LIST

(import (owl toplevel) (ya sys) (bootstrap sx lang sx) (backend amd64-baseline image))

(define (nats x) (cond ((integer? x) (number->nat x)) ((pair? x) (cons (nats (car x)) (nats (cdr x)))) (else x)))
(define (octets l)
	(let loop ((l l) (out '())) (if (eq? l 'Nil) (reverse out) (loop (caddr l) (cons (nat->number (cadr l)) out)))))

(define (main sys)
	(let loop ((jobs (force-ll (read-ll (read-file-string (sys-fs sys) (cadr (command-line sys)))))))
		(if (null? jobs) 0
			(let ((out (car (car jobs))) (r (bl-image (nats (cadr (car jobs))))))
				(cond
					((eq? out 'refused) (if (eq? r 'None) (loop (cdr jobs)) (begin (write-stderr sys "elf: not refused\n") 1)))
					((and (pair? r) (write-file (sys-fs sys) out (octets (cadr r)))) (loop (cdr jobs)))
					(else (write-stderr sys (string-append "elf: refused or not written: " out "\n")) 1))))))
