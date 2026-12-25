# The blocks of the runtime for WASIp1, whose reads and writes take the same operands as those of Linux
(define-library (frontend lisp lower wasip1)
	(import (owl toplevel))
	(export wasip1-calls)
	(begin
		(define (wasip1-calls t)
			(cond
				((pair? t) (cons (wasip1-calls (car t)) (wasip1-calls (cdr t))))
				((eq? t 'bRead) 'bFdRead)
				((eq? t 'bWrite) 'bFdWrite)
				(else t)))))
