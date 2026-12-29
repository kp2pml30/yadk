# The YAIR text IN, a program with objects, as records of rank 1 for the baseline compiler, with the collector of the text HEAP
# Usage: records.scm IN HEAP OUT
(import (owl toplevel) (ya sys) (only (frontend lisp tests runtime) nats) (only (bootstrap sx lang sx) nat->number) (only (frontend sx text read) rd-text)
	(only (frontend yair text program) yr-program) (only (frontend yair text check) yk-program) (backend baseline tests records) (backend baseline tests heap))

(define (main sys)
	(lets ((args (cdr (command-line sys))) (fs (sys-fs sys)) (d (rd-text (nats (string->bytes (read-file-string fs (car args)))))))
		(if (eq? d 'None) (error "records: no text of datums" (car args)))
		(let ((p (yr-program (cadr d))))
			(if (not (eq? (car p) 'yIs)) (error "records: no program" p))
			(let ((c (yk-program (cadr p)))) (if (not (eq? c 'ykOk)) (error "records: a type" c)))
			(write-file fs (caddr args) (with-heap (heap-records fs (cadr args)) (object-records-of (cadr p)))))
		0))
