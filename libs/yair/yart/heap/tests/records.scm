# The YAIR text IN, a program with objects, as records of rank 1 for the baseline compiler, with the collector of the text HEAP, or `none`
# Usage: records.scm IN HEAP OUT
(import (owl toplevel) (ya sys) (only (backend baseline tests seal) read-with-seals) (backend baseline tests records) (backend baseline tests heap))

(define (main sys)
	(lets ((args (cdr (command-line sys))) (fs (sys-fs sys)) (l (object-records-of (read-with-seals (car args) (read-file-string fs (car args))))))
		(write-file fs (caddr args) (if (string=? (cadr args) "none") l (with-heap (heap-records fs (cadr args)) l)))
		0))
