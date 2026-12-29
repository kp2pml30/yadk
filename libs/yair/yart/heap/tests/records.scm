# The YAIR text IN, a program with objects, as records of rank 1 for the baseline compiler, with the collector of the text HEAP, or `none`. `wasip1` is for a program with
# that dialect
# Usage: records.scm IN HEAP OUT [wasip1]
(import (owl toplevel) (ya sys) (only (backend baseline tests seal) read-with-seals) (only (backend baseline tests host) wasip1-text wasip1-data)
	(backend baseline tests records) (backend baseline tests heap))

(define (main sys)
	(lets ((args (cdr (command-line sys))) (fs (sys-fs sys)) (in (car args)) (text (read-file-string fs in)) (host? (not (null? (list-tail args 3))))
			(l (object-records-of (if host? (wasip1-data (read-with-seals in (wasip1-text in text))) (read-with-seals in text)))))
		(write-file fs (caddr args) (if (string=? (cadr args) "none") l (with-heap (heap-records fs (cadr args)) l)))
		0))
