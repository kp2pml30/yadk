# The YAIR text IN of rank 0 as records for the baseline compiler, whose output is an ELF for `linux_amd64` and a module for `wasip1`
# Usage: records.scm IN linux_amd64|wasip1 OUT
(import (owl toplevel) (ya sys) (only (bootstrap yair-compiler bottom) yc-lower) (only (backend baseline tests seal) read-with-seals) (backend baseline tests records))

(define (main sys)
	(lets ((args (cdr (command-line sys))) (fs (sys-fs sys)) (in (car args)) (p (yc-lower (read-with-seals in (read-file-string fs in)))))
		(if (eq? p 'None) (error "records: refused by the lowering" in))
		(let ((l (records-of (cadr p))))
			(write-file fs (caddr args) (if (string=? (cadr args) "wasip1") (append (take l 24) (cons 3 (list-tail l 25))) l)))
		0))
