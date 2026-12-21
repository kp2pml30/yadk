# distinct terms until the store is full: run on a VM built with a small MAXNODES
(import (ya store))
(define (main sys)
	(let ((S c-store))
		(let loop ((i 0) (st ((store-new S))))
			(lets ((t st ((store-lvar S) st i)))
				(loop (+ i 1) st)))))
