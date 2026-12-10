# distinct terms until the store is full: run on a VM built with a small MAXNODES
(import (ya store))
(define (main sys)
	(let ((S (sys-store sys)))
		(let loop ((i 0) (st ((store-start S))))
			(lets ((t st ((store-lvar S) st i)))
				(loop (+ i 1) st)))))
