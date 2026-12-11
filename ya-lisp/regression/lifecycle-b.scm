# the term store and finite maps; writes its result to the file named by its argument
(import (ya sys) (ya store))
(define (main sys)
	(let ((S (sys-store sys)))
		(let loop ((i 0) (st ((store-start S))) (ff empty))
			(if (= i 2000)
				(if (write-file-string (sys-fs sys) (cadr (command-line sys)) (str (ff->list ff))) 0 1)
				(lets ((t st ((store-lvar S) st (remainder i 97))))
					(loop (+ i 1) st (put ff (remainder (* i i) 101) i)))))))
