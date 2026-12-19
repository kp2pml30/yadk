# SX cc backend on the frontend's output: `c-p4c-compile` of the blocks and data of the octet example
# (`r34-blocks`, `r34-data ex_mod ws_xArgs fgxm_nine (Tb1 u2)`), the size checks of its tables, and the extent
# refusal. Usage: ya-elab -I work THIS MODULE

(import (owl toplevel) (ya sys) (SX lisp sx) (SX lisp nat) (SX cc base) (SX cc yair) (SX cc top value)
	(SX cc fe walk) (SX cc top data) (SX cc top compile) (SX cc bk layout) (SX cc bk image))

(define (check name got want)
	(if (equal? got want) #t (begin (debug-print "FAIL " name ": got " got ", expected " want) #f)))

(define (n x) (number->nat x))

(define (main sys)
	(lets ((args (command-line sys))
			(m (sx-read-value (read-file-string (sys-fs sys) (list-ref args (- (length args) 1)))))
			(blocks (cadr (r34-blocks m)))
			(data (r34-data m `(SCons ,(n 1) SNil) (n 9) (n 5)))
			(huge (list 'data (cadr data) `(pair (heap cz ,(n (expt 2 31)) Nil) nil)))
			(tot (nat->number (c-p4c-total blocks))))
		(if (and
				(check "total slots" tot 1520)
				(check "blocks" (nat->number (c-bk-nb blocks)) 19)
				(check "slot table" (nat->number (list-len (c-p4c-E cv-eq blocks data))) tot)
				(check "data cells" (nat->number (list-len (c-p4c-DV cv-eq blocks data))) (+ 64 (* 9 32)))
				(check "extent over 2^31" (c-p4c-compile cv-eq blocks huge) 'err)
				(check "ok" (car (c-p4c-compile cv-eq blocks data)) 'ok))
			0
			1)))
