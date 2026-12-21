# SX cc backend on the frontend's output: `c-p4c-compile` of the blocks and data of the octet example
# (`r34-blocks`, `r34-data ex_mod ws_xArgs fgxm_nine (Tb1 u2)`), the size checks of its tables, and the extent
# and reservation refusals. Usage: ya-elab -I work -I . THIS MODULE

(import (owl toplevel) (ya sys) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (bootstrap sx-compiler src yair) (bootstrap sx-compiler src top value)
	(bootstrap sx-compiler src fe walk) (bootstrap sx-compiler src top data) (bootstrap sx-compiler src top compile) (bootstrap sx-compiler src bk layout) (bootstrap sx-compiler src bk image))

(define (check name got want)
	(if (equal? got want) #t (begin (debug-print "FAIL " name ": got " got ", expected " want) #f)))

(define (n x) (number->nat x))

(define (main sys)
	(lets ((args (command-line sys))
			(m (sx-read-value (read-file-string (sys-fs sys) (list-ref args (- (length args) 1)))))
			(blocks (cadr (r34-blocks m)))
			(data (r34-data m `(SCons ,(n 1) SNil) (n 9) (n 5)))
			(heap (λ (len mx) (list 'data (cadr data) `(pair (heap cz ,(n len) ,(n mx) Nil) nil))))
			(tot (nat->number (c-p4c-total blocks))))
		(if (and
				(check "total slots" tot 1541)
				(check "blocks" (nat->number (c-bk-nb blocks)) 19)
				(check "slot table" (nat->number (list-len (c-p4c-E cv-eq blocks data))) tot)
				(check "data cells" (nat->number (list-len (c-p4c-DV cv-eq blocks data))) (+ 64 (* 9 32)))
				(check "extent over 2^31" (c-p4c-compile cv-eq blocks (heap (expt 2 31) (expt 2 31))) 'err)
				(check "reservation below the extent" (c-p4c-compile cv-eq blocks (heap 16 8)) 'err)
				(check "reservation the extent" (car (c-p4c-compile cv-eq blocks (heap 16 16))) 'ok)
				(check "reservation past 2^64" (c-p4c-compile cv-eq blocks (heap 16 (expt 2 64))) 'err)
				(check "reservation" (car (c-p4c-compile cv-eq blocks (heap 16 (expt 2 63)))) 'ok)
				(check "ok" (car (c-p4c-compile cv-eq blocks data)) 'ok))
			0
			1)))
