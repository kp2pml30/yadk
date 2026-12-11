(import (owl toplevel))

(define (check-length n)
	(let* ((s (make-string n #\a))
			(copy (list->string (string->list s)))
			(different (string-append (make-string (- n 1) #\a) "b")))
		(for-each
			(λ (cmp)
				(unless (and (cmp s copy) (cmp copy s) (not (cmp s different)))
					(error "string equality at length " n)))
			(list string=? equal?))))

(define (main sys)
	(for-each check-length '(4095 4096 4097 100000))
	0)
