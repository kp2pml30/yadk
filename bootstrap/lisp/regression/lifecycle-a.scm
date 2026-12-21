# bignums, strings and symbols; writes its result to the file named by its argument
(import (ya sys) (ya fasl))
(define (fact n) (if (= n 0) 1 (* n (fact (- n 1)))))
(define (main sys)
	(let ((v (list (fact 200) (string-append "ab" (number->string (expt 7 77))) (map string->symbol '("x" "y")))))
		(if (equal? (fasl-decode (fasl-encode v)) v)
			(if (write-file-string (sys-fs sys) (cadr (command-line sys)) (str v)) 0 1)
			2)))
