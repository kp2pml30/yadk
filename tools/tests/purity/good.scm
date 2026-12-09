(import (only (owl syscall) error) (except (scheme base) set! call/cc) (only (except (owl list) map) fold))
# After (scheme base), whose define-record-type is a failing stub
(import (only (owl core) define-record-type) (tools driver))

# Comments, strings and quoted data mention removed names: set! eval call/cc
; (set! x 1)
#| (eval x) #| nested (call/cc k) |# |#
(define text "(set! x 1) ; eval")
(define verbatim #"(vector-set! v 0 1) \ eval")
(define chars (list #\( #\; #\) #\|))
(define quoted '(set! (eval x) #(call/cc) . print))
(define numbers (list 1.5 -1/2 '.symbol #x10 #t #false))
(define pair '(a . b))
(define vec #(1 2 3))
(define-record-type point (make-point x y) point? (x point-x) (y point-y))

(define (sample x)
	`(set! ,(+ x 1) `(eval ,x ,,x) #(,x display)))

(define-syntax twice
	(syntax-rules ()
		((_ x) (+ x x))))

(define-syntax keyword
	(syntax-rules (force)
		((_ force set!) 'set!)))

(define (tail first . rest) rest)

(define (main)
	(let ((args (cddr (command-line))))
		(for-each (lambda (a) (print a)) args)
		(print-error (string-append "ok" ""))
		(exit (twice 0))))

(main)
