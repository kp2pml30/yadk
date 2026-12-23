# The YAIR compiler (bootstrap/yair-compiler/main.scm) in ya-lisp, which says why it refuses a text and where. Untrusted
# Usage: ya-elab -I . cmd/yc.scm TEXT OUT

(import (owl toplevel) (ya sys) (bootstrap sx lang sx) (only (frontend sx source eval) from-list)
	(bootstrap yair-compiler main))

# the octets of a name, whose first one is the highest digit
(define (name-text n)
	(let loop ((n n) (out '())) (if (= n 0) (list->string out) (loop (quotient n 256) (cons (remainder n 256) out)))))
(define (datum d)
	(cond
		((eq? d 'dNil) '())
		((eq? (car d) 'dName) (string->symbol (name-text (nat->number (cadr d)))))
		((eq? (car d) 'dNumber) (nat->number (cadr d)))
		(else (cons (datum (cadr d)) (datum (caddr d))))))

(define (why w)
	(cond
		((eq? w 'whyItem) "not a form that may stand here")
		((eq? w 'whyTwice) "set twice")
		((eq? w 'whyType) "not a type")
		((eq? w 'whyOp) "no such op, or not its operands")
		((eq? w 'whyEnd) "a body has 1 end, at its end")
		(else w)))

(define (main sys)
	(let ((args (cdr (command-line sys))) (fs (sys-fs sys)))
		(let ((r (yc-main (foldr (λ (x r) (list 'Cons (number->nat x) r)) 'Nil (bytevector->list (read-file fs (car args)))))))
			(define (refuse . why) (write-stderr sys (string-append (car args) ": " (apply string-append why) "\n")) 1)
			(cond
				((eq? r 'ycText) (refuse "not a text of datums"))
				((eq? r 'ycImage) (refuse "the backend refuses it"))
				((eq? (car r) 'ok) (write-file fs (cadr args) (map nat->number (from-list (cadr r)))) 0)
				(else (refuse (why (cadr r)) ": " (list->string (render (datum (caddr r)) '()))))))))
