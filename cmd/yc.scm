# The YAIR compiler (bootstrap/yair-compiler/main.scm) in ya-lisp, which says why it refuses a text and where. Untrusted
# Usage: ya-elab -I . cmd/yc.scm TEXT OUT

(import (owl toplevel) (ya sys) (bootstrap sx lang sx) (only (frontend sx source eval) from-list)
	(only (frontend sx text read) rd-text) (bootstrap yair-compiler main))

(define reasons
	'(
		(whyItem . "not a form that may stand here") (whyTwice . "a name set twice") (whyType . "not a type")
		(whyOp . "no such op, name or block here, or not the operands of this op") (whyEnd . "a body has 1 end, behind all else")
		(whyLater . "this compiler does not have this op yet") (ykLater . "this compiler does not have this op yet")
		(ykStart . "the first block is the start, and it has no parameters") (ykNames . "more than 4095 names, or 4092 next to objects")
		(ykCodePtr . "no code_ptr in a program with objects") (ykIndex . "a constant above 2^61 - 3 as the index of a slot")
		(ykWidth . "a width is 1 to 64") (ykOctets . "an access is of 1 or 8 octets") (ykConst . "a constant that does not fit its width")
		(ykResize . "int_zext does not narrow, int_trunc does not widen") (ykType . "an operand of another type")
		(ykArgs . "not the arguments that the block takes") (ykNoValue . "an op without a value in a let")
		(ykUnused . "the value of an op needs a let")))
(define (reason w) (cdr (assq w reasons)))

# the octets of a name, whose first one is the highest digit
(define (name-text n)
	(let loop ((n n) (out '())) (if (= n 0) (list->string out) (loop (quotient n 256) (cons (remainder n 256) out)))))
(define (datum d)
	(cond
		((eq? d 'dNil) '())
		((eq? (car d) 'dName) (string->symbol (name-text (nat->number (cadr d)))))
		((eq? (car d) 'dNumber) (nat->number (cadr d)))
		(else (cons (datum (cadr d)) (datum (caddr d))))))
# the block of FORMS and the item in it that are at the place AT, a list of numbers
(define (place forms at)
	(if (null? at) '()
		(let ((block (list-ref (filter (λ (f) (eq? (car f) 'block)) forms) (car at))))
			(let loop ((items (cdddr block)) (at (cdr at)))
				(cond
					((null? at) (list (cadr block) (caddr block)))
					((null? (cdr at)) (list (cadr block) (list-ref items (car at))))
					(else (loop (list-ref (cddr (list-ref items (car at))) (cadr at)) (cddr at))))))))

(define (main sys)
	(lets ((args (cdr (command-line sys))) (fs (sys-fs sys))
			(text (foldr (λ (x r) (list 'Cons (number->nat x) r)) 'Nil (bytevector->list (read-file fs (car args))))) (r (yc-main text)))
		(define (refuse why at)
			(write-stderr sys
				(foldr string-append "\n" (cons (string-append (car args) ": " why) (map (λ (d) (string-append ": " (list->string (render d '())))) at))))
			1)
		(cond
			((eq? r 'ycText) (refuse "not a text of datums" '()))
			((eq? r 'ycLower) (refuse "the lowering of objects does not take it" '()))
			((eq? r 'ycImage) (refuse "the backend does not take it" '()))
			((eq? (car r) 'ok) (write-file fs (cadr args) (map nat->number (from-list (cadr r)))) 0)
			((eq? (car r) 'ycProgram) (refuse (reason (cadr r)) (list (datum (caddr r)))))
			(else (refuse (reason (cadr r)) (place (datum (cadr (rd-text text))) (map nat->number (from-list (caddr r)))))))))
