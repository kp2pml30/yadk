# Texts, and the actions of the real world. Behind list.scm

(define (text? x) (and (typed? x) (eq? (type-name x) 'utf8)))
(define (bytevector->list b)
	(let loop ((i (bytevector-length b)) (l '())) (if (= i 0) l (loop (- i 1) (cons (bytevector-u8-ref b (- i 1)) l)))))
(define (string->bytes t) (bytevector->list (inner t)))
# octets that are UTF-8 as a text; nothing looks whether they are
(define (bytes->string l) (typed 'utf8 (list->bytevector l)))

# The octets of an integer in decimal before those of L. All sums are of negative numbers, whose range of small ones is the wider one
(define (decimal n l) (if (< n 0) (cons #\- (decimal-below n l)) (decimal-below (- 0 n) l)))
# those of -N, 8 digits at a time
(define (decimal-below n l)
	(if (< -100000000 n) (digits n (powers n -1 '()) l)
		(decimal-below (quotient n 100000000) (digits (remainder n 100000000) (powers -99999999 -1 '()) l))))
# the powers of 10 that go into N, the biggest one first, from P on
(define (powers n p l)
	(let loop ((k 9) (s p) (r (- n p)))
		(cond ((= k 0) (powers n s (cons p l))) ((< p r) (cons p l)) (else (loop (- k 1) (+ s p) (- r p))))))
(define (digits n ps l)
	(if (null? ps) l
		(let loop ((n n) (d #\0)) (if (< (car ps) n) (cons d (digits n (cdr ps) l)) (loop (- n (car ps)) (+ d 1))))))
# the text of texts and integers side by side
(define (str . xs) (text-of xs))
(define (text-of xs)
	(bytes->string
		(foldr
			(lambda (x l) (cond ((integer? x) (decimal x l)) ((text? x) (append (string->bytes x) l)) (else (error "str: neither a text nor an integer"))))
			'() xs)))

(define (pure x) (typed 'pure x))
(define (bind m f) (typed 'bind (cons m f)))
(define (op tag . xs) (typed 'op (cons tag xs)))
# octets to stdout: `(Ok ())` or `(Err io)`; up to N octets of stdin, none at its end: `(Ok OCTETS)` or `(Err io)`; the end with a message
(define (write octets) (op 'write octets))
(define (read n) (op 'read n))
(define (fail message) (op 'fail message))

# the steps, if the test holds; a macro, as a procedure would make the action also where it does not
(define-syntax when-do (syntax-rules () ((_ test step ...) (if test (do step ...) (pure '())))))
(define (for-each f l) (if (null? l) (pure '()) (do (f (car l)) (for-each f (cdr l)))))
# what an operation gave, or the end of the program
(define (expect what action)
	(do (<- r action) (if (eq? (car r) 'Ok) (pure (cadr r)) (fail (str "cannot " what)))))
# texts and integers to stdout, and `print` ends the line
(define (display . xs) (expect "write" (write (inner (text-of xs)))))
(define (print . xs) (expect "write" (write (inner (text-of (append xs '("\n")))))))
# all octets of stdin, a list
(define read-all
	(let more ((chunks '()))
		(do
			(<- b (expect "read" (read 4096)))
			(if (= (bytevector-length b) 0) (pure (fold (lambda (l c) (append (bytevector->list c) l)) '() chunks)) (more (cons b chunks))))))
