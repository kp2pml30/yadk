# Whether each (, [ and { of stdin has its end; ends with status 1 and the line of the first that has not

(define-record-type open (open line end) open? (line line-of) (end end-of))
(define (end-for c) (case c ((#\() #\)) ((#\[) #\]) ((#\{) #\}) (else #f)))
(define (end? c) (or (= c #\)) (= c #\]) (= c #\})))
(define (character c) (bytes->string (list c)))

# `(ok N)`, the number of pairs, or `(bad LINE TEXT)`
(define (check l)
	(let loop ((l l) (line 1) (opened '()) (n 0))
		(cond
			((null? l) (if (null? opened) (list 'ok n) (list 'bad (line-of (car opened)) (str "no " (character (end-of (car opened))) " for it"))))
			((= (car l) #\newline) (loop (cdr l) (+ line 1) opened n))
			((end-for (car l)) => (lambda (end) (loop (cdr l) line (cons (open line end) opened) n)))
			((not (end? (car l))) (loop (cdr l) line opened n))
			((and (pair? opened) (= (end-of (car opened)) (car l))) (loop (cdr l) line (cdr opened) (+ n 1)))
			(else (list 'bad line (str "a " (character (car l)) " that ends nothing"))))))

(define main
	(do
		(<- input read-all)
		(let ((r (check input)))
			(if (eq? (car r) 'ok) (print (cadr r) " pairs") (fail (str "line " (cadr r) ": " (caddr r)))))))
