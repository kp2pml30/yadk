# Symbols made at run time against those of the program; strings.sh has the runs
(define (truths . bs) (foldr (lambda (b s) (str (if b " yes" " no") s)) "" bs))
# another text with the octets of T
(define (again t) (bytes->string (string->bytes t)))
(define (made t) (string->symbol (again t)))
(define (kind s) (case s ((abc utf8) "known") ((none) "reason") (else "other")))
(define (row t s) (print "[" (symbol->string s) "]" (truths (eq? (made t) s) (eqv? (made t) (made t)) (equal? (symbol->string (made t)) t) (symbol? (made t))) " " (kind (made t))))

# N symbols, and whether each is found again behind them and is the only one with its name
(define (many n) (let loop ((i n) (l '())) (if (= i 0) l (loop (- i 1) (cons (made (str "s" i)) l)))))
(define (found? l i) (or (null? l) (and (eq? (car l) (made (str "s" i))) (not (eq? (car l) (made (str "s" (+ i 1))))) (found? (cdr l) (+ i 1)))))

(define main
	(do
		(row "abc" 'abc)
		(row "utf8" 'utf8)
		(row "none" 'none)
		(row "" (made ""))
		(row "λ𐍈 (" (made "λ𐍈 ("))
		(row "abcdefgh" 'abcdefgh)
		(row "abcdefghi" 'abcdefghi)
		(print (truths (eq? (made "abd") 'abc) (eq? (made "ab") 'abc) (eq? 'abc "abc") (eq? (made "") '()) (symbol? "abc") (equal? '(a (abc)) (list 'a (list (made "abc"))))))
		# the runtime knows a type, an action, an operation and a reason by the name
		(print (typed (made "utf8") (inner "a text")))
		(<- r (typed (made "bind") (cons (typed (made "op") (list (made "write") (inner "an action\n"))) (lambda (r) (typed (made "pure") r)))))
		(print (truths (eq? (car r) (made "Ok"))))
		(<- r (read-file "/there/is/no/such/file"))
		(print (truths (eq? (car r) (made "Err")) (or (eq? (cadr r) (made "none")) (eq? (cadr r) (made "denied")) (eq? (cadr r) (made "io")))))
		(print (truths (found? (many 3000) 1)))
		(row "abc" 'abc)))
