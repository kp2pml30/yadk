# The procedures on texts; positions and lengths count octets
(define (truths . bs) (foldr (lambda (b s) (str (if b " yes" " no") s)) "" bs))
(define (all-chars t) (string-foldr cons '() t))
(define (backwards t) (string-fold (lambda (l c) (cons c l)) '() t))
(define (row t) (print "[" t "] " (string-length t) " " (str-list (all-chars t)) (truths (equal? (reverse (all-chars t)) (backwards t)) (string=? (string-map (lambda (c) c) t) t) (string=? (bytes->string (string->bytes t)) t))))
(define (str-list l) (foldr (lambda (n s) (str n " " s)) "" l))
# the texts of N times T side by side
(define (times n t) (let loop ((n n) (l '())) (if (= n 0) (apply-all l) (loop (- n 1) (cons t l)))))
(define (apply-all l) (foldr string-append "" l))
# for the first and last code points of each length, and next to the surrogates, the octets of 1 character
(define borders '(0 1 127 128 2047 2048 55295 57344 65535 65536 1114111))
(define (of-char c) (string-map (lambda (_) c) "a"))

(define main
	(do
		(row "")
		(row "abc")
		(row "aé€𐍈z")
		(for-each (lambda (c) (print c ": " (str-list (string->bytes (of-char c))) (truths (equal? (all-chars (of-char c)) (list c)) (utf8? (string->bytes (of-char c)))))) borders)
		(print (str-list (list (string-ref "abc" 0) (string-ref "abc" 2) (string-ref "é" 0) (string-ref "é" 1))))
		(let ((t "aé€𐍈z"))
			(do
				(print "[" (substring t 0 0) "][" (substring t 11 11) "][" (substring t 0 11) "][" (substring t 1 3) "][" (substring t 3 6) "][" (substring t 6 10) "][" (substring t 1 10) "]")
				(print "[" (string-append) "][" (string-append "a") "][" (string-append "" "") "][" (string-append "é" "" "€" "𐍈") "]")
				(print "[" (string-map (lambda (c) (if (= c #\a) 66376 (if (= c 66376) #\a (+ c 1)))) t) "]")))
		(print (truths (string=? "" "") (string=? "é" "é") (string=? "a" "b") (string=? "a" "ab") (string=? "ab" "a") (string=? "a" "a" "a") (string=? "a" "a" "b") (string=? "a" "b" "b")))
		(print (truths (equal? "ab" (string-append "a" "b")) (eq? (string->symbol (string-append "a" "b")) 'ab) (string=? (symbol->string 'ab) (substring "xabx" 1 3))))
		(let ((t (times 500 "aé€𐍈")))
			(print (string-length t) " " (string-fold (lambda (n c) (+ n 1)) 0 t) " " (string-foldr (lambda (c n) (+ n c)) 0 t)
				(truths (string=? t (string-map (lambda (c) c) t)) (string=? (substring t 4990 5000) "aé€𐍈"))))))
