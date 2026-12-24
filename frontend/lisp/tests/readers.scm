# The reader of the pushing, ../push/read.scm, against read.mm0 by (frontend lisp source reader): what it takes has to be the same
# datums there, and it may refuse more. On all texts of 1 and 2 octets, all of up to LENGTH octets of `alphabet`, COUNT random ones and FILES
#   readers.scm LENGTH COUNT FILE ...
(import (owl toplevel) (only (frontend lisp source reader) read-text) (only (frontend lisp push read) lps-read))

(define (unnat n) (cond ((= n 0) 'Z) ((even? n) (list 'B0 (unnat (quotient n 2)))) (else (list 'B1 (unnat (quotient n 2))))))
(define (nat n) (cond ((eq? n 'Z) 0) ((eq? (car n) 'B0) (* 2 (nat (cadr n)))) (else (+ 1 (* 2 (nat (cadr n)))))))
(define nats (fold (λ (t n) (put t n (unnat n))) empty (iota 0 1 256)))
# the tuple of a datum of the pushing
(define (names l) (if (pair? l) (ilist 2 (cons 8 (nat (cadr l))) (names (caddr l))) '(0 . 0)))
(define (octets-of l) (if (pair? l) (cons (nat (cadr l)) (octets-of (caddr l))) '()))
(define (tuple d)
	(case (if (pair? d) (car d) d)
		((ldNil) '(0 . 0))
		((ldTrue) '(7 . 0))
		((ldFalse) '(1 . 0))
		((ldInt) (cons 8 (nat (cadr d))))
		((ldNeg) (cons 9 (nat (cadr d))))
		((ldSym) (cons 10 (names (cadr d))))
		((ldBytes) (ilist 4 'seq (octets-of (cadr d))))
		((ldTyped) (ilist 11 (cons 10 (names (cadr d))) (tuple (caddr d))))
		(else (ilist 2 (tuple (cadr d)) (tuple (caddr d))))))
(define (pushed octets)
	(let ((r (lps-read (foldr (λ (c l) (list 'Cons (get nats c #false) l)) 'Nil octets)))) (and (pair? r) (tuple (cadr r)))))
(define (against octets)
	(lets ((a (pushed octets)) (b (read-text octets))) (cond ((not a) (if b 'fewer 'neither)) ((equal? a b) 'same) (else 'wrong))))

(define (octets l) (foldr (λ (x r) (if (string? x) (append (string->bytes x) r) (cons x r))) '() l))
# (HOW PART ...): texts at the ends, a PART is a string or an octet
(define ends
	'((same "") (same " ") (same "#") (same "# ") (same "# x") (same "# x\r1") (same "1 # x") (same "(# x\n)") (neither "(# x") (neither "#x") (same "(#t)") (neither "(.)") (same "(a . b)")
		(same "(a 1 . (b))") (same "(a .(b))") (same "((a . b) . 'c)") (same "'(a . # x\n b # y\n)") (fewer "(a .'b)") (fewer "(a .\"b\")") (neither "(. a)") (neither "(a .)") (neither "(a . b c)")
		(neither "(a . b . c)") (neither "(a . b '") (neither "(a . b 'c)") (neither "(a . b #u8())") (neither "(a . b ())") (neither "#u8(1 . 2)") (neither ". a") (neither "a . b") (neither "('. a)") (neither "(a . b") (neither "(a .") (neither "(a .1)")
		(fewer "...") (neither "-.5") (same "+") (same "-0") (same "-007") (same "+-1") (neither "1a") (neither "1.") (neither "1/2") (neither "+i") (same "+in") (same "+inf") (neither "+inf.0")
		(same "18446744073709551616") (same "-18446744073709551617") (same "340282366920938463463374607431768211456") (neither "'") (same "''a") (neither "(')") (same "'# x\na")
		(neither "\"a") (same "\"a\"\"b\"") (fewer "\"\\n\"") (same "\"# x\"") (neither "(()") (neither "())") (same "()()") (neither 0) (neither 128) (same "\"" 127 "\"") (neither "\"" 128 "\"")
		(fewer "\"λ\"") (fewer "λ") (same "# " 127) (same "# " 0) (neither "# " 128) (neither "# " 255 "\n1") (neither "# " 206) (neither "# " 192 128) (fewer "# λ") (fewer "# λ\n1")
		(same "#t #true #f #false") (same "(#quote a)(#lambda (x) x)(#if a b c)(#letrec () 1)(#seq a b)") (neither "#foo") (neither "#T") (neither "#tt") (neither "#t1")
		(neither "#qoute") (neither "#8") (fewer "#t#f") (fewer "#x-1F") (fewer "#\\a") (fewer "#\"a\"") (fewer "#|a|#") (same "#u8()") (same "#u8( 0 255 -0)x")
		(same "'#u8(1)") (neither "#u8(256)") (neither "#u8(-1)") (neither "#u8(a)") (neither "#u8('1)") (neither "#u8(#u8())") (neither "#u8 ()") (neither "#u8")
		(neither "#u8(1") (neither "#u8[") (neither "#u9()") (neither "#(1)")))

(define alphabet (string->list "a18i+-.'\"()# \ntu/\\"))
(define tokens
	'("a" "b1" "->x" "+" "-" "+a" "-1" "+2" "0" "007" "-0" "340282366920938463463374607431768211456" "#t" "#false" "#if" "#u8(" "#u8(" "#u8(255 0)" "\"\"" "\"a b\"" "\"# '(\"" "\"\n\"" "'" "'" "(" ")" "(" ")" "(" ")" "()"
		"# x\n" "#\n" "# x" "# λ" "#\r" "\"" "+i" "x!" "." "|"))
(define gaps '("" " " "\n" "\r" "\t" "  "))
(define (mix s k) (modulo (+ (* (+ s k 1) 6364136223846793005) 1442695040888963407) 18446744073709551616))
(define (random s)
	(define (pick k l) (list-ref l (modulo (quotient (mix (* s 7919) k) 4294967296) (length l))))
	(string->bytes (fold (λ (t i) (str t (pick (* 2 i) tokens) (pick (+ 1 (* 2 i)) gaps))) "" (iota 0 1 (+ 1 (modulo s 12))))))

(define (main sys)
	(lets ((args (cdr (command-line sys))) (size (string->number (car args) 10)) (count (string->number (cadr args) 10)) (fs (sys-fs sys)))
		(define (tally t l)
			(let ((r (against l))) (if (eq? r 'wrong) (debug-print "wrong: " l)) (put t r (+ 1 (get t r 0)))))
		(define (short n l t) (fold (λ (t c) (let ((l (cons c l))) (if (= n 1) (tally t l) (short (- n 1) l (tally t l))))) t alphabet))
		(define bad (filter (λ (e) (not (eq? (against (octets (cdr e))) (car e)))) ends))
		(define all
			(lets
				((bytes (iota 0 1 256))
					(t (fold (λ (t c) (fold (λ (t d) (tally t (list c d))) (tally t (list c)) bytes)) empty bytes))
					(t (short size '() t))
					(t (fold (λ (t i) (tally t (random i))) t (iota 0 1 count))))
				(fold (λ (t f) (tally t (string->bytes (or (read-file-string fs f) (error "cannot read" f))))) t (cddr args))))
		(for-each (λ (e) (debug-print "not " (car e) ": " (cdr e))) bad)
		(debug-print (length ends) " texts at the ends, and " (map (λ (k) (cons k (get all k 0))) '(same wrong fewer neither)))
		(if (and (null? bad) (= 0 (get all 'wrong 0))) 0 1)))
