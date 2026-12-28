# The reader and the printer of ../expand against the reader of the meaning, (frontend lisp source reader): random texts that the latter
# takes read the same, and random constants in core text are what they were
# Usage: expand-read.scm SEED COUNT
(import (owl toplevel) (ya sys) (only (frontend lisp source reader) read-text program) (only (frontend lisp source eval) value->int gives)
	(only (frontend lisp expand read) read-datums) (only (frontend lisp expand scope) plain) (only (frontend lisp expand print) print-program))

(define (datum v)
	(case (car v)
		((0) '()) ((1) #false) ((7) #true) ((8 9) (value->int v)) ((2) (cons (datum (cadr v)) (datum (cddr v))))
		((10) (string->symbol (list->string (datum (cdr v))))) ((4) (list->bytevector (cddr v))) (else (utf8->string (datum (cddr v))))))
(define pieces
	'("(" ")" "(" ")" " " " " " " "\n" "'" "`" "," ",@" "." " . " "#" "# c\n" "#|" "|#" "|" "\"" "\"a\\n\"" "\\" "\\x41;" "x" "a" "+" "-" "1" "23" "#x1F" "#t" "#false"
		"#u8(" "256" "#\\a" "#\\space" "#\\(" "#\"" "λ" "inf.0" "nan." "i" "e" "/" "..." "#if" "#seq" ";" "[" "#b10" "|a b|" "\t" "\r" "#\\"))
(define (mix s) (modulo (+ (* s 6364136223846793005) 1442695040888963407) 18446744073709551616))
(define (pick s l) (list-ref l (modulo (quotient (mix s) 4294967296) (length l))))
(define (text s n) (if (= n 0) "" (str (pick s pieces) (text (+ (mix s) 1) (- n 1)))))

(define characters '("a" "b" "." "." "#" "+" "-" "1" "0" "i" "|" "\\" "x" "\"" ";" " " "λ" "é" "'" "(" ")" "," "`" "@" "e" "\n" "\t" "Z" "~" "_" "n" "f" "/" ":" "quote" "if" "inf"))
(define (random s d)
	(define (r k) (mix (+ (mix s) k)))
	(define (letters s n) (if (= n 0) "" (str (pick s characters) (letters (+ (mix s) 1) (- n 1)))))
	(define (word) (letters (r 1) (modulo (quotient (r 2) 65536) 5)))
	(define (sub k) (random (r k) (- d 1)))
	(case (modulo (quotient (r 3) 4294967296) (if (= d 0) 7 14))
		((0 1 2) (string->symbol (word)))
		((3) (word))
		((4) (pick (r 4) (list 0 -1 5 536870911 536870912 -536870912 -100000000000000000000 340282366920938463463374607431768211456)))
		((5) (list->bytevector (map (λ (k) (modulo (quotient (r k) 65536) 256)) (iota 10 1 (+ 10 (modulo (quotient (r 5) 65536) 40))))))
		((6) (pick (r 6) '(#true #false ())))
		((7) (cons (sub 7) (sub 8)))
		(else (map sub (iota 20 1 (+ 20 (modulo (quotient (r 9) 65536) 6)))))))
(define (read-back d)
	(let ((p (program (string->bytes (print-program (list (list 'main (list 'quote d))) #true))))) (if (eq? (car p) 'no) p (list (datum (gives p 100000))))))

(define (main sys)
	(lets ((args (map (λ (a) (string->number a 10)) (cdr (command-line sys)))) (seed (* (car args) 1000003)) (count (cadr args)) (constants (quotient count 10)))
		(let loop ((i 0) (taken 0))
			(if (= i count)
				(begin
					(if (< (* taken 10) count) (error "expand: too few random texts are read:" taken))
					(debug-print "expand: " taken " of " count " random texts are read, and read the same: OK"))
				(lets ((t (text (+ seed i) (+ 1 (modulo i 9)))) (want (read-text (string->bytes t))))
					(if want
						(let ((got (plain (read-datums "random" (string->bytes t)))))
							(if (not (equal? got (datum want))) (error "expand: read differently:" (list t got (datum want))))
							(loop (+ i 1) (+ taken 1)))
						(loop (+ i 1) taken)))))
		(for-each
			(λ (i) (lets ((d (random (+ seed i) 4)) (got (read-back d))) (if (not (equal? got (list d))) (error "expand: a constant is not what it was:" (list d got)))))
			(iota 0 1 constants))
		(debug-print "expand: " constants " random constants are what they were: OK")
		0))
