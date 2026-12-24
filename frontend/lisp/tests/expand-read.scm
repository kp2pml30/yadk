# The reader of ../expand against that of the meaning, (frontend lisp source reader), on random texts: what the latter takes reads the same
# Usage: expand-read.scm SEED COUNT
(import (owl toplevel) (ya sys) (only (frontend lisp source reader) read-text) (only (frontend lisp source eval) value->int)
	(only (frontend lisp expand read) read-datums) (only (frontend lisp expand scope) plain))

(define (datum v)
	(case (car v)
		((0) '()) ((1) #false) ((7) #true) ((8 9) (value->int v)) ((2) (cons (datum (cadr v)) (datum (cddr v))))
		((10) (string->symbol (list->string (datum (cdr v))))) ((4) (list->bytevector (cddr v))) (else (utf8->string (datum (cddr v))))))
(define pieces
	'("(" ")" "(" ")" " " " " " " "\n" "'" "`" "," ",@" "." " . " "#" "# c\n" "#|" "|#" "|" "\"" "\"a\\n\"" "\\" "\\x41;" "x" "a" "+" "-" "1" "23" "#x1F" "#t" "#false"
		"#u8(" "256" "#\\a" "#\\space" "#\\(" "#\"" "λ" "inf.0" "nan." "i" "e" "/" "..." "#if" "#seq" ";" "[" "#b10" "|a b|" "\t" "\r" "#\\"))
(define (mix s) (modulo (+ (* s 6364136223846793005) 1442695040888963407) 18446744073709551616))
(define (text s n)
	(if (= n 0) "" (let ((q (mix s))) (str (list-ref pieces (modulo (quotient q 4294967296) (length pieces))) (text (+ q 1) (- n 1))))))

(define (main sys)
	(lets ((args (map (λ (a) (string->number a 10)) (cdr (command-line sys)))) (count (cadr args)))
		(let loop ((i 0) (taken 0))
			(if (= i count) (debug-print "expand: " taken " of " count " random texts are read, and read the same: OK")
				(lets ((t (text (+ (* (car args) 1000003) i) (+ 1 (modulo i 9)))) (want (read-text (string->bytes t))))
					(if want
						(let ((got (plain (read-datums "random" (string->bytes t)))))
							(if (not (equal? got (datum want))) (error "expand: read differently:" (list t got (datum want))))
							(loop (+ i 1) (+ taken 1)))
						(loop (+ i 1) taken)))))
		0))
