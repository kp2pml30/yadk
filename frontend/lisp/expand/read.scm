# The octets of a file to the list of its datums, as `../source/read.mm0` says. A symbol and a list have their place,
# `(FILE . LINE)`; the rest of a list never has one of its own
(define-library (frontend lisp expand read)
	(import (owl toplevel))
	(export complain place-of peel put-at read-datums word-datum inner?)
	(begin
		# ends the program
		(define (complain place why) (error (str (car place) ":" (cdr place) ": " why)))

		(define-record-type placed (make-placed place datum) placed? (place placed-place) (datum placed-datum))
		(define (put-at place x) (if (or (symbol? x) (pair? x) (null? x)) (make-placed place x) x))
		# the place of X, or that of what is around it
		(define (place-of x around) (if (placed? x) (placed-place x) around))
		(define (peel x) (if (placed? x) (placed-datum x) x))

		# -- Octets
		(define (within? c from to) (and (<= from c) (<= c to)))
		(define (digit? c) (within? c 48 57))
		(define (white? c) (or (within? c 9 13) (= c 32)))
		(define (line-end? c) (or (= c 10) (= c 13)))
		(define (sign? c) (or (= c 43) (= c 45)))
		# what a word has: letters, digits, !$%&*+-./:<=>?@^_~ and all outside of ASCII
		(define (inner? c)
			(or (within? c 97 122) (within? c 60 90) (within? c 42 43) (within? c 45 58) (within? c 36 38) (within? c 94 95) (= c 33) (= c 126) (> c 127)))
		(define (text l) (utf8->string (list->bytevector l)))
		(define (symbol l) (string->symbol (text l)))
		# the word that L begins with, and what is behind it
		(define (word l k)
			(let loop ((l l) (w '())) (if (and (pair? l) (inner? (car l))) (loop (cdr l) (cons (car l) w)) (k (reverse w) l))))
		(define (starts? w l) (or (null? w) (and (pair? l) (= (car w) (car l)) (starts? (cdr w) (cdr l)))))
		(define (find x l) (cond ((null? l) #f) ((equal? x (car (car l))) (cdr (car l))) (else (find x (cdr l)))))

		# -- Numbers
		(define (digit base c)
			(let ((v (cond ((digit? c) (- c 48)) ((within? c 97 102) (- c 87)) ((within? c 65 70) (- c 55)) (else 16)))) (and (< v base) v)))
		# #f where L is no number
		(define (natural base l)
			(and (pair? l)
				(let loop ((l l) (n 0)) (if (null? l) n (let ((d (digit base (car l)))) (and d (loop (cdr l) (+ (* base n) d))))))))
		(define (integer base l)
			(if (and (pair? l) (sign? (car l))) (let ((n (natural base (cdr l)))) (and n (if (= (car l) 45) (- 0 n) n))) (natural base l)))
		(define (lower l) (map (lambda (c) (if (within? c 65 90) (+ c 32) c)) l))
		(define (digit-first? l) (and (pair? l) (digit? (car l))))
		# numbers of R7RS that the language has not: 1/2, 1.5, .5, +i, -inf.0
		(define (number-like? w)
			(let ((l (if (sign? (car w)) (cdr w) w)))
				(or (digit-first? l) (and (pair? l) (= (car l) 46) (digit-first? (cdr l)))
					(and (sign? (car w))
						(or (equal? (lower l) (string->bytes "i"))
							(and (or (starts? (string->bytes "inf.") (lower l)) (starts? (string->bytes "nan.") (lower l))) (digit-first? (cdr (cdr (cdr (cdr l)))))))))))
		# the word W as an integer or a symbol, #f for none
		(define (word-datum w) (or (integer 10 w) (and (not (number-like? w)) (symbol w))))

		# -- Behind #
		(define core-forms (map string->bytes '("quote" "lambda" "if" "letrec" "seq" "let")))
		(define radices '((98 . 2) (111 . 8) (100 . 10) (120 . 16)))
		(define characters
			(map (lambda (e) (cons (string->bytes (car e)) (cdr e)))
				'(("null" . 0) ("alarm" . 7) ("backspace" . 8) ("tab" . 9) ("newline" . 10) ("return" . 13) ("escape" . 27) ("space" . 32) ("delete" . 127))))
		(define escapes '((97 . 7) (98 . 8) (116 . 9) (110 . 10) (114 . 13) (34 . 34) (92 . 92) (124 . 124)))
		(define (character w)
			(or (find w characters) (let ((l (string->list (text w)))) (and (pair? l) (null? (cdr l)) (car l)))))
		# (K DATUM) for the word W behind #
		(define (hashed w k no)
			(cond
				((or (equal? w '(116)) (equal? w (string->bytes "true"))) (k #t))
				((or (equal? w '(102)) (equal? w (string->bytes "false"))) (k #f))
				((member w core-forms) (k (symbol (cons 35 w))))
				(else (let* ((base (find (car w) radices)) (n (and base (integer base (cdr w))))) (if n (k n) (no))))))

		(define (reverse-onto l tail) (if (null? l) tail (reverse-onto (cdr l) (cons (car l) tail))))

		# -- A reader takes a line and the octets L from there, and calls K with what it read, the line and the octets behind it

		(define (read-datums file octets)
			(define (bad line why) (complain (cons file line) why))
			(define (at line x) (put-at (cons file line) x))
			(define (skip line l k)
				(cond
					((null? l) (k line l))
					((= (car l) 10) (skip (+ line 1) (cdr l) k))
					((white? (car l)) (skip line (cdr l) k))
					((not (= (car l) 35)) (k line l))
					((or (null? (cdr l)) (= (cadr l) 32) (line-end? (cadr l))) (note line (cdr l) k))
					((= (cadr l) 124) (block line line (cdr (cdr l)) k))
					(else (k line l))))
			(define (note line l k) (if (or (null? l) (line-end? (car l))) (skip line l k) (note line (cdr l) k)))
			(define (block from line l k)
				(cond
					((null? l) (bad from "a #| without its |#"))
					((starts? '(124 35) l) (skip line (cdr (cdr l)) k))
					(else (block from (if (= (car l) 10) (+ line 1) line) (cdr l) k))))
			# the datums up to a closing parenthesis, onto those of DS; NO-DOT is #f, or why there may be no dot
			(define (items from line l no-dot ds k)
				(skip line l
					(lambda (line l)
						(cond
							((null? l) (bad from "a ( without its )"))
							((= (car l) 41) (k (reverse ds) line (cdr l)))
							((and (= (car l) 46) (not (and (pair? (cdr l)) (inner? (cadr l)))))
								(if (or no-dot (null? ds)) (bad line (or no-dot "a dot with nothing before it"))
									(datum line (cdr l)
										(lambda (d line l)
											(skip line l
												(lambda (line l)
													(if (and (pair? l) (= (car l) 41)) (k (reverse-onto ds (peel d)) line (cdr l)) (bad line "not 1 datum behind a dot"))))))))
							(else (datum line l (lambda (d line l) (items from line l no-dot (cons d ds) k))))))))
			# what is between two of the octet END, which L is behind the first of; the octets, the last first
			(define (quoted end from line l out k)
				(cond
					((null? l) (bad from (if (= end 34) "a text without its end" "a symbol without its end")))
					((= (car l) end) (k (reverse out) line (cdr l)))
					((= (car l) 92) (escaped end from line (cdr l) out k))
					(else (quoted end from (if (= (car l) 10) (+ line 1) line) (cdr l) (cons (car l) out) k))))
			(define (escaped end from line l out k)
				(cond
					((null? l) (bad from "a text without its end"))
					((find (car l) escapes) => (lambda (c) (quoted end from line (cdr l) (cons c out) k)))
					((= (car l) 120)
						(let loop ((m (cdr l)) (w '()))
							(cond
								((and (pair? m) (digit 16 (car m))) (loop (cdr m) (cons (car m) w)))
								((and (pair? m) (= (car m) 59) (pair? w) (scalar (natural 16 (reverse w)))) =>
									(lambda (c) (quoted end from line (cdr m) (reverse-onto (string->bytes (list->string (list c))) out) k)))
								(else (bad line "no character behind \\x")))))
					((and (white? (car l)) (= end 34))
						(let loop ((line line) (l l))
							(cond
								((and (pair? l) (= (car l) 10)) (loop (+ line 1) (cdr l)))
								((and (pair? l) (white? (car l))) (loop line (cdr l)))
								(else (quoted end from line l out k)))))
					(else (bad line "no escape behind \\"))))
			(define (scalar n) (and (< n 1114112) (not (within? n 55296 57343)) n))
			(define (raw from line l out k)
				(cond
					((null? l) (bad from "a text without its end"))
					((= (car l) 34) (k (text (reverse out)) line (cdr l)))
					(else (raw from (if (= (car l) 10) (+ line 1) line) (cdr l) (cons (car l) out) k))))
			(define (marked name line l k) (datum line l (lambda (d next l) (k (at line (list (at line name) d)) next l))))
			(define (behind-hash line l k)
				(cond
					((null? l) (bad line "a # with nothing behind it"))
					((= (car l) 34) (raw line line (cdr l) '() k))
					((= (car l) 40) (bad line "a vector is not a value"))
					((= (car l) 92)
						(if (null? (cdr l)) (bad line "no character behind #\\")
							(word (cdr (cdr l))
								(lambda (w rest)
									(let ((c (character (cons (cadr l) w)))) (if c (k c (if (= (cadr l) 10) (+ line 1) line) rest) (bad line "no character behind #\\")))))))
					((starts? '(117 56 40) l)
						(items line line (cdr (cdr (cdr l))) "not only octets in #u8(" '()
							(lambda (ds next l) (if (octets? ds) (k (list->bytevector ds) next l) (bad line "not only octets in #u8(")))))
					((inner? (car l))
						(word l
							(lambda (w l) (hashed w (lambda (d) (k (at line d) line l)) (lambda () (bad line (str "no word of the language: #" (text w))))))))
					(else (bad line "a # with nothing behind it"))))
			(define (octets? l) (or (null? l) (and (pair? l) (integer? (car l)) (within? (car l) 0 255) (octets? (cdr l)))))
			(define (datum line l k)
				(skip line l
					(lambda (line l)
						(if (null? l) (bad line "the file ends where a datum has to be")
							(let ((c (car l)) (l (cdr l)))
								(cond
									((= c 40) (items line line l #f '() (lambda (ds next l) (k (at line ds) next l))))
									((= c 41) (bad line "a ) without its ("))
									((= c 39) (marked 'quote line l k))
									((= c 96) (marked 'quasiquote line l k))
									((and (= c 44) (starts? '(64) l)) (marked 'unquote-splicing line (cdr l) k))
									((= c 44) (marked 'unquote line l k))
									((= c 34) (quoted 34 line line l '() (lambda (o line l) (k (text o) line l))))
									((= c 124) (quoted 124 line line l '() (lambda (o next l) (k (at line (symbol o)) next l))))
									((= c 35) (behind-hash line l k))
									((inner? c)
										(word (cons c l)
											(lambda (w l)
												(let ((d (word-datum w)))
													(cond
														((equal? w '(46)) (bad line "a dot outside of a list"))
														(d (k (at line d) line l))
														(else (bad line (str "neither a number nor a name: " (text w)))))))))
									(else (bad line (str "a character that starts no datum: " (text (list c)))))))))))
			(let loop ((line 1) (l octets) (ds '()))
				(skip line l
					(lambda (line l) (if (null? l) (reverse ds) (datum line l (lambda (d line l) (loop line l (cons d ds)))))))))))
