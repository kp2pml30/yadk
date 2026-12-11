# Lexers on the bytes of a file. A token is (kind value . offset); kinds: sym (the character code),
# id (a symbol), num, math (content offsets (start . end)), str (import paths, an mm0-rs
# extension), bad (a message), eof. Names become symbols through an atom table threaded by the
# caller, so each distinct name is copied and interned once: 34 s instead of 38 s on the corpus

(define-library (mm0 lex)
	(import (owl toplevel))
	(export
		empty-atoms intern-range
		lex
		tok-kind tok-value tok-offset
		ident-start? ident-rest?
		math-tokens
		delims-empty delims-add delim-left? delim-right?)
	(begin
		(define (tok-kind t) (car t))
		(define (tok-value t) (cadr t))
		(define (tok-offset t) (cddr t))
		(define (tok kind value offset) (cons kind (cons value offset)))

		# hash -> list of (bytevector . symbol)
		(define empty-atoms empty)

		# Only the low 20 bits matter; wrapping fixnum operations preserve them
		(define (range-hash bv i j)
			(let loop ((i i) (h 0))
				(if (eq? i j) (fxand h #xfffff)
					(lets ((h _ (fx* h 31)) (h _ (fx+ h (ref bv i))) (i _ (fx+ i 1))) (loop i h)))))

		(define (range=? bv i j b)
			(if (not (bytevector? b)) (error "not a bytevector:" b))
			(and (= (- j i) (bytevector-length b))
				(let loop ((i i) (k 0))
					(or (eq? i j)
						(and (eq? (ref bv i) (ref b k)) (lets ((i _ (fx+ i 1)) (k _ (fx+ k 1))) (loop i k)))))))

		# The symbol for bytes i..j of bv, and the table
		(define (intern-range atoms bv i j)
			(if (not (and (bytevector? bv) (eq? (type i) type-fix+) (eq? (type j) type-fix+) (<= i j (bytevector-length bv))))
				(error "intern-range: invalid byte range"))
			(let* ((h (range-hash bv i j)) (bucket (get atoms h '())))
				(let loop ((b bucket))
					(cond
						((null? b)
							(let* ((bytes (bytevector-copy bv i j))
									(sym (string->symbol (bytes->string (bytevector->list bytes)))))
								(values sym (put atoms h (cons (cons bytes sym) bucket)))))
						((range=? bv i j (caar b)) (values (cdar b) atoms))
						(else (loop (cdr b)))))))

		(define (ident-start? c) (or (<= 97 c 122) (<= 65 c 90) (eq? c 95)))
		(define (ident-rest? c) (or (ident-start? c) (<= 48 c 57)))
		(define (digit? c) (<= 48 c 57))
		(define symbol-chars (map char->integer (string->list "*.:;()>{}=_")))

		(define (skip-line bv i n)
			(if (or (= i n) (eq? (bytevector-u8-ref bv i) 10)) i (skip-line bv (+ i 1) n)))

		# All tokens of bv, ending with eof or the first bad one
		(define (lex bv atoms)
			(let ((n (bytevector-length bv)))
				(define (at i) (if (< i n) (bytevector-u8-ref bv i) -1))
				(define (scan-to i c)
					(cond
						((= i n) #f)
						((eq? (bytevector-u8-ref bv i) c) i)
						(else (scan-to (+ i 1) c))))
				(define (scan-while i ok?) (if (ok? (at i)) (scan-while (+ i 1) ok?) i))
				(define (utf8? i j)
					(let ascii ((k i))
						(cond
							((= k j) #t)
							((< (bytevector-u8-ref bv k) 128) (ascii (+ k 1)))
							(else (bytes->string (bytevector->list (bytevector-copy bv i j)))))))
				(let loop ((i 0) (out '()) (atoms atoms))
					(define (done t) (values (reverse (cons t out)) atoms))
					(define (emit t j) (loop j (cons t out) atoms))
					(let ((c (at i)))
						(cond
							((= i n) (done (tok 'eof #f i)))
							((or (eq? c 32) (eq? c 10)) (loop (+ i 1) out atoms))
							((and (eq? c 45) (eq? (at (+ i 1)) 45)) (loop (skip-line bv i n) out atoms))
							((eq? c 36)
								(let ((j (scan-to (+ i 1) 36)))
									(cond
										((not j) (done (tok 'bad "unclosed math string" i)))
										((not (utf8? (+ i 1) j)) (done (tok 'bad "math string is not UTF-8" i)))
										(else (emit (tok 'math (cons (+ i 1) j) i) (+ j 1))))))
							((eq? c 34)
								(let ((j (scan-to (+ i 1) 34)))
									(cond
										((not j) (done (tok 'bad "unclosed string" i)))
										((not (utf8? (+ i 1) j)) (done (tok 'bad "string is not UTF-8" i)))
										(else (emit (tok 'str (bytes->string (bytevector->list (bytevector-copy bv (+ i 1) j))) i) (+ j 1))))))
							((and (eq? c 95) (not (ident-rest? (at (+ i 1))))) (emit (tok 'sym c i) (+ i 1)))
							((ident-start? c)
								(let ((j (scan-while (+ i 1) ident-rest?)))
									(receive (intern-range atoms bv i j)
										(lambda (sym atoms) (loop j (cons (tok 'id sym i) out) atoms)))))
							((digit? c)
								(let ((j (scan-while i digit?)))
									(cond
										((ident-rest? (at j)) (done (tok 'bad "invalid number" i)))
										((and (eq? c 48) (> j (+ i 1))) (done (tok 'bad "number with a leading zero" i)))
										(else
											(emit (tok 'num (string->number (bytes->string (bytevector->list (bytevector-copy bv i j))) 10) i) j)))))
							((memq c symbol-chars) (emit (tok 'sym c i) (+ i 1)))
							(else (done (tok 'bad (string-append "unexpected character code " (number->string c)) i))))))))

		# Delimiters: a 256-byte table, bit 1 left, bit 2 right
		(define delims-empty (make-bytevector 256 0))

		(define (delims-add table left right)
			(list->bytevector
				(let loop ((c 0) (out '()))
					(if (= c 256)
						(reverse out)
						(loop (+ c 1)
							(cons
								(bior (bytevector-u8-ref table c)
									(bior (if (memq c left) 1 0) (if (memq c right) 2 0)))
								out))))))

		(define (delim-left? table c) (eq? 1 (band 1 (bytevector-u8-ref table c))))
		(define (delim-right? table c) (eq? 2 (band 2 (bytevector-u8-ref table c))))

		# The tokens of the math string at s..e as (symbol . offset), as mm0-c splits them: on
		# white space, after a left delimiter and before a right one
		(define (math-tokens bv s e delims atoms)
			(define (ws? c) (or (eq? c 32) (eq? c 10)))
			(let loop ((i s) (out '()) (atoms atoms))
				(cond
					((= i e) (values (reverse out) atoms))
					((ws? (bytevector-u8-ref bv i)) (loop (+ i 1) out atoms))
					(else
						(let scan ((j i))
							(let ((c (bytevector-u8-ref bv j)) (k (+ j 1)))
								(if (or (delim-left? delims c)
										(= k e)
										(ws? (bytevector-u8-ref bv k))
										(delim-right? delims (bytevector-u8-ref bv k)))
									(receive (intern-range atoms bv i k)
										(lambda (sym atoms) (loop k (cons (cons sym i) out) atoms)))
									(scan k))))))))))
