# Texts, and the actions of the real world. Behind list.scm

(define (text? x) (and (typed? x) (eq? (type-name x) 'utf8)))
(define (octets-of-text t) (if (text? t) (inner t) (error "not a text")))
(define (bytevector->list b)
	(let loop ((i (bytevector-length b)) (l '())) (if (= i 0) l (loop (- i 1) (cons (bytevector-u8-ref b (- i 1)) l)))))
(define (string->bytes t) (bytevector->list (octets-of-text t)))
# octets that are known to be UTF-8, a list, as a text
(define (text-of-octets l) (typed 'utf8 (list->bytevector l)))
(define (bytes->string l) (if (utf8? l) (text-of-octets l) (error "bytes->string: not UTF-8")))
# whether the octets L are UTF-8: no longer code than it takes, no surrogate, none above #x10ffff
(define (utf8? l)
	(or (null? l)
		(let ((a (car l)) (r (cdr l)))
			(cond
				((< a 0) #f)
				((< a 128) (utf8? r))
				((< a 194) #f)
				((< a 224) (utf8-tail? 1 128 191 r))
				((< a 240) (utf8-tail? 2 (if (= a 224) 160 128) (if (= a 237) 159 191) r))
				((< a 245) (utf8-tail? 3 (if (= a 240) 144 128) (if (= a 244) 143 191) r))
				(else #f)))))
# N more octets, the first of them from LOW to HIGH
(define (utf8-tail? n low high l)
	(if (= n 0) (utf8? l) (and (pair? l) (<= low (car l)) (<= (car l) high) (utf8-tail? (- n 1) 128 191 (cdr l)))))
(define (symbol->string s) (bytes->string (bytevector->list (symbol->octets s))))
# the symbol with this name, the same one that the program has
(define (string->symbol t) (octets->symbol (octets-of-text t)))

# Lengths and positions count octets. A character is its code point

(define (string-length t) (bytevector-length (octets-of-text t)))
(define (string-ref t i) (bytevector-u8-ref (octets-of-text t) i))
# an octet that is not the first one of its character
(define (goes-on? o) (and (< 127 o) (< o 192)))
# from octet A on, up to B
(define (substring t a b)
	(let*
		((s (octets-of-text t)) (n (bytevector-length s))
			(inside? (lambda (i) (and (< i n) (goes-on? (bytevector-u8-ref s i))))))
		(cond
			((or (< a 0) (< b a) (< n b)) (error "substring: no such positions"))
			((or (inside? a) (inside? b)) (error "substring: inside of a character"))
			(else (let loop ((i b) (l '())) (if (= i a) (text-of-octets l) (loop (- i 1) (cons (bytevector-u8-ref s (- i 1)) l))))))))
(define (string-append . ts) (text-of-octets (foldr (lambda (t l) (append (string->bytes t) l)) '() ts)))
(define (string=? a b . ts)
	(let ((s (octets-of-text a))) (foldr (lambda (t r) (and (equal? s (octets-of-text t)) r)) #t (cons b ts))))
# the character whose first octet is at I
(define (char-at s i)
	(let ((o (bytevector-u8-ref s i)) (more (lambda (k) (band (bytevector-u8-ref s (+ i k)) 63))))
		(cond
			((< o 128) o)
			((< o 224) (bior (<< (band o 31) 6) (more 1)))
			((< o 240) (bior (<< (band o 15) 12) (bior (<< (more 1) 6) (more 2))))
			(else (bior (<< (band o 7) 18) (bior (<< (more 1) 12) (bior (<< (more 2) 6) (more 3))))))))
(define (char-size c) (cond ((< c 128) 1) ((< c 2048) 2) ((< c 65536) 3) (else 4)))
# the octets of C before those of L
(define (char-octets c l)
	(let ((tail (lambda (shift) (bior 128 (band (>> c shift) 63)))))
		(cond
			((or (< c 0) (< 1114111 c) (and (< 55295 c) (< c 57344))) (error "string-map: not a character"))
			((< c 128) (cons c l))
			((< c 2048) (cons (bior 192 (>> c 6)) (cons (tail 0) l)))
			((< c 65536) (cons (bior 224 (>> c 12)) (cons (tail 6) (cons (tail 0) l))))
			(else (cons (bior 240 (>> c 18)) (cons (tail 12) (cons (tail 6) (cons (tail 0) l))))))))
# as `fold` and `foldr`, on the characters
(define (string-fold f a t)
	(let* ((s (octets-of-text t)) (n (bytevector-length s)))
		(let loop ((i 0) (a a)) (if (= i n) a (let ((c (char-at s i))) (loop (+ i (char-size c)) (f a c)))))))
(define (string-foldr f a t)
	(let ((s (octets-of-text t)))
		(let loop ((i (bytevector-length s)) (a a)) (if (= i 0) a (let ((i (char-start s (- i 1)))) (loop i (f (char-at s i) a)))))))
(define (char-start s i) (if (goes-on? (bytevector-u8-ref s i)) (char-start s (- i 1)) i))
(define (string-map f t) (text-of-octets (string-foldr (lambda (c l) (char-octets (f c) l)) '() t)))

# the octets of an integer in decimal before those of L
(define (decimal n l) (if (< n 0) (cons #\- (decimal-of (- 0 n) l)) (decimal-of n l)))
# N isn't negative; 8 digits at a time
(define (decimal-of n l)
	(if (< n 100000000) (digits n (powers n 1 '()) l)
		(decimal-of (quotient n 100000000) (digits (remainder n 100000000) '(10000000 1000000 100000 10000 1000 100 10 1) l))))
# the powers of 10 that go into N, the biggest one first, from P on
(define (powers n p l)
	(let loop ((k 9) (s p) (r (- n p)))
		(cond ((= k 0) (powers n s (cons p l))) ((< r p) (cons p l)) (else (loop (- k 1) (+ s p) (- r p))))))
(define (digits n ps l)
	(if (null? ps) l
		(let loop ((n n) (d #\0)) (if (< n (car ps)) (cons d (digits n (cdr ps) l)) (loop (- n (car ps)) (+ d 1))))))
# the text of texts and integers side by side
(define (str . xs) (text-of xs))
(define (text-of xs)
	(text-of-octets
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
# 1 write to a file, or to a stream, 0 for stdin, 1 for stdout, 2 for stderr, of the octets from a position on, 1 or more: `(Ok COUNT)`, maybe
# not all of them, or `(Err REASON)`; the end with a status from 0 to 125 other than 2, which is that of a program that gave up
(define (put stream position octets) (op 'put stream position octets))
(define (exit status) (op 'exit status))
# 1 read of up to N octets of a file, or of a stream: `(Ok OCTETS)`, none at the end
(define (get file n) (op 'get file n))
# `(Ok FILE)` for a path, octets, from a directory on: 0 for the current one, or a file that mode 4 opened. The modes: 0 to read, 1 to
# write from empty, 2 to append, 3 to write a file that isn't there yet, 4 a directory, 5 to read and write a file that is there
(define (open mode directory path) (op 'open mode directory path))
# the position goes to OFFSET from the start, 0, from where it is, 1, or from the end, 2: `(Ok POSITION)`, from the start
(define (seek file from offset) (op 'seek file from offset))
# of a file that `open` gave: `(Ok ())` always, also if it is closed. It says nothing about what was written: who has to know calls `flush` or `sync` before it
(define (close file) (op 'close file))
# whether all that was put into the file has reached the system: nothing here holds it back, so `put` said it already
(define (flush file) (pure '(Ok ())))
# whether it has reached the storage. A stream or a pipe has none: `(Err kind)`
(define (sync file) (op 'sync file))

# the steps, if the test holds; a macro, as a procedure would make the action also where it does not
(define-syntax when-do (syntax-rules () ((_ test step ...) (if test (do step ...) (pure '())))))
(define (for-each f l) (if (null? l) (pure '()) (do (f (car l)) (for-each f (cdr l)))))
# what an operation gave, or the end of the program
(define (expect what action)
	(do (<- r action) (if (eq? (car r) 'Ok) (pure (cadr r)) (fail (str "cannot " what)))))
# texts and integers to stdout, and `print` ends the line
(define (display . xs) (expect "write" (write (inner (text-of xs)))))
(define (print . xs) (expect "write" (write (inner (text-of (append xs '("\n")))))))
# all octets to a stream, by as many writes as it takes: `(Ok ())`, or `(Err io)` from the first one that failed
(define (put-all stream octets)
	(let ((n (bytevector-length octets)))
		(let loop ((i 0))
			(if (= i n) (pure '(Ok ()))
				(do (<- r (put stream i octets)) (if (eq? (car r) 'Ok) (loop (+ i (cadr r))) (pure r)))))))
# as `print`, to stderr
(define (print-error . xs) (expect "write" (put-all 2 (inner (text-of (append xs '("\n")))))))
# all octets of stdin, a list
(define read-all
	(let more ((chunks '()))
		(do
			(<- b (expect "read" (read 4096)))
			(if (= (bytevector-length b) 0) (pure (fold (lambda (l c) (append (bytevector->list c) l)) '() chunks)) (more (cons b chunks))))))

# Files by their names, texts from the current directory on. What is not `(Ok ...)` is `(Err REASON)`: `none`, `exists`, `denied`, `kind`
# for a directory or no directory, `full`, `closed`, `memory`, or `io` for all else

(define (open-file mode name) (open mode 0 (inner name)))
# the action M, then F's of what it gave, or its `(Err REASON)`
(define (and-then m f) (do (<- r m) (if (eq? (car r) 'Ok) (f (cadr r)) (pure r))))
# what F's action on the open file gave, once the file is closed, or why it could not be opened or closed
(define (with-file mode name f)
	(and-then (open-file mode name)
		(lambda (file)
			(do
				(<- r (f file))
				(<- _ (close file))
				(pure r)))))
# `(Ok A)`: F's action takes an accumulator and the next octets of the file, and gives `(Ok A)` for the next one or `(Err REASON)`
(define (fold-chunks file f a)
	(and-then (get file 65536) (lambda (b) (if (= (bytevector-length b) 0) (pure (list 'Ok a)) (and-then (f a b) (lambda (a) (fold-chunks file f a)))))))
(define (joined chunks) (fold (lambda (l b) (append (bytevector->list b) l)) '() chunks))
# all octets of a file, `(Ok OCTETS)`, and as a text, `(Err utf8)` if they are none
(define (read-file name)
	(and-then (with-file 0 name (lambda (file) (fold-chunks file (lambda (bs b) (pure (list 'Ok (cons b bs)))) '())))
		(lambda (bs) (pure (list 'Ok (list->bytevector (joined bs)))))))
(define (read-text name)
	(and-then (read-file name) (lambda (b) (pure (if (utf8? (bytevector->list b)) (list 'Ok (typed 'utf8 b)) (list 'Err 'utf8))))))
# the octets, or a text, into a file: from empty, at its end
(define (write-file name x) (with-file 1 name (lambda (file) (put-all file (octets-of x)))))
(define (append-file name x) (with-file 2 name (lambda (file) (put-all file (octets-of x)))))
(define (octets-of x) (if (text? x) (inner x) x))
# FROM and TO are 2 files: a copy onto itself would leave none of it
(define (copy-file from to)
	(with-file 0 from
		(lambda (in) (with-file 1 to (lambda (out) (fold-chunks in (lambda (a b) (put-all out b)) '()))))))
# `(Ok A)`: F's action takes an accumulator and a line without its end, a list of octets, and gives `(Ok A)` or `(Err REASON)`. The last
# line needs no end
(define (fold-lines file f a)
	(and-then (fold-chunks file (lambda (s b) (chunk-lines f (car s) (cdr s) b 0)) (cons a '()))
		(lambda (s) (if (null? (cdr s)) (pure (list 'Ok (car s))) (f (car s) (reverse (cdr s)))))))
# LINE is what came of the line before octet I of B, last octet first
(define (chunk-lines f a line b i)
	(cond
		((= i (bytevector-length b)) (pure (list 'Ok (cons a line))))
		((= (bytevector-u8-ref b i) #\newline) (and-then (f a (reverse line)) (lambda (a) (chunk-lines f a '() b (+ i 1)))))
		(else (chunk-lines f a (cons (bytevector-u8-ref b i) line) b (+ i 1)))))
