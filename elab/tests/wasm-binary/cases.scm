# The cases of wasm-binary.sh in DIR: NAME.wasm, and NAME.wat if `wasm-module` takes it. IN is a module that it takes
#   ya-elab -I elab/tests elab/tests/wasm-binary/cases.scm IN DIR >LIST, lines `NAME WANT TAKEN`
# WANT is `same`: it is taken, and wasm-tools reads the same; `bad`: both refuse it; `outside`: only wasm-tools takes it; `mutant`: IN
# but for 1 octet

(import (owl toplevel) (ya sys) (wasm-binary decode))

# the number n in k octets at least; `s` is for signed ones
(define (u k n) (if (and (< n 128) (<= k 1)) (list n) (cons (+ 128 (remainder n 128)) (u (- k 1) (quotient n 128)))))
(define (s k n)
	(define (low x) (modulo x 128))
	(if (and (<= -64 n 63) (<= k 1)) (list (low n)) (cons (+ 128 (low n)) (s (- k 1) (quotient (- n (low n)) 128)))))
(define (cat . xs) (apply append xs))
(define (counted k items) (cat (u k (length items)) (apply append items)))
(define (sized k o) (cat (u k (length o)) o))
(define (octets text) (map char->integer (string->list text)))

# a module with its numbers in k octets at least, and its parts replaced by those in `with`, an association list
(define (module k with)
	(define (part name o) (let ((e (assq name with))) (if e (cdr e) o)))
	(define (section n o) (part n (cons n (sized k (part (- 0 n) o)))))
	(define (n x) (u k x))
	(define (text t) (sized k (octets t)))
	(cat (part 'preamble '(0 #x61 #x73 #x6d 1 0 0 0))
		(section 1 (counted k (list (cat '(#x60) (counted k '((#x7f))) (n 0)) (cat '(#x60) (n 0) (n 0)) (cat '(#x60) (counted k '((#x7e))) (n 0)))))
		(section 2 (counted k (list (cat (text "wasi_snapshot_preview1") (text "proc_exit") '(0) (n 0)))))
		(section 3 (counted k (list (n 1) (n 2))))
		(section 4 (counted k (list (cat '(#x70 0) (n 2)))))
		(section 5 (counted k (list (cat '(0) (n 1)))))
		(section 7 (counted k (list (cat (text "memory") '(2) (n 0)) (cat (text "_start") '(0) (n 1)))))
		(section 9 (counted k (list (cat (n 0) '(#x41) (s k 0) '(#x0b) (counted k (list (n 1) (n 2)))))))
		(section 10
			(counted k
				(list
					(sized k
						(cat (part 'locals (counted k (list (cat (n 2) '(#x7e)) (cat (n 0) '(#x7f)) (cat (n 1) '(#x7f)))))
							(part 'code
								(cat '(#x42) (s (if (= k 1) 1 10) -2) '(#x21) (n 0) '(#x41) (s k -70) '(#x40) (n 0) '(#x45 #x04 #x40 #x41) (s k 0) '(#x10) (n 0) '(#x05 #x0b #x41)
									(s k 64) '(#x20) (n 0) '(#x37) (n 3) (n 300) '(#x20) (n 1) '(#x41) (s k 1) '(#x13) (n 2) (n 0)))
							(part 'end '(#x0b))))
					(sized k (cat (n 0) '(#x0b))))))
		(part 'after '())))

(define (code . with) (list (cons 'code with)))
(define (one n o) (list (cons n o)))
(define cases
	(list
		(list "shortest" 'same (module 1 '()))
		(list "padded-2" 'same (module 2 '()))
		(list "padded-5" 'same (module 5 '()))
		# LEB128: 6 octets, unused bits, the sign
		(list "u32-6-octets" 'bad (module 1 (code #x20 #x80 #x80 #x80 #x80 #x80 0 #x21 0)))
		(list "u32-unused-bit" 'bad (module 1 (code #x20 #x80 #x80 #x80 #x80 #x10 #x21 0)))
		(list "i32-largest" 'same (module 1 (code #x41 #xff #xff #xff #xff 7 #x21 2)))
		(list "i32-smallest" 'same (module 1 (code #x41 #x80 #x80 #x80 #x80 #x78 #x21 2)))
		(list "i32-minus-1" 'same (module 1 (code #x41 #xff #xff #xff #xff #x7f #x21 2)))
		(list "i32-unused-bit" 'bad (module 1 (code #x41 #xff #xff #xff #xff #x0f #x21 2)))
		(list "i32-sign-missing" 'bad (module 1 (code #x41 #xff #xff #xff #xff #x4f #x21 2)))
		(list "i32-6-octets" 'bad (module 1 (code #x41 #x80 #x80 #x80 #x80 #x80 0 #x21 2)))
		(list "i64-largest" 'same (module 1 (code #x42 #xff #xff #xff #xff #xff #xff #xff #xff #xff 0 #x21 0)))
		(list "i64-smallest" 'same (module 1 (code #x42 #x80 #x80 #x80 #x80 #x80 #x80 #x80 #x80 #x80 #x7f #x21 0)))
		(list "i64-unused-bit" 'bad (module 1 (code #x42 #x80 #x80 #x80 #x80 #x80 #x80 #x80 #x80 #x80 1 #x21 0)))
		(list "i64-sign-missing" 'bad (module 1 (code #x42 #xff #xff #xff #xff #xff #xff #xff #xff #xff #x7e #x21 0)))
		# blocks and lengths
		(list "no-end" 'bad (module 1 (one 'end '())))
		(list "2-ends" 'bad (module 1 (one 'end '(#x0b #x0b))))
		(list "else-alone" 'bad (module 1 (code #x05)))
		(list "if-open" 'bad (module 1 (code #x41 0 #x04 #x40 #x05)))
		(list "2-elses" 'bad (module 1 (code #x41 0 #x04 #x40 #x05 #x05 #x0b)))
		(list "code-cut" 'bad (module 1 (one 'code '(#x42))))
		(list "octets-after" 'bad (module 1 (one 'after '(0))))
		(list "section-long" 'bad (module 1 (one 3 '(3 4 2 1 2))))
		(list "section-short" 'bad (module 1 (one 3 '(3 2 2 1 2))))
		(list "version-2" 'bad (module 1 (one 'preamble '(0 #x61 #x73 #x6d 2 0 0 0))))
		(list "functions-without-code" 'bad (module 1 (one -3 '(3 1 1 2))))
		(list "empty" 'bad '())
		# what the format has and the definitions leave out
		(list "if-without-else" 'outside (module 1 (code #x41 0 #x04 #x40 #x01 #x0b)))
		(list "if-with-a-type" 'outside (module 1 (code #x41 0 #x04 #x7f #x41 0 #x05 #x41 1 #x0b #x21 2)))
		(list "no-elements" 'outside (module 1 (one 9 '())))
		(list "custom-section" 'outside (module 1 (one 'after '(0 2 1 #x61))))
		(list "memory-with-maximum" 'outside (module 1 (one -5 '(1 1 1 2))))
		(list "table-with-maximum" 'outside (module 1 (one -4 '(1 #x70 1 2 2))))
		(list "name-not-ascii" 'outside (module 1 (one -7 '(1 2 #xc3 #xa9 2 0))))))

(define (main sys)
	(lets ((args (cdr (command-line sys))) (fs (sys-fs sys)) (dir (cadr args)) (whole (bytevector->list (read-file fs (car args)))))
		(define (save name o) (write-file fs (string-append dir "/" name) (list->bytevector o)))
		(define (try name want o)
			(let ((text (wasm-module o)))
				(save (string-append name ".wasm") o)
				(if text (save (string-append name ".wat") (octets text)))
				(write-stdout sys (string-append name " " (symbol->string want) (if text " taken\n" " refused\n")))))
		(for-each (λ (c) (try (car c) (cadr c) (caddr c))) cases)
		(let next ((before '()) (after whole) (i 0))
			(if (pair? after)
				(lets ((b (car after)))
					(for-each
						(λ (x)
							(if (not (= x b))
								(try (string-append "at-" (number->string i 10) "-" (number->string x 10)) 'mutant (append (reverse before) (cons x (cdr after))))))
						(list (modulo (+ b 1) 256) (modulo (- b 1) 256) (modulo (+ b 128) 256) 0 11))
					(next (cons b before) (cdr after) (+ i 1)))))
		0))
