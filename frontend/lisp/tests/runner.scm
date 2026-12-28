# The runner of ../lower/runtime.yair and its operations on the machine of YAIR with objects: `pure`, `bind`, `write`, `read`, `fail`, `put`, `exit`
# Usage: runner.scm DIR, where DIR/echo.elf becomes a program that writes what it reads
(import (owl toplevel) (ya sys) (only (frontend lisp tests runtime) runtime) (frontend lisp tests by-hand))

(define (action n e) (list 'type (list 'quote n) e))
(define (pure e) (action 'pure e))
(define (bind m f) (action 'bind (list 'cons m f)))
(define (op n . es) (action 'op (list 'cons (list 'quote n) (foldr (λ (e l) (list 'cons e l)) ''() es))))
# the same as constants
(define (write-now s) (list 'quote (typed 'op (list 'write (octets (string->bytes s))))))
(define done (list 'quote (typed 'pure '())))
(define (then m next) (bind m (list 'lambda '(_) next)))
# writes T if all E of ES are true, else F
(define (all-true es) (foldr (λ (e next) (list 'if e next (write-now "F"))) (write-now "T") es))
(define (gives m x) (bind m (list 'lambda '(r) (all-true (probes 'r x)))))
(define ok '(Ok ()))
(define io '(Err io))
(define t '(84))

(define (fail-now s) (op 'fail (list 'quote (typed 'utf8 (octets (string->bytes s))))))

# reads 100000 octets at a time and writes them, up to the end
(define write-and-go-on (bind (op 'write '(car (cdr r))) `(lambda (w) (if (eq? (car w) 'Ok) (call f f) ,(fail-now "write")))))
(define echo
	`(call (lambda (f) (call f f))
		(lambda (f)
			,(bind (op 'read 100000)
				`(lambda (r)
					(if (eq? (car r) 'Ok)
						(if (= (length (car (cdr r))) 0) ,done ,write-and-go-on)
						,(fail-now "read")))))))

(define (main sys)
	(let ((run (runtime (sys-fs sys))) (count 0))
		(define (wrong what want got) (error "runner: differs:" (list what 'wants want 'gets got)))
		(define (same what want got) (if (not (equal? want got)) (wrong what want got)))
		(define (first3 l) (list (car l) (cadr l) (caddr l)))
		(define (check e in chunk fail status out) (same e (list status out '()) (first3 (ends (lowered run e) in chunk plenty fail))))
		(define (ends-well e out) (check e '() 4096 0 0 out))
		(define (fails e out)
			(let ((got (ends (lowered run e) '(1 2 3) 4096 plenty 0)))
				(if (not (and (= (car got) 1) (equal? (cadr got) out) (starts? (string->bytes "error: ") (caddr got)))) (wrong e 'error got))))
		(define (letters n) (map (λ (i) (+ 97 (modulo i 26))) (iota 0 1 n)))
		(define (constant x) (list 'quote x))

		# pure and bind: any value comes through, in each nesting; the 1st action is carried out first
		(for-each (λ (x) (ends-well (pure (built x)) '()) (ends-well (gives (pure (built x)) x) t)) values-of-each-kind)
		(ends-well (then (write-now "a") (then (write-now "b") (write-now "c"))) (string->bytes "abc"))
		(ends-well (then (then (write-now "a") (write-now "b")) (write-now "c")) (string->bytes "abc"))
		(ends-well (then (then (then (write-now "a") (write-now "b")) (pure 1)) (then (write-now "c") (pure 2))) (string->bytes "abc"))
		(ends-well (gives (bind (bind (pure 1) `(lambda (x) ,(pure '(+ x 1)))) `(lambda (y) ,(pure '(cons y y)))) '(2 . 2)) t)
		(ends-well (gives (bind (pure 1) `(lambda (x) ,(bind (pure 2) `(lambda (y) ,(pure '(cons x y)))))) '(1 . 2)) t)
		# N parameters and one for all others, on G arguments; no memory for each object in turn
		(for-each
			(λ (n)
				(for-each
					(λ (g)
						(lets ((names (take '(a b c) n)) (args (iota 1 1 (+ g 1)))
								(all (foldr (λ (x r) (list 'cons x r)) 'r names)) (e (ilist 'call (list 'lambda (append names 'r) (pure all)) args)))
							(if (< g n) (fails e '())
								(lets ((e (gives e (append (take args n) (if (= n g) '() (drop args n))))) (p (lowered run e)) (new (cadddr (ends p '() 4096 plenty 0))))
									(ends-well e t)
									(for-each (λ (room) (let ((got (ends p '() 4096 room 0))) (if (not (= (car got) (if (< room new) 2 0))) (wrong e room got)))) (iota 0 1 (+ new 1)))))))
					(iota 0 1 7)))
			(iota 0 1 4))
		# an action is only a value until the runner has it
		(ends-well `(call (lambda (a) ,(then 'a 'a)) ,(write-now "a")) (string->bytes "aa"))
		(ends-well `(call (lambda (a) ,done) ,(write-now "a")) '())
		# constants of octets and typed values are what the primitives make
		(for-each (λ (x) (if (not (or (prim? x) (and (typed? x) (prim? (vector-ref x 2))))) (ends-well (gives (pure (constant x)) x) t))) values-of-each-kind)
		(for-each (λ (n) (let ((x (octets (map (λ (i) (modulo (+ 250 i) 256)) (iota 0 1 n))))) (ends-well (gives (pure (constant x)) x) t))) '(7 8 9 15 16 17))

		# what is no action, in each place; a text of an error before it is there
		(for-each (λ (x) (fails (built x) '()) (fails (then (built x) done) '()) (fails (then (write-now "a") (built x)) '(97))) values-of-each-kind)
		(for-each
			(λ (x) (fails (built x) '()))
			(list (typed 'bind 5) (typed 'bind '()) (typed 'bind (octets '(1))) (typed 'op 5) (typed 'op '()) (typed 'op '(write)) (typed 'op '(write . 5))
				(typed 'op '(fail 1 2)) (typed 'op '(write 1 . 2)) (typed 'op '(5 1)) (typed 'op '(pure 1)) (typed 'op '(a 1)) (typed 'op '((write) 1))
				(typed 'read 5) (typed 'Ok '())
				# 1 argument that would do, and more behind it
				(typed 'op (list 'write (octets '(65)) 2)) (typed 'op (cons 'write (cons (octets '(65)) 2))) (typed 'op '(read 1 2)) (typed 'op '(read 1 . 2))))
		(for-each
			(λ (c) (same c (list 1 '() (said (string->bytes (car c)))) (first3 (ends (lowered run (cdr c)) '() 4096 plenty 0))))
			(list (cons "wrong count" (built (typed 'op (list 'fail (typed 'utf8 (octets '(65))) 2)))) (cons "wrong count" `(call (lambda (x) ,done)))
				(cons "wrong value" ''5) (cons "no procedure" '(call '5))))
		(for-each (λ (x) (fails (bind (pure 1) (built x)) '())) values-of-each-kind)
		(fails (bind (pure 1) `(lambda () ,done)) '())
		(fails (bind (pure 1) `(lambda (x y) ,done)) '())
		(fails (then (write-now "a") (say ''5)) '(97))

		# the operations on values of every kind
		(for-each
			(λ (x)
				(if (octets? x) (ends-well (gives (op 'write (built x)) ok) (append (vector-ref x 1) t)) (fails (op 'write (built x)) '()))
				(if (and (integer? x) (> x 0))
					(check (gives (op 'read (built x)) (list 'Ok (octets (take '(9 8 7) (min x 3))))) '(9 8 7) 4096 0 0 t)
					(fails (op 'read (built x)) '()))
				(if (and (typed? x) (eq? (vector-ref x 1) 'utf8) (octets? (vector-ref x 2)))
					(same x (list 1 '() (said (vector-ref (vector-ref x 2) 1))) (first3 (ends (lowered run (then (op 'fail (built x)) (write-now "a"))) '() 4096 plenty 0)))
					(fails (op 'fail (built x)) '())))
			values-of-each-kind)

		# `put` and `exit` with values of every kind in each place
		(let ((abc (octets '(97 98 99))) (put (λ (f p s) (op 'put f p s))) (counts (λ (n) (list 'Ok n))))
			(for-each
				(λ (x)
					(let ((b (built x)))
						(fails (op 'put b) '())
						(fails (op 'put 1 b) '())
						(fails (op 'put 1 0 (built abc) b) '())
						# the arguments as 1, and a list that ends otherwise
						(fails (op 'put (list 'cons 1 (list 'cons 0 (built abc)))) '())
						(if (not (null? x)) (fails (action 'op (list 'cons ''put (list 'cons 1 (list 'cons 0 (list 'cons (built abc) b))))) '()))
						(fails (op 'exit 1 b) '())
						(fails (op 'other 1 0 b) '())
						(if (not (member x '(0 1 2))) (fails (put b 0 (built abc)) '()))
						(if (member x '(0 1 2))
							(ends-well (gives (put 1 b (built abc)) (counts (- 3 x))) (append (drop '(97 98 99) x) t))
							(fails (put 1 b (built abc)) '()))
						(if (and (octets? x) (pair? (vector-ref x 1)))
							(ends-well (gives (put 1 0 b) (counts (length (vector-ref x 1)))) (append (vector-ref x 1) t))
							(fails (put 1 0 b) '()))
						(if (and (integer? x) (<= 0 x 125) (not (= x 2)))
							(check (then (write-now "a") (then (op 'exit b) (write-now "b"))) '() 4096 0 x '(97))
							(fails (op 'exit b) '()))))
				(append '(3 125 126 127 255 256) values-of-each-kind))
			(same 'put-2 (list 0 t '(98 99)) (first3 (ends (lowered run (gives (put 2 1 (built abc)) (counts 2))) '() 4096 plenty 0)))
			(for-each
				(λ (n)
					(for-each
						(λ (p)
							(for-each
								(λ (chunk)
									(let* ((l (letters n)) (e (λ (r) (replaced 65536 24 (lowered run (gives (put 1 p (constant (octets l))) r))))) (moved (min chunk (min 24 (- n p)))))
										(same (list 'put n p chunk) (list 0 (append (take (drop l p) moved) t) '()) (first3 (ends (e (counts moved)) '() chunk plenty 0)))
										# the 1st call maps the buffer
										(same (list 'put n p 'fails) (list 0 t '()) (first3 (ends (e io) '() chunk plenty 2)))))
								'(1 23 24 4096)))
						(filter (λ (p) (< p n)) '(0 1 23 24 25))))
				'(1 8 23 24 25 48 60)))

		# writes and reads of every length around that of the buffer, here 24, in pieces of every size; each system call that fails
		(define (small e) (replaced 65536 24 (lowered run e)))
		(for-each
			(λ (n)
				(let* ((l (letters n)) (w (small (gives (op 'write (constant (octets l))) ok))) (f (small (gives (op 'write (constant (octets l))) io)))
						(calls (λ (chunk) (let loop ((n n) (c 0)) (if (= n 0) c (let ((p (min n 24))) (loop (- n p) (+ c (quotient (+ p (- chunk 1)) chunk)))))))))
					(for-each
						(λ (chunk)
							(same (list 'write n chunk) (list 0 (append l t) '()) (first3 (ends w '() chunk plenty 0)))
							# the 1st call maps the buffer
							(for-each
								(λ (c)
									(let ((got (ends f '() chunk plenty (+ c 2))) (out (let loop ((c c) (n n) (p (min n 24)) (o 0)) (if (= c 0) o (let ((m (min p chunk))) (if (= m p) (loop (- c 1) (- n m) (min (- n m) 24) (+ o m)) (loop (- c 1) (- n m) (- p m) (+ o m))))))))
										(same (list 'write n chunk 'fails c) (list 0 (append (take l out) t) '()) (first3 got))))
								(iota 0 1 (calls chunk)))
							(let* ((moved (min (min n 24) chunk)))
								(if (> n 0)
									(same (list 'read n chunk) (list 0 t '())
										(first3 (ends (small (gives (op 'read n) (list 'Ok (octets (take (letters 100) moved))))) (letters 100) chunk plenty 0))))))
						'(1 5 23 24 25 4096))))
			'(0 1 7 8 9 23 24 25 47 48 49 60))
		(check (gives (op 'read 5) (list 'Ok (octets '()))) '() 4096 0 0 t)
		(check (gives (op 'read 5) io) '(1 2) 4096 2 0 t)
		(same 'mmap '(2 () ()) (first3 (ends (lowered run done) '() 4096 plenty 1)))

		# no memory for each object in turn: what is out are whole writes
		(let* ((in (letters 60)) (p (small (bind (op 'read 60) `(lambda (r) ,(then (op 'write '(car (cdr r))) (then (constant (typed 'op (list 'write (octets in)))) (write-now "T")))))))
				(whole (ends p in 4096 plenty 0)) (read (take in 24)) (outs (list '() read (append read in) (append read (append in t)))))
			(same 'room (list 0 (list-ref outs 3) '()) (first3 whole))
			(for-each
				(λ (room)
					(let ((got (ends p in 4096 room 0)))
						(if (not (and (= (car got) 2) (null? (caddr got)) (mem equal? outs (cadr got)))) (wrong (list 'room room) 'whole-writes got))))
				(iota 0 1 (cadddr whole)))
			(same 'room (first3 whole) (first3 (ends p in 4096 (cadddr whole) 0))))

		(let ((l (letters 200))) (same 'echo (list 0 l '()) (first3 (ends (small echo) l 13 plenty 0))))
		(write-file (sys-fs sys) (str (cadr (command-line sys)) "/echo.elf") (elf (lowered run echo)))
		(debug-print "runner: OK")
		0))
