(import (ya fasl) (only (owl ff) put empty) (only (owl bytevector) bytevector-concatenate))

(define (check ok property trial)
	(unless ok (error "FASL property failed:" property trial)))

(define (step s) (modulo (* 48271 s) 2147483647))

(define (leaf s)
	(let ((b (modulo s 256)))
		(case (modulo s 10)
			((0) #n) ((1) #false) ((2) #true)
			((3) (- b 128)) ((4) (- 0 (expt 2 (+ 70 b))))
			((5) (/ (+ 1 (* b 3)) 3)) ((6) 2-3i)
			((7) (bytevector 0 b 255))
			((8) (list->string (list b 955 #x10000)))
			(else (string->symbol (list->string (list 955 (+ 97 (modulo b 26)))))))))

(define (generate s depth)
	(if (or (= depth 0) (= (modulo s 7) 0)) (leaf s)
		(let* ((a (step s)) (b (step a))
				(x (generate a (- depth 1))) (y (generate b (- depth 1))))
			(case (modulo s 5)
				((0) (cons x y)) ((1) (list x y)) ((2) (tuple x y x))
				((3) (cons y (cons x x)))
				# equal? compares tree shape; single-entry maps have only one shape
				(else (put empty (modulo s 11) (cons x y)))))))

(define (split bytes start s)
	(let ((end (bytevector-length bytes)))
		(if (= start end) (list (bytevector))
			(let ((next (min end (+ start 1 (modulo s 23)))))
				(cons (bytevector) (cons (bytevector-copy bytes start next)
					(split bytes next (step s))))))))

(define (trial build s)
	(let* ((x (build s)) (blob (fasl-encode x))
			(bytes (bytevector-concatenate blob))
			(y (fasl-decode blob)))
		(check (equal? x y) 'roundtrip s)
		(check (equal? blob (fasl-encode x)) 'repeat s)
		(check (equal? blob (fasl-encode (build s))) 'rebuild s)
		(check (equal? y (fasl-decode-or (split bytes 0 s) 'rejected)) 'split s)))

(define (chain n)
	(let loop ((n n) (out #n))
		(if (= n 0) out (loop (- n 1) (cons n out)))))

(define-record-type sample (make-sample value) sample? (value sample-value))

# Owl vectors contain procedures, which FASL refuses. Records with data fields are supported
(define (boundaries s)
	(make-sample (list -16777217 -16777216 -16777215 16777215 16777216 16777217
		"ASCII" "" (bytevector) (make-bytevector 65537 s))))

(define (after-collection edited)
	(let* ((x (chain 2048)) (graph (tuple x x 'λ))
			(copy (tuple (chain 2048) (chain 2048) 'λ))
			(y (fasl-decode (fasl-encode graph))) (z (fasl-decode (fasl-encode copy))))
		# Keep the decoded graph live across heap pressure
		(check (= (length (chain 500000)) 500000) 'allocation 0)
		(check (any (λ (item) (tuple? (cdr item))) edited) 'accepted-edited-tuple 0)
		(for-each (λ (item)
			(check (equal? (fasl-decode-or (car item) 'rejected) (cdr item)) 'edited 0)) edited)
		(check (equal? graph y) 'deep 0)
		(check (and (equal? z y) (not (eq? (ref z 1) (ref z 2)))) 'unshared 0)
		(check (eq? (ref y 1) (ref y 2)) 'sharing 0)
		(check (eq? (ref y 3) 'λ) 'interning 0)))

(define (rejections)
	(let ((bytes (car (fasl-encode '(1 2 3)))))
		(for-each (λ (b)
			(check (eq? (fasl-decode-or (list b) 'rejected) 'rejected) 'invalid b))
			(list (bytevector) (bytevector-copy bytes 0 (- (bytevector-length bytes) 1))
				(bytevector-append bytes (bytevector 0))))))

# Change a random payload byte in a flat encoding; only a bit flip preserves its length
(define (edit-payload s)
	(let* ((b (modulo s 256)) (n (+ 1 (modulo (step s) 32)))
			(raw (make-bytevector n b)) (bytes (car (fasl-encode raw)))
			(i (modulo s n)) (at (+ 3 i)) # tag, type and one-byte length
			(pre (bytevector-copy bytes 0 at)) (post (bytevector-copy bytes (+ at 1)))
			(bit (expt 2 (modulo (step (step s)) 8)))
			(changed (bytevector (fxxor b bit))))
		(check (equal? (fasl-decode-or (list pre changed post) 'rejected)
			(bytevector-append (bytevector-copy raw 0 i) changed (bytevector-copy raw (+ i 1))))
			'flip s)
		(for-each (λ (blob) (check (eq? (fasl-decode-or blob 'rejected) 'rejected) 'length s))
			(list (list pre (bytevector b b) post) (list pre post) (list pre)))))

# Sample complete small streams too: an edit need not corrupt the file
(define (edited-samples)
	(let loop ((i 0) (s 4139) (out #n))
		(if (= i 16) out
			(let* ((v (tuple (generate s 2) (leaf (step s))))
					(bs (bytevector-concatenate (fasl-encode v)))
					(at (modulo (step s) (bytevector-length bs)))
					(pre (bytevector-copy bs 0 at)) (rest (bytevector-copy bs (+ at 1)))
					(b (bytevector-u8-ref bs at)) (t (step (step s)))
					(edits (list (list pre (bytevector (fxxor b (expt 2 (modulo t 8)))) rest)
						(list pre (bytevector (modulo t 256) b) rest) (list pre rest) (list pre))))
				(loop (+ i 1) t
					(append (map (λ (blob) (cons blob (fasl-decode-or blob 'rejected))) edits) out))))))

(define (main sys)
	(let* ((args (cdr (command-line sys)))
			(n (if (null? args) 64 (string->number (car args)))))
		(unless (and (<= (length args) 1) (exact-integer? n) (>= n 0))
			(error "expected a nonnegative iteration count" args))
		(rejections)
		(trial boundaries 55)
		(after-collection (edited-samples))
		(let loop ((i 0)) (when (< i 10) (trial leaf i) (loop (+ i 1))))
		(let loop ((i 0) (s 72891))
			(when (< i n)
				(trial (λ (s) (generate s 4)) s)
				(edit-payload s)
				(loop (+ i 1) (step s))))
		(debug-print "FASL properties OK: " n)
		0))
