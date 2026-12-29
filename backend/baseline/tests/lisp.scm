# Programs of the Lisp as records of rank 2, and what comes out against ../../../frontend/lisp/lower/lower.scm, once its blocks are in 1 order
#   lisp.scm make DIR COUNT SEED: DIR/N.lisp, and what `lz-lower` makes of it, DIR/N.want1, that after `ol-program`, DIR/N.want0. No
#     DIR/N.want1 is there if it has to be refused. DIR/N.broken has 1 other word in a record of rank 2. The first ones are
#     `elves` of frontend/lisp/tests/programs.scm, e0 and on; COUNT random ones and `ends` of there follow if COUNT isn't 0
#     DIR/N.bind have the op `bind`, which `lz-lower` doesn't know: `binds` prints a text, the other ones are at the limit of the names
#     DIR/heap-N.bind are these with a collector, and DIR/heap-I.broken have 1 other word in what is behind the runtime's blocks
#   lisp.scm compare DIR: DIR/N.out1 and DIR/N.out0 of the compiler with these
(import (owl toplevel) (ya sys) (only (bootstrap sx lang sx) number->nat) (only (frontend lisp push text) lps-text) (only (frontend lisp lower lower) lz-lower)
	(only (backend object lower) ol-program) (only (frontend lisp tests runtime) nats runtime) (frontend lisp tests programs)
	(backend baseline tests records) (backend baseline tests dialect) (backend baseline tests heap))

(define num number->nat)
(define (sx-list l) (foldr (λ (x r) (list 'Cons x r)) 'Nil l))
# a body of N names, of which N - 2 are constants, then more ops, each at the limit of the names
(define (long n last)
	(sx-list (list (list 'lbBody (num 0)
		(let loop ((z 2)) (if (< z n) (list 'ltLet (num z) '(loConst (lvDatum ldNil)) (loop (+ z 1))) (last n)))))))
(define (return n) (list 'ltReturn (num 1) (num (- n 1))))
(define (closure n) (list 'ltLet (num n) (list 'loClosure (list 'lCount 'False (num 1)) (num 0) (num 0)) (return (+ n 1))))
(define (call n) (list 'ltApply (num (- n 1)) (sx-list (list (num 0) (num (- n 1)))) (num 1)))
(define (a-branch n) (list 'ltLet (num n) (list 'loIsFalse (num 2)) (list 'ltBranch (num n) (closure (+ n 1)) (call (+ n 1)))))
# (NAME TAKEN? BLOCKS): the last name that a body can set is 4085
(define by-hand
	(list (list "long" #true (long 4086 return)) (list "too-long" #false (long 4087 return)) (list "long-call" #true (long 4086 call))
		(list "long-closure" #true (long 4085 closure)) (list "too-long-closure" #false (long 4086 closure)) (list "short-branch" #true (long 3 a-branch))
		(list "wrong-name" #false (sx-list (list (list 'lbBody (num 0) (list 'ltLet (num 2) (list 'loFrame (num 0) 'Nil) (list 'ltReturn (num 1) (num 5)))))))
		# splits in both arms, and behind each other in 1
		(list "arms" #true (long 3 (λ (n) (list 'ltBranch (num 2) (list 'ltBranch (num 1) (closure n) (list 'ltLet (num n) (list 'loFrame (num 0) (sx-list (list (num 2) (num 0)))) (closure (+ n 1)))) (a-branch n)))))))

(define (symbol s) (list 'ldSym (nats (string->bytes s))))
(define (pair a b) (list 'ldPair a b))
(define (binding n g x k) (list 'ltLet (num n) (list 'loBind (num g) (num x)) k))
(define (bind n) (binding n 0 (- n 1) (return n)))
(define (constant n d k) (list 'ltLet (num n) (list 'loConst (list 'lvDatum d)) k))
# the action that prints is 1 frame out, between 2 others
(define binds
	(sx-list (list (list 'lbBody (num 0)
		(constant 2 'ldNil
			(binding 3 0 2
				(constant 4 (list 'ldTyped (nats (string->bytes "op")) (pair (symbol "write") (pair (list 'ldBytes (nats (string->bytes "bound\n"))) 'ldNil)))
					(binding 5 3 4
						(binding 6 5 2
							(list 'ltLet (num 7) (list 'loVar (num 6) (num 1) (num 0)) (list 'ltReturn (num 1) (num 7))))))))))))
(define with-bind (list (cons "binds" binds) (cons "long-bind" (long 4085 bind)) (cons "too-long-bind" (long 4086 bind))))

# a program of rank 1 with a block in an open arm, whose 2nd arm uses what is known from before the branch; and its blocks in a row
(define any (expt 2 63))
(define nested
	(raw-records 3 1
		(list '(37 0 0 0 0 0 0 0) '(38 64 0 1 0 0 0 3) '(74 0 0 2 0 0 0 0) '(42 0 0 3 1 1 0 0) '(56 0 0 0 3 0 0 0)
			'(79 0 1 1 1 2 1 1 1) (list 37 0 2 0 2 0 0 0 any 64) '(38 64 0 1 0 0 0 5) '(48 0 0 3 2 0 0 0) '(59 0 0 0 1 0 0 0)
			'(75 0 0 4 2 1 0 0) '(48 0 0 5 2 0 0 0) '(59 0 0 0 1 0 0 0)
			'(37 0 0 0 1 0 0 0) '(38 64 0 1 0 0 0 2) '(59 0 0 0 1 0 0 0))))
(define (o-let x f k) (list 'oLet (num x) f k))
(define (o-const n) (list 'oB (list 'bConst (num 64) (num n))))
(define exit-1 (list 'oExit (num 1)))
(define in-a-row
	(let ((ones (sx-list (list (num 1)))))
		(sx-list
			(list
				(list 'oBlock 'Nil
					(o-let 1 (o-const 3) (o-let 2 'oEmpty (o-let 3 (list 'oB (list 'bEq (num 1) (num 1)))
						(list 'oBranch (num 3) (list 'oNew (num 1) (num 1) (num 1) ones (num 2) 'Nil)
							(o-let 4 (list 'oGet (num 2) (num 1)) (o-let 5 (list 'oToAny (num 2)) exit-1)))))))
				(list 'oBlock (sx-list (list 'oAny (list 'oBv (num 64)))) (o-let 1 (o-const 5) (o-let 3 (list 'oToAny (num 2)) exit-1)))
				(list 'oBlock 'Nil (o-let 1 (o-const 2) exit-1))))))

(define (main sys)
	(lets ((args (cdr (command-line sys))) (dir (cadr args)) (fs (sys-fs sys)) (file (λ (name end) (string-append dir "/" name end))))
		(define (make)
			(define run (runtime fs))
			(define count (string->number (caddr args) 10))
			(define seed (string->number (cadddr args) 10))
			# whether the pass takes Q
			(define (write name q taken?)
				(let ((low (lz-lower run q)))
					(and (not (eq? low 'None))
						(begin
							(let ((rs (dialect-records-of run q)))
								(write-file fs (file name ".lisp") rs)
								# the mistake is behind the runtime
								(lets ((low high (take-while (λ (r) (< (car r) 83)) (split-records (list-tail (numbers rs) 8))))
										(m s (odd-field rs (length low) (next (+ seed (fold + 0 (string->bytes name)))))))
									(write-file fs (file name ".broken") m)))
							(if taken?
								(begin
									(write-file fs (file name ".want1") (object-records-of (cadr low)))
									(write-file fs (file name ".want0") (records-of (cadr (ol-program (cadr low)))))))
							#true))))
			(define (write-text c) (let ((q (lps-text (nats (string->bytes (cdr c)))))) (and (not (eq? q 'None)) (write (car c) (cadr q) #true))))
			(define (numbered name l) (zip cons (map (λ (i) (string-append name (number->string i 10))) (iota 0 1 (length l))) l))
			(define texts
				(append (numbered "e" elves)
					(if (= count 0) '()
						(append (numbered "t" (map cadr ends)) (numbered "r" (map (λ (i) (random-program seed i)) (iota 0 1 count)))))))
			(write-file fs (file "nested" ".lisp") nested)
			(write-file fs (file "nested" ".want1") (object-records-of in-a-row))
			(write-file fs (file "nested" ".want0") (records-of (cadr (ol-program in-a-row))))
			(for-each (λ (c) (if (not (write (car c) (caddr c) (cadr c))) (error "lisp: refused by the pass:" (car c)))) by-hand)
			(for-each (λ (c) (write-file fs (file (car c) ".bind") (dialect-records-of run (cdr c)))) with-bind)
			(let ((heap (heap-records fs "libs/yair/yart/heap/linux_amd64.yair")))
				(for-each (λ (c) (write-file fs (file (string-append "heap-" (car c)) ".bind") (with-heap heap (dialect-records-of run (cdr c))))) with-bind)
				(lets ((l (with-heap heap (dialect-records-of run binds))) (rs (split-records (list-tail (numbers l) 8))) (front _ (take-while (λ (r) (< (car r) 83)) rs)) (low (length front)))
					(let loop ((i 0) (s (next (+ seed 77))))
						(when (< i 24)
							# half of them in the collector
							(lets ((m s (odd-field l (if (< i 12) low (- (length rs) (length heap))) s)))
								(write-file fs (file (string-append "heap-" (number->string i 10)) ".broken") m)
								(loop (+ i 1) s))))))
			(let ((n (length (filter write-text texts))))
				(write-stdout sys (string-append (number->string n 10) " programs of the Lisp, of " (number->string (length texts) 10) "\n"))))
		(define (compare)
			(define (octets path) (bytevector->list (read-file fs path)))
			(define (check name end want)
				(let ((got (flat (octets (file name end)))) (want (octets (file name want))))
					(if (not (equal? got want))
						(let loop ((g (numbers got)) (w (numbers want)) (i 0))
							(if (or (null? g) (null? w) (not (= (car g) (car w)))) (error "lisp: differs:" (list name end 'word i 'got (if (null? g) g (take g (min 12 (length g)))) 'want (if (null? w) w (take w (min 12 (length w))))))
								(loop (cdr g) (cdr w) (+ i 1)))))))
			(for-each (λ (name) (check name ".out1" ".want1") (check name ".out0" ".want0")) (cddr args)))
		(if (string=? (car args) "make") (make) (compare))
		0))
