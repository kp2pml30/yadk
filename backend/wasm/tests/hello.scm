# Programs of the bottom subset as modules: DIR/N.wasm, and DIR/arithmetic.elf and DIR/wide.elf
# Usage: hello.scm DIR
(import (owl toplevel) (ya sys) (bootstrap sx lang sx) (only (backend amd64-bootstrap image) ab-image) (only (backend wasm image) bw-image))

(define (sx x) (cond ((number? x) (number->nat x)) ((pair? x) (cons (car x) (map sx (cdr x)))) (else x)))
(define (sx-list l) (foldr (λ (x r) (list 'Cons (sx x) r)) 'Nil l))
(define (block-of types body) (list 'bBlock (sx-list types) (sx (foldr (λ (op k) (append op (if k (list k) '()))) #f body))))
(define (block types . body) (block-of types body))
(define (word x c) `(bLet ,x (bConst 64 ,c)))
(define (nats . l) (sx-list l))
(define w '(bBv 64))

# writes TEXT, of at most 8 octets, and exits with the code C
(define (say text c)
	(let ((l (string->bytes text)))
		(list
			(block '() (word 1 65536) '(bLet 2 (bMmap 1)) (word 3 (foldr (λ (b n) (+ b (* 256 n))) 0 l)) '(bDo (bStore 2 8 3)) (word 4 1)
				(word 5 (length l)) '(bLet 6 (bFdWrite 4 2 5)) '(bLet 7 (bEq 6 5)) `(bLet 8 (bConst 64 ,c)) '(bExit 8)))))
# copies stdin; 1 after an error of a call, 3 without memory
(define copy
	(list
		(block '() (word 1 65536) '(bLet 2 (bMmap 1)) (word 3 #x100000000) '(bLet 4 (bLtu 2 3))
			(list 'bBranch 4 (list 'bJump 1 (nats 2)) '(bLet 5 (bConst 64 3) (bExit 5))))
		(block (list w) (word 2 0) (word 3 65536) '(bLet 4 (bFdRead 2 1 3)) '(bLet 5 (bLtu 3 4)) '(bLet 6 (bEq 4 2))
			(list 'bBranch 5 '(bLet 7 (bConst 64 1) (bExit 7)) (list 'bBranch 6 '(bExit 2) (list 'bJump 2 (nats 1 1 4)))))
		(block (list w w w) (word 4 1) '(bLet 5 (bFdWrite 4 2 3)) '(bLet 6 (bLtu 3 5))
			(list 'bBranch 6 '(bExit 4)
				(list 'bLet 2 '(bAdd 64 2 5) (list 'bLet 3 '(bSub 64 3 5) (list 'bLet 7 '(bConst 64 0) (list 'bLet 6 '(bEq 3 7)
					(list 'bBranch 6 (list 'bJump 1 (nats 1)) (list 'bJump 2 (nats 1 2 3)))))))))))
# asks for more than there is, then for nearly all, whose last octet it writes; an indirect jump goes to the end
(define (memory n)
	(list
		(block '() (word 1 #x10000000000) '(bLet 2 (bMmap 1)) (word 3 #xFFFFFFFFFFFFF000) '(bLet 4 (bLtu 2 3))
			(list 'bBranch 4 '(bLet 5 (bConst 64 4) (bExit 5)) (list 'bJump 1 'Nil)))
		(block '() (word 1 n) '(bLet 2 (bMmap 1)) (word 3 #x100000000) '(bLet 4 (bLtu 2 3)) '(bLet 5 (bAddr 2))
			(list 'bBranch 4 (list 'bJumpInd 5 (nats 1 2)) '(bLet 5 (bConst 64 2) (bExit 5))))
		(block (list w w) '(bLet 3 (bAdd 64 1 2)) (word 4 1) '(bLet 3 (bSub 64 3 4)) (word 5 263) '(bDo (bStore 3 1 5)) '(bLet 6 (bLoad 3 1))
			'(bExit 6))))

# products, quotients and rests of the words at the edges, a block for every width: 1 counts those that are wrong, and the exit
# code is 7 if none is
(define (edges n) (let ((h (expt 2 (- n 1)))) (if (= n 1) '(0 1) (if (= n 2) '(0 1 2 3) (list 0 1 (- h 1) h (- (* 2 h) 1))))))
(define (all f l) (foldr append '() (map f l)))
(define (checked n a b op c)
	`((bLet 2 (bConst ,n ,a)) (bLet 3 (bConst ,n ,b)) (bLet 4 ,op) (bLet 5 (bConst ,n ,c)) (bLet 6 (bEq 4 5)) (bLet 7 (bConst 1 0))
		(bLet 6 (bEq 6 7)) (bLet 6 (bZext 64 6)) (bLet 1 (bAdd 64 1 6))))
(define (checked-width n)
	(all
		(λ (a)
			(all
				(λ (b)
					(append (checked n a b `(bMul ,n 2 3) (modulo (* a b) (expt 2 n)))
						(if (= b 0) '() (append (checked n a b '(bDivu 2 3) (quotient a b)) (checked n a b '(bRemu 2 3) (remainder a b))))))
				(edges n)))
		(edges n)))
(define arithmetic
	(append (list (block '() (word 1 0) (list 'bJump 1 (nats 1))))
		(map (λ (n) (block-of (list w) (append (checked-width n) (list (list 'bJump (+ n 1) (nats 1)))))) (iota 1 1 65))
		(list (block (list w) (word 2 0) '(bLet 3 (bEq 1 2)) (list 'bBranch 3 '(bLet 4 (bConst 64 7) (bExit 4)) '(bLet 4 (bConst 64 1) (bExit 4)))))))
(define (by-0 op) (list (block '() (word 1 5) (word 2 0) `(bLet 3 (,op 1 2)) '(bExit 2))))

# the ops of 32 and 64 bits in the same way, at the edges and on random operands, to which 0 from a parameter is added, so that no
# compiler knows them
(define (signed n a) (if (< a (expt 2 (- n 1))) a (- a (expt 2 n))))
(define (halved a k) (let ((p (expt 2 k))) (quotient (- a (modulo a p)) p)))
(define (bitwise f)
	(λ (n a b)
		(let loop ((i 0) (a a) (b b) (p 1) (r 0))
			(if (= i n) r (loop (+ i 1) (quotient a 2) (quotient b 2) (* 2 p) (+ r (* p (f (modulo a 2) (modulo b 2)))))))))
(define (quotient-to-0 a b) (let ((q (quotient (abs a) (abs b)))) (if (eq? (< a 0) (< b 0)) q (- 0 q))))
(define (divides? n a b) (not (or (= b 0) (and (= a (expt 2 (- n 1))) (= b (- (expt 2 n) 1))))))
(define (always n a b) #t)
# (NAME WIDTH? RESULT-WIDTH? DEFINED? RESULT)
(define wide-ops
	(list
		(list 'bAnd #f #t always (bitwise (λ (a b) (* a b)))) (list 'bOr #f #t always (bitwise (λ (a b) (max a b))))
		(list 'bXor #f #t always (bitwise (λ (a b) (if (= a b) 0 1)))) (list 'bShlBy #t #t always (λ (n a b) (* a (expt 2 (modulo b n)))))
		(list 'bLshrBy #t #t always (λ (n a b) (halved a (modulo b n)))) (list 'bAshrBy #t #t always (λ (n a b) (halved (signed n a) (modulo b n))))
		(list 'bLts #t #f always (λ (n a b) (if (< (signed n a) (signed n b)) 1 0)))
		(list 'bDivs #t #t divides? (λ (n a b) (quotient-to-0 (signed n a) (signed n b))))
		(list 'bRems #t #t divides? (λ (n a b) (let ((a (signed n a)) (b (signed n b))) (- a (* b (quotient-to-0 a b))))))))
(define (wide-checked n a b op m c)
	`((bLet 8 (bTrunc ,n 9)) (bLet 2 (bConst ,n ,a)) (bLet 2 (bAdd ,n 2 8)) (bLet 3 (bConst ,n ,b)) (bLet 3 (bAdd ,n 3 8)) (bLet 4 ,op)
		(bLet 5 (bConst ,m ,(modulo c (expt 2 m)))) (bLet 6 (bEq 4 5)) (bLet 7 (bConst 1 0)) (bLet 6 (bEq 6 7)) (bLet 6 (bZext 64 6))
		(bLet 1 (bAdd 64 1 6))))
(define (next s) (modulo (+ (* s 6364136223846793005) 1442695040888963407) (expt 2 64)))
# about half of them are short
(define (random-of n s) (let ((v (quotient s (expt 2 (- 64 n)))) (k (modulo (quotient s 1024) (* 2 n)))) (if (< k n) (quotient v (expt 2 k)) v)))
(define random-pairs 100)
(define (pairs-of n s)
	(let ((h (expt 2 (- n 1))))
		(append
			(all (λ (a) (map (λ (b) (cons a b)) (list 0 1 (- n 1) n (+ n 1) (- (* 2 n) 1) (- h 1) h (+ h 5) (- (* 2 h) 1)))) (list 0 1 7 (- h 1) h (- (* 2 h) 7) (- (* 2 h) 1)))
			(let loop ((i 0) (s s)) (if (= i random-pairs) '() (let ((t (next s))) (cons (cons (random-of n s) (random-of n t)) (loop (+ i 1) (next t)))))))))
(define (wide-cases n o)
	(all
		(λ (p)
			(let ((a (car p)) (b (cdr p)))
				(if ((list-ref o 3) n a b)
					(wide-checked n a b (cons (car o) (if (cadr o) (list n 2 3) '(2 3))) (if (caddr o) n 1) ((list-ref o 4) n a b)) '())))
		(pairs-of n n)))
(define (constant-cases n)
	(all
		(λ (p)
			(let ((a (car p)))
				(append (if (= n 32) (wide-checked n a 0 '(bSext 64 2) 64 (signed n a)) '())
					(all (λ (k) (wide-checked n a 0 `(bAshr ,n ,k 2) n (halved (signed n a) k))) (list 0 1 3 (- n 1) n 63 64 200)))))
		(map (λ (a) (cons a 0)) (let ((h (expt 2 (- n 1)))) (list 0 1 7 (- h 1) h (- (* 2 h) 7) (- (* 2 h) 1) (quotient (expt 2 n) 3))))))
(define wide-arithmetic
	(let ((bodies (all (λ (n) (cons (constant-cases n) (map (λ (o) (wide-cases n o)) wide-ops))) '(32 64))))
		(append (list (block '() (word 1 0) (list 'bJump 1 (nats 1 1))))
			(zip (λ (i body) (block-of (list w w) (append (cons '(bLet 9 (bZext 64 2)) body) (list (list 'bJump (+ i 1) (nats 1 9))))))
				(iota 1 1 (+ 1 (length bodies))) bodies)
			(list (block (list w w) (word 2 0) '(bLet 3 (bEq 1 2)) (list 'bBranch 3 '(bLet 4 (bConst 64 7) (bExit 4)) '(bLet 4 (bConst 64 1) (bExit 4))))))))
(define (signed-by op n a b)
	(list (block '() `(bLet 1 (bConst ,n ,a)) `(bLet 2 (bConst ,n ,b)) `(bLet 3 (,op ,n 1 2)) '(bLet 4 (bConst 64 2)) '(bExit 4))))
(define trapping
	(all
		(λ (op)
			(all
				(λ (n)
					(let ((name (λ (s) (str (if (eq? op 'bDivs) "divs" "rems") n "-" s))))
						(append (list (cons (name "by-0") (signed-by op n 5 0)))
							# WASM has a rest here, 0
							(if (eq? op 'bDivs) (list (cons (name "overflow") (signed-by op n (expt 2 (- n 1)) (- (expt 2 n) 1)))) '()))))
				'(32 64)))
		'(bDivs bRems)))

(define programs
	(append trapping
		(list (cons "hello" (say "hello\n" 0)) (cons "seven" (say "" 7)) (cons "hang" (say "" 126)) (cons "copy" copy)
			(cons "arithmetic" arithmetic) (cons "wide" wide-arithmetic) (cons "divu-by-0" (by-0 'bDivu)) (cons "remu-by-0" (by-0 'bRemu))
			(cons "grow" (memory (- #x100000000 #x200000))) (cons "too-much" (memory #x100000000)))))

# an argument too few, one too many, a call of Linux, as many parameters as no engine takes
(define refused
	(list (list (block '() (list 'bJump 1 'Nil)) (block (list w) '(bExit 1))) (list (block '() (word 1 0) (list 'bJump 0 (nats 1))))
		(list (block '() (word 1 0) '(bLet 1 (bRead 1 1 1)) '(bExit 1))) (list (block '() (word 1 0) '(bExit 1)) (block (make-list 1000 w) '(bExit 1)))))

(define (main sys)
	(let ((dir (cadr (command-line sys))) (fs (sys-fs sys)))
		(for-each (λ (p) (if (not (eq? (bw-image (foldr (λ (b r) (list 'Cons b r)) 'Nil p)) 'None)) (error "hello: not refused" p))) refused)
		(define (write image name p)
			(let ((m (image (foldr (λ (b r) (list 'Cons b r)) 'Nil p))))
				(if (eq? m 'None) (error "hello: refused" name))
				(let loop ((l (cadr m)) (out '()))
					(if (eq? l 'Nil) (write-file fs (str dir "/" name) (reverse out)) (loop (caddr l) (cons (nat->number (cadr l)) out))))))
		(for-each (λ (p) (write bw-image (str (car p) ".wasm") (cdr p))) programs)
		(write ab-image "arithmetic.elf" arithmetic)
		(write ab-image "wide.elf" wide-arithmetic)
		0))
