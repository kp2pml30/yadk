# Programs of the bottom subset as modules: DIR/N.wasm
# Usage: hello.scm DIR
(import (owl toplevel) (ya sys) (bootstrap sx lang sx) (only (backend wasm image) bw-image))

(define (sx x) (cond ((number? x) (number->nat x)) ((pair? x) (cons (car x) (map sx (cdr x)))) (else x)))
(define (sx-list l) (foldr (λ (x r) (list 'Cons (sx x) r)) 'Nil l))
(define (block types . body) (list 'bBlock (sx-list types) (sx (foldr (λ (op k) (append op (if k (list k) '()))) #f body))))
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

(define programs
	(list (cons "hello" (say "hello\n" 0)) (cons "seven" (say "" 7)) (cons "hang" (say "" 126)) (cons "copy" copy)
		(cons "grow" (memory (- #x100000000 #x200000))) (cons "too-much" (memory #x100000000))))

# products and quotients, an argument too few, one too many, a call of Linux, as many parameters as no engine takes
(define refused
	(list (list (block '() (word 1 1) '(bLet 1 (bMul 64 1 1)) '(bExit 1))) (list (block '() (word 1 1) '(bLet 1 (bDivu 1 1)) '(bExit 1)))
		(list (block '() (word 1 1) '(bLet 1 (bRemu 1 1)) '(bExit 1)))
(list (block '() (list 'bJump 1 'Nil)) (block (list w) '(bExit 1))) (list (block '() (word 1 0) (list 'bJump 0 (nats 1))))
		(list (block '() (word 1 0) '(bLet 1 (bRead 1 1 1)) '(bExit 1))) (list (block '() (word 1 0) '(bExit 1)) (block (make-list 1000 w) '(bExit 1)))))

(define (main sys)
	(let ((dir (cadr (command-line sys))) (fs (sys-fs sys)))
		(for-each (λ (p) (if (not (eq? (bw-image (foldr (λ (b r) (list 'Cons b r)) 'Nil p)) 'None)) (error "hello: not refused" p))) refused)
		(for-each
			(λ (p)
				(let ((m (bw-image (foldr (λ (b r) (list 'Cons b r)) 'Nil (cdr p)))))
					(if (eq? m 'None) (error "hello: refused" (car p)))
					(let loop ((l (cadr m)) (out '()))
						(if (eq? l 'Nil) (write-file fs (str dir "/" (car p) ".wasm") (reverse out)) (loop (caddr l) (cons (nat->number (cadr l)) out))))))
			programs)
		0))
