# SX cc backend end to end: `c-p4c-compile` of the octet example (blocks of the Python mirror,
# `work/SX/cc/ex/blocks.scm`; data `r34_data ex_mod ws_xArgs fgxm_nine (Tb1 u2)` as ex_elf.py
# builds it) written to OUT, then layout checks. Usage: ya-elab -I work THIS OUT

(import (owl toplevel) (ya sys) (SX lisp sx) (SX lisp nat) (SX cc base) (SX cc yair) (SX cc bk layout)
	(SX cc bk image) (SX cc ex blocks))

(define (nats x)
	(cond
		((number? x) (number->nat x))
		((pair? x) (cons (nats (car x)) (nats (cdr x))))
		(else x)))
(define (to-list l) (if (null? l) 'Nil (list 'Cons (car l) (to-list (cdr l)))))
(define (from-list l)
	(let loop ((l l) (out '())) (if (eq? l 'Nil) (reverse out) (loop (caddr l) (cons (nat->number (cadr l)) out)))))
(define (to-irl l) (if (null? l) 'nil (list 'pair (car l) (to-irl (cdr l)))))
(define (idx k) (if (= k 0) 'cz (list 's (idx (- k 1)))))
(define (repeat n x) (let loop ((n n) (out '())) (if (= n 0) out (loop (- n 1) (cons x out)))))

(define page 65536)
(define w64 '(tWord w64))
(define s0 (to-irl (repeat 4 w64)))
# `r34_row`: handle, element type, the cells of `r34_tab T X Y 2^K`
(define (row h e t x y) (list 'tab (idx h) e (to-irl (append (repeat t x) (repeat (- 32 t) y)))))
(define (word n) (list 'wordV (number->nat n)))
(define code-mz (list 'codeV (number->nat ex-code-mz)))
(define data
	(list 'data
		(list 'old (number->nat 5) (to-irl (map word '(1 0 0 0)))
			(to-irl
				(append
					(list (row 0 w64 1 (word (expt 2 32)) (word 0)))
					(map (λ (h) (row h w64 0 (word 0) (word 0))) '(1 2 3 4 5))
					(map (λ (h) (row h (list 'tCode s0) 0 code-mz code-mz)) '(6 7))
					(list (row 8 w64 1 (word 9) (word 0))))))
		(to-irl (list (list 'heap 'cz (number->nat page) (to-list (map number->nat (append '(0 1) (repeat (- page 2) 0)))))))))
(define blocks (nats ex-blocks))

(define (check name got want)
	(if (equal? got want) #t (begin (debug-print "FAIL " name ": got " got ", expected " want) #f)))

(define (n x) (number->nat x))
# the index functions the bridges use, at each node of the mirror's layout
(define (node-ok e)
	(let* ((j (list-ref e 0)) (m (list-ref e 1)) (t (list-ref e 2)) (x (c-bk-node blocks (n j) (n m) (n t))))
		(and
			(check (list "bk_en" e) (nat->number (c-bk-en blocks (n j) (n m) (n t))) (list-ref e 3))
			(check (list "p4c_idx" e) (nat->number (c-p4c-idx blocks (n j) (n m) (n t) 'Z)) (list-ref e 4))
			(check (list "p4c_size" e) (and (eq? (car x) 'Some) (nat->number (c-p4c-size (cadr x)))) (list-ref e 5))
			(check (list "bk_gl" e) (< t (nat->number (c-bk-gl (cadr (c-bk-node blocks (n j) (n m) 'Z))))) #t))))
(define (last-m j) (fold (λ (acc e) (if (= (car e) j) (max acc (cadr e)) acc)) 0 ex-nodes))
(define huge
	(list 'data (cadr data) (to-irl (list (list 'heap 'cz (number->nat (expt 2 31)) 'Nil)))))

(define (main sys)
	(let* ((args (command-line sys))
			(out (list-ref args (- (length args) 1)))
			(tot (nat->number (c-p4c-total blocks)))
			(r (c-p4c-compile nat-eq blocks data))
			(ok (and
					(check "total slots" tot 1520)
					(check "blocks" (nat->number (c-bk-nb blocks)) 19)
					(all node-ok ex-nodes)
					(check "bk_n" (map (λ (j) (nat->number (c-bk-n blocks (n j)))) (iota 0 1 19)) (map last-m (iota 0 1 19)))
					(check "slot table" (nat->number (list-len (c-p4c-E nat-eq blocks data))) tot)
					(check "data cells" (nat->number (list-len (c-p4c-DV nat-eq blocks data))) (+ 64 (* 9 32)))
					(check "extent over 2^31" (c-p4c-compile nat-eq blocks huge) 'err)
					(check "ok" (car r) 'ok))))
		(if ok
			(let ((img (from-list (cadr r))))
				(write-file (sys-fs sys) out img)
				(write-stdout sys (string-append "sx cc image: " (number->string (length img) 10) " octets\n"))
				0)
			1)))
