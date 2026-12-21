# SX cc's `c-p4c-src?` on the YAIR examples' blocks and data (work/SX/cmd/yair.scm's output): `True` on each, `False` on
# each mutation that breaks one clause of R3.1.3's `p4c_src`. Usage: ya-elab -I work -I . THIS TERM...

(import (owl toplevel) (ya sys) (bootstrap sx lang sx) (bootstrap sx-compiler src top value) (bootstrap sx-compiler src bk src))

(define (eqv a b) (if (equal? a b) 'True 'False))

(define (check name got want)
	(if (equal? got want) #t (begin (debug-print "FAIL " name ": got " got ", expected " want) #f)))

(define (lines s)
	(let loop ((cs (string->list s)) (cur '()) (acc '()))
		(cond
			((null? cs) (reverse (if (null? cur) acc (cons (list->string (reverse cur)) acc))))
			((eq? (car cs) #\newline) (loop (cdr cs) '() (if (null? cur) acc (cons (list->string (reverse cur)) acc))))
			(else (loop (cdr cs) (cons (car cs) cur) acc)))))

# the blocks with block 0's body replaced by F of it
(define (body0 l f) (list 'pair (let ((b (cadr l))) (list 'block (cadr b) (caddr b) (f (cadddr b)))) (caddr l)))
# the innermost terminator of a body replaced by X
(define (term-to b x) (if (memq (car b) '(exit jmp)) x (append (list (car b) (cadr b) (caddr b)) (list (term-to (cadddr b) x)))))

(define (main sys)
	(let loop ((fs (cdr (command-line sys))) (ok #t))
		(if (null? fs)
			(if ok 0 1)
			(lets ((ls (lines (read-file-string (sys-fs sys) (car fs))))
					(l (sx-read-value (car ls)))
					(d (sx-read-value (cadr ls)))
					(old (cadr d))
					(name (car fs)))
				(loop (cdr fs)
					(and ok
						(check (string-append name ": ok") (c-p4c-src? eqv l d) 'True)
						(check (string-append name ": no blocks") (c-p4c-src? eqv 'nil d) 'False)
						(check (string-append name ": exit of an unbound index")
							(c-p4c-src? eqv (body0 l (λ (b) (term-to b '(exit (s (s (s (s (s (s (s (s (s (s cz)))))))))))))) d) 'False)
						(check (string-append name ": exit of a 64-bit word")
							(c-p4c-src? eqv (body0 l (λ (b) (list 'op (list 'fConst64 (number->nat 7)) 'nil '(exit cz)))) d) 'False)
						(check (string-append name ": table exponent 32")
							(c-p4c-src? eqv l (list 'data (list 'old (number->nat 32) (caddr old) (cadddr old)) (caddr d))) 'False)
						(check (string-append name ": heap octets past its length")
							(c-p4c-src? eqv l (list 'data old (list 'pair (list 'heap 'cz (number->nat 1) (number->nat 1) (list 'Cons 'Z (list 'Cons 'Z 'Nil))) 'nil))) 'False)
						(check (string-append name ": heap octets short of its length")
							(c-p4c-src? eqv l (list 'data old (list 'pair (list 'heap 'cz (number->nat 3) (number->nat 3) (list 'Cons 'Z 'Nil)) 'nil))) 'True)
						(check (string-append name ": 2 heaps")
							(let ((h (list 'heap 'cz (number->nat 1) (number->nat 1) (list 'Cons 'Z 'Nil))))
								(c-p4c-src? eqv l (list 'data old (list 'pair h (list 'pair h 'nil))))) 'False)
						(check (string-append name ": octet 256")
							(c-p4c-src? eqv l (list 'data old (list 'pair (list 'heap 'cz (number->nat 1) (number->nat 1) (list 'Cons (number->nat 256) 'Nil)) 'nil))) 'False)))))))
