# Unit tests of MMU in chunks: ya-lisp ya-elab/mmu-unit.scm DIR prints each failure and a summary;
# DIR gets a theorem whose proof is over 16 MiB, written and read back

(import (only (owl bytevector) bytevector-max-length) (mm0 lex) (out mmu) (ya hash))

(define out-chunk 1048576)

(define (bytes s) (list->bytevector (string->bytes s)))

(define (bytes->list s) (bytevector->list (bytes s)))

(define (lengths bvs) (map bytevector-length bvs))

(define (as-list bvs) (foldr (λ (bv tl) (append (bytevector->list bv) tl)) '() bvs))

# the items of chunks as text written back by item-chunks, or the message
(define (round-trip chunks)
	(lets ((items atoms (mmu-read-chunks chunks empty-atoms)))
		(if (string? items) items (as-list (foldr append '() (map item-chunks items))))))

(define small
	"(sort wff strict provable)

(term im ((a wff ()) (b wff ())) (wff ()))

(local def id ((a wff ())) (wff ())
()
a)

(axiom ax_1 ((a wff ()) (b wff ()))
()
(im a (im b a)))

(theorem a1i ((a wff ()) (b wff ()))
((h b)) (im a b)
() -- )) a comment (
(ax_1 (b a) h--1 h))

(local theorem t2 ((a wff ()))
() (im a a) ()
(:let H1 (ax_1 (a a))
(ax_mp (a a) H1
H1)))

")

# every split of small in 2, and small in 1-byte chunks, reads as small does
(define (split-tests)
	(lets ((bv (bytes small)) (n (bytevector-length bv)) (whole (round-trip (list bv))))
		(list
			(list "whole small" (string? whole) #f)
			(list "every split"
				(let loop ((k 0) (bad '()))
					(if (> k n) (reverse bad)
						(loop (+ k 1) (if (equal? (round-trip (list (bytevector-copy bv 0 k) (bytevector-copy bv k n))) whole) bad (cons k bad)))))
				'())
			(list "1-byte chunks" (equal? (round-trip (map (λ (b) (bytevector b)) (bytevector->list bv))) whole) #t)
			(list "empty chunks" (equal? (round-trip (list (bytevector) bv (bytevector))) whole) #t)
			(list "no chunks" (round-trip '()) '())
			(list "unclosed across chunks"
				(round-trip (list (bytes "(theorem t () () (p)\n() (open") (bytes " -- not a close )")))
				"byte 46: a declaration is not closed"))))

(define (chunk-tests)
	(define (a-chars n) (map (λ (_) 97) (iota 0 1 n)))
	(list
		(list "just below" (lengths (chars-chunks "" (a-chars (- out-chunk 1)))) (list (- out-chunk 1)))
		(list "exactly 1 chunk" (lengths (chars-chunks "" (a-chars out-chunk))) (list out-chunk))
		(list "1 byte over" (lengths (chars-chunks "" (a-chars (+ out-chunk 1)))) (list out-chunk 1))
		(list "exactly 2 chunks" (lengths (chars-chunks "x" (a-chars (- (* 2 out-chunk) 1)))) (list out-chunk out-chunk))
		(list "nothing" (chars-chunks "" '()) '())
		# a 2-byte character from the last byte of the first chunk on stays whole
		(list "UTF-8 at the edge"
			(let ((cs (chars-chunks "" (append (a-chars (- out-chunk 1)) (list 233 98)))))
				(list (lengths cs) (bytevector->list (bytevector-copy (car cs) (- out-chunk 1) (+ out-chunk 1))) (bytevector->list (cadr cs))))
			(list (list (+ out-chunk 1) 1) '(195 169) '(98)))
		(list "lazy tails" (as-list (chars-chunks "t" (cons 97 (λ () (cons 98 (λ () '())))))) (bytes->list "tab"))))

# a theorem whose proof is a long name 4500 times: over 16 MiB, written and read back
(define (big-tests fs dir)
	(lets ((h (string->symbol (list->string (map (λ (i) (+ 97 (modulo i 26))) (iota 0 1 4000)))))
			(d (list 'theorem 'big '() (list (list h '(top))) '(top)))
			(p (cons 'ax (cons '() (map (λ (_) h) (iota 0 1 4500)))))
			(chars n-shared (proof-mmu p (list h)))
			(chunks (append (chars-chunks (string-append (theorem-mmu d 'pub) "()\n") chars) (list decl-end)))
			(size (fold + 0 (lengths chunks)))
			(path (string-append dir "/big.mmu"))
			(written (write-file fs path chunks))
			(back (read-file-chunks fs path))
			(items atoms (mmu-read-chunks back empty-atoms)))
		(list
			(list "big over 16 MiB" (> size bytevector-max-length) #t)
			(list "big chunks fit" (all (λ (n) (<= n bytevector-max-length)) (lengths chunks)) #t)
			(list "big shares nothing" n-shared 0)
			(list "big read" (if (string? items) items (map item-name items)) '(big))
			(list "big written back" (and (pair? items) (equal? (blake3 (item-chunks (car items))) (blake3 chunks))) #t)
			(list "big proof bytes"
				(and (pair? items) (fold + 0 (lengths (item-proof-chunks (car items)))))
				(- size (bytevector-length (text-bytes (theorem-mmu d 'pub))) (bytevector-length decl-end))))))

(define (main sys)
	(let ((args (cdr (command-line sys))))
		(if (not (= (length args) 1))
			(begin (write-stderr sys "usage: ya-lisp ya-elab/mmu-unit.scm DIR\n") 2)
			(let loop ((ts (append (split-tests) (chunk-tests) (big-tests (sys-fs sys) (car args)))) (failed 0) (n 0))
				(if (null? ts)
					(begin
						(write-stdout sys (string-append "mmu-unit: " (number->string n 10) " tests, " (number->string failed 10) " failed\n"))
						(if (= failed 0) 0 1))
					(let* ((t (car ts)) (ok (equal? (cadr t) (caddr t))))
						(if (not ok)
							(write-stdout sys
								(string-append "FAIL " (car t) ": got " (list->string (render (cadr t) '()))
									", expected " (list->string (render (caddr t) '())) "\n")))
						(loop (cdr ts) (if ok failed (+ failed 1)) (+ n 1))))))))
