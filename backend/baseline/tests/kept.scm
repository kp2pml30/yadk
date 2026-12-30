# A program in M-YAIR, on stdout: beside 0 to 18 objects and nothing else it makes one of a known size, and one of a size that it reads. Then it keeps more and
# more until there is no memory left, and exits with 3 if all is as it has to be
(import (owl toplevel) (ya sys))

(define most 18)
(define (names n) (foldr (λ (i r) (string-append " x" (str i) r)) "" (iota 0 1 n)))
(define (typed n) (foldr (λ (i r) (string-append " (x" (str i) " any)" r)) "" (iota 0 1 n)))
# the object I has I in its octets, and itself in its slot
(define (checks n)
	(foldr (λ (i r) (string-append "\t(check " (str (+ i 10)) " (= (any-read-octets 64 x" (str i) " 0) " (str i) "))\n\t(check " (str (+ i 40)) " (any-eq (any-read-slot x" (str i) " 0) x" (str i) "))\n" r))
		"" (iota 0 1 n)))
(define (blocks n)
	(let ((s (str n)))
		(string-append
			"(block known-" s " (" (typed n) ") (ref_new 1 8 (made-" s " (" (names n) ")) (no-memory ())))\n"
			"(block made-" s " ((x" s " any)" (typed n) ")\n\t(any-write-octets 64 x" s " 0 " s ") (any-write-slot x" s " 0 x" s ")\n" (checks (+ n 1))
			"\t(let slots (any-read-octets 64 x" s " 0))\n\t(ref_new slots (+ slots 9) (read-" s " (" (names n) " x" s ")) (no-memory ())))\n"
			"(block read-" s " ((o any)" (typed (+ n 1)) ")\n" (checks (+ n 1))
			"\t(check 70 (= (any-read-octets 8 o (+ (any-read-octets 64 x" s " 0) 8)) (const 8 0)))\n"
			(if (= n most) "\t(jump eat (x0)))\n" (string-append "\t(jump known-" (str (+ n 1)) " (" (names (+ n 1)) ")))\n")))))
(define (main sys)
	(write-stdout sys
		(string-append
			"(dialect int)\n(dialect ref)\n(dialect linux_amd64)\n(macro (check n x) (unless x (linux_amd64_exit n)))\n"
			"(block main () (jump known-0 ()))\n(block no-memory () (linux_amd64_exit 3))\n"
			"(block eat ((x any)) (ref_new 1 #x100000 (eaten (x)) (no-memory ())))\n(block eaten ((o any) (x any)) (any-write-slot o 0 x) (jump eat (o)))\n"
			(foldr (λ (n r) (string-append (blocks n) r)) "" (iota 0 1 (+ most 1)))))
	0)
