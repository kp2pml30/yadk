# Records of rank 1, where a value has the highest name that is taken, across an op that needs names of its own: DIR/NAME.1 each.
# As an ELF and as a module each exits with that value, 7
# Usage: ya-elab -I . high-names.scm DIR
(import (owl toplevel) (ya sys) (backend baseline tests records))

(define any (expt 2 63))
(define (exits x) (list 59 0 0 0 x 0 0 0))
(define (across . ops) (raw-records 1 1 (append '((37 0 0 0 0 0 0 0) (38 30 0 1 0 0 0 5) (38 64 0 4092 0 0 0 7)) (append ops (list (exits 4092))))))
# sealed and unsealed, with the value as an argument; the other blocks exit with 91 and 92
(define unsealed
	(raw-records 5 1
		(list '(37 0 0 0 0 0 0 0) '(38 64 0 1 0 0 0 2) '(38 64 0 2 0 0 0 0) '(79 0 0 1 2 1 2 0)
			(list 37 0 1 0 1 0 0 0 any) '(74 0 0 2 0 0 0 0) '(112 0 0 0 2 1 2 0) '(38 64 0 4092 0 0 0 7) '(113 0 1 1 2 3 4 1 4092)
			'(37 0 0 0 2 0 0 0) '(38 64 0 1 0 0 0 91) (exits 1)
			(list 37 0 2 0 3 0 0 0 any 64) (exits 2)
			'(37 0 0 0 4 0 0 0) '(38 64 0 1 0 0 0 92) (exits 1))))
# OPS on the new object 1 with 1 slot and 8 octets, where 2 is 0, 3 is 0 that the compiler doesn't know, and 5 is the Klass of 1; then the exit with X
(define (on-object x . ops)
	(raw-records 3 1
		(append (list '(37 0 0 0 0 0 0 0) '(38 64 0 1 0 0 0 1) '(38 64 0 2 0 0 0 8) '(79 0 0 1 2 1 2 0) '(37 0 0 0 2 0 0 0) '(38 64 0 1 0 0 0 91) (exits 1)
				(list 37 0 1 0 1 0 0 0 any) '(38 64 0 2 0 0 0 0) '(40 64 0 3 2 2 0 0) '(131 0 0 5 1 0 0 0) '(38 64 0 4092 0 0 0 7))
			(append ops (list (exits x))))))
(define with-integers
	(list (cons "wrap" (across '(114 0 0 2 1 0 0 0))) (cons "unwrap" (across '(74 0 0 2 0 0 0 0) '(116 0 0 3 2 0 0 0)))))
(define all
	(append
		(list (cons "to-any" (across '(39 0 0 2 0 0 0 0) '(48 0 0 3 2 0 0 0))) (cons "unseal" unsealed)
			(cons "stored" (on-object 4 '(78 8 0 0 1 2 4092 0) '(77 8 0 4 1 2 0 0))) (cons "stored-any" (on-object 4 '(78 8 0 0 1 3 4092 0) '(77 8 0 4 1 3 0 0))))
		(map (λ (r) (cons (string-append "across-" (number->string (car r) 10) "-" (number->string (list-ref r 5) 10)) (on-object 4092 r)))
			'((77 8 0 4 1 2 0 0) (77 8 0 4 1 3 0 0) (78 8 0 0 1 2 1 0) (78 8 0 0 1 3 1 0) (131 0 0 4 1 0 0 0) (132 0 0 4 1 0 0 0) (133 0 0 4 5 0 0 0) (134 0 0 4 1 0 0 0)
				(135 0 0 4 1 0 0 0) (136 0 0 4 1 0 0 0) (137 0 0 4 0 0 0 0)))))

(define (main sys)
	(define (write name l) (write-file (sys-fs sys) (string-append (cadr (command-line sys)) "/" name ".1") l))
	(for-each (λ (p) (write (car p) (with-small (cdr p)))) (append with-integers all))
	(for-each (λ (p) (write (string-append (car p) "-plain") (cdr p))) all)
	0)
