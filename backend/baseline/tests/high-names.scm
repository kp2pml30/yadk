# Records of rank 1 with small integers, where a value has the highest name that is taken, across an op that needs names of its own: DIR/NAME.1 each.
# As an ELF and as a module each exits with that value, 7
# Usage: ya-elab -I . high-names.scm DIR
(import (owl toplevel) (ya sys) (backend baseline tests records))

(define any (expt 2 63))
(define (exits x) (list 59 0 0 0 x 0 0 0))
(define (across . ops) (raw-records 1 1 (append '((37 0 0 0 0 0 0 0) (38 30 0 1 0 0 0 5) (38 64 0 4093 0 0 0 7)) (append ops (list (exits 4093))))))
# sealed and unsealed, with the value as an argument; the other blocks exit with 91 and 92
(define unsealed
	(raw-records 5 1
		(list '(37 0 0 0 0 0 0 0) '(38 64 0 1 0 0 0 2) '(38 64 0 2 0 0 0 0) '(79 0 0 1 2 1 2 0)
			(list 37 0 1 0 1 0 0 0 any) '(74 0 0 2 0 0 0 0) '(112 0 0 0 2 1 2 0) '(38 64 0 4092 0 0 0 7) '(113 0 1 1 2 3 4 1 4092)
			'(37 0 0 0 2 0 0 0) '(38 64 0 1 0 0 0 91) (exits 1)
			(list 37 0 2 0 3 0 0 0 any 64) (exits 2)
			'(37 0 0 0 4 0 0 0) '(38 64 0 1 0 0 0 92) (exits 1))))

(define (main sys)
	(for-each (λ (p) (write-file (sys-fs sys) (string-append (cadr (command-line sys)) "/" (car p) ".1") (with-small (cdr p))))
		(list (cons "wrap" (across '(114 0 0 2 1 0 0 0))) (cons "unwrap" (across '(74 0 0 2 0 0 0 0) '(116 0 0 3 2 0 0 0)))
			(cons "to-any" (across '(39 0 0 2 0 0 0 0) '(48 0 0 3 2 0 0 0))) (cons "unseal" unsealed)))
	0)
