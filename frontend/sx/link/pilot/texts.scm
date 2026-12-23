# The texts of the programs that are linked here
(define-library (frontend sx link pilot texts)
	(import (owl toplevel))
	(export cat-text)
	(begin
		# cmd/sx/cat.scm
		(define cat-text (string->bytes "(define-type Nat (or 'Z ('B0 Nat) ('B1 Nat)))
(define-type (List t) (or ('Cons t (List t)) 'Nil))
(define-type Out (or ('ok (List Nat)) 'err))
(define-fn (main (input (List Nat))) Out `(ok ,input))
"))))
