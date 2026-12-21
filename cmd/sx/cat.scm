# The example of cmd/sxelf.sh: the input is the output
(define-library (cmd sx cat)
	(import (owl toplevel) (bootstrap sx lang sx))
	(export cat)
	(begin
		(define-sx cat ()
			(define-type Nat (or 'Z ('B0 Nat) ('B1 Nat)))
			(define-type (List t) (or ('Cons t (List t)) 'Nil))
			(define-type Out (or ('ok (List Nat)) 'err))
			(define-fn (main (input (List Nat))) Out `(ok ,input)))))
