# The example of cmd/sxcc.sh: the length of a list by a recursion that is not a loop
(define-library (cmd sx len)
	(import (owl toplevel) (bootstrap sx lang sx))
	(export len)
	(begin
		(define-sx len ()
			(define-type Bool (or 'True 'False))
			(define-type Peano (or 'PZ ('PS Peano)))
			(define-type (List t) (or ('Cons t (List t)) 'Nil))
			(define-fn (list-peano (l (List t))) Peano (match l ('Nil 'PZ) (('Cons _ r) `(PS ,(list-peano r)))))
			(define-fn (main) Bool (match (list-peano '(Cons True (Cons False Nil))) (('PS ('PS 'PZ)) 'True) (_ 'False))))))
