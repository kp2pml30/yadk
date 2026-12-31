# What the walks over the compiler take as given for an input of rank 0 whose output is an ELF
(define-library (backend baseline proof rank-0)
	(import (owl toplevel))
	(export rank-0 rank-0-blocks)
	(begin
		# the fields of the arena that have 1 value then
		(define rank-0
			'((fixed ("rank" . 0) ("lowest" . 0) ("ops" . 37) ("final" . 37) ("shift" . 0) ("heap" . 0) ("stage" . 0) ("lambda" . 0) ("lambda-end" . 0))))
		(define (inside . xs) (list (list 'options (cons 'insides xs))))
		(define (zero . xs) (list (list 'options (cons 'fixed (map (λ (x) (cons x 0)) xs)))))
		# a field of the arena at which the block writes a word
		(define (with-field x field zeros) (append (inside (ilist x field 8)) (apply zero zeros)))
		# and by block: the parameters and words that are 0, as the rank, `to` and whether records are written are, and those that are addresses in the arena
		(define rank-0-blocks
			(append
				(list
					(cons "assign" (inside '(X2 "places" . 16)))
					(cons "assign+14" (inside '(X2 "places" . 16)))
					(cons "undo" (inside '(V4 "places" . 16)))
					(cons "given+41" (inside '(X6 "head" . 8)))
					(cons "next-record+127" (inside '(X4 "current" . 112)))
					# these write at the end of the output with its old value and with the one in `pos`
					(cons "locked+44" '((options (parameters ("pos" . X5)))))
					(cons "sink-finish+80" '((options (parameters ("pos" . X6)))))
					(cons "compile+1657" (with-field 'X9 "final" '(X6 X7 X8)))
					(cons "compile+1654" (with-field 'X9 "longest" '(X6 X7 X8)))
					(cons "compile+1651" (with-field 'X9 "heap-size" '(X6 X7 X8)))
					(cons "compile+1648" (with-field 'X9 "code-end" '(X6 X7 X8)))
					(cons "compile+1646" (with-field 'X9 "code-from" '(X6 X7 X8)))
					(cons "compile+1643" (with-field 'X9 "code-room" '(X6 X7 X8)))
					(cons "compile+1624" (with-field 'X11 "marked" '(X6 X7 X8))))
				(map (λ (x) (cons (car x) (apply zero (cdr x))))
					'(("compile" V2) ("compile+1664" X5 V1) ("compile+1660" X5 X6 X7) ("compile+1638" X6 X7 X8) ("compile+1629" X5 X6 X7 X10) ("compile+1625" X5 X6 X7)
						("clear-header" X6 X7 X8) ("compile+1619" X6 X7) ("compile+1608" X6 X7) ("compile+1597" X6 X7) ("compile+1590" X6 X7) ("compile+1579" X4 X5) ("clear-blocks" X3 X4)
						("clear-names" X3 X4) ("no-shapes" X3 X4) ("no-hashes" X3 X4) ("fill-order" X4 X5) ("compile+1355" X2 X3) ("compile-lift-used+860" X3 X4)
						("compile-float-used+860" X3 X4) ("compile-object-used+860" X3 X4) ("compile+1330" X2 X3)))))))
