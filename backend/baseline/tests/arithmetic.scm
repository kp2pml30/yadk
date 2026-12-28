# Products and divisions with each sign, up to the largest small integers and beyond; check.sh has what it prints
(define (show a b) (print a " " b ": " (* a b) " " (quotient a b) " " (remainder a b)))
(define (signs a b) (do (show a b) (show (- 0 a) b) (show a (- 0 b)) (show (- 0 a) (- 0 b))))
(define main (do (signs 17 5) (signs 5 17) (signs 536870911 1) (signs 23170 23170) (show -536870912 1) (print (quotient 536870911 -536870912))
	(signs 18446744073709551617 536870912) (show -536870913 -1)))
