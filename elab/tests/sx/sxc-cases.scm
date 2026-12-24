# The cases of the tests of both SX compilers (sxc.scm, ../sx-baseline/cases.scm): functions of sxc-progs, base or nat at values;
# their results in ya-lisp are the values that a compiled program compares with, by sx-equal?

(define-library (sxc-cases)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (sxc-progs))
	(export cases case-calls test-of down-calls)
	(begin
		(define (nats x)
			(cond ((integer? x) (number->nat x)) ((pair? x) (cons (nats (car x)) (nats (cdr x)))) (else x)))
		(define (to-list l) (foldr (λ (x r) (list 'Cons (nats x) r)) 'Nil l))
		(define list-20 (to-list (iota 0 1 20)))
		(define list-789 (to-list '(7 8 9)))
		(define opts '(Cons None (Cons (Some (B1 Z)) (Cons (Some Z) Nil))))
		(define (each f code argss) (map (λ (args) (list f code (nats args))) argss))

		# (NAME K ((FUNCTION CLOSURE (ARG ...)) ...) [EXPECTED EXIT]): with EXPECTED, the program compares with that instead
		(define cases
			(list
				(list "peano" 9 (list (list 'peano-len peano-len (list list-20)) (list 'peano-add peano-add '((PS (PS PZ)) (PS (PS (PS PZ)))))))
				(list "list-len" 9 (list (list 'list-len list-len (list list-20))))
				(list "append" 10 (each 'list-append list-append (list (list list-20 list-789) '(Nil Nil) (list 'Nil list-789) (list list-789 'Nil))))
				(list "reverse" 9 (list (list 'list-rev list-rev (list list-20 'Nil))))
				(list "add" 11 (each 'nat-add nat-add '((123456789012345678901234567890 987654321) (18446744073709551615 1) (0 7) (7 0))))
				(list "mul" 12 (each 'nat-mul nat-mul '((65537 4294967295) (0 5) (5 0) (12 12))))
				(list "arithmetic" 12
					(append (each 'nat-sub nat-sub '((1000000 77777) (3 4))) (each 'nat-shr nat-shr '((1000000 5))) (each 'nat-range nat-range '((13)))))
				(list "rot" 11 (each 'rot rot '(((Rec8 1 2 3 4 5 6 7 8) 5))))
				(list "equal" 9
					(each 'eq-list eq-list
						(list (list opts opts) (list opts '(Cons None (Cons (Some 3) (Cons (Some Z) Nil)))) (list opts '(Cons None Nil)))))
				(list "equal-wide" 9
					(each 'eq-rec16 eq-rec16
						(map (λ (l) (list (cons 'Rec16 (iota 1 1 17)) (cons 'Rec16 l)))
							(list (iota 1 1 17) '(1 2 0 4 5 6 7 8 9 10 11 12 13 14 15 16) '(1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 0)))))
				(list "alternatives" 9
					(append
						(each 'strip strip '(((Line (Dot 1) Void)) ((Line (Dot 1) (Dot 2))) (Void)))
						(each 'strip-in strip-in
							'(((Some (Line (Dot 1) Void))) ((Some (Line (Dot 1) (Dot 2)))) ((Some (Wrap (Some (Dot 3))))) ((Some (Wrap None))) (None)))))
				(list "wide" 11 (append (each 'wide wide '((5))) (each 'big big '((1000)))))
				(list "join" 11 (each 'join join (list (list 4 'Nil) (list 0 (to-list '(6 7))) (list 9 (to-list '(3 7 8))) (list 2 (to-list '(3 7 8))))))
				(list "instances" 10 (list (list 'sum-to sum-to (list (to-list '(12 5 31))))))
				(list "shape" 10
					(each 'shape shape
						'(((Line (Dot 1) (Dot 9))) ((Line (Dot 9) (Dot 2))) ((Line (Line (Dot 4) (Dot 1)) Void)) (Void)
							((Line (Line (Dot 1) (Dot 2)) (Line Void (Wrap None)))) ((Wrap (Some (Dot 12)))) ((Wrap (Some (Line (Dot 3) (Dot 3))))))))
				(list "both" 9 (each 'both both '((True True) (True False) (False True) (False False))))
				(list "wrong" 9 (list (list 'list-len list-len (list list-20))) (number->nat 21) 1)
				(list "wrong-append" 9 (list (list 'list-append list-append (list list-20 list-789))) list-789 1)))

		# ((FUNCTION (ARG ...) EXPECTED) ...)
		(define (case-calls c)
			(map (λ (f) (list (car f) (caddr f) (if (pair? (cdddr c)) (cadddr c) (apply (cadr f) (caddr f))))) (caddr c)))
		# n calls deep
		(define (down-calls n) (list (list 'down (list (number->nat n)) (number->nat n))))
		# an expression that is YES if all calls give what is expected, else NO
		(define (test-of calls yes no)
			(foldr
				(λ (c more) (list 'if (list 'sx-equal? (cons (car c) (map (λ (a) (list 'quote a)) (cadr c))) (list 'quote (caddr c))) more no))
				yes calls))))
