# Bool, Nat and the Nat helpers, in SX

(define-library (bootstrap sx lang nat)
	(import (owl toplevel) (bootstrap sx lang sx))
	(export sx-nat nat-inc nat-dbl nat-add nat-mul nat-cmp nat-le nat-eq)
	(begin
		(define-sx sx-nat ()
			(define-type Bool (or 'True 'False))
			(define-type Nat (or 'Z ('B0 Nat) ('B1 Nat)))
			(define-type Ordering (or 'Lt 'Eq 'Gt))
			(define-fn (nat-inc (x Nat)) Nat+
				(match x
					('Z 1)
					(('B0 n) `(B1 ,n))
					(('B1 n) `(B0 ,(nat-inc n)))))
			(define-fn (nat-dbl (x Nat)) Nat
				(match x
					('Z 'Z)
					((or ('B0 _) ('B1 _)) `(B0 ,x))))
			(define-fn (nat-add (x Nat) (y Nat)) Nat
				(match x
					('Z y)
					(('B0 a)
						(match y
							('Z x)
							# a + b is not Z, but not known to be
							(('B0 b) (nat-dbl (nat-add a b)))
							(('B1 b) `(B1 ,(nat-add a b)))))
					(('B1 a)
						(match y
							('Z x)
							(('B0 b) `(B1 ,(nat-add a b)))
							(('B1 b) `(B0 ,(nat-inc (nat-add a b))))))))
			(define-fn (nat-mul (x Nat) (y Nat)) Nat
				(match x
					('Z 'Z)
					(('B0 a) (nat-dbl (nat-mul a y)))
					(('B1 a) (nat-add y (nat-dbl (nat-mul a y))))))
			# 2a against 2b+1 is a against b but Eq becomes Lt
			(define-fn (nat-cmp (x Nat) (y Nat)) Ordering
				(match x
					('Z (match y ('Z 'Eq) ((or ('B0 _) ('B1 _)) 'Lt)))
					(('B0 a)
						(match y
							('Z 'Gt)
							(('B0 b) (nat-cmp a b))
							(('B1 b) (match (nat-cmp a b) ('Gt 'Gt) ((or 'Lt 'Eq) 'Lt)))))
					(('B1 a)
						(match y
							('Z 'Gt)
							(('B0 b) (match (nat-cmp a b) ('Lt 'Lt) ((or 'Eq 'Gt) 'Gt)))
							(('B1 b) (nat-cmp a b))))))
			(define-fn (nat-le (x Nat) (y Nat)) Bool
				(match (nat-cmp x y) ('Gt 'False) ((or 'Lt 'Eq) 'True)))
			(define-fn (nat-eq (x Nat) (y Nat)) Bool
				(match x
					('Z (match y ('Z 'True) ((or ('B0 _) ('B1 _)) 'False)))
					(('B0 a) (match y (('B0 b) (nat-eq a b)) ((or 'Z ('B1 _)) 'False)))
					(('B1 a) (match y (('B1 b) (nat-eq a b)) ((or 'Z ('B0 _)) 'False))))))))
