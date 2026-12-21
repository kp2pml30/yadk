# Programs for the SX compiler's test (elab/tests/sxc.sh)

(define-library (sxc-progs)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base))
	(export sx-t-progs peano-len peano-add down list-rev shape both rot strip strip-in eq-list eq-rec16 wide big join pick apply-to sum-to)
	(begin
		(define-sx sx-t-progs (sx-cc-base)
			(define-type Peano (or 'PZ ('PS Peano)))
			(define-type Shape (or ('Dot Nat) ('Line Shape Shape) 'Void ('Wrap (Option Shape))))
			(define-type Rec8 (or ('Rec8 Nat Nat Nat Nat Nat Nat Nat Nat)))
			(define-type Rec16 (or ('Rec16 Nat Nat Nat Nat Nat Nat Nat Nat Nat Nat Nat Nat Nat Nat Nat Nat)))
			(define-fn (peano-len (l (List t))) Peano (match l ('Nil 'PZ) (('Cons _ r) `(PS ,(peano-len r)))))
			(define-fn (peano-add (a Peano) (b Peano)) Peano (match a ('PZ b) (('PS n) `(PS ,(peano-add n b)))))
			# n calls deep
			(define-fn (down (n Nat)) Nat (match n ('Z 0) (_ (nat-inc (down (nat-pred n))))))
			(define-fn (list-rev (l (List t)) (acc (List t))) (List t)
				(match l ('Nil acc) (('Cons x r) (list-rev r `(Cons ,x ,acc)))))
			# or-patterns, one of them binding and one inside a constructor, and constructors in constructors
			(define-fn (shape (s Shape)) Nat
				(match s
					((or ('Line ('Dot 1) ('Dot n)) ('Line ('Dot n) ('Dot 2))) (nat-add n 100))
					(('Line ('Line a _) (or 'Void ('Dot _))) (nat-inc (shape a)))
					(('Line a b) (nat-add (shape a) (nat-dbl (shape b))))
					((or 'Void ('Wrap 'None)) 7)
					(('Wrap ('Some t)) (shape t))
					(('Dot n) n)))
			(define-fn (both (a Bool) (b Bool)) Nat
				(match a ('True (match b ('True 3) ('False 2))) ('False (if b 1 0))))
			# 8 values live across calls
			(define-fn (rot (r Rec8) (n Nat)) Rec8
				(match n
					('Z r)
					(_
						(match r
							(('Rec8 a b c d e f g h)
								(let* ((x (nat-add a h)) (y (nat-mul b g)))
									(rot `(Rec8 ,b ,c ,d ,(nat-add e x) ,f ,(nat-inc g) ,h ,y) (nat-pred n))))))))
			# a variable as an alternative, after one that has bound it before it fails, and inside a constructor
			(define-fn (strip (s Shape)) Shape (match s ((or ('Line a 'Void) a) a)))
			(define-fn (strip-in (s (Option Shape))) Shape (match s (('Some (or ('Line a 'Void) ('Wrap ('Some a)) a)) a) ('None 'Void)))
			(define-fn (eq-list (a (List (Option Nat))) (b (List (Option Nat)))) Bool (sx-equal? a b))
			(define-fn (eq-rec16 (a Rec16) (b Rec16)) Bool (sx-equal? a b))
			# more than 64 values in 1 go
			(define-fn (wide (x Nat)) (List (List Nat))
				(let* ((a `(Cons ,x (Cons ,x (Cons ,x (Cons ,x Nil))))) (b `(Cons ,x (Cons 1 (Cons ,x ,a)))) (c `(Cons 3 (Cons ,x (Cons 4 ,b)))))
					`(Cons ,a (Cons ,b (Cons ,c (Cons (Cons ,x ,c) (Cons (Cons ,x (Cons ,x ,a)) (Cons (Cons ,x ,b) Nil))))))))
			(define-fn (big (x Nat)) Rec8 `(Rec8 ,(nat-inc x) ,(nat-dbl x) ,x ,(nat-add x 3) ,(nat-mul x x) ,(nat-pred x) 6 ,(nat-half x)))
			# a match as a value, with calls in its arms
			(define-fn (join (x Nat) (l (List Nat))) Nat
				(let ((y (match l ('Nil 5) (('Cons ('B0 z) _) z) (('Cons z r) (if (nat-lt z x) (nat-add z (list-len r)) (list-len l))))))
					(nat-add x (nat-mul y (match x ('Z 1) (_ (nat-pred x)))))))
			(define-fn (pick (x Nat) (y Nat)) Nat (match (nat-cmp x y) ('Lt x) ((or 'Eq 'Gt) y)))
			(define-fn (apply-to (f (-> Nat Nat Nat)) (l (List Nat)) (d Nat)) Nat
				(match l ('Nil d) (('Cons x r) (f x (apply-to f r d)))))
			(define-fn (sum-to (l (List Nat))) Nat (nat-add (apply-to nat-add l 0) (nat-add (apply-to pick l 9) (apply-to nat-mul l 1)))))))
