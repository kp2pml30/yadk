# Lists, options and the Nat arithmetic of the compiler, in SX, over sx-nat

(define-library (bootstrap sx-compiler src base)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat))
	(export sx-cc-base
		bool-and bool-or bool-not
		nat-pred nat-sub nat-subb nat-lt nat-half nat-pow2 nat-shr nat-shl nat-mod2k nat-lo8 nat-hi8
		list-append list-concat list-len list-nth-or list-take list-take-pad list-rep list-shift nat-range)
	(begin
		(define-sx sx-cc-base (sx-nat)
			# ('Cons x l) / 'Nil; old lists are ir_pair chains ending in cz, bytes are function classes
			(define-type (List t) (or ('Cons t (List t)) 'Nil))
			(define-type (Option t) (or ('Some t) 'None))
			(define-fn (bool-and (a Bool) (b Bool)) Bool (match a ('True b) ('False 'False)))
			(define-fn (bool-or (a Bool) (b Bool)) Bool (match a ('True 'True) ('False b)))
			(define-fn (bool-not (a Bool)) Bool (match a ('True 'False) ('False 'True)))
			# x - 1, 0 at 0 (`ws_pred`)
			(define-fn (nat-pred (x Nat)) Nat
				(match x
					('Z 'Z)
					(('B1 n) (nat-dbl n))
					(('B0 n) `(B1 ,(nat-pred n)))))
			# x - y - c for x >= y + c, c the borrow
			(define-fn (nat-subb (x Nat) (y Nat) (c Bool)) Nat
				(match x
					('Z 'Z)
					(('B0 a)
						(match y
							('Z (match c ('False x) ('True (nat-pred x))))
							(('B0 b) (match c ('False (nat-dbl (nat-subb a b 'False))) ('True `(B1 ,(nat-subb a b 'True)))))
							(('B1 b) (match c ('False `(B1 ,(nat-subb a b 'True))) ('True (nat-dbl (nat-subb a b 'True)))))))
					(('B1 a)
						(match y
							('Z (match c ('False x) ('True (nat-dbl a))))
							(('B0 b) (match c ('False `(B1 ,(nat-subb a b 'False))) ('True (nat-dbl (nat-subb a b 'False)))))
							(('B1 b) (match c ('False (nat-dbl (nat-subb a b 'False))) ('True `(B1 ,(nat-subb a b 'True)))))))))
			# `paLT`
			(define-fn (nat-lt (x Nat) (y Nat)) Bool (match (nat-cmp x y) ('Lt 'True) ((or 'Eq 'Gt) 'False)))
			# truncated: 0 if x < y
			(define-fn (nat-sub (x Nat) (y Nat)) Nat (if (nat-lt x y) 0 (nat-subb x y 'False)))
			(define-fn (nat-half (x Nat)) Nat (match x ('Z 'Z) ((or ('B0 n) ('B1 n)) n)))
			(define-fn (nat-pow2 (k Nat)) Nat
				(match k
					('Z 1)
					(('B0 m) (let ((p (nat-pow2 m))) (nat-mul p p)))
					(('B1 m) (let ((q (nat-pow2 m))) (nat-dbl (nat-mul q q))))))
			# x div 2^k, by x's bits: no call nests in another
			(define-fn (nat-shr (x Nat) (k Nat)) Nat
				(match x
					('Z 'Z)
					((or ('B0 a) ('B1 a)) (match k ('Z x) ((or ('B0 _) ('B1 _)) (nat-shr a (nat-pred k)))))))
			(define-fn (nat-shl (x Nat) (k Nat)) Nat (nat-mul x (nat-pow2 k)))
			# x mod 2^k
			(define-fn (nat-mod2k (x Nat) (k Nat)) Nat (nat-sub x (nat-shl (nat-shr x k) k)))
			(define-fn (nat-lo8 (x Nat)) Nat (nat-mod2k x 8))
			(define-fn (nat-hi8 (x Nat)) Nat (nat-shr x 8))
			(define-fn (list-append (a (List t)) (b (List t))) (List t)
				(match a
					('Nil b)
					(('Cons x r) `(Cons ,x ,(list-append r b)))))
			(define-fn (list-concat (l (List (List t)))) (List t)
				(match l
					('Nil 'Nil)
					(('Cons x r) (list-append x (list-concat r)))))
			(define-fn (list-len (l (List t))) Nat
				(match l
					('Nil 0)
					(('Cons _ r) (nat-inc (list-len r)))))
			# entry i, d past the end
			(define-fn (list-nth-or (l (List t)) (i Nat) (d t)) t
				(match l
					('Nil d)
					(('Cons x r) (match i ('Z x) ((or ('B0 _) ('B1 _)) (list-nth-or r (nat-pred i) d))))))
			(define-fn (list-take (l (List t)) (n Nat)) (List t)
				(match l
					('Nil 'Nil)
					(('Cons x r) (match n ('Z 'Nil) ((or ('B0 _) ('B1 _)) `(Cons ,x ,(list-take r (nat-pred n))))))))
			(define-fn (list-rep (n Nat) (d t)) (List t)
				(match n
					('Z 'Nil)
					(('B0 m) (let ((r (list-rep m d))) (list-append r r)))
					(('B1 m) (let ((s (list-rep m d))) `(Cons ,d ,(list-append s s))))))
			# the first n entries, d past the end
			(define-fn (list-take-pad (l (List t)) (n Nat) (d t)) (List t)
				(match n
					('Z 'Nil)
					((or ('B0 _) ('B1 _))
						(match l
							('Nil (list-rep n d))
							(('Cons x r) `(Cons ,x ,(list-take-pad r (nat-pred n) d)))))))
			(define-fn (list-shift (l (List Nat)) (m Nat)) (List Nat)
				(match l
					('Nil 'Nil)
					(('Cons x r) `(Cons ,(nat-add x m) ,(list-shift r m)))))
			# 0 .. n - 1
			(define-fn (nat-range (n Nat)) (List Nat)
				(match n
					('Z 'Nil)
					(('B0 m) (let ((r (nat-range m))) (list-append r (list-shift r m))))
					(('B1 m)
						(let ((s (nat-range m)))
							(list-append s (list-append (list-shift s m) `(Cons ,(nat-dbl m) Nil))))))))))
