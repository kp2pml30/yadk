# The instructions of the bootstrap backend and their octets. Name x lives in cell x, 8 octets at rbx + 8 x, always by a
# displacement of 4 octets

(define-library (backend amd64-bootstrap ins)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (model yair bottom syntax))
	(export sx-ab-ins ab-quad ab-enc ab-puts ab-len ab-quad-at ab-quad-put)
	(begin
		(define-sx sx-ab-ins (sx-yair-bottom)
			# 4 octets, the lowest first
			(define-type Quad (or ('quad Nat Nat Nat Nat)))
			# the addresses of the blocks, by the bits of the block's number, the lowest first
			(define-type Labels (or 'noLabel ('label Quad Labels Labels)))
			# octets; the 4 octets of n mod 2^32; those of the address of block L
			(define-type Ins (or ('iRaw (List Nat)) ('iQuad Nat) ('iLab Nat)))

			# x mod 2^k
			(define-fn (nat-low (x Nat) (k Nat)) Nat
				(match k
					('Z 0)
					(_ (match x ('Z 'Z) (('B0 a) (nat-dbl (nat-low a (nat-pred k)))) (('B1 a) `(B1 ,(nat-low a (nat-pred k))))))))
			(define-fn (ab-quad (x Nat)) Quad
				(let* ((x1 (nat-shr x 8)) (x2 (nat-shr x1 8)) (x3 (nat-shr x2 8)))
					`(quad ,(nat-low x 8) ,(nat-low x1 8) ,(nat-low x2 8) ,(nat-low x3 8))))
			(define-fn (ab-quad-put (q Quad) (r (List Nat))) (List Nat)
				(match q (('quad a b c d) `(Cons ,a (Cons ,b (Cons ,c (Cons ,d ,r)))))))
			(define-fn (ab-quad-at (ls Labels) (l Nat)) Quad
				(match ls
					('noLabel '(quad 0 0 0 0))
					(('label q a b) (match l ('Z q) (('B0 m) (ab-quad-at a m)) (('B1 m) (ab-quad-at b m))))))
			# the octets of I, then R
			(define-fn (ab-enc (i Ins) (ls Labels) (r (List Nat))) (List Nat)
				(match i
					(('iRaw l) (list-append l r))
					(('iQuad n) (ab-quad-put (ab-quad n) r))
					(('iLab l) (ab-quad-put (ab-quad-at ls l) r))))
			(define-fn (ab-puts (is (List Ins)) (ls Labels) (r (List Nat))) (List Nat)
				(match is ('Nil r) (('Cons i js) (ab-enc i ls (ab-puts js ls r)))))
			(define-fn (ab-len (is (List Ins))) Nat
				(match is
					('Nil 0)
					(('Cons i js) (nat-add (match i (('iRaw l) (list-len l)) (('iQuad _) 4) (('iLab _) 4)) (ab-len js))))))))
