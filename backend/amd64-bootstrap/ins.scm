# The instructions of the bootstrap backend and their octets. Name x lives in cell x, 8 octets at rbx - 128 + 8 x, so the
# first 32 cells take a displacement of 1 octet

(define-library (backend amd64-bootstrap ins)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (model yair bottom syntax))
	(export sx-ab-ins ab-quad ab-enc ab-puts ab-len ab-quad-at ab-quad-put)
	(begin
		(define-sx sx-ab-ins (sx-yair-bottom)
			# 4 octets, the lowest first
			(define-type Quad (or ('quad Nat Nat Nat Nat)))
			# the addresses of the blocks, by the bits of the block's number, the lowest first
			(define-type Labels (or 'noLabel ('label Quad Labels Labels)))
			(define-type Disp (or ('near Nat) ('far Quad)))
			(define-type Ins
				(or
					# opcode, ModRM for a displacement of 1 octet, cell
					('iCell Nat Nat Nat)
					# the same after a prefix
					('iCell2 Nat Nat Nat Nat)
					# opcode, ModRM, C: the operand is at rax + C
					('iAt Nat Nat Nat)
					# ModRM, cell, C: ADD or CMP qword [cell], C
					('iImm Nat Nat Nat)
					# PUSH C, C below 2^31; PUSH the address of block L
					('iPush Nat) ('iPushLab Nat)
					# MOV rax, C
					('iMov Nat)
					# the opcode's second octet and the octets jumped over
					('iJcc Nat Nat)
					('iRaw (List Nat))))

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
			(define-fn (nat-8 (x Nat)) Nat (match x ('Z 0) (_ `(B0 (B0 (B0 ,x))))))
			(define-fn (ab-cell (x Nat)) Disp
				(if (nat-lt x 32)
					`(near ,(nat-8 (if (nat-lt x 16) (nat-add x 16) (nat-subb x 16 'False))))
					`(far ,(ab-quad (nat-8 (nat-subb x 16 'False))))))
			(define-fn (ab-disp (c Nat)) Disp (if (nat-lt c 128) `(near ,c) `(far ,(ab-quad c))))
			(define-fn (ab-mem (m Nat) (d Disp) (r (List Nat))) (List Nat)
				(match d (('near o) `(Cons ,m (Cons ,o ,r))) (('far q) `(Cons ,(nat-add m 64) ,(ab-quad-put q r)))))
			(define-fn (ab-quad-at (ls Labels) (l Nat)) Quad
				(match ls
					('noLabel '(quad 0 0 0 0))
					(('label q a b) (match l ('Z q) (('B0 m) (ab-quad-at a m)) (('B1 m) (ab-quad-at b m))))))
			# the octets of I, then R
			(define-fn (ab-enc (i Ins) (ls Labels) (r (List Nat))) (List Nat)
				(match i
					(('iCell o m x) `(Cons ,o ,(ab-mem m (ab-cell x) r)))
					(('iCell2 p o m x) `(Cons ,p (Cons ,o ,(ab-mem m (ab-cell x) r))))
					(('iAt o m c) `(Cons ,o ,(ab-mem m (ab-disp c) r)))
					(('iImm m x c)
						(match (ab-disp c)
							(('near b) `(Cons #x48 (Cons #x83 ,(ab-mem m (ab-cell x) `(Cons ,b ,r)))))
							(('far q) `(Cons #x48 (Cons #x81 ,(ab-mem m (ab-cell x) (ab-quad-put q r)))))))
					(('iPush c) (match (ab-disp c) (('near b) `(Cons #x6A (Cons ,b ,r))) (('far q) `(Cons #x68 ,(ab-quad-put q r)))))
					(('iPushLab l) `(Cons #x68 ,(ab-quad-put (ab-quad-at ls l) r)))
					(('iMov c) `(Cons #x48 (Cons #xB8 ,(ab-quad-put (ab-quad c) (ab-quad-put (ab-quad (nat-shr c 32)) r)))))
					(('iJcc o n) `(Cons #x0F (Cons ,o ,(ab-quad-put (ab-quad n) r))))
					(('iRaw l) (list-append l r))))
			(define-fn (ab-puts (is (List Ins)) (ls Labels) (r (List Nat))) (List Nat)
				(match is ('Nil r) (('Cons i js) (ab-enc i ls (ab-puts js ls r)))))
			(define-fn (ab-len (is (List Ins))) Nat
				(match is ('Nil 0) (('Cons i js) (nat-add (list-len (ab-enc i 'noLabel 'Nil)) (ab-len js))))))))
