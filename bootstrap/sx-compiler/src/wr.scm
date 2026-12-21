# The ELF writer of R3.3.1 `writer` in SX: octet lists for `bytes_cat` chains, tables `T V F` as
# lists read by `x_at` (0 past the end, the empty class)

(define-library (bootstrap sx-compiler src wr)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (bootstrap sx-compiler src x86))
	(export sx-cc-wr
		c-wr-lo c-wr-hi c-wr-le64 c-wr-ehdr c-wr-align c-wr-header c-x-at c-x-len c-wr-sys c-wr-insLen c-wr-off
		c-wr-off-sum c-wr-rip c-wr-imm c-wr-encSys c-wr-encMov c-wr-enc c-wr-code c-wr-code-at c-wr-size c-wr-image)
	(begin
		(define-sx sx-cc-wr (sx-cc-x86)
			# DESC `pThe` of `paRem X 256`: `c_wr_lo X = wr_lo (natv X)`
			(define-fn (c-wr-lo (x Nat)) Nat (nat-lo8 x))
			# DESC `pThe` of `x_digit (wr_lo X) q = X`: `c_wr_hi X = wr_hi (natv X)`
			(define-fn (c-wr-hi (x Nat)) Nat (nat-hi8 x))
			# the last octet is `wr_hi^7 X`, unmasked
			(define-fn (c-wr-le64 (x Nat)) (List Nat)
				(let* ((h1 (c-wr-hi x)) (h2 (c-wr-hi h1)) (h3 (c-wr-hi h2)) (h4 (c-wr-hi h3)) (h5 (c-wr-hi h4))
						(h6 (c-wr-hi h5)) (h7 (c-wr-hi h6)))
					`(Cons ,(c-wr-lo x) (Cons ,(c-wr-lo h1) (Cons ,(c-wr-lo h2) (Cons ,(c-wr-lo h3)
						(Cons ,(c-wr-lo h4) (Cons ,(c-wr-lo h5) (Cons ,(c-wr-lo h6) (Cons ,h7 Nil))))))))))
			# the ELF64 header and the one program header of `wr_ehdr`, 96 octets
			(define-fn (c-wr-ehdr) (List Nat)
				`(Cons 127 (Cons 69 (Cons 76 (Cons 70 (Cons 2 (Cons 1 (Cons 1 (Cons 0
					(Cons 0 (Cons 0 (Cons 0 (Cons 0 (Cons 0 (Cons 0 (Cons 0 (Cons 0
					(Cons 2 (Cons 0 (Cons 62 (Cons 0 (Cons 1 (Cons 0 (Cons 0 (Cons 0
					(Cons 120 (Cons 0 (Cons 64 (Cons 0 (Cons 0 (Cons 0 (Cons 0 (Cons 0
					(Cons 64 (Cons 0 (Cons 0 (Cons 0 (Cons 0 (Cons 0 (Cons 0 (Cons 0
					(Cons 0 (Cons 0 (Cons 0 (Cons 0 (Cons 0 (Cons 0 (Cons 0 (Cons 0
					(Cons 0 (Cons 0 (Cons 0 (Cons 0 (Cons 64 (Cons 0 (Cons 56 (Cons 0
					(Cons 1 (Cons 0 (Cons 0 (Cons 0 (Cons 0 (Cons 0 (Cons 0 (Cons 0
					(Cons 1 (Cons 0 (Cons 0 (Cons 0 (Cons 5 (Cons 0 (Cons 0 (Cons 0
					(Cons 0 (Cons 0 (Cons 0 (Cons 0 (Cons 0 (Cons 0 (Cons 0 (Cons 0
					(Cons 0 (Cons 0 (Cons 64 (Cons 0 (Cons 0 (Cons 0 (Cons 0 (Cons 0
					(Cons 0 (Cons 0 (Cons 64 (Cons 0 (Cons 0 (Cons 0 (Cons 0 (Cons 0 Nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
			# the page alignment `wr_align`, 0x1000 in 8 octets
			(define-fn (c-wr-align) (List Nat)
				`(Cons 0 (Cons 16 (Cons 0 (Cons 0 (Cons 0 (Cons 0 (Cons 0 (Cons 0 Nil)))))))))
			(define-fn (c-wr-header (s Nat)) (List Nat)
				(list-append (c-wr-ehdr) (list-append (c-wr-le64 s) (list-append (c-wr-le64 s) (c-wr-align)))))
			# `x_at M I`: entry I of a table, 0 where the table has none
			(define-fn (c-x-at (m (List Nat)) (i Nat)) Nat (list-nth-or m i 0))
			# DESC `pThe` of `bytes_seq M n`: `c_x_len l = x_len (to_bytes l)`
			(define-fn (c-x-len (m (List Nat))) Nat (list-len m))
			(define-fn (c-wr-sys (t (List Nat)) (k Nat)) Bool (nat-eq (c-x-at t k) (c-x-syscall)))
			(define-fn (c-wr-insLen (t (List Nat)) (k Nat)) Nat (if (c-wr-sys t k) 2 (c-x-lenMov)))
			(define-fn (c-wr-off-sum (t (List Nat)) (ks (List Nat))) Nat
				(match ks
					('Nil 0)
					(('Cons k r) (nat-add (c-wr-insLen t k) (c-wr-off-sum t r)))))
			# DESC `foldVal` prefix sum of `wr_insLen`: `c_wr_off T K = wr_off (to T) (natv K)`
			(define-fn (c-wr-off (t (List Nat)) (k Nat)) Nat (c-wr-off-sum t (nat-range k)))
			(define-fn (c-wr-rip (t (List Nat)) (k Nat)) Nat (c-x-addr (nat-add (c-x-elf78) (c-wr-off t k))))
			(define-fn (c-wr-imm (t (List Nat)) (v (List Nat)) (f (List Nat)) (n Nat) (k Nat)) Nat
				(nat-add (c-x-at v k) (nat-mul (c-x-at f k) (c-wr-rip t n))))
			(define-fn (c-wr-encSys) (List Nat) `(Cons ,(c-x-escape) (Cons ,(c-x-syscall) Nil)))
			(define-fn (c-wr-encMov (i Nat) (x Nat)) (List Nat) `(Cons ,(c-x-rexW) (Cons ,i ,(c-wr-le64 x))))
			(define-fn (c-wr-enc (t (List Nat)) (v (List Nat)) (f (List Nat)) (n Nat) (k Nat)) (List Nat)
				(if (c-wr-sys t k) (c-wr-encSys) (c-wr-encMov (c-x-at t k) (c-wr-imm t v f n k))))
			(define-fn (c-wr-code-at (t (List Nat)) (v (List Nat)) (f (List Nat)) (n Nat) (ks (List Nat))) (List Nat)
				(match ks
					('Nil 'Nil)
					(('Cons k r) (list-append (c-wr-enc t v f n k) (c-wr-code-at t v f n r)))))
			# DESC index graph over k < M at `wr_off T k`: `to_bytes (c_wr_code T V F N M) = wr_code ..`
			(define-fn (c-wr-code (t (List Nat)) (v (List Nat)) (f (List Nat)) (n Nat) (m Nat)) (List Nat)
				(c-wr-code-at t v f n (nat-range m)))
			(define-fn (c-wr-size (t (List Nat)) (n Nat) (d (List Nat))) Nat
				(nat-add (c-x-elf78) (nat-add (c-wr-off t n) (c-x-len d))))
			(define-fn (c-wr-image (t (List Nat)) (v (List Nat)) (f (List Nat)) (n Nat) (d (List Nat))) (List Nat)
				(list-append (c-wr-header (c-wr-size t n d)) (list-append (c-wr-code t v f n n) d))))))
