# The octet constants and slot emitters of the backend (`backend/amd64/block/defs`,
# `backend/amd64/layout/isa`) in SX; a slot is a list of octets, `bytes_cat` is `list-append`

(define-library (bootstrap sx-compiler src bk emit)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (bootstrap sx-compiler src x86) (bootstrap sx-compiler src wr))
	(export sx-cc-bk-emit
		c-bk-fs c-bk-ltN c-bk-ten c-bk-nopB c-bk-oLd c-bk-oSt c-bk-sh63 c-p4-b6 c-p4-b88 c-p4-bc0 c-p4-bc1 c-p4-be1
		c-bk-hi c-bk-lo c-bk-pad c-bk-e2 c-bk-e3 c-bk-4 c-bk-e4 c-bk-eMovI c-bk-eMovR c-bk-eAdd c-bk-eSub
		c-bk-eJrcxz c-bk-eJmp c-bk-eSys c-bk-eNop c-bk-le32 c-bk-eAbs c-bk-eLd c-bk-eSt c-bk-eLdx c-bk-eStx
		c-bk-eShr c-p4-eLoad8 c-p4-eStore8 c-p4-eZx8 c-p4-eShl32 c-p4-eLoad64 c-p4-eStore64)
	(begin
		(define-sx sx-cc-bk-emit (sx-cc-wr)
			# `u40`
			(define-fn (c-bk-fs) Nat 64)
			# `Tb0 (Tb1 (Tb1 u1))`
			(define-fn (c-bk-ltN) Nat 14)
			# `x_lenMov`
			(define-fn (c-bk-ten) Nat (c-x-lenMov))
			# `Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 u2)))))`
			(define-fn (c-bk-nopB) Nat #x90)
			# `Tb1 (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 u2)))))`
			(define-fn (c-bk-oLd) Nat #x8B)
			# `Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 u2)))))`
			(define-fn (c-bk-oSt) Nat #x89)
			# `Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1))))`
			(define-fn (c-bk-sh63) Nat 63)
			# `Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 u2)))))`
			(define-fn (c-p4-b6) Nat #xB6)
			# `Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 u2)))))`
			(define-fn (c-p4-b88) Nat #x88)
			# `Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1))))))`
			(define-fn (c-p4-bc0) Nat #xC0)
			# `Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1))))))`
			(define-fn (c-p4-bc1) Nat #xC1)
			# `Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u1))))))`
			(define-fn (c-p4-be1) Nat #xE1)
			# `wr_ite (paLT G u8) mz u1`
			(define-fn (c-bk-hi (g Nat)) Nat (if (nat-lt g 8) 0 1))
			# DESC `pThe` of `8 hi + l = G`, so `G - 8 hi`: `c_bk_lo G = bk_lo (natv G)`
			(define-fn (c-bk-lo (g Nat)) Nat (nat-sub g (nat-mul 8 (c-bk-hi g))))
			# DESC index graph of N `NOP`s: `to_bytes (c_bk_pad N) = bk_pad (natv N)`
			(define-fn (c-bk-pad (n Nat)) (List Nat) (list-rep n (c-bk-nopB)))
			# `bytes_cat (bytes_cat (bytes_one B) u1 (bytes_one C)) u2 (bk_pad u8)`
			(define-fn (c-bk-e2 (b Nat) (c Nat)) (List Nat) `(Cons ,b (Cons ,c ,(c-bk-pad 8))))
			# `bk_e3 B C D`: the octets B C D, then `bk_pad 7`
			(define-fn (c-bk-e3 (b Nat) (c Nat) (d Nat)) (List Nat) `(Cons ,b (Cons ,c (Cons ,d ,(c-bk-pad 7)))))
			# `bk_4 B C D E`: the four octets
			(define-fn (c-bk-4 (b Nat) (c Nat) (d Nat) (e Nat)) (List Nat) `(Cons ,b (Cons ,c (Cons ,d (Cons ,e Nil)))))
			# `bk_e4 B C D E`: `bk_4 B C D E`, then `bk_pad 6`
			(define-fn (c-bk-e4 (b Nat) (c Nat) (d Nat) (e Nat)) (List Nat) (list-append (c-bk-4 b c d e) (c-bk-pad 6)))
			# `bk_eMovI G X`: the REX octet, `MOV r64, imm64` with the register `bk_lo G`, then `wr_le64 X`
			(define-fn (c-bk-eMovI (g Nat) (x Nat)) (List Nat)
				`(Cons ,(c-a64-rex 0 (c-bk-hi g)) (Cons ,(nat-add (c-x-movRax) (c-bk-lo g)) ,(c-wr-le64 x))))
			# `bk_eMovR S D`: `bk_e3` of the REX octet, `89`, and the ModRM octet
			(define-fn (c-bk-eMovR (s Nat) (d Nat)) (List Nat)
				(c-bk-e3 (c-a64-rex (c-bk-hi s) (c-bk-hi d)) #x89 (c-a64-modrm (c-bk-lo s) (c-bk-lo d))))
			# `bk_eAdd S D`: `bk_e3` of the REX octet, `01`, and the ModRM octet
			(define-fn (c-bk-eAdd (s Nat) (d Nat)) (List Nat)
				(c-bk-e3 (c-a64-rex (c-bk-hi s) (c-bk-hi d)) 1 (c-a64-modrm (c-bk-lo s) (c-bk-lo d))))
			# `bk_eSub S D`: `bk_e3` of the REX octet, `29`, and the ModRM octet
			(define-fn (c-bk-eSub (s Nat) (d Nat)) (List Nat)
				(c-bk-e3 (c-a64-rex (c-bk-hi s) (c-bk-hi d)) #x29 (c-a64-modrm (c-bk-lo s) (c-bk-lo d))))
			# `bk_eJrcxz B`: `JRCXZ` with the displacement `B`
			(define-fn (c-bk-eJrcxz (b Nat)) (List Nat) (c-bk-e2 #xE3 b))
			# `bk_eJmp`: `JMP RAX` as the two octets `FF E1`
			(define-fn (c-bk-eJmp) (List Nat) (c-bk-e2 #xFF #xE1))
			# `bk_eSys`: `x_escape x_syscall`
			(define-fn (c-bk-eSys) (List Nat) (c-bk-e2 (c-x-escape) (c-x-syscall)))
			# `bk_eNop`: `bk_pad bk_ten`
			(define-fn (c-bk-eNop) (List Nat) (c-bk-pad (c-bk-ten)))
			# `bk_le32 A`: the four little-endian octets of `A`
			(define-fn (c-bk-le32 (a Nat)) (List Nat)
				(c-bk-4 (c-wr-lo a) (c-wr-lo (c-wr-hi a)) (c-wr-lo (c-wr-hi (c-wr-hi a)))
					(c-wr-lo (c-wr-hi (c-wr-hi (c-wr-hi a))))))
			# `bk_eAbs O G A`: `bk_4` of REX.W, `O`, `8 G + 4` and `25`, then `bk_le32 A`, then `bk_pad 2`
			(define-fn (c-bk-eAbs (o Nat) (g Nat) (a Nat)) (List Nat)
				(list-append (list-append (c-bk-4 (c-x-rexW) o (nat-add (nat-mul 8 g) 4) #x25) (c-bk-le32 a)) (c-bk-pad 2)))
			# `bk_eLd G A`: `bk_eAbs bk_oLd G A`
			(define-fn (c-bk-eLd (g Nat) (a Nat)) (List Nat) (c-bk-eAbs (c-bk-oLd) g a))
			# `bk_eSt G A`: `bk_eAbs bk_oSt G A`
			(define-fn (c-bk-eSt (g Nat) (a Nat)) (List Nat) (c-bk-eAbs (c-bk-oSt) g a))
			# `bk_eLdx`: `MOV RAX, [RDX + 8 RCX]`
			(define-fn (c-bk-eLdx) (List Nat) (c-bk-e4 (c-x-rexW) (c-bk-oLd) 4 #xCA))
			# `bk_eStx`: `MOV [RDX + 8 RCX], RAX`
			(define-fn (c-bk-eStx) (List Nat) (c-bk-e4 (c-x-rexW) (c-bk-oSt) 4 #xCA))
			# `bk_eShr K`: `SHR RCX, K`
			(define-fn (c-bk-eShr (k Nat)) (List Nat) (c-bk-e4 (c-x-rexW) #xC1 #xE9 k))
			# `p4_eLoad8`: `bk_e4 x_escape p4_b6 u4 bk_ten`
			(define-fn (c-p4-eLoad8) (List Nat) (c-bk-e4 (c-x-escape) (c-p4-b6) 4 (c-bk-ten)))
			# `p4_eStore8`: `bk_e3 p4_b88 u4 bk_ten`
			(define-fn (c-p4-eStore8) (List Nat) (c-bk-e3 (c-p4-b88) 4 (c-bk-ten)))
			# `p4_eZx8`: `bk_e3 x_escape p4_b6 p4_bc0`
			(define-fn (c-p4-eZx8) (List Nat) (c-bk-e3 (c-x-escape) (c-p4-b6) (c-p4-bc0)))
			# `p4_eShl32`: `bk_e4 x_rexW p4_bc1 p4_be1 u20`
			(define-fn (c-p4-eShl32) (List Nat) (c-bk-e4 (c-x-rexW) (c-p4-bc1) (c-p4-be1) 32))
			# `p4_eLoad64`: `MOV RAX, [RDX + RCX]`
			(define-fn (c-p4-eLoad64) (List Nat) (c-bk-e4 (c-x-rexW) (c-bk-oLd) 4 (c-bk-ten)))
			# `p4_eStore64`: `MOV [RDX + RCX], RAX`
			(define-fn (c-p4-eStore64) (List Nat) (c-bk-e4 (c-x-rexW) (c-bk-oSt) 4 (c-bk-ten)))
			)))
