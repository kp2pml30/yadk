# x86 constants of R2.1.1 (`cpu/decode`, `cpu/host`, `loader`, `address`) and the REX and ModRM
# octets of R3.2.3 `a64/model`, in SX

(define-library (SX cc x86)
	(import (owl toplevel) (SX lisp sx) (SX lisp nat) (SX cc base))
	(export sx-cc-x86
		c-x-movRax c-x-syscall c-x-rexW c-x-escape c-x-lenMov c-x-rax c-x-rcx c-x-rdx c-x-rdi c-x-exitNr c-x-elfF
		c-x-elf78 c-x-addr c-x-digit c-a64-modrm c-a64-rex c-a64-pow2)
	(begin
		(define-sx sx-cc-x86 (sx-cc-base)
			# `Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 u2)))))`
			(define-fn (c-x-movRax) Nat #xB8)
			# `Tb1 u2`
			(define-fn (c-x-syscall) Nat 5)
			# `Tb0 (Tb0 (Tb0 (Tb1 u4)))`
			(define-fn (c-x-rexW) Nat #x48)
			# `Tb1 (Tb1 (Tb1 u1))`
			(define-fn (c-x-escape) Nat #x0F)
			# `Tb0 x_syscall`
			(define-fn (c-x-lenMov) Nat (nat-dbl (c-x-syscall)))
			# `pAdd B (pMul word_mod8 H)`
			(define-fn (c-x-digit (b Nat) (h Nat)) Nat (nat-add b (nat-mul 256 h)))
			# `mz`
			(define-fn (c-x-rax) Nat 0)
			# `u1`
			(define-fn (c-x-rcx) Nat 1)
			# `u2`
			(define-fn (c-x-rdx) Nat 2)
			# `Tb1 (Tb1 u1)`
			(define-fn (c-x-rdi) Nat 7)
			# `Tb0 (Tb0 (Tb1 (Tb1 (Tb1 u1))))`
			(define-fn (c-x-exitNr) Nat 60)
			# `Tb1 (Tb1 (Tb1 u1))`
			(define-fn (c-x-elfF) Nat 15)
			# `Tb0 (Tb0 (Tb0 x_elfF))`
			(define-fn (c-x-elf78) Nat (nat-dbl (nat-dbl (nat-dbl (c-x-elfF)))))
			# `pAdd u400000 I`
			(define-fn (c-x-addr (i Nat)) Nat (nat-add #x400000 i))
			# `pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1))))))) (pAdd (pMul u8 G) E)`
			(define-fn (c-a64-modrm (g Nat) (e Nat)) Nat (nat-add #xC0 (nat-add (nat-mul 8 g) e)))
			# `pAdd x_rexW (pAdd (pMul u4 R) B)`
			(define-fn (c-a64-rex (r Nat) (b Nat)) Nat (nat-add (c-x-rexW) (nat-add (nat-mul 4 r) b)))
			# DESC `pThe` of the `foldVal` doubling from 1: `c_a64_pow2 K = a64_pow2 (natv K)`
			(define-fn (c-a64-pow2 (k Nat)) Nat (nat-pow2 k)))))
