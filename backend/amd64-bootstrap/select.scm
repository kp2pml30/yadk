# Instruction selection of the bootstrap backend, 1 op at a time: every op reads its operands from their cells and writes
# its result to its cell, and its code has at least 1 instruction

(define-library (backend amd64-bootstrap select)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (model yair bottom syntax)
		(backend amd64-bootstrap ins))
	(export sx-ab-select ab-code-end ab-op ab-branch ab-end)
	(begin
		(define-sx sx-ab-select (sx-ab-ins)
			# elf_cells and elf_codeEnd of model/linux/elf
			(define-fn (ab-cells) Nat #x200000)
			(define-fn (ab-code-end) Nat #x80000000)

			(define-fn (nat-8 (x Nat)) Nat (match x ('Z 0) (_ `(B0 (B0 (B0 ,x))))))
			# octets O ending in a ModRM of [rbx + disp32], then the displacement of cell y
			(define-fn (ab-cell (o (List Nat)) (y Nat) (is (List Ins))) (List Ins) `(Cons (iRaw ,o) (Cons (iQuad ,(nat-8 y)) ,is)))
			(define-fn (ab-raw (l (List Nat)) (is (List Ins))) (List Ins) `(Cons (iRaw ,l) ,is))
			(define-fn (ab-get (y Nat) (is (List Ins))) (List Ins) (ab-cell '(Cons #x48 (Cons #x8B (Cons #x83 Nil))) y is))
			# rax to x
			(define-fn (ab-put (x Nat)) (List Ins) (ab-cell '(Cons #x48 (Cons #x89 (Cons #x83 Nil))) x 'Nil))
			(define-fn (ab-push (y Nat) (is (List Ins))) (List Ins) (ab-cell '(Cons #xFF (Cons #xB3 Nil)) y is))
			(define-fn (ab-pop (x Nat) (is (List Ins))) (List Ins) (ab-cell '(Cons #x8F (Cons #x83 Nil)) x is))

			(define-fn (ab-shift (m Nat) (k Nat) (is (List Ins))) (List Ins) (ab-raw `(Cons #x48 (Cons #xC1 (Cons ,m (Cons ,k Nil)))) is))
			# rax mod 2^n
			(define-fn (ab-mask (n Nat) (is (List Ins))) (List Ins)
				(if (nat-lt n 64) (let ((m (nat-sub 64 n))) (ab-shift #xE0 m (ab-shift #xE8 m is))) is))
			(define-fn (ab-alu (o Nat) (n Nat) (y Nat) (z Nat) (x Nat)) (List Ins)
				(ab-get y (ab-cell `(Cons #x48 (Cons ,o (Cons #x83 Nil))) z (ab-mask n (ab-put x)))))
			# the bit of SETcc J to rax
			(define-fn (ab-cmp (j Nat) (y Nat) (z Nat) (x Nat)) (List Ins)
				(ab-get y
					(ab-cell '(Cons #x48 (Cons #x3B (Cons #x83 Nil))) z
						(ab-raw `(Cons #x0F (Cons ,j (Cons #xC0 (Cons #x0F (Cons #xB6 (Cons #xC0 Nil)))))) (ab-put x)))))
			# a shift by 64 or more gives 0
			(define-fn (ab-shl (m Nat) (k Nat) (y Nat) (n Nat) (x Nat)) (List Ins)
				(if (nat-lt k 64) (ab-get y (ab-shift m k (ab-mask n (ab-put x)))) (ab-raw '(Cons #x6A (Cons 0 Nil)) (ab-pop x 'Nil))))
			# z to rcx by MOV rcx, rax, y in rax, then the octets O, whose result is in rax
			(define-fn (ab-wide-op (o (List Nat)) (n Nat) (y Nat) (z Nat) (x Nat)) (List Ins)
				(ab-get z (ab-raw '(Cons #x48 (Cons #x8B (Cons #xC8 Nil))) (ab-get y (ab-raw o (ab-mask n (ab-put x)))))))
			# before the octets O, of words of 32 bits: MOVSXD rax, eax; MOVSXD rcx, ecx
			(define-fn (ab-signs (w Nat) (o (List Nat))) (List Nat)
				(if (nat-eq w 32) `(Cons #x48 (Cons #x63 (Cons #xC0 (Cons #x48 (Cons #x63 (Cons #xC9 ,o)))))) o))
			# also: AND rcx, 31
			(define-fn (ab-count (w Nat) (o (List Nat))) (List Nat)
				(if (nat-eq w 32) `(Cons #x48 (Cons #x81 (Cons #xE1 (Cons 31 (Cons 0 (Cons 0 (Cons 0 ,o))))))) o))
			# system call C on names, by rdi, rsi and rdx
			(define-fn (ab-sys (c Nat) (f Nat) (p Nat) (n Nat) (x Nat)) (List Ins)
				(ab-push f (ab-raw '(Cons #x5F Nil) (ab-push p (ab-raw '(Cons #x5E Nil) (ab-push n
					(ab-raw `(Cons #x5A (Cons #x6A (Cons ,c (Cons #x58 (Cons #x0F (Cons #x05 Nil)))))) (ab-put x))))))))
			# also by r10, and any C below 2^31
			(define-fn (ab-sys4 (c Nat) (f Nat) (p Nat) (n Nat) (w Nat) (x Nat)) (List Ins)
				(ab-push f (ab-raw '(Cons #x5F Nil) (ab-push p (ab-raw '(Cons #x5E Nil) (ab-push n (ab-raw '(Cons #x5A Nil) (ab-push w
					(ab-raw '(Cons #x41 (Cons #x5A (Cons #x68 Nil)))
						`(Cons (iQuad ,c) ,(ab-raw '(Cons #x58 (Cons #x0F (Cons #x05 Nil))) (ab-put x))))))))))))
			# the code of `bLet x F`; of `bDo F` with x = 0
			(define-fn (ab-op (x Nat) (f BOp)) (List Ins)
				(match f
					(('bConst _ c) `(Cons (iRaw (Cons #x48 (Cons #xB8 Nil))) (Cons (iQuad ,c) (Cons (iQuad ,(nat-shr c 32)) ,(ab-put x)))))
					(('bAddr l) `(Cons (iRaw (Cons #x68 Nil)) (Cons (iLab ,l) ,(ab-pop x 'Nil))))
					(('bAdd n y z) (ab-alu #x03 n y z x))
					(('bSub n y z) (ab-alu #x2B n y z x))
					(('bEq y z) (ab-cmp #x94 y z x))
					(('bLtu y z) (ab-cmp #x92 y z x))
					((or ('bZext _ y) ('bWord y) ('bCode _ y)) (ab-push y (ab-pop x 'Nil)))
					(('bTrunc n y) (ab-get y (ab-mask n (ab-put x))))
					(('bShl n k y) (ab-shl #xE0 k y n x))
					(('bLshr k y) (ab-shl #xE8 k y 64 x))
					# IMUL rax, rcx
					(('bMul n y z) (ab-wide-op '(Cons #x48 (Cons #x0F (Cons #xAF (Cons #xC1 Nil)))) n y z x))
					# MOV edx, 0; DIV rcx; for the rest MOV rax, rdx
					(('bDivu y z)
						(ab-wide-op '(Cons #xBA (Cons 0 (Cons 0 (Cons 0 (Cons 0 (Cons #x48 (Cons #xF7 (Cons #xF1 Nil)))))))) 64 y z x))
					(('bRemu y z)
						(ab-wide-op
							'(Cons #xBA (Cons 0 (Cons 0 (Cons 0 (Cons 0 (Cons #x48 (Cons #xF7 (Cons #xF1 (Cons #x48 (Cons #x8B (Cons #xC2 Nil)))))))))))
							64 y z x))
					# AND, OR or XOR rax, rcx
					(('bAnd y z) (ab-wide-op '(Cons #x48 (Cons #x23 (Cons #xC1 Nil))) 64 y z x))
					(('bOr y z) (ab-wide-op '(Cons #x48 (Cons #x0B (Cons #xC1 Nil))) 64 y z x))
					(('bXor y z) (ab-wide-op '(Cons #x48 (Cons #x33 (Cons #xC1 Nil))) 64 y z x))
					# SHL, SHR or SAR rax, cl
					(('bShlBy w y z) (ab-wide-op (ab-count w '(Cons #x48 (Cons #xD3 (Cons #xE0 Nil)))) w y z x))
					(('bLshrBy w y z) (ab-wide-op (ab-count w '(Cons #x48 (Cons #xD3 (Cons #xE8 Nil)))) 64 y z x))
					(('bAshrBy w y z) (ab-wide-op (ab-signs w (ab-count w '(Cons #x48 (Cons #xD3 (Cons #xF8 Nil))))) w y z x))
					# SAR rax, by 63 at most
					(('bAshr w k y)
						(ab-get y (ab-raw (ab-signs w `(Cons #x48 (Cons #xC1 (Cons #xF8 (Cons ,(if (nat-lt k 64) k 63) Nil))))) (ab-mask w (ab-put x)))))
					# CMP rax, rcx; SETL al; MOVZX eax, al
					(('bLts w y z)
						(ab-wide-op
							(ab-signs w '(Cons #x48 (Cons #x3B (Cons #xC1 (Cons #x0F (Cons #x9C (Cons #xC0 (Cons #x0F (Cons #xB6 (Cons #xC0 Nil))))))))))
							64 y z x))
					(('bSext _ y) (ab-get y (ab-raw (ab-signs 32 'Nil) (ab-put x))))
					# CQO; IDIV rcx; for the rest MOV rax, rdx
					(('bDivs w y z) (ab-wide-op (ab-signs w '(Cons #x48 (Cons #x99 (Cons #x48 (Cons #xF7 (Cons #xF9 Nil)))))) w y z x))
					(('bRems w y z)
						(ab-wide-op
							(ab-signs w '(Cons #x48 (Cons #x99 (Cons #x48 (Cons #xF7 (Cons #xF9 (Cons #x48 (Cons #x8B (Cons #xC2 Nil)))))))))
							w y z x))
					(('bLoad y k)
						(match k
							((or 'Z ('B1 _)) (ab-get y (ab-raw '(Cons #x0F (Cons #xB6 (Cons #x00 Nil))) (ab-put x))))
							(_ (ab-get y (ab-raw '(Cons #xFF (Cons #x70 (Cons #x00 Nil))) (ab-pop x 'Nil))))))
					(('bStore y k v)
						(match k
							((or 'Z ('B1 _)) (ab-get y (ab-cell '(Cons #x8A (Cons #x8B Nil)) v (ab-raw '(Cons #x88 (Cons #x08 Nil)) 'Nil))))
							(_ (ab-get y (ab-push v (ab-raw '(Cons #x8F (Cons #x40 (Cons #x00 Nil))) 'Nil))))))
					# PUSH 0; POP rax: an instruction that leaves cells and memory as they are
					(('bForget _ _) (ab-raw '(Cons #x6A (Cons 0 (Cons #x58 Nil))) 'Nil))
					# refused
					((or ('bFdRead _ _ _) ('bFdWrite _ _ _)) 'Nil)
					(('bRead fd p n) (ab-sys 0 fd p n x))
					(('bWrite fd p n) (ab-sys 1 fd p n x))
					(('bAsk c fd p n w) (ab-sys4 c fd p n w x))
					# getdents64 has no 4th word
					(('bList fd p n) (ab-sys4 217 fd p n n x))
					# PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE
					(('bMmap n)
						(ab-push n
							(ab-raw '(Cons #x5E (Cons #x31 (Cons #xFF (Cons #x6A (Cons 3 (Cons #x5A (Cons #x41 (Cons #xBA (Cons #x22 (Cons #x40
								(Cons 0 (Cons 0 (Cons #x6A (Cons #xFF (Cons #x41 (Cons #x58 (Cons #x45 (Cons #x31 (Cons #xC9 (Cons #x6A (Cons 9
								(Cons #x58 (Cons #x0F (Cons #x05 Nil))))))))))))))))))))))))
								(ab-put x))))))

			# -- Ends of bodies

			# CMP qword [cell c], 0; JE over the N octets of the first arm
			(define-fn (ab-branch (c Nat) (n Nat)) (List Ins)
				(ab-cell '(Cons #x48 (Cons #x83 (Cons #xBB Nil))) c `(Cons (iRaw (Cons 0 (Cons #x0F (Cons #x84 Nil)))) (Cons (iQuad ,n) Nil))))
			# the names XS to the cells from i on, all at once by way of the stack, then the code END
			(define-fn (ab-moves (xs (List Nat)) (i Nat) (end (List Ins))) (List Ins)
				(match xs ('Nil end) (('Cons x r) (ab-push x (ab-moves r (nat-inc i) (ab-pop i end))))))
			(define-fn (ab-ret (is (List Ins))) (List Ins) (ab-raw '(Cons #xC3 Nil) is))
			# a body's end but `bBranch`; the target of a jump is on the stack for RET to take
			(define-fn (ab-end (t BTerm)) (List Ins)
				(match t
					(('bJump l xs) (ab-moves xs 1 `(Cons (iRaw (Cons #x68 Nil)) (Cons (iLab ,l) ,(ab-ret 'Nil)))))
					(('bJumpInd v ys) (ab-push v (ab-moves ys 1 (ab-ret 'Nil))))
					(('bExit c) (ab-push c (ab-raw '(Cons #x5F (Cons #x6A (Cons #x3C (Cons #x58 (Cons #x0F (Cons #x05 Nil)))))) 'Nil)))
					(_ 'Nil))))))
