# Instruction selection of the baseline backend, 1 op at a time, in 1 pass forward. A register is its number in the
# encoding; names live in the 12 of `bl-order`, rax and rcx are scratch, rsp and r12 unused. Cell x is the word at
# `ab-cells` + 8 x, by its absolute address

(define-library (backend amd64-baseline select)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (model yair bottom syntax)
		(backend amd64-bootstrap ins) (backend amd64-bootstrap select))
	(export sx-bl-select bl-enter bl-after bl-op bl-test bl-end)
	(begin
		(define-sx sx-bl-select (sx-ab-select)
			# where the value of a name is: a register, the name's own cell, or known without code
			(define-type Place (or ('pReg Nat) 'pCell ('pConst Nat) ('pLab Nat)))
			# the places of the names, by the bits of the name, the lowest first; a name that is not in it is in its cell
			(define-type Places (or 'noPlace ('place Place Places Places)))
			# a register and the last name it was given to
			(define-type Slot (or ('slot Nat Nat)))
			# all registers, the one to take next first
			(define-type Regs (or ('regs Places (List Slot))))
			# to the first register from the second
			(define-type Move (or ('move Nat Nat)))

			# rsi rdi rdx r8 r9 r10 r11, those that a system call takes or destroys
			(define-fn (bl-lost) (List Nat) '(Cons 6 (Cons 7 (Cons 2 (Cons 8 (Cons 9 (Cons 10 (Cons 11 Nil))))))))
			# parameters 1 to 12: rbx rbp r13 r14 r15 and those above; the later ones are in their cells
			(define-fn (bl-order) (List Nat) `(Cons 3 (Cons 5 (Cons 13 (Cons 14 (Cons 15 ,(bl-lost)))))))

			# -- Places

			(define-fn (bl-place (e Places) (y Nat)) Place
				(match e
					('noPlace 'pCell)
					(('place p a b) (match y ('Z p) (('B0 m) (bl-place a m)) (('B1 m) (bl-place b m))))))
			(define-fn (bl-put (e Places) (x Nat) (p Place)) Places
				(match x
					('Z (match e ('noPlace `(place ,p noPlace noPlace)) (('place _ a b) `(place ,p ,a ,b))))
					(('B0 m)
						(match e
							('noPlace `(place pCell ,(bl-put 'noPlace m p) noPlace))
							(('place u c d) `(place ,u ,(bl-put c m p) ,d))))
					(('B1 n)
						(match e
							('noPlace `(place pCell noPlace ,(bl-put 'noPlace n p)))
							(('place v f g) `(place ,v ,f ,(bl-put g n p)))))))
			(define-fn (bl-holds (e Places) (d Nat) (x Nat)) Bool
				(match (bl-place e x) (('pReg r) (nat-eq r d)) ((or 'pCell ('pConst _) ('pLab _)) 'False)))
			# x goes to its cell if it is in register D
			(define-fn (bl-evict (e Places) (d Nat) (x Nat)) Places (if (bl-holds e d x) (bl-put e x 'pCell) e))
			(define-fn (bl-has (ds (List Nat)) (d Nat)) Bool (match ds ('Nil 'False) (('Cons x r) (if (nat-eq x d) 'True (bl-has r d)))))
			(define-fn (bl-evicts (e Places) (q (List Slot))) Places
				(match q ('Nil e) (('Cons ('slot d x) r) (bl-evicts (if (bl-has (bl-lost) d) (bl-evict e d x) e) r))))
			(define-fn (bl-kept (q (List Slot))) (List Slot)
				(match q ('Nil 'Nil) (('Cons h r) (match h (('slot d _) (if (bl-has (bl-lost) d) (bl-kept r) `(Cons ,h ,(bl-kept r))))))))
			# the registers DS, which hold nothing, then Q
			(define-fn (bl-spare (ds (List Nat)) (q (List Slot))) (List Slot)
				(match ds ('Nil q) (('Cons d r) `(Cons (slot ,d 0) ,(bl-spare r q)))))
			# parameters from i on in the registers DS; Q are those of the ones before
			(define-fn (bl-params (ts (List BTy)) (i Nat) (ds (List Nat)) (e Places) (q (List Slot))) Regs
				(match ts
					('Nil `(regs ,e ,(bl-spare ds q)))
					(('Cons _ r)
						(match ds
							('Nil `(regs ,e ,q))
							(('Cons d s) (bl-params r (nat-inc i) s (bl-put e i `(pReg ,d)) (list-append q `(Cons (slot ,d ,i) Nil))))))))
			(define-fn (bl-enter (ts (List BTy))) Regs (bl-params ts 1 (bl-order) 'noPlace 'Nil))

			(define-fn (bl-set (s Regs) (x Nat) (p Place)) Regs (match s (('regs e q) `(regs ,(bl-put e x p) ,q))))
			(define-fn (bl-take (s Regs) (x Nat)) Regs
				(match s
					(('regs e q)
						(match q
							('Nil s)
							(('Cons ('slot d y) r) `(regs ,(bl-put (bl-evict e d y) x `(pReg ,d)) ,(list-append r `(Cons (slot ,d ,x) Nil))))))))
			(define-fn (bl-free (s Regs)) Regs
				(match s (('regs e q) `(regs ,(bl-evicts e q) ,(bl-spare (bl-lost) (bl-kept q))))))
			(define-fn (bl-copy (s Regs) (x Nat) (y Nat)) Regs
				(match s (('regs e _) (let ((p (bl-place e y))) (match p ((or ('pConst _) ('pLab _)) (bl-set s x p)) ((or ('pReg _) 'pCell) (bl-take s x)))))))
			# the places after `bLet x F`
			(define-fn (bl-after (s Regs) (x Nat) (f BOp)) Regs
				(match f
					(('bConst _ c) (bl-set s x `(pConst ,c)))
					(('bAddr l) (bl-set s x `(pLab ,l)))
					((or ('bZext _ y) ('bWord y) ('bCode _ y)) (bl-copy s x y))
					((or ('bShl _ k _) ('bLshr k _)) (if (nat-lt k 64) (bl-take s x) (bl-set s x '(pConst 0))))
					((or ('bRead _ _ _) ('bWrite _ _ _) ('bMmap _) ('bAsk _ _ _ _ _) ('bList _ _ _)) (bl-take (bl-free s) x))
					(_ (bl-take s x))))

			# -- Instructions, on 64 bits; o is the opcode

			(define-fn (bl-rex (r Nat) (b Nat)) Nat (if (nat-lt r 8) (if (nat-lt b 8) #x48 #x49) (if (nat-lt b 8) #x4C #x4D)))
			(define-fn (bl-modrm (m Nat) (r Nat) (b Nat)) Nat (nat-add m (nat-add (nat-8 (nat-low r 3)) (nat-low b 3))))
			# register R and register B; the word at [B + 0]; cell Y
			(define-fn (bl-rr (o Nat) (r Nat) (b Nat) (is (List Ins))) (List Ins)
				(ab-raw `(Cons ,(bl-rex r b) (Cons ,o (Cons ,(bl-modrm 192 r b) Nil))) is))
			(define-fn (bl-rm (o Nat) (r Nat) (b Nat) (is (List Ins))) (List Ins)
				(ab-raw `(Cons ,(bl-rex r b) (Cons ,o (Cons ,(bl-modrm 64 r b) (Cons 0 Nil)))) is))
			(define-fn (bl-rc (o Nat) (r Nat) (y Nat) (is (List Ins))) (List Ins)
				(ab-raw `(Cons ,(bl-rex r 0) (Cons ,o (Cons ,(bl-modrm 0 r 4) (Cons #x25 Nil)))) `(Cons (iQuad ,(nat-add (ab-cells) (nat-8 y))) ,is)))
			# the immediate I of 4 octets, sign-extended; G selects the operation
			(define-fn (bl-ri (g Nat) (r Nat) (i Ins) (is (List Ins))) (List Ins)
				(ab-raw `(Cons ,(bl-rex 0 r) (Cons #x81 (Cons ,(bl-modrm 192 g r) Nil))) `(Cons ,i ,is)))
			(define-fn (bl-shift (g Nat) (r Nat) (k Nat) (is (List Ins))) (List Ins)
				(ab-raw `(Cons ,(bl-rex 0 r) (Cons #xC1 (Cons ,(bl-modrm 192 g r) (Cons ,k Nil)))) is))
			# I of 4 octets, zero-extended
			(define-fn (bl-low (r Nat) (i Ins) (is (List Ins))) (List Ins)
				(let ((o (nat-add #xB8 (nat-low r 3)))) (ab-raw (if (nat-lt r 8) `(Cons ,o Nil) `(Cons #x41 (Cons ,o Nil))) `(Cons ,i ,is))))
			(define-fn (bl-const (r Nat) (c Nat) (is (List Ins))) (List Ins)
				(if (nat-lt c #x100000000)
					(bl-low r `(iQuad ,c) is)
					(ab-raw `(Cons ,(bl-rex 0 r) (Cons ,(nat-add #xB8 (nat-low r 3)) Nil)) `(Cons (iQuad ,c) (Cons (iQuad ,(nat-shr c 32)) ,is)))))

			# -- Operands

			# R := y
			(define-fn (bl-mov (e Places) (r Nat) (y Nat) (is (List Ins))) (List Ins)
				(match (bl-place e y)
					(('pReg b) (bl-rr #x8B r b is))
					('pCell (bl-rc #x8B r y is))
					(('pConst c) (bl-const r c is))
					(('pLab l) (bl-low r `(iLab ,l) is))))
			# R := R o y, or their comparison; destroys rcx
			(define-fn (bl-alu (e Places) (o Nat) (g Nat) (r Nat) (y Nat) (is (List Ins))) (List Ins)
				(match (bl-place e y)
					(('pReg b) (bl-rr o r b is))
					('pCell (bl-rc o r y is))
					(('pConst c) (if (nat-lt c #x80000000) (bl-ri g r `(iQuad ,c) is) (bl-const 1 c (bl-rr o r 1 is))))
					(('pLab l) (bl-ri g r `(iLab ,l) is))))
			# the register of y, else T, to which `bl-load` brings it
			(define-fn (bl-reg (e Places) (y Nat) (t Nat)) Nat
				(match (bl-place e y) (('pReg b) b) ((or 'pCell ('pConst _) ('pLab _)) t)))
			(define-fn (bl-load (e Places) (y Nat) (t Nat) (is (List Ins))) (List Ins)
				(match (bl-place e y) (('pReg _) is) ((or 'pCell ('pConst _) ('pLab _)) (bl-mov e t y is))))
			(define-fn (bl-spill (e Places) (d Nat) (x Nat) (is (List Ins))) (List Ins) (if (bl-holds e d x) (bl-rc #x89 d x is) is))
			(define-fn (bl-spills (e Places) (q (List Slot)) (is (List Ins))) (List Ins)
				(match q
					('Nil is)
					(('Cons ('slot d x) r) (let ((k (bl-spills e r is))) (if (bl-has (bl-lost) d) (bl-spill e d x k) k)))))

			# -- Ops

			# R mod 2^n
			(define-fn (bl-mask (n Nat) (r Nat) (is (List Ins))) (List Ins)
				(if (nat-lt n 64) (let ((m (nat-sub 64 n))) (bl-shift 4 r m (bl-shift 5 r m is))) is))
			(define-fn (bl-cmp (e Places) (y Nat) (z Nat) (is (List Ins))) (List Ins)
				(bl-load e y 0 (bl-alu e #x3B 7 (bl-reg e y 0) z is)))
			# SETcc al; MOVZX D, al
			(define-fn (bl-bit (j Nat) (d Nat)) (List Ins)
				(ab-raw `(Cons #x0F (Cons ,j (Cons #xC0 (Cons ,(bl-rex d 0) (Cons #x0F (Cons #xB6 (Cons ,(bl-modrm 192 d 0) Nil))))))) 'Nil))
			(define-fn (bl-sys (n Nat) (d Nat)) (List Ins) (bl-low 0 `(iQuad ,n) (ab-raw '(Cons #x0F (Cons #x05 Nil)) (bl-rr #x8B d 0 'Nil))))
			(define-fn (bl-io (e Places) (n Nat) (f Nat) (p Nat) (l Nat) (d Nat)) (List Ins)
				(bl-mov e 7 f (bl-mov e 6 p (bl-mov e 2 l (bl-sys n d)))))
			# IMUL
			(define-fn (bl-mul (r Nat) (b Nat) (is (List Ins))) (List Ins)
				(ab-raw `(Cons ,(bl-rex r b) (Cons #x0F (Cons #xAF (Cons ,(bl-modrm 192 r b) Nil)))) is))
			# rax := y / z, rdx := the rest; what was in rdx, maybe a name, goes to D
			(define-fn (bl-div (e Places) (d Nat) (y Nat) (z Nat) (is (List Ins))) (List Ins)
				(bl-mov e 1 z (bl-mov e 0 y (bl-rr #x8B d 2 (bl-const 2 0 (ab-raw '(Cons #x48 (Cons #xF7 (Cons #xF1 Nil))) is))))))
			# rdx := D, D := rax
			(define-fn (bl-swap (d Nat)) (List Ins) (bl-rr #x8B 2 d (bl-rr #x8B d 0 'Nil)))
			# R := y, of 32 bits by MOVSXD, else of 64
			(define-fn (bl-sx (e Places) (w Nat) (r Nat) (y Nat) (is (List Ins))) (List Ins)
				(if (nat-eq w 32) (bl-load e y r (bl-rr #x63 r (bl-reg e y r) is)) (bl-mov e r y is)))
			# rcx := z, of 32 bits modulo 32; the shift of R by cl that G selects
			(define-fn (bl-count (e Places) (w Nat) (z Nat) (is (List Ins))) (List Ins)
				(bl-mov e 1 z (if (nat-eq w 32) (bl-ri 4 1 '(iQuad 31) is) is)))
			(define-fn (bl-by (g Nat) (r Nat) (is (List Ins))) (List Ins)
				(ab-raw `(Cons ,(bl-rex 0 r) (Cons #xD3 (Cons ,(bl-modrm 192 g r) Nil))) is))
			# as `bl-div`, with signs: CQO; IDIV rcx
			(define-fn (bl-idiv (e Places) (w Nat) (d Nat) (y Nat) (z Nat) (is (List Ins))) (List Ins)
				(bl-sx e w 1 z (bl-sx e w 0 y (bl-rr #x8B d 2 (ab-raw '(Cons #x48 (Cons #x99 (Cons #x48 (Cons #xF7 (Cons #xF9 Nil))))) is)))))
			# F to register D, which holds no name of E
			(define-fn (bl-to (e Places) (d Nat) (f BOp)) (List Ins)
				(match f
					(('bAdd n y z) (bl-mov e d y (bl-alu e #x03 0 d z (bl-mask n d 'Nil))))
					(('bSub n y z) (bl-mov e d y (bl-alu e #x2B 5 d z (bl-mask n d 'Nil))))
					(('bEq y z) (bl-cmp e y z (bl-bit #x94 d)))
					(('bLtu y z) (bl-cmp e y z (bl-bit #x92 d)))
					((or ('bZext _ y) ('bWord y) ('bCode _ y)) (bl-mov e d y 'Nil))
					(('bTrunc n y) (bl-mov e d y (bl-mask n d 'Nil)))
					(('bShl n k y) (bl-mov e d y (bl-shift 4 d k (bl-mask n d 'Nil))))
					(('bLshr k y) (bl-mov e d y (bl-shift 5 d k 'Nil)))
					(('bMul n y z) (bl-mov e d y (bl-load e z 1 (bl-mul d (bl-reg e z 1) (bl-mask n d 'Nil)))))
					(('bDivu y z) (bl-div e d y z (bl-swap d)))
					(('bRemu y z) (bl-div e d y z (bl-rr #x8B 0 2 (bl-swap d))))
					(('bAnd y z) (bl-mov e d y (bl-alu e #x23 4 d z 'Nil)))
					(('bOr y z) (bl-mov e d y (bl-alu e #x0B 1 d z 'Nil)))
					(('bXor y z) (bl-mov e d y (bl-load e z 1 (bl-rr #x33 d (bl-reg e z 1) 'Nil))))
					(('bShlBy w y z) (bl-count e w z (bl-mov e d y (bl-by 4 d (bl-mask w d 'Nil)))))
					(('bLshrBy w y z) (bl-count e w z (bl-mov e d y (bl-by 5 d 'Nil))))
					(('bAshrBy w y z) (bl-count e w z (bl-sx e w d y (bl-by 7 d (bl-mask w d 'Nil)))))
					(('bAshr w k y) (bl-sx e w d y (bl-shift 7 d (if (nat-lt k 64) k 63) (bl-mask w d 'Nil))))
					(('bLts w y z) (bl-sx e w 0 y (bl-sx e w 1 z (bl-rr #x3B 0 1 (bl-bit #x9C d)))))
					(('bSext _ y) (bl-sx e 32 d y 'Nil))
					(('bDivs w y z) (bl-idiv e w d y z (bl-rr #x8B 2 d (bl-rr #x8B d 0 (bl-mask w d 'Nil)))))
					(('bRems w y z) (bl-idiv e w d y z (bl-rr #x8B 0 2 (bl-rr #x8B 2 d (bl-rr #x8B d 0 (bl-mask w d 'Nil))))))
					(('bLoad y k)
						(let ((b (bl-reg e y 1)))
							(bl-load e y 1
								(match k
									((or 'Z ('B1 _)) (ab-raw `(Cons ,(bl-rex d b) (Cons #x0F (Cons #xB6 (Cons ,(bl-modrm 64 d b) (Cons 0 Nil))))) 'Nil))
									(_ (bl-rm #x8B d b 'Nil))))))
					(('bRead h p l) (bl-io e 0 h p l d))
					(('bWrite h p l) (bl-io e 1 h p l d))
					(('bAsk c h p l w) (bl-mov e 10 w (bl-io e c h p l d)))
					(('bList h p l) (bl-io e 217 h p l d))
					# PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE
					(('bMmap n)
						(bl-mov e 6 n (bl-const 7 0 (bl-const 2 3 (bl-const 10 #x4022 (bl-const 8 #xFFFFFFFFFFFFFFFF (bl-const 9 0 (bl-sys 9 d))))))))
					((or ('bConst _ _) ('bAddr _) ('bStore _ _ _) ('bForget _ _) ('bFdRead _ _ _) ('bFdWrite _ _ _)) 'Nil)))
			(define-fn (bl-let (s Regs) (f BOp)) (List Ins)
				(match s (('regs e q) (match q ('Nil 'Nil) (('Cons ('slot d x) _) (bl-spill e d x (bl-to (bl-evict e d x) d f)))))))
			(define-fn (bl-known (e Places) (y Nat)) Bool
				(match (bl-place e y) ((or ('pConst _) ('pLab _)) 'True) ((or ('pReg _) 'pCell) 'False)))
			# the code of `bLet x F` for any x, or of `bDo F`
			(define-fn (bl-op (s Regs) (f BOp)) (List Ins)
				(match f
					((or ('bConst _ _) ('bAddr _) ('bForget _ _)) 'Nil)
					((or ('bZext _ y) ('bWord y) ('bCode _ y)) (match s (('regs e _) (if (bl-known e y) 'Nil (bl-let s f)))))
					((or ('bShl _ k _) ('bLshr k _)) (if (nat-lt k 64) (bl-let s f) 'Nil))
					((or ('bRead _ _ _) ('bWrite _ _ _) ('bMmap _) ('bAsk _ _ _ _ _) ('bList _ _ _)) (match s (('regs e q) (bl-spills e q (bl-let (bl-free s) f)))))
					(('bStore y k z)
						(match s
							(('regs e _)
								(let ((b (bl-reg e y 1)) (v (bl-reg e z 0)))
									(bl-load e y 1 (bl-load e z 0 (bl-rm (match k ((or 'Z ('B1 _)) #x88) (_ #x89)) v b 'Nil)))))))
					(_ (bl-let s f))))
			# sets the flags for c, then for a branch on them: 0 is equal
			(define-fn (bl-test (s Regs) (f BOp)) (List Ins)
				(match s
					(('regs e _)
						(match f
							((or ('bEq y z) ('bLtu y z)) (bl-cmp e y z 'Nil))
							(('bWord c) (bl-load e c 0 (bl-ri 7 (bl-reg e c 0) '(iQuad 0) 'Nil)))
							(_ 'Nil)))))

			# -- Jumps

			# the arguments for registers that are in another one; those that are in none
			(define-fn (bl-moves (e Places) (xs (List Nat)) (ds (List Nat))) (List Move)
				(match xs
					('Nil 'Nil)
					(('Cons x r)
						(match ds
							('Nil 'Nil)
							(('Cons d s)
								(match (bl-place e x)
									(('pReg b) (if (nat-eq b d) (bl-moves e r s) `(Cons (move ,d ,b) ,(bl-moves e r s))))
									((or 'pCell ('pConst _) ('pLab _)) (bl-moves e r s))))))))
			(define-fn (bl-loads (e Places) (xs (List Nat)) (ds (List Nat)) (is (List Ins))) (List Ins)
				(match xs
					('Nil is)
					(('Cons x r) (match ds ('Nil is) (('Cons d s) (bl-load e x d (bl-loads e r s is)))))))
			(define-fn (bl-reads (ms (List Move)) (d Nat)) Bool
				(match ms ('Nil 'False) (('Cons ('move _ b) r) (if (nat-eq b d) 'True (bl-reads r d)))))
			# moves to do one after another, then those to do all at once
			(define-type Sorted (or ('sorted (List Move) (List Move))))
			# MS and LATE all at once: a move to a register that no later one reads is done in its turn
			(define-fn (bl-sort (ms (List Move)) (late (List Move))) Sorted
				(match ms
					('Nil `(sorted Nil ,late))
					(('Cons m r)
						(match m
							(('move d _)
								(if (bool-or (bl-reads r d) (bl-reads late d))
									(bl-sort r `(Cons ,m ,late))
									(match (bl-sort r late) (('sorted q l) `(sorted (Cons ,m ,q) ,l)))))))))
			(define-fn (bl-seq (ms (List Move)) (is (List Ins))) (List Ins)
				(match ms ('Nil is) (('Cons ('move d s) r) (bl-rr #x8B d s (bl-seq r is)))))
			# all sources are read before a target is written: source K waits in rax for K = 0, else in a cell of the second bank,
			# which `bl-out` uses from 13 on; the last one needs no such place
			(define-fn (bl-keep (s Nat) (k Nat) (is (List Ins))) (List Ins)
				(match k ('Z (bl-rr #x8B 0 s is)) (_ (bl-rc #x89 s (nat-add k 4096) is))))
			(define-fn (bl-fetch (d Nat) (k Nat) (is (List Ins))) (List Ins)
				(match k ('Z (bl-rr #x8B d 0 is)) (_ (bl-rc #x8B d (nat-add k 4096) is))))
			(define-fn (bl-via (ms (List Move)) (k Nat) (is (List Ins))) (List Ins)
				(match ms
					('Nil is)
					(('Cons ('move d s) r)
						(match r
							('Nil (bl-rr #x8B d s is))
							(('Cons _ _) (bl-keep s k (bl-via r (nat-inc k) (bl-fetch d k is))))))))
			# the second time around, chains of moves in the wrong order are in the right one
			(define-fn (bl-all (ms (List Move)) (is (List Ins))) (List Ins)
				(match (bl-sort ms 'Nil)
					(('sorted p l) (bl-seq p (match (bl-sort l 'Nil) (('sorted q c) (bl-seq q (bl-via c 0 is))))))))
			(define-fn (bl-past (xs (List Nat)) (ds (List Nat))) (List Nat)
				(match ds ('Nil xs) (('Cons _ s) (match xs ('Nil 'Nil) (('Cons _ r) (bl-past r s))))))
			(define-fn (bl-stays (e Places) (x Nat) (i Nat)) Bool
				(match (bl-place e x) ('pCell (nat-eq x i)) ((or ('pReg _) ('pConst _) ('pLab _)) 'False)))
			# the arguments for the cells from i on, first to a second bank of 4096 cells, then from there
			(define-fn (bl-out (e Places) (xs (List Nat)) (i Nat) (is (List Ins))) (List Ins)
				(match xs
					('Nil is)
					(('Cons x r)
						(let ((k (bl-out e r (nat-inc i) is)))
							(if (bl-stays e x i) k (bl-load e x 0 (bl-rc #x89 (bl-reg e x 0) (nat-add i 4096) k)))))))
			(define-fn (bl-back (e Places) (xs (List Nat)) (i Nat) (is (List Ins))) (List Ins)
				(match xs
					('Nil is)
					(('Cons x r)
						(let ((k (bl-back e r (nat-inc i) is))) (if (bl-stays e x i) k (bl-rc #x8B 0 (nat-add i 4096) (bl-rc #x89 0 i k)))))))
			(define-fn (bl-args (e Places) (xs (List Nat)) (is (List Ins))) (List Ins)
				(let ((more (bl-past xs (bl-order))))
					(bl-out e more 13 (bl-all (bl-moves e xs (bl-order)) (bl-loads e xs (bl-order) (bl-back e more 13 is))))))
			(define-fn (bl-octet (a Nat) (x Nat)) Nat (nat-add a (nat-mul 256 x)))
			(define-fn (bl-address (q Quad)) Nat (match q (('quad a b c d) (bl-octet a (bl-octet b (bl-octet c d))))))
			# a body's end but `bBranch`, whose code ends at the address P
			(define-fn (bl-end (s Regs) (t BTerm) (ls Labels) (p Nat)) (List Ins)
				(match s
					(('regs e _)
						(match t
							(('bJump l xs)
								(bl-args e xs
									(ab-raw '(Cons #xE9 Nil)
										`(Cons (iQuad ,(nat-subb (nat-add (bl-address (ab-quad-at ls l)) #x100000000) p 'False)) Nil))))
							(('bJumpInd v ys) (bl-mov e 1 v (bl-args e ys (ab-raw '(Cons #xFF (Cons #xE1 Nil)) 'Nil))))
							(('bExit c) (bl-mov e 7 c (bl-low 0 '(iQuad 60) (ab-raw '(Cons #x0F (Cons #x05 Nil)) 'Nil))))
							(_ 'Nil))))))))
