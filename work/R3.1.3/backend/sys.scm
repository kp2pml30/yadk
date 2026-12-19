(define-library (R3.1.3 backend sys)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 backend isa) F) R3.1.3/backend/isa:)
		(only (R3.2.3 a64 sem) bkM-ne))
	(export F)
	(begin
		(define F (unit "R3.1.3/backend/sys"))
		(import-unit F R3.1.3/backend/isa:F)
		# Linux syscalls beyond R2.1.1's `write` and `exit`, and the instruction a failed startup stops on. amd64 syscall
		# ABI: number in rax, arguments in rdi, rsi, rdx, r10, r8, r9, result in rax, rcx and r11 clobbered
		(def F x_r9 () class #"Tb1 u4")
		(def F x_r10 () class #"Tb0 (Tb1 (Tb0 u1))")
		(def F x_mmapNr () class #"Tb1 u4")
		# `PROT_READ | PROT_WRITE`
		(def F x_protRW () class #"Tb1 u1")
		# `MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE`
		(def F x_mapAnonFixed () class #"pAdd u100000 (pAdd u20 u2)")
		# The least multiple of the page size 4096 not below `X`
		(def F x_pageUp ((X class) (dummy y q set)) class
			#"pThe (pAb y (E. q (pNat q /\ y = pMul u1000 q) /\ (~ paLT y X /\ paLT y (pAdd X u1000))))")
		# The `mmap` arguments of bank `R` ask for private anonymous pages at the first page boundary from the end of memory
		# `M`. The length is rsi; the descriptor r8 is ignored for `MAP_ANONYMOUS`, the offset r9 must be 0
		(def F x_mmapAsk ((M R class)) wff
			#"(x_reg R x_rdi = x_addr (x_pageUp (x_len M)) /\ x_reg R x_rdx = x_protRW) /\ (x_reg R x_r10 = x_mapAnonFixed /\ x_reg R x_r9 = mz)")
		# `M2` is `M` followed by zero octets up to the end of the `L` octets asked for, rounded up to a page. The octets from
		# the end of `M` to the page boundary are zero too: the end of the file is the end of its mapping (mmap(2): "the
		# remaining bytes in the partial page at the end of the mapping are zeroed")
		(def F x_grown ((M L M2 class) (dummy i set)) wff
			#"(x_seq M2 /\ x_len M2 = pAdd (x_pageUp (x_len M)) (x_pageUp L)) /\ A. i (pNat i -> (paLT i (x_len M) -> x_at M2 i = x_at M i) /\ (~ paLT i (x_len M) -> x_at M2 i = mz))")
		# mmap(2), syscall 9, at rip `P` with memory `M` and bank `R`; next rip `N`, bank `S`, memory `M2`. Asked as
		# `x_mmapAsk` says, it may succeed: rax is the address asked for and memory grows by zero octets. Otherwise, or asked
		# in any other way, memory is unchanged, and an asked call returns another word: `-errno`, or an address elsewhere
		# when the kernel (before 4.17) treats `MAP_FIXED_NOREPLACE` as a hint; a mapping not at the end of memory is not
		# modelled
		(def F x_mmapStep ((M P R N S M2 class)) wff
			#"((x_trap M P N /\ x_reg R x_rax = x_mmapNr) /\ (x_callEffect R S (x_reg S x_rax) /\ x_word (x_reg S x_rax))) /\ ((x_mmapAsk M R /\ (x_reg S x_rax = x_reg R x_rdi /\ x_grown M (x_reg R x_rsi) M2)) \/ (M2 = M /\ (x_mmapAsk M R -> ~ x_reg S x_rax = x_reg R x_rdi)))")
		(def F x_ud2b () class #"Tb1 (Tb1 (Tb0 u1))")
		# SDM vol. 2B UD2, `0F 0B`: raises #UD, which Linux delivers as SIGILL. No step leaves it
		(def F x_ud2 ((M P class)) wff #"a64_at M P mz x_escape /\ a64_at M P u1 x_ud2b")
		# `0F 0B` is no byte instruction: `0F B6` at 0, else no `0F` at 0
		(theorem F x_ud2New ((M P R N S M2 class)) #"x_ud2 M P -> ~ p4_new M P R N S M2"
			(let ((two (λ (at) `(exp (sylc absurd (La1i ,(bkM-ne 11 182)) (bkM_atFun (Lsyl anr anl) ,at)))))
					(esc (λ (b at) `(exp (sylc absurd (La1i ,(bkM-ne 15 b)) (bkM_atFun (Lsyl anl anl) ,at))))))
				`(inotda (imp (eord ,(two '(Lsyl anlr (Lsyl anl (Lsyl anl anr))))
					(eord ,(esc 136 '(Lsyl anll (Lsyl anl anr)))
						(eord ,(two '(Lsyl anlr (Lsyl anl anr))) ,(esc 72 '(Lsyl anll (Lsyl anl (Lsyl anl anr)))))))))))
		(theorem F pub x_ud2Ins ((M P R N S M2 class)) #"x_ud2 M P -> ~ p4_ins M P R N S M2"
			'(Lsyl (bi2i notor) (iand (Lsyl bkM_tEsc anl) x_ud2New)))
		(theorem F pub x_ud2Sys ((M P class)) #"x_ud2 M P -> ~ x_sysPrefix M P"
			`(inotda (sylc absurd (La1i ,(bkM-ne 5 11)) (mEqTrd (Lsyl anrr anr) (Lsyl anr (Lsyl anr anl))))))))
