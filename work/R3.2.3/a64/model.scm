# Transpiled once from R3.2.3/a64/model.mm1 at e2fee3e7400c; this is the source
(define-library (R3.2.3 a64 model)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.2 stage R2.1.1 slice) F) R3.2.2/stage/R2.1.1/slice:))
	(export F)
	(begin
		(define F (unit "R3.2.3/a64/model"))
		(import-unit F R3.2.2/stage/R2.1.1/slice:F)
		# Trusted amd64 model of R3.2.3: R3.2.2's instructions plus memory operands. Memory is the loaded image `M` with the
		# writes so far (one RWX segment), so fetches see stores (SDM vol. 3A 11.6, self-modifying code is coherent)
		# Octet `B` is fetched from memory `M` at `P + K`
		(def F a64_at ((M P K B class)) wff #"x_fetch M (pAdd P K) /\ x_byte M (pAdd P K) = B")
		# `X` modulo `2^64`
		(def F a64_wrap ((X class) (dummy r set)) class #"pThe (pAb r (paRem X word_mod64 r))")
		# GPR number `8 H + L` from a REX bit `H` and a 3-bit field `L`
		(def F a64_gpr ((H L class)) class #"pAdd (pMul u8 H) L")
		(def F a64_bit ((H class)) wff #"H = mz \/ H = u1")
		(def F a64_low ((L class)) wff #"pNat L /\ paLT L u8")
		# `MOD = 11` ModRM octet with fields `reg = G`, `r/m = E`
		(def F a64_modrm ((G E class)) class
			#"pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1))))))) (pAdd (pMul u8 G) E)")
		# REX.W with REX.R = `R` and REX.B = `B`
		(def F a64_rex ((R B class)) class #"pAdd x_rexW (pAdd (pMul u4 R) B)")
		# Destination `J` gets `V`, RFLAGS gets some word, the other registers keep their values
		(def F a64_arith ((R S J V class) (dummy j set)) wff
			#"(x_reg S J = V /\ x_word (x_reg S x_flags)) /\ A. j (~ j = J -> ~ j = x_flags -> x_reg S j = x_reg R j)")
		# SDM vol. 2B MOV, `REX.W + B8+rd io`: `MOV r64, imm64`, RIP + 10, no flags
		(def F a64_movI ((M P R N S class) (dummy h l set)) wff
			#"E. h E. l ((a64_bit h /\ a64_low l) /\ ((a64_at M P mz (a64_rex mz h) /\ a64_at M P u1 (pAdd x_movRax l)) /\ (x_fetchImm M P /\ (N = pAdd P x_lenMov /\ x_movEffect R S (a64_gpr h l) (x_imm M P)))))")
		# SDM vol. 2B MOV, `REX.W + 89 /r`, `MOD = 11`: `MOV r/m64, r64`, RIP + 3, no flags
		(def F a64_movR ((M P R N S class) (dummy a b c d set)) wff
			#"E. a E. b E. c E. d (((a64_bit a /\ a64_low b) /\ (a64_bit c /\ a64_low d)) /\ ((a64_at M P mz (a64_rex a c) /\ a64_at M P u1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 u2))))))) /\ (a64_at M P u2 (a64_modrm b d) /\ (N = pAdd P (Tb1 u1) /\ x_movEffect R S (a64_gpr c d) (x_reg R (a64_gpr a b))))))")
		# SDM vol. 2A ADD, `REX.W + 01 /r`, `MOD = 11`: `r/m64 := r/m64 + r64` modulo `2^64`; the flags it sets are any word here
		(def F a64_add ((M P R N S class) (dummy a b c d set)) wff
			#"E. a E. b E. c E. d (((a64_bit a /\ a64_low b) /\ (a64_bit c /\ a64_low d)) /\ ((a64_at M P mz (a64_rex a c) /\ a64_at M P u1 u1) /\ (a64_at M P u2 (a64_modrm b d) /\ (N = pAdd P (Tb1 u1) /\ a64_arith R S (a64_gpr c d) (a64_wrap (pAdd (x_reg R (a64_gpr c d)) (x_reg R (a64_gpr a b))))))))")
		# SDM vol. 2B SUB, `REX.W + 29 /r`, `MOD = 11`: `r/m64 := r/m64 - r64` modulo `2^64`; the flags it sets are any word here
		(def F a64_sub ((M P R N S class) (dummy a b c d set)) wff
			#"E. a E. b E. c E. d (((a64_bit a /\ a64_low b) /\ (a64_bit c /\ a64_low d)) /\ ((a64_at M P mz (a64_rex a c) /\ a64_at M P u1 (Tb1 (Tb0 (Tb0 (Tb1 u2))))) /\ (a64_at M P u2 (a64_modrm b d) /\ (N = pAdd P (Tb1 u1) /\ (a64_arith R S (a64_gpr c d) (x_reg S (a64_gpr c d)) /\ (x_word (x_reg S (a64_gpr c d)) /\ a64_wrap (pAdd (x_reg R (a64_gpr a b)) (x_reg S (a64_gpr c d))) = a64_wrap (x_reg R (a64_gpr c d))))))))")
		# `N` is `P + 2` plus the sign-extended octet `B`, modulo `2^64`
		(def F a64_rel8 ((P B N class)) wff
			#"x_word N /\ ((paLT B u80 /\ N = a64_wrap (pAdd (pAdd P u2) B)) \/ (~ paLT B u80 /\ a64_wrap (pAdd N u100) = a64_wrap (pAdd (pAdd P u2) B)))")
		# SDM vol. 2A Jcc, `E3 cb`: `JRCXZ rel8`, jump short if RCX is 0, registers and flags unchanged
		(def F a64_jrcxz ((M P R N S class)) wff
			#"(a64_at M P mz (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u1))))))) /\ x_fetchAt M P u1) /\ (S = R /\ (x_reg R x_rcx = mz /\ a64_rel8 P (x_codeAt M P u1) N \/ ~ x_reg R x_rcx = mz /\ N = pAdd P u2))")
		# SDM vol. 2A JMP, `FF /4` with `MOD = 11`, `r/m = 001`: `JMP RCX`, near absolute indirect, registers and flags unchanged
		(def F a64_jmpRcx ((M P R N S class)) wff
			#"(a64_at M P mz (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1))))))) /\ a64_at M P u1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u1)))))))) /\ (S = R /\ N = x_reg R x_rcx)")
		# SDM vol. 2B NOP, `90`: RIP + 1, nothing else changes
		(def F a64_nop ((M P R N S class)) wff
			#"a64_at M P mz (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 u2)))))) /\ (S = R /\ N = pAdd P u1)")
		# Memory operands. SDM vol. 1 1.3.1: quadwords are little-endian. `M` holds the quadword `X` at address `A`
		(def F a64_rd ((M A X class)) wff
			#"((x_fetchAt M A mz /\ x_fetchAt M A u1 /\ x_fetchAt M A u2 /\ x_fetchAt M A (Tb1 u1)) /\ (x_fetchAt M A u4 /\ x_fetchAt M A (Tb1 u2) /\ x_fetchAt M A (Tb0 (Tb1 u1)) /\ x_fetchAt M A (Tb1 (Tb1 u1)))) /\ X = x_le64 (x_codeAt M A mz) (x_codeAt M A u1) (x_codeAt M A u2) (x_codeAt M A (Tb1 u1)) (x_codeAt M A u4) (x_codeAt M A (Tb1 u2)) (x_codeAt M A (Tb0 (Tb1 u1))) (x_codeAt M A (Tb1 (Tb1 u1)))")
		# `M2` is `M` with the 8 octets at `A` replaced by the little-endian octets of `X`; all of them must be mapped
		(def F a64_wr ((M A X M2 class) (dummy i set)) wff
			#"((x_seq M2 /\ x_len M2 = x_len M) /\ a64_rd M2 A X) /\ A. i (pNat i -> (paLT i (x_offset A) \/ ~ paLT i (pAdd (x_offset A) u8)) -> x_at M2 i = x_at M i)")
		# The 32-bit little-endian field at `P + 4` (the disp32 after `REX.W`, opcode, ModRM, SIB)
		(def F a64_d32 ((M P class)) class
			#"x_digit (x_codeAt M P u4) (x_digit (x_codeAt M P (Tb1 u2)) (x_digit (x_codeAt M P (Tb0 (Tb1 u1))) (x_codeAt M P (Tb1 (Tb1 u1)))))")
		# `REX.W`, opcode `O`, ModRM `MOD = 00`, `reg = L`, `r/m = 100`, SIB `25` (no base, no index), disp32 below `2^31`.
		# SDM vol. 2A 2.2.1.6 and Table 2-3: the address is disp32 sign-extended; a larger disp32 addresses the kernel half,
		# which faults, and has no step here
		(def F a64_absOp ((M P O L class)) wff
			#"((a64_at M P mz x_rexW /\ a64_at M P u1 O) /\ (a64_at M P u2 (pAdd (pMul u8 L) u4) /\ a64_at M P (Tb1 u1) (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 u1))))))) /\ ((x_fetchAt M P u4 /\ x_fetchAt M P (Tb1 u2) /\ x_fetchAt M P (Tb0 (Tb1 u1)) /\ x_fetchAt M P (Tb1 (Tb1 u1))) /\ paLT (a64_d32 M P) u80000000)")
		# SDM vol. 2B MOV, `REX.W + 8B /r` with that operand: `MOV r64, [disp32]` for `r64` below `r8`, RIP + 8, no flags
		(def F a64_ld ((M P R N S class) (dummy l x set)) wff
			#"E. l E. x ((a64_low l /\ a64_absOp M P (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 u2)))))) l) /\ ((N = pAdd P u8 /\ a64_rd M (a64_d32 M P) x) /\ x_movEffect R S l x))")
		# SDM vol. 2B MOV, `REX.W + 89 /r` with that operand: `MOV [disp32], r64` for `r64` below `r8`, RIP + 8, no flags
		(def F a64_st ((M P R N S M2 class) (dummy l set)) wff
			#"E. l ((a64_low l /\ a64_absOp M P (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 u2)))))) l) /\ ((N = pAdd P u8 /\ S = R) /\ a64_wr M (a64_d32 M P) (x_reg R l) M2))")
		# `RDX + 8 RCX` modulo `2^64`: ModRM `04` (`MOD = 00`, `reg = rax`, `r/m = 100`), SIB `CA` (scale 8, index rcx, base rdx)
		(def F a64_idx ((R class)) class #"a64_wrap (pAdd (x_reg R x_rdx) (pMul u8 (x_reg R x_rcx)))")
		(def F a64_idxOp ((M P O class)) wff
			#"(a64_at M P mz x_rexW /\ a64_at M P u1 O) /\ (a64_at M P u2 u4 /\ a64_at M P (Tb1 u1) (Tb0 (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 u1))))))))")
		# SDM vol. 2B MOV, `REX.W + 8B /r`: `MOV RAX, [RDX + 8 RCX]`, RIP + 4, no flags
		(def F a64_ldx ((M P R N S class) (dummy x set)) wff
			#"a64_idxOp M P (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 u2)))))) /\ E. x ((N = pAdd P u4 /\ a64_rd M (a64_idx R) x) /\ x_movEffect R S x_rax x)")
		# SDM vol. 2B MOV, `REX.W + 89 /r`: `MOV [RDX + 8 RCX], RAX`, RIP + 4, no flags
		(def F a64_stx ((M P R N S M2 class)) wff
			#"a64_idxOp M P (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 u2)))))) /\ ((N = pAdd P u4 /\ S = R) /\ a64_wr M (a64_idx R) (x_reg R x_rax) M2)")
		# `2^K` for a natural `K`
		(def F a64_dbl ((dummy u v set)) class #"relationClass u v (v = pAdd u u)")
		(def F a64_pow2 ((K class) (dummy n r z set)) class
			#"pThe (pAb r (E. z E. n ((z = u1 /\ n = K) /\ foldVal z a64_dbl n r)))")
		# SDM vol. 2B SAL/SAR/SHL/SHR, `REX.W + C1 /5 ib` with `MOD = 11`, `r/m = 001`: `SHR RCX, imm8`, count below 64,
		# `RCX := RCX div 2^imm8`, RIP + 4; the flags it sets are any word here
		(def F a64_shr ((M P R N S class) (dummy q t set)) wff
			#"((a64_at M P mz x_rexW /\ a64_at M P u1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))))) /\ (a64_at M P u2 (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 u1))))))) /\ (x_fetchAt M P (Tb1 u1) /\ paLT (x_codeAt M P (Tb1 u1)) u40))) /\ (N = pAdd P u4 /\ E. q E. t ((pNat q /\ (pNat t /\ paLT t (a64_pow2 (x_codeAt M P (Tb1 u1))))) /\ (x_reg R x_rcx = pAdd (pMul q (a64_pow2 (x_codeAt M P (Tb1 u1)))) t /\ a64_arith R S x_rcx q)))")
		# One silent instruction at rip `P` with memory `M` and bank `R`; next rip `N`, bank `S`, memory `M2`
		(def F a64_ins ((M P R N S M2 class)) wff
			#"(M2 = M /\ ((a64_movI M P R N S \/ a64_movR M P R N S) \/ ((a64_add M P R N S \/ a64_sub M P R N S) \/ (a64_jrcxz M P R N S \/ (a64_jmpRcx M P R N S \/ a64_nop M P R N S))))) \/ ((M2 = M /\ (a64_ld M P R N S \/ a64_ldx M P R N S \/ a64_shr M P R N S)) \/ (a64_st M P R N S M2 \/ a64_stx M P R N S M2))")
		# Configuration `<p, <r, <m, t>>>`: rip, bank, memory, remaining trace
		(def F a64_cfg ((p r m t c set) (dummy x y set)) wff
			#"E. x E. y (zOp m t x /\ (zOp r x y /\ zOp p y c))")
		# One step: a silent instruction with the trace unchanged, or an R2.1.1 write whose event heads the remaining trace.
		# R2.1.1's `exit` is terminal and has no step
		(def F a64_step ((dummy b d e m m2 p p2 r r2 t t2 u w z set)) class
			#"relationClass u w (E. p E. r E. m E. t E. p2 E. r2 E. m2 E. t2 ((a64_cfg p r m t u /\ a64_cfg p2 r2 m2 t2 w) /\ ((t2 = t /\ a64_ins m p r p2 r2 m2) \/ (m2 = m /\ E. b E. z E. d E. e (x_emitStep m p r p2 r2 b z d e /\ zOp e t2 t)))))")
		# `w` is reached in `n` steps from rip `p`, bank `r`, the loaded image `M`, remaining trace `tr`
		(def F a64_reach ((M class) (p r tr n w set) (dummy c m set)) wff
			#"E. m E. c ((m = M /\ a64_cfg p r m tr c) /\ foldVal c a64_step n w)")
		# A run from the loaded image that emits exactly `tr` and then makes the Linux `exit` call with status `bit`
		(def F a64_run ((M class) (p r tr bit set) (dummy m n q s t w set)) wff
			#"E. n E. w E. q E. s E. m E. t ((a64_reach M p r tr n w /\ (a64_cfg q s m t w /\ zEmpty t)) /\ x_exitStep m q s bit)")
		# ELF loader: R2.1.1's `x_elf` with the one segment readable, writable and executable (`p_flags = 7`); the System V gABI
		# program header puts `p_flags` at offset `0x44`, PF_X = 1, PF_W = 2, PF_R = 4
		(def F a64_segment ((M class)) wff
			#"((x_elfWord M u40 = u1 /\ x_elfWord M (Tb0 (Tb0 (Tb1 u8))) = Tb1 (Tb1 u1)) /\ (x_elfQuad M (Tb0 (Tb0 (Tb0 (Tb1 u4)))) = mz /\ x_elfQuad M (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2))))) = u400000)) /\ (x_elfQuad M (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u2))))) = u400000 /\ x_elfQuad M (Tb0 x_elf38) = u1000)")
		(def F a64_elf ((M class)) wff
			#"((x_seq M /\ x_elfRange M) /\ (x_elfMain M /\ x_elfTable M)) /\ (a64_segment M /\ x_elfExtent M)")
		(def F a64_start ((M P class)) wff #"a64_elf M /\ P = x_entry")))
