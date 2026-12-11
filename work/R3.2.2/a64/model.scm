# Transpiled once from R3.2.2/a64/model.mm1 at eb542aff0297; this is the source
(define-library (R3.2.2 a64 model)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.2 stage R2.1.1 slice) F) R3.2.2/stage/R2.1.1/slice:))
	(export F)
	(begin
		(define F (unit "R3.2.2/a64/model"))
		(import-unit F R3.2.2/stage/R2.1.1/slice:F)
		# Octet `B` is fetched from the RX image `M` at `P + K`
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
		# One silent instruction at rip `P` with bank `R`, next rip `N` and bank `S`
		(def F a64_ins ((M P R N S class)) wff
			#"(a64_movI M P R N S \/ a64_movR M P R N S) \/ ((a64_add M P R N S \/ a64_sub M P R N S) \/ (a64_jrcxz M P R N S \/ (a64_jmpRcx M P R N S \/ a64_nop M P R N S)))")
		# Configuration `<p, <r, t>>`: rip, bank, remaining trace
		(def F a64_cfg ((p r t c set) (dummy x set)) wff #"E. x (zOp r t x /\ zOp p x c)")
		# One step: a silent instruction with the trace unchanged, or an R2.1.1 write whose event heads the remaining trace.
		# R2.1.1's `exit` is terminal and has no step
		(def F a64_step ((M class) (dummy b d e p p2 r r2 t t2 u w z set)) class
			#"relationClass u w (E. p E. r E. t E. p2 E. r2 E. t2 ((a64_cfg p r t u /\ a64_cfg p2 r2 t2 w) /\ ((t2 = t /\ a64_ins M p r p2 r2) \/ E. b E. z E. d E. e (x_emitStep M p r p2 r2 b z d e /\ zOp e t2 t))))")
		# `w` is reached in `n` steps from rip `p`, bank `r`, remaining trace `tr`
		(def F a64_reach ((M class) (p r tr n w set) (dummy c set)) wff
			#"E. c (a64_cfg p r tr c /\ foldVal c (a64_step M) n w)")
		# A run from `<p, <r, tr>>` that emits exactly `tr` and then makes the Linux `exit` call with status `bit`
		(def F a64_run ((M class) (p r tr bit set) (dummy n q s t w set)) wff
			#"E. n E. w E. q E. s E. t ((a64_reach M p r tr n w /\ (a64_cfg q s t w /\ zEmpty t)) /\ x_exitStep M q s bit)")))
