(define-library (model amd64 ins)
	(import (owl toplevel)
		(core file)
		(prefix (only (model amd64 mem model) F) model/amd64/mem/model:)
		(prefix (only (model yair bottom mem_raw) F) model/yair/bottom/mem_raw:))
	(export F)
	(begin
		(define F (unit "model/amd64/ins"))
		(import-unit F model/amd64/mem/model:F)
		(import-unit F model/yair/bottom/mem_raw:F)
		(def F cpu_x03 () class #"Tb1 u1")
		(def F cpu_x08 () class #"u8")
		(def F cpu_x2B () class #"Tb1 (Tb1 (Tb0 (Tb1 u2)))")
		(def F cpu_x31 () class #"Tb1 (Tb0 (Tb0 (Tb0 (Tb1 u1))))")
		(def F cpu_x3B () class #"Tb1 (Tb1 (Tb0 (Tb1 (Tb1 u1))))")
		(def F cpu_x41 () class #"Tb1 (Tb0 (Tb0 u8))")
		(def F cpu_x45 () class #"Tb1 (Tb0 (Tb1 u8))")
		(def F cpu_x58 () class #"Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u2))))")
		(def F cpu_x68 () class #"Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 u1)))))")
		(def F cpu_x6A () class #"Tb0 (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 u1)))))")
		(def F cpu_x81 () class #"Tb1 (Tb0 (Tb0 (Tb0 u8)))")
		(def F cpu_x83 () class #"Tb1 (Tb1 (Tb0 (Tb0 u8)))")
		(def F cpu_x84 () class #"Tb0 (Tb0 (Tb1 (Tb0 u8)))")
		(def F cpu_x85 () class #"Tb1 (Tb0 (Tb1 (Tb0 u8)))")
		(def F cpu_x88 () class #"Tb0 (Tb0 (Tb0 (Tb1 u8)))")
		(def F cpu_x89 () class #"Tb1 (Tb0 (Tb0 (Tb1 u8)))")
		(def F cpu_x8A () class #"Tb0 (Tb1 (Tb0 (Tb1 u8)))")
		(def F cpu_x8B () class #"Tb1 (Tb1 (Tb0 (Tb1 u8)))")
		(def F cpu_x8F () class #"Tb1 (Tb1 (Tb1 (Tb1 u8)))")
		(def F cpu_x92 () class #"Tb0 (Tb1 (Tb0 (Tb0 (Tb1 u4))))")
		(def F cpu_x94 () class #"Tb0 (Tb0 (Tb1 (Tb0 (Tb1 u4))))")
		(def F cpu_xB6 () class #"Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 u2)))))")
		(def F cpu_xBA () class #"Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 u2)))))")
		(def F cpu_xBB () class #"Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 u2)))))")
		(def F cpu_xBC () class #"Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 u2)))))")
		(def F cpu_xC0 () class #"Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1))))))")
		(def F cpu_xC1 () class #"Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1))))))")
		(def F cpu_xC3 () class #"Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1))))))")
		(def F cpu_xC9 () class #"Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 u1))))))")
		(def F cpu_xE0 () class #"Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u1))))))")
		(def F cpu_xE8 () class #"Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 u1))))))")
		(def F cpu_xFF () class #"Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1))))))")
		(def F cpu_rbx () class #"Tb1 u1")
		(def F cpu_rsp () class #"u4")
		(def F cpu_r8 () class #"u8")
		(def F cpu_r9 () class #"Tb1 u4")
		(def F cpu_r10 () class #"Tb0 (Tb1 u2)")
		(def F cpu_bit ((F P B class) (dummy q r set)) wff
			#"E. q E. r ((pNat q /\ (pNat r /\ paLT r P)) /\ F = pAdd (pMul (pAdd (pMul u2 q) B) P) r)")
		(def F cpu_cmpFlags ((F A C class)) wff
			#"x_word F /\ ((paLT A C /\ cpu_bit F u1 u1 \/ ~ paLT A C /\ cpu_bit F u1 mz) /\ (A = C /\ cpu_bit F u40 u1 \/ ~ A = C /\ cpu_bit F u40 mz))")
		(def F cpu_sx ((B H X class)) wff #"paLT B H /\ X = B \/ ~ paLT B H /\ pAdd X (pAdd H H) = pAdd B word_mod64")
		(def F cpu_four ((V P I class)) wff
			#"(x_fetchAt V P I /\ x_fetchAt V P (pAdd I u1)) /\ (x_fetchAt V P (pAdd I u2) /\ x_fetchAt V P (pAdd I (Tb1 u1)))")
		(def F cpu_d4 ((V P I class)) class
			#"x_digit (x_codeAt V P I) (x_digit (x_codeAt V P (pAdd I u1)) (x_digit (x_codeAt V P (pAdd I u2)) (x_codeAt V P (pAdd I (Tb1 u1)))))")
		(def F cpu_imm ((V P I W X class)) wff
			#"W = u1 /\ (x_fetchAt V P I /\ cpu_sx (x_codeAt V P I) u80 X) \/ W = u4 /\ (cpu_four V P I /\ cpu_sx (cpu_d4 V P I) u80000000 X)")
		(def F cpu_ea ((V P R I G B A J class) (dummy w d set)) wff
			#"E. w E. d (((w = u1 /\ a64_at V P I (pAdd u40 (pAdd (pMul u8 G) B)) \/ w = u4 /\ a64_at V P I (pAdd u80 (pAdd (pMul u8 G) B))) /\ cpu_imm V P (pAdd I u1) w d) /\ (A = a64_wrap (pAdd (x_reg R B) d) /\ J = pAdd (pAdd I u1) w))")
		(def F cpu_set2 ((R S J V L W class) (dummy j set)) wff
			#"(x_reg S J = V /\ x_reg S L = W) /\ A. j (~ j = J -> ~ j = L -> x_reg S j = x_reg R j)")
		(def F cpu_flagsAny ((R S class) (dummy f set)) wff #"E. f (x_word f /\ x_movEffect R S x_flags f)")
		(def F cpu_low8 ((R S J X class) (dummy q o set)) wff
			#"E. q E. o (((pNat q /\ paLT o word_mod8) /\ x_reg R J = pAdd (pMul q word_mod8) o) /\ x_movEffect R S J (pAdd (pMul q word_mod8) X))")
		(def F cpu_push ((K R X K2 S class) (dummy t set)) wff
			#"E. t ((x_word t /\ a64_wrap (pAdd t u8) = x_reg R cpu_rsp) /\ (mem_raw_storeRel K t u8 X K2 /\ x_movEffect R S cpu_rsp t))")
		(def F cpu_pop ((K R X T class)) wff
			#"mem_raw_loadRel K (x_reg R cpu_rsp) u8 X /\ T = a64_wrap (pAdd (x_reg R cpu_rsp) u8)")
		(def F cpu_pushM ((V P R K N S K2 class) (dummy a j b x set)) wff
			#"E. a E. j E. b E. x ((a64_at V P mz cpu_xFF /\ (b = x_rax \/ b = cpu_rbx)) /\ ((cpu_ea V P R u1 (Tb0 (Tb1 u1)) b a j /\ N = pAdd P j) /\ (mem_raw_loadRel K a u8 x /\ cpu_push K R x K2 S)))")
		(def F cpu_popM ((V P R K N S K2 class) (dummy a j b x t set)) wff
			#"E. a E. j E. b E. x E. t ((a64_at V P mz cpu_x8F /\ (b = x_rax \/ b = cpu_rbx)) /\ ((cpu_ea V P R u1 mz b a j /\ N = pAdd P j) /\ ((cpu_pop K R x t /\ x_movEffect R S cpu_rsp t) /\ mem_raw_storeRel K a u8 x K2)))")
		(def F cpu_movCl ((V P R K N S K2 class) (dummy a j x set)) wff
			#"E. a E. j E. x ((a64_at V P mz cpu_x8A /\ cpu_ea V P R u1 u1 cpu_rbx a j) /\ ((N = pAdd P j /\ K2 = K) /\ (mem_raw_loadRel K a u1 x /\ cpu_low8 R S x_rcx x)))")
		(def F cpu_rm ((V P R O A N class) (dummy j set)) wff
			#"(a64_at V P mz x_rexW /\ a64_at V P u1 O) /\ E. j (cpu_ea V P R u2 mz cpu_rbx A j /\ N = pAdd P j)")
		(def F cpu_quad ((V P R K N S K2 class) (dummy a x y f set)) wff
			#"E. a E. x ((cpu_rm V P R cpu_x8B a N /\ mem_raw_loadRel K a u8 x) /\ (x_movEffect R S x_rax x /\ K2 = K) \/ cpu_rm V P R cpu_x89 a N /\ (mem_raw_storeRel K a u8 (x_reg R x_rax) K2 /\ S = R) \/ (cpu_rm V P R cpu_x03 a N /\ mem_raw_loadRel K a u8 x) /\ (a64_arith R S x_rax (a64_wrap (pAdd (x_reg R x_rax) x)) /\ K2 = K) \/ (cpu_rm V P R cpu_x2B a N /\ mem_raw_loadRel K a u8 x) /\ (E. y ((x_word y /\ a64_wrap (pAdd y x) = x_reg R x_rax) /\ a64_arith R S x_rax y) /\ K2 = K) \/ (cpu_rm V P R cpu_x3B a N /\ mem_raw_loadRel K a u8 x) /\ (E. f (cpu_cmpFlags f (x_reg R x_rax) x /\ x_movEffect R S x_flags f) /\ K2 = K))")
		(def F cpu_immOp ((V P R G A X N class) (dummy w j set)) wff
			#"E. w E. j ((a64_at V P mz x_rexW /\ (w = u1 /\ a64_at V P u1 cpu_x83 \/ w = u4 /\ a64_at V P u1 cpu_x81)) /\ ((cpu_ea V P R u2 G cpu_rbx A j /\ cpu_imm V P j w X) /\ N = pAdd (pAdd P j) w))")
		(def F cpu_quadImm ((V P R K N S K2 class) (dummy a x y f set)) wff
			#"E. a E. x E. y ((cpu_immOp V P R mz a y N /\ mem_raw_loadRel K a u8 x) /\ (mem_raw_storeRel K a u8 (a64_wrap (pAdd x y)) K2 /\ cpu_flagsAny R S) \/ (cpu_immOp V P R (Tb1 (Tb1 u1)) a y N /\ mem_raw_loadRel K a u8 x) /\ (E. f (cpu_cmpFlags f x y /\ x_movEffect R S x_flags f) /\ K2 = K))")
		(def F cpu_pushI ((V P R K N S K2 class) (dummy w x set)) wff
			#"E. w E. x ((w = u1 /\ a64_at V P mz cpu_x6A \/ w = u4 /\ a64_at V P mz cpu_x68) /\ ((cpu_imm V P u1 w x /\ N = pAdd (pAdd P u1) w) /\ cpu_push K R x K2 S))")
		(def F cpu_movI ((V P R K N S K2 class)) wff
			#"(a64_at V P mz x_rexW /\ a64_at V P u1 x_movRax) /\ (a64_movI V P R N S /\ K2 = K)")
		(def F cpu_taken ((O F class)) wff
			#"O = cpu_x83 /\ cpu_bit F u1 mz \/ O = cpu_x84 /\ cpu_bit F u40 u1 \/ O = cpu_x85 /\ cpu_bit F u40 mz")
		(def F cpu_kept ((O F class)) wff
			#"O = cpu_x83 /\ cpu_bit F u1 u1 \/ O = cpu_x84 /\ cpu_bit F u40 mz \/ O = cpu_x85 /\ cpu_bit F u40 u1")
		(def F cpu_jcc ((V P R K N S K2 class) (dummy o d set)) wff
			#"E. o E. d ((a64_at V P mz x_escape /\ a64_at V P u1 o) /\ ((cpu_imm V P u2 u4 d /\ (S = R /\ K2 = K)) /\ (cpu_taken o (x_reg R x_flags) /\ N = a64_wrap (pAdd (pAdd P (Tb0 (Tb1 u1))) d) \/ cpu_kept o (x_reg R x_flags) /\ N = pAdd P (Tb0 (Tb1 u1)))))")
		(def F cpu_shift ((V P R K N S K2 class) (dummy q t set)) wff
			#"((a64_at V P mz x_rexW /\ a64_at V P u1 cpu_xC1) /\ (x_fetchAt V P (Tb1 u1) /\ paLT (x_codeAt V P (Tb1 u1)) u40)) /\ ((N = pAdd P u4 /\ K2 = K) /\ (a64_at V P u2 cpu_xE0 /\ a64_arith R S x_rax (a64_wrap (pMul (x_reg R x_rax) (a64_pow2 (x_codeAt V P (Tb1 u1))))) \/ a64_at V P u2 cpu_xE8 /\ E. q E. t ((pNat q /\ (pNat t /\ paLT t (a64_pow2 (x_codeAt V P (Tb1 u1))))) /\ (x_reg R x_rax = pAdd (pMul q (a64_pow2 (x_codeAt V P (Tb1 u1)))) t /\ a64_arith R S x_rax q))))")
		(def F cpu_setcc ((V P R K N S K2 class) (dummy b set)) wff
			#"E. b ((a64_at V P mz x_escape /\ a64_at V P u2 cpu_xC0) /\ ((a64_at V P u1 cpu_x94 /\ cpu_bit (x_reg R x_flags) u40 b \/ a64_at V P u1 cpu_x92 /\ cpu_bit (x_reg R x_flags) u1 b) /\ ((b = mz \/ b = u1) /\ ((N = pAdd P (Tb1 u1) /\ K2 = K) /\ cpu_low8 R S x_rax b))))")
		(def F cpu_movzx ((V P R K N S K2 class) (dummy x set)) wff
			#"E. x ((a64_at V P mz x_escape /\ a64_at V P u1 cpu_xB6) /\ ((N = pAdd P (Tb1 u1) /\ K2 = K) /\ (x_movEffect R S x_rax x /\ (a64_at V P u2 cpu_xC0 /\ paRem (x_reg R x_rax) word_mod8 x \/ a64_at V P u2 mz /\ mem_raw_loadRel K (x_reg R x_rax) u1 x))))")
		(def F cpu_storeCl ((V P R K N S K2 class) (dummy o set)) wff
			#"(a64_at V P mz cpu_x88 /\ a64_at V P u1 cpu_x08) /\ ((N = pAdd P u2 /\ S = R) /\ E. o (paRem (x_reg R x_rcx) word_mod8 o /\ mem_raw_storeRel K (x_reg R x_rax) u1 o K2))")
		(def F cpu_popR ((V P R K N S K2 class) (dummy j x t set)) wff
			#"E. j E. x E. t (((a64_at V P mz (pAdd cpu_x58 j) /\ ((j = x_rax \/ j = x_rdx) \/ (j = x_rsi \/ j = x_rdi))) /\ N = pAdd P u1 \/ (a64_at V P mz cpu_x41 /\ a64_at V P u1 cpu_x58) /\ (j = cpu_r8 /\ N = pAdd P u2)) /\ ((cpu_pop K R x t /\ K2 = K) /\ cpu_set2 R S j x cpu_rsp t))")
		(def F cpu_xor ((V P R K N S K2 class) (dummy j set)) wff
			#"E. j (((a64_at V P mz cpu_x31 /\ a64_at V P u1 cpu_xFF) /\ (j = x_rdi /\ N = pAdd P u2) \/ (a64_at V P mz cpu_x45 /\ (a64_at V P u1 cpu_x31 /\ a64_at V P u2 cpu_xC9)) /\ (j = cpu_r9 /\ N = pAdd P (Tb1 u1))) /\ (a64_arith R S j mz /\ K2 = K))")
		(def F cpu_mov32 ((V P R K N S K2 class) (dummy j i set)) wff
			#"E. j E. i (((a64_at V P mz cpu_xBB /\ j = cpu_rbx \/ a64_at V P mz cpu_xBC /\ j = cpu_rsp) /\ i = u1 \/ (a64_at V P mz cpu_x41 /\ a64_at V P u1 cpu_xBA) /\ (j = cpu_r10 /\ i = u2)) /\ ((cpu_four V P i /\ x_movEffect R S j (cpu_d4 V P i)) /\ (N = pAdd (pAdd P i) u4 /\ K2 = K)))")
		(def F cpu_ret ((V P R K N S K2 class) (dummy x t set)) wff
			#"a64_at V P mz cpu_xC3 /\ E. x E. t (cpu_pop K R x t /\ ((N = x /\ K2 = K) /\ x_movEffect R S cpu_rsp t))")
		(def F cpu_ins ((V P R K N S K2 class)) wff
			#"((cpu_pushM V P R K N S K2 \/ cpu_popM V P R K N S K2) \/ (cpu_movCl V P R K N S K2 \/ cpu_quad V P R K N S K2)) \/ ((cpu_quadImm V P R K N S K2 \/ cpu_pushI V P R K N S K2) \/ (cpu_movI V P R K N S K2 \/ cpu_jcc V P R K N S K2)) \/ (((cpu_shift V P R K N S K2 \/ cpu_setcc V P R K N S K2) \/ (cpu_movzx V P R K N S K2 \/ cpu_storeCl V P R K N S K2)) \/ ((cpu_popR V P R K N S K2 \/ cpu_xor V P R K N S K2) \/ (cpu_mov32 V P R K N S K2 \/ cpu_ret V P R K N S K2)))")))
