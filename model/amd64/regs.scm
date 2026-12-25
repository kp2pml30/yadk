(define-library (model amd64 regs)
	(import (owl toplevel)
		(core file)
		(prefix (only (model amd64 ins) F) model/amd64/ins:))
	(export F)
	(begin
		(define F (unit "model/amd64/regs"))
		(import-unit F model/amd64/ins:F)
		(def F cpu_x0B () class #"Tb1 (Tb1 (Tb0 u1))")
		(def F cpu_x23 () class #"Tb1 (Tb1 (Tb0 (Tb0 (Tb0 u1))))")
		(def F cpu_x25 () class #"Tb1 (Tb0 (Tb1 (Tb0 (Tb0 u1))))")
		(def F cpu_x33 () class #"Tb1 (Tb1 (Tb0 (Tb0 (Tb1 u1))))")
		(def F cpu_x43 () class #"Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 u1)))))")
		(def F cpu_x63 () class #"Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))")
		(def F cpu_x8D () class #"Tb1 (Tb0 (Tb1 (Tb1 u8)))")
		(def F cpu_x99 () class #"Tb1 (Tb0 (Tb0 (Tb1 (Tb1 u4))))")
		(def F cpu_x9C () class #"Tb0 (Tb0 (Tb1 (Tb1 (Tb1 u4))))")
		(def F cpu_xAF () class #"Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 u2)))))")
		(def F cpu_xD3 () class #"Tb1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 u1))))))")
		(def F cpu_xE1 () class #"Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u1))))))")
		(def F cpu_xE9 () class #"Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 u1))))))")
		(def F cpu_xF7 () class #"Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 u1))))))")
		(def F cpu_r12 () class #"Tb0 (Tb0 (Tb1 u1))")
		(def F cpu_and ((X Y Z class) (dummy k a b set)) wff
			#"x_word Z /\ A. k (pNat k -> paLT k u40 -> E. a E. b ((a64_bit a /\ a64_bit b) /\ ((cpu_bit X (a64_pow2 k) a /\ cpu_bit Y (a64_pow2 k) b) /\ cpu_bit Z (a64_pow2 k) (pMul a b))))")
		(def F cpu_or ((X Y Z class) (dummy k a b c set)) wff
			#"x_word Z /\ A. k (pNat k -> paLT k u40 -> E. a E. b E. c (((a64_bit a /\ a64_bit b) /\ pAdd c (pMul a b) = pAdd a b) /\ ((cpu_bit X (a64_pow2 k) a /\ cpu_bit Y (a64_pow2 k) b) /\ cpu_bit Z (a64_pow2 k) c)))")
		(def F cpu_less ((F B class) (dummy s o set)) wff
			#"E. s E. o (((a64_bit s /\ a64_bit o) /\ (cpu_bit F u80 s /\ cpu_bit F u800 o)) /\ (s = o /\ B = mz \/ ~ s = o /\ B = u1))")
		(def F cpu_signedLt ((A C class)) wff #"paLT (a64_wrap (pAdd A u8000000000000000)) (a64_wrap (pAdd C u8000000000000000))")
		(def F cpu_cmpSigned ((F A C class)) wff
			#"cpu_cmpFlags F A C /\ (cpu_signedLt A C /\ cpu_less F u1 \/ ~ cpu_signedLt A C /\ cpu_less F mz)")
		(def F cpu_two ((V P I M J B class) (dummy h l g m set)) wff
			#"E. h E. l E. g E. m (((a64_bit h /\ a64_low l) /\ (a64_bit g /\ a64_low m)) /\ ((a64_at V P mz (a64_rex h g) /\ a64_at V P I (pAdd M (pAdd (pMul u8 l) m))) /\ (J = a64_gpr h l /\ B = a64_gpr g m)))")
		(def F cpu_quadOp ((R S O J X class) (dummy y f set)) wff
			#"(O = cpu_x8B /\ x_movEffect R S J X \/ O = cpu_x03 /\ a64_arith R S J (a64_wrap (pAdd (x_reg R J) X))) \/ (O = cpu_x2B /\ E. y ((x_word y /\ a64_wrap (pAdd y X) = x_reg R J) /\ a64_arith R S J y) \/ (O = cpu_x23 /\ E. y (cpu_and (x_reg R J) X y /\ a64_arith R S J y) \/ (O = cpu_x0B /\ E. y (cpu_or (x_reg R J) X y /\ a64_arith R S J y) \/ O = cpu_x3B /\ E. f (cpu_cmpSigned f (x_reg R J) X /\ x_movEffect R S x_flags f))))")
		(def F cpu_regReg ((V P R K N S K2 class) (dummy o j b set)) wff
			#"E. o E. j E. b ((a64_at V P u1 o /\ cpu_two V P u2 cpu_xC0 j b) /\ (cpu_quadOp R S o j (x_reg R b) /\ (N = pAdd P (Tb1 u1) /\ K2 = K)))")
		(def F cpu_cellAt ((V P O J A class)) wff
			#"(a64_at V P u1 O /\ cpu_two V P u2 mz J cpu_rsp) /\ (a64_at V P (Tb1 u1) cpu_x25 /\ cpu_imm V P u4 u4 A)")
		(def F cpu_regCell ((V P R K N S K2 class) (dummy o j a x set)) wff
			#"E. o E. j E. a (cpu_cellAt V P o j a /\ (N = pAdd P u8 /\ (E. x (mem_raw_loadRel K a u8 x /\ cpu_quadOp R S o j x) /\ K2 = K \/ o = cpu_x89 /\ (mem_raw_storeRel K a u8 (x_reg R j) K2 /\ S = R))))")
		(def F cpu_regImm ((V P R K N S K2 class) (dummy g b o x set)) wff
			#"E. g E. b E. o E. x ((a64_at V P u1 cpu_x81 /\ cpu_two V P u2 cpu_xC0 g b) /\ ((((g = mz /\ o = cpu_x03 \/ (g = u1 /\ o = cpu_x0B \/ g = u4 /\ o = cpu_x23)) \/ (g = Tb1 u2 /\ o = cpu_x2B \/ g = Tb1 (Tb1 u1) /\ o = cpu_x3B)) /\ cpu_imm V P (Tb1 u1) u4 x) /\ (cpu_quadOp R S o b x /\ (N = pAdd P (Tb1 (Tb1 u1)) /\ K2 = K))))")
		(def F cpu_baseAt ((V P I J B class)) wff
			#"cpu_two V P I u40 J B /\ (a64_at V P (ms I) mz /\ ~ (B = cpu_rsp \/ B = cpu_r12))")
		(def F cpu_regAt ((V P R K N S K2 class) (dummy j b x set)) wff
			#"E. j E. b ((cpu_baseAt V P u2 j b /\ ~ (a64_at V P mz x_rexW /\ a64_at V P u2 cpu_x43)) /\ (N = pAdd P u4 /\ (a64_at V P u1 cpu_x8B /\ (E. x (mem_raw_loadRel K (x_reg R b) u8 x /\ x_movEffect R S j x) /\ K2 = K) \/ a64_at V P u1 cpu_x89 /\ (mem_raw_storeRel K (x_reg R b) u8 (x_reg R j) K2 /\ S = R))))")
		(def F cpu_regOctet ((V P R K N S K2 class) (dummy j b x set)) wff
			#"E. j E. b E. x ((a64_at V P u1 x_escape /\ a64_at V P u2 cpu_xB6) /\ ((x_movEffect R S j x /\ K2 = K) /\ (cpu_baseAt V P (Tb1 u1) j b /\ (N = pAdd P (Tb1 u2) /\ mem_raw_loadRel K (x_reg R b) u1 x) \/ cpu_two V P (Tb1 u1) cpu_xC0 j b /\ (N = pAdd P u4 /\ paRem (x_reg R b) word_mod8 x))) \/ (a64_at V P u1 cpu_x88 /\ cpu_baseAt V P u2 j b) /\ ((N = pAdd P u4 /\ S = R) /\ (paRem (x_reg R j) word_mod8 x /\ mem_raw_storeRel K (x_reg R b) u1 x K2)))")
		(def F cpu_regShift ((V P R K N S K2 class) (dummy g b c q t set)) wff
			#"E. g E. b E. c (((a64_at V P u1 cpu_xC1 /\ cpu_two V P u2 cpu_xC0 g b) /\ (~ (a64_at V P mz x_rexW /\ (a64_at V P u2 cpu_xE0 \/ a64_at V P u2 cpu_xE8)) /\ (a64_at V P (Tb1 u1) c /\ paLT c u40))) /\ ((N = pAdd P u4 /\ K2 = K) /\ (g = u4 /\ a64_arith R S b (a64_wrap (pMul (x_reg R b) (a64_pow2 c))) \/ g = Tb1 u2 /\ E. q E. t ((pNat q /\ (pNat t /\ paLT t (a64_pow2 c))) /\ (x_reg R b = pAdd (pMul q (a64_pow2 c)) t /\ a64_arith R S b q)))))")
		(def F cpu_regLow ((V P R K N S K2 class) (dummy l i j set)) wff
			#"E. l E. i E. j ((a64_low l /\ ((a64_at V P mz (pAdd x_movRax l) /\ (i = u1 /\ j = l)) /\ ~ (l = Tb1 u1 \/ l = u4) \/ (a64_at V P mz cpu_x41 /\ a64_at V P u1 (pAdd x_movRax l)) /\ ((i = u2 /\ j = pAdd u8 l) /\ ~ l = u2))) /\ ((cpu_four V P i /\ x_movEffect R S j (cpu_d4 V P i)) /\ (N = pAdd (pAdd P i) u4 /\ K2 = K)))")
		(def F cpu_regWord ((V P R K N S K2 class)) wff
			#"(a64_movI V P R N S /\ K2 = K) /\ ~ (a64_at V P mz x_rexW /\ a64_at V P u1 x_movRax)")
		(def F cpu_jmp ((V P R K N S K2 class) (dummy d set)) wff
			#"(S = R /\ K2 = K) /\ (a64_at V P mz cpu_xE9 /\ E. d (cpu_imm V P u1 u4 d /\ N = a64_wrap (pAdd (pAdd P (Tb1 u2)) d)) \/ (a64_at V P mz cpu_xFF /\ a64_at V P u1 cpu_xE1) /\ N = x_reg R x_rcx)")
		(def F cpu_regMul ((V P R K N S K2 class) (dummy j b set)) wff
			#"E. j E. b (((a64_at V P u1 x_escape /\ a64_at V P u2 cpu_xAF) /\ cpu_two V P (Tb1 u1) cpu_xC0 j b) /\ (a64_arith R S j (a64_wrap (pMul (x_reg R j) (x_reg R b))) /\ (N = pAdd P u4 /\ K2 = K)))")
		(def F cpu_regWide ((V P R K N S K2 class) (dummy g b h l t set)) wff
			#"E. g E. b E. h E. l (((a64_at V P u1 cpu_xF7 /\ cpu_two V P u2 cpu_xC0 g b) /\ (N = pAdd P (Tb1 u1) /\ K2 = K)) /\ (((x_word h /\ x_word l) /\ E. t (a64_arith R t x_rax l /\ x_movEffect t S x_rdx h)) /\ (g = u4 /\ pMul (x_reg R x_rax) (x_reg R b) = pAdd (pMul h word_mod64) l \/ g = Tb0 (Tb1 u1) /\ (paLT h (x_reg R b) /\ pAdd (pMul (x_reg R x_rdx) word_mod64) (x_reg R x_rax) = pAdd (pMul l (x_reg R b)) h))))")
		(def F cpu_signed ((V P R K N S K2 class) (dummy b d set)) wff
			#"E. b (((a64_at V P mz x_escape /\ cpu_less (x_reg R x_flags) b) /\ K2 = K) /\ ((a64_at V P u1 cpu_x9C /\ a64_at V P u2 cpu_xC0) /\ (N = pAdd P (Tb1 u1) /\ cpu_low8 R S x_rax b) \/ (a64_at V P u1 cpu_x8D /\ S = R) /\ E. d (cpu_imm V P u2 u4 d /\ (b = mz /\ N = a64_wrap (pAdd (pAdd P (Tb0 (Tb1 u1))) d) \/ b = u1 /\ N = pAdd P (Tb0 (Tb1 u1))))))")
		(def F cpu_bitXor ((X Y Z class) (dummy k a b c set)) wff
			#"x_word Z /\ A. k (pNat k -> paLT k u40 -> E. a E. b E. c (((a64_bit a /\ a64_bit b) /\ pAdd c (pMul u2 (pMul a b)) = pAdd a b) /\ ((cpu_bit X (a64_pow2 k) a /\ cpu_bit Y (a64_pow2 k) b) /\ cpu_bit Z (a64_pow2 k) c)))")
		(def F cpu_neg ((X class)) wff #"~ paLT X u8000000000000000")
		(def F cpu_sar ((X C Y class) (dummy t u v set)) wff
			#"E. t E. u E. v (((pNat v /\ (pNat t /\ paLT t (a64_pow2 C))) /\ u = pAdd (pMul v (a64_pow2 C)) t) /\ (~ cpu_neg X /\ (X = u /\ Y = v) \/ cpu_neg X /\ (ms (pAdd X u) = word_mod64 /\ ms (pAdd Y v) = word_mod64)))")
		(def F cpu_abs ((X H C class)) wff #"paLT X H /\ C = X \/ ~ paLT X H /\ (pNat C /\ pAdd X C = pAdd H H)")
		(def F cpu_fits ((P wff) (V Z class)) wff
			#"~ P /\ (paLT V u8000000000000000 /\ Z = V) \/ P /\ (~ paLT u8000000000000000 V /\ (x_word Z /\ a64_wrap (pAdd V Z) = mz))")
		(def F cpu_regXor ((V P R K N S K2 class) (dummy j b y set)) wff
			#"E. j E. b E. y ((a64_at V P u1 cpu_x33 /\ cpu_two V P u2 cpu_xC0 j b) /\ ((cpu_bitXor (x_reg R j) (x_reg R b) y /\ a64_arith R S j y) /\ (N = pAdd P (Tb1 u1) /\ K2 = K)))")
		(def F cpu_regSar ((V P R K N S K2 class) (dummy b c y set)) wff
			#"E. b E. c E. y (((a64_at V P u1 cpu_xC1 /\ cpu_two V P u2 cpu_xC0 (Tb1 (Tb1 u1)) b) /\ (a64_at V P (Tb1 u1) c /\ paLT c u40)) /\ ((cpu_sar (x_reg R b) c y /\ a64_arith R S b y) /\ (N = pAdd P u4 /\ K2 = K)))")
		(def F cpu_regShiftCl ((V P R K N S K2 class) (dummy g b c y t set)) wff
			#"E. g E. b E. c E. y (((a64_at V P u1 cpu_xD3 /\ cpu_two V P u2 cpu_xC0 g b) /\ (pNat c /\ paRem (x_reg R x_rcx) u40 c)) /\ (((N = pAdd P (Tb1 u1) /\ K2 = K) /\ (c = mz /\ S = R \/ ~ c = mz /\ a64_arith R S b y)) /\ (g = u4 /\ y = a64_wrap (pMul (x_reg R b) (a64_pow2 c)) \/ g = Tb1 u2 /\ E. t ((pNat y /\ (pNat t /\ paLT t (a64_pow2 c))) /\ x_reg R b = pAdd (pMul y (a64_pow2 c)) t) \/ g = Tb1 (Tb1 u1) /\ cpu_sar (x_reg R b) c y)))")
		(def F cpu_regSx ((V P R K N S K2 class) (dummy j b t x set)) wff
			#"E. j E. b E. t E. x ((a64_at V P u1 cpu_x63 /\ cpu_two V P u2 cpu_xC0 j b) /\ (((pNat t /\ paRem (x_reg R b) u100000000 t) /\ (cpu_sx t u80000000 x /\ x_movEffect R S j x)) /\ (N = pAdd P (Tb1 u1) /\ K2 = K)))")
		(def F cpu_cqo ((V P R K N S K2 class) (dummy y set)) wff
			#"E. y ((a64_at V P mz x_rexW /\ a64_at V P u1 cpu_x99) /\ (((~ cpu_neg (x_reg R x_rax) /\ y = mz \/ cpu_neg (x_reg R x_rax) /\ ms y = word_mod64) /\ x_movEffect R S x_rdx y) /\ (N = pAdd P u2 /\ K2 = K)))")
		(def F cpu_regIdiv ((V P R K N S K2 class) (dummy b m d q r h l t set)) wff
			#"E. b E. m E. d E. q E. r E. h E. l (((a64_at V P u1 cpu_xF7 /\ cpu_two V P u2 cpu_xC0 (Tb1 (Tb1 u1)) b) /\ (N = pAdd P (Tb1 u1) /\ K2 = K)) /\ (((cpu_abs (pAdd (pMul (x_reg R x_rdx) word_mod64) (x_reg R x_rax)) (pMul u8000000000000000 word_mod64) m /\ cpu_abs (x_reg R b) u8000000000000000 d) /\ ((pNat q /\ (pNat r /\ paLT r d)) /\ m = pAdd (pMul q d) r)) /\ ((cpu_fits (~ (cpu_neg (x_reg R x_rdx) <-> cpu_neg (x_reg R b))) q l /\ cpu_fits (cpu_neg (x_reg R x_rdx)) r h) /\ E. t (a64_arith R t x_rax l /\ x_movEffect t S x_rdx h))))")
		(def F cpu_regMore ((V P R K N S K2 class)) wff
			#"(cpu_regXor V P R K N S K2 \/ (cpu_regSar V P R K N S K2 \/ cpu_regShiftCl V P R K N S K2)) \/ (cpu_regSx V P R K N S K2 \/ (cpu_cqo V P R K N S K2 \/ cpu_regIdiv V P R K N S K2))")
		(def F cpu_reg ((V P R K N S K2 class)) wff
			#"(((cpu_regReg V P R K N S K2 \/ cpu_regCell V P R K N S K2) \/ (cpu_regImm V P R K N S K2 \/ cpu_regAt V P R K N S K2)) \/ ((cpu_regOctet V P R K N S K2 \/ cpu_regShift V P R K N S K2) \/ ((cpu_regLow V P R K N S K2 \/ cpu_regWord V P R K N S K2) \/ cpu_jmp V P R K N S K2))) \/ ((cpu_regMul V P R K N S K2 \/ cpu_regWide V P R K N S K2) \/ cpu_signed V P R K N S K2) \/ cpu_regMore V P R K N S K2")))
