# The top of the proof of the backend: the code map that the relation of the simulation takes, the obligations that the
# code and the selection meet, and `yb_elfBackend` from them
(define-library (backend amd64-bootstrap proof top)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64-bootstrap proof code) F) backend/amd64-bootstrap/proof/code:)
		(prefix (only (backend amd64-bootstrap proof sim env) F) backend/amd64-bootstrap/proof/sim/env:)
		(prefix (only (model yair bottom elf) F) model/yair/bottom/elf:)
		(prefix (only (backend amd64-bootstrap proof start) F) backend/amd64-bootstrap/proof/start:)
		(prefix (only (backend amd64-bootstrap proof rcx) F) backend/amd64-bootstrap/proof/rcx:)
		(only (model amd64 mem sem) bkM-nat bkM-lt))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/top"))
		(import-unit F backend/amd64-bootstrap/proof/code:F)
		(import-unit F backend/amd64-bootstrap/proof/sim/env:F)
		(import-unit F model/yair/bottom/elf:F)
		(import-unit F backend/amd64-bootstrap/proof/start:F)
		(import-unit F backend/amd64-bootstrap/proof/rcx:F)

		(def F abp_kDisp ((W P I X class)) wff #"cpu_four W P I /\ cpu_d4 W P I = pMul u8 X")
		(def F abp_kImm32 ((W P B class)) wff #"cpu_four W P u1 /\ cpu_d4 W P u1 = B")
		(def F abp_kGet ((W P Y class)) wff #"abp_cGet W P /\ abp_kDisp W P (Tb1 u1) Y")
		(def F abp_kAdd ((W P Z class)) wff #"abp_cAdd W P /\ abp_kDisp W P (Tb1 u1) Z")
		(def F abp_kSub ((W P Z class)) wff #"abp_cSub W P /\ abp_kDisp W P (Tb1 u1) Z")
		(def F abp_kCmp ((W P Z class)) wff #"abp_cCmp W P /\ abp_kDisp W P (Tb1 u1) Z")
		(def F abp_kPut ((W P X class)) wff #"abp_cPut W P /\ abp_kDisp W P (Tb1 u1) X")
		(def F abp_kPush ((W P Y class)) wff #"abp_cPush W P /\ abp_kDisp W P u2 Y")
		(def F abp_kPop ((W P X class)) wff #"abp_cPop W P /\ abp_kDisp W P u2 X")
		(def F abp_kShl ((W P K class)) wff #"abp_cShl W P /\ a64_at W P (Tb1 u1) K")
		(def F abp_kShr ((W P K class)) wff #"abp_cShr W P /\ a64_at W P (Tb1 u1) K")
		(def F abp_kPush8 ((W P B class)) wff #"abp_cPush8 W P /\ a64_at W P u1 B")
		(def F abp_kPush32 ((W P B class)) wff #"abp_cPush32 W P /\ abp_kImm32 W P B")
		(def F abp_kMovI ((W P C class)) wff #"abp_cMovI W P /\ (x_fetchImm W P /\ x_imm W P = C)")
		(def F abp_kSete ((W P class)) wff #"abp_cSete W P /\ a64_at W P u2 cpu_xC0")
		(def F abp_kSetb ((W P class)) wff #"abp_cSetb W P /\ a64_at W P u2 cpu_xC0")
		(def F abp_kPushInd ((W P class)) wff #"abp_cPushInd W P /\ a64_at W P u2 mz")
		(def F abp_kPopInd ((W P class)) wff #"abp_cPopInd W P /\ a64_at W P u2 mz")
		(def F abp_kMovCl ((W P V class)) wff #"abp_cMovCl W P /\ abp_kDisp W P u2 V")
		(def F abp_kXorEdi ((W P class)) wff #"abp_cXorEdi W P /\ a64_at W P u1 cpu_xFF")
		(def F abp_kXorR9d ((W P class)) wff #"abp_cXorR9d W P /\ (a64_at W P u1 cpu_x31 /\ a64_at W P u2 cpu_xC9)")
		(def F abp_kMovR10 ((W P B class)) wff #"abp_cMovR10 W P /\ (cpu_four W P u2 /\ cpu_d4 W P u2 = B)")
		(def F abp_kRet ((W P class)) wff #"a64_at W P mz cpu_xC3")
		(def F abp_kCmpZ ((W P C class)) wff #"abp_cCmpZ W P /\ (abp_kDisp W P (Tb1 u1) C /\ a64_at W P (Tb1 (Tb1 u1)) mz)")
		(def F abp_kJe ((W P D class)) wff #"abp_cJe W P /\ (cpu_four W P u2 /\ cpu_d4 W P u2 = D)")
		(def F abp_kPro ((W P class)) wff
			#"(a64_at W P mz cpu_xBB /\ abp_kImm32 W P u10000000) /\ (a64_at W (pAdd P (Tb1 u2)) mz cpu_xBC /\ abp_kImm32 W (pAdd P (Tb1 u2)) (pAdd u10000000 u10000))")
		(def F abp_kMove ((W Q X Y D class)) wff
			#"D = Tb0 (Tb0 (Tb1 u1)) /\ (abp_kPush W Q Y /\ abp_kPop W (pAdd Q (Tb0 (Tb1 u1))) X)")
		(def F abp_kZero ((W Q X D class)) wff #"D = u8 /\ (abp_kPush8 W Q mz /\ abp_kPop W (pAdd Q u2) X)")
		(def F abp_kTail ((W Q I X N D class) (dummy m set)) wff
			#"N = u40 /\ (D = pAdd I (Tb1 (Tb1 u1)) /\ abp_kPut W (pAdd Q I) X) \/ paLT N u40 /\ (D = pAdd I (Tb1 (Tb1 (Tb1 u1))) /\ E. m (pAdd m N = u40 /\ ((abp_kShl W (pAdd Q I) m /\ abp_kShr W (pAdd Q (pAdd I u4)) m) /\ abp_kPut W (pAdd Q (pAdd I u8)) X)))")
		(def F abp_kCall ((W Q X F A N C class)) wff
			#"((abp_kPush W Q F /\ abp_cPopRdi W (pAdd Q (Tb0 (Tb1 u1)))) /\ (abp_kPush W (pAdd Q (Tb1 (Tb1 u1))) A /\ abp_cPopRsi W (pAdd Q (Tb1 (Tb0 (Tb1 u1)))))) /\ ((abp_kPush W (pAdd Q (Tb0 (Tb1 (Tb1 u1)))) N /\ abp_cPopRdx W (pAdd Q (Tb0 (Tb0 (Tb1 u2))))) /\ ((abp_kPush8 W (pAdd Q (Tb1 (Tb0 (Tb1 u2)))) C /\ abp_cPopRax W (pAdd Q (Tb1 (Tb1 (Tb1 u2))))) /\ (abp_cSys W (pAdd Q (Tb0 (Tb0 (Tb0 (Tb1 u1))))) /\ abp_kPut W (pAdd Q (Tb0 (Tb1 (Tb0 (Tb1 u1))))) X)))")
		(def F abp_kMmap ((W Q X N class)) wff
			#"((abp_kPush W Q N /\ abp_cPopRsi W (pAdd Q (Tb0 (Tb1 u1)))) /\ (abp_kXorEdi W (pAdd Q (Tb1 (Tb1 u1))) /\ (abp_kPush8 W (pAdd Q (Tb1 u4)) (Tb1 u1) /\ abp_cPopRdx W (pAdd Q (Tb1 (Tb1 u2)))))) /\ ((abp_kMovR10 W (pAdd Q (Tb0 (Tb0 (Tb1 u1)))) (pAdd u4000 (pAdd u20 u2)) /\ (abp_kPush8 W (pAdd Q (Tb0 (Tb1 u4))) cpu_xFF /\ abp_cPopR8 W (pAdd Q (Tb0 (Tb0 (Tb1 u2)))))) /\ ((abp_kXorR9d W (pAdd Q (Tb0 (Tb1 (Tb1 u2)))) /\ (abp_kPush8 W (pAdd Q (Tb1 (Tb0 (Tb0 (Tb1 u1))))) (Tb1 u4) /\ abp_cPopRax W (pAdd Q (Tb1 (Tb1 (Tb0 (Tb1 u1))))))) /\ (abp_cSys W (pAdd Q (Tb0 (Tb0 (Tb1 (Tb1 u1))))) /\ abp_kPut W (pAdd Q (Tb0 (Tb1 (Tb1 (Tb1 u1))))) X)))")
		(def F abp_kExit ((W Q Y class)) wff
			#"(abp_kPush W Q Y /\ abp_cPopRdi W (pAdd Q (Tb0 (Tb1 u1)))) /\ (abp_kPush8 W (pAdd Q (Tb1 (Tb1 u1))) x_exitNr /\ (abp_cPopRax W (pAdd Q (Tb1 u4)) /\ abp_cSys W (pAdd Q (Tb0 (Tb1 u2)))))")
		(def F abp_kOp2 ((P L W Q X F T D V class) (dummy n c b w s k y z set)) wff
			#"(E. n E. c (F = yb_const n c /\ ((D = Tb1 u8 /\ V = yb_bv n) /\ (abp_kMovI W Q c /\ abp_kPut W (pAdd Q (Tb0 (Tb1 u2))) X))) \/ E. b E. w E. s E. k (F = yb_addr b /\ (((pr b w e. L /\ pr b (pr s k) e. P) /\ (D = Tb1 (Tb1 u2) /\ V = yb_code s)) /\ (abp_kPush32 W Q w /\ abp_kPop W (pAdd Q (Tb1 u2)) X)))) \/ (E. y E. z E. n (F = yb_add y z /\ (((pr y (yb_bv n) e. T /\ V = yb_bv n) /\ (paLT mz n /\ ~ paLT u40 n)) /\ ((abp_kGet W Q y /\ abp_kAdd W (pAdd Q (Tb1 (Tb1 u1))) z) /\ abp_kTail W Q (Tb0 (Tb1 (Tb1 u1))) X n D))) \/ E. y E. z E. n (F = yb_sub y z /\ (((pr y (yb_bv n) e. T /\ V = yb_bv n) /\ (paLT mz n /\ ~ paLT u40 n)) /\ ((abp_kGet W Q y /\ abp_kSub W (pAdd Q (Tb1 (Tb1 u1))) z) /\ abp_kTail W Q (Tb0 (Tb1 (Tb1 u1))) X n D)))) \/ (E. y E. z (F = yb_eq y z /\ ((D = Tb1 (Tb1 (Tb0 (Tb1 u1))) /\ V = yb_bv u1) /\ ((abp_kGet W Q y /\ abp_kCmp W (pAdd Q (Tb1 (Tb1 u1))) z) /\ ((abp_kSete W (pAdd Q (Tb0 (Tb1 (Tb1 u1)))) /\ abp_cMovzx W (pAdd Q (Tb1 u8))) /\ abp_kPut W (pAdd Q (Tb0 (Tb0 (Tb1 u2)))) X)))) \/ E. y E. z (F = yb_ltu y z /\ ((D = Tb1 (Tb1 (Tb0 (Tb1 u1))) /\ V = yb_bv u1) /\ ((abp_kGet W Q y /\ abp_kCmp W (pAdd Q (Tb1 (Tb1 u1))) z) /\ ((abp_kSetb W (pAdd Q (Tb0 (Tb1 (Tb1 u1)))) /\ abp_cMovzx W (pAdd Q (Tb1 u8))) /\ abp_kPut W (pAdd Q (Tb0 (Tb0 (Tb1 u2)))) X)))))")
		(def F abp_kOp1 ((W Q X F T D V class) (dummy n k s y set)) wff
			#"((E. n E. y (F = yb_zext n y /\ (V = yb_bv n /\ abp_kMove W Q X y D)) \/ E. y (F = code_ptr_word y /\ (V = yb_bv u40 /\ abp_kMove W Q X y D))) \/ (E. s E. y (F = code_ptr_code s y /\ (V = yb_code s /\ abp_kMove W Q X y D)) \/ E. n E. y (F = yb_trunc n y /\ ((V = yb_bv n /\ (paLT mz n /\ ~ paLT u40 n)) /\ (abp_kGet W Q y /\ abp_kTail W Q (Tb1 (Tb1 u1)) X n D))))) \/ (E. k E. y E. n (F = yb_shl k y /\ (((pr y (yb_bv n) e. T /\ V = yb_bv n) /\ (paLT mz n /\ ~ paLT u40 n)) /\ (paLT k u40 /\ ((abp_kGet W Q y /\ abp_kShl W (pAdd Q (Tb1 (Tb1 u1))) k) /\ abp_kTail W Q (Tb1 (Tb1 u2)) X n D) \/ (pNat k /\ ~ paLT k u40) /\ abp_kZero W Q X D))) \/ E. k E. y (F = yb_lshr k y /\ (A. n (pr y (yb_bv n) e. T -> V = yb_bv n) /\ (paLT k u40 /\ ((abp_kGet W Q y /\ abp_kShr W (pAdd Q (Tb1 (Tb1 u1))) k) /\ abp_kTail W Q (Tb1 (Tb1 u2)) X u40 D) \/ (pNat k /\ ~ paLT k u40) /\ abp_kZero W Q X D))))")
		(def F abp_kOpM ((W Q X F D V class) (dummy a n y v f set)) wff
			#"((E. y (F = mem_raw_load y u1 /\ ((D = Tb1 u8 /\ V = yb_bv u8) /\ ((abp_kGet W Q y /\ abp_cMovzxInd W (pAdd Q (Tb1 (Tb1 u1)))) /\ abp_kPut W (pAdd Q (Tb0 (Tb1 u2))) X))) \/ E. y (F = mem_raw_load y u8 /\ ((D = u10 /\ V = yb_bv u40) /\ ((abp_kGet W Q y /\ abp_kPushInd W (pAdd Q (Tb1 (Tb1 u1)))) /\ abp_kPop W (pAdd Q (Tb0 (Tb1 u2))) X)))) \/ (E. y E. v (F = mem_raw_store y u1 v /\ (D = Tb1 (Tb1 (Tb1 u1)) /\ ((abp_kGet W Q y /\ abp_kMovCl W (pAdd Q (Tb1 (Tb1 u1))) v) /\ abp_cStoreCl W (pAdd Q (Tb1 (Tb0 (Tb1 u1))))))) \/ E. y E. v (F = mem_raw_store y u8 v /\ (D = u10 /\ ((abp_kGet W Q y /\ abp_kPush W (pAdd Q (Tb1 (Tb1 u1))) v) /\ abp_kPopInd W (pAdd Q (Tb1 (Tb0 (Tb1 u1))))))))) \/ ((E. a E. n (F = mem_raw_forget a n /\ (D = Tb1 u1 /\ (abp_kPush8 W Q mz /\ abp_cPopRax W (pAdd Q u2)))) \/ E. f E. a E. n (F = linux_amd64_read f a n /\ ((D = Tb1 u10 /\ V = yb_bv u40) /\ abp_kCall W Q X f a n mz))) \/ (E. f E. a E. n (F = linux_amd64_write f a n /\ ((D = Tb1 u10 /\ V = yb_bv u40) /\ abp_kCall W Q X f a n u1)) \/ E. n (F = linux_amd64_mmap n /\ ((D = Tb1 (Tb0 (Tb1 u4)) /\ V = yb_bv u40) /\ abp_kMmap W Q X n))))")
		(def F abp_kOp ((P L W Q X F T D V class)) wff
			#"(abp_kOp2 P L W Q X F T D V \/ abp_kOp1 W Q X F T D V) \/ abp_kOpM W Q X F D V")
		(def F abp_kArgs ((W R A N class) (dummy i y k m set)) wff
			#"(pNat N /\ paLT N u1000) /\ (A. i A. y (pr i y e. A -> E. k (i = ms k /\ paLT k N)) /\ (A. k (paLT k N -> E. y (pr (ms k) y e. A /\ abp_kPush W (pAdd R (pMul (Tb0 (Tb1 u1)) k)) y)) /\ A. k A. m (paLT k N -> pAdd (ms m) k = N -> abp_kPop W (pAdd R (pMul (Tb0 (Tb1 u1)) (pAdd N k))) (ms m))))")
		(def F abp_kBody ((P L W C J T Q D class) (dummy x f j v d c i n b a w set)) wff
			#"((E. x E. f E. j E. v (J = yb_let x f j /\ (((pNat x /\ paLT x u1000) /\ abp_kOp P L W Q x f T D v) /\ E. d pr j (pr (yb_set T x v) (pr (pAdd Q D) d)) e. C)) \/ E. f E. j E. v (J = yb_do f j /\ (abp_kOp P L W Q mz f T D v /\ E. d pr j (pr T (pr (pAdd Q D) d)) e. C))) \/ E. c E. i E. j E. n (J = yb_branch c i j /\ ((D = Tb0 (Tb1 (Tb1 u1)) /\ (abp_kCmpZ W Q c /\ abp_kJe W (pAdd Q u8) n)) /\ (paLT n u80000000 /\ (E. d pr i (pr T (pr (pAdd Q D) d)) e. C /\ E. d pr j (pr T (pr (pAdd (pAdd Q D) n) d)) e. C))))) \/ ((E. b E. a E. n E. w (J = yb_jump b a /\ ((pr b w e. L /\ D = pAdd (pMul (Tb0 (Tb0 (Tb1 u1))) n) (Tb0 (Tb1 u1))) /\ (abp_kArgs W Q a n /\ (abp_kPush32 W (pAdd Q (pMul (Tb0 (Tb0 (Tb1 u1))) n)) w /\ abp_kRet W (pAdd (pAdd Q (pMul (Tb0 (Tb0 (Tb1 u1))) n)) (Tb1 u2)))))) \/ E. c E. a E. n (J = yb_jumpInd c a /\ (D = pAdd (pMul (Tb0 (Tb0 (Tb1 u1))) n) (Tb1 (Tb1 u1)) /\ (abp_kPush W Q c /\ (abp_kArgs W (pAdd Q (Tb0 (Tb1 u1))) a n /\ abp_kRet W (pAdd (pAdd Q (Tb0 (Tb1 u1))) (pMul (Tb0 (Tb0 (Tb1 u1))) n))))))) \/ E. c (J = linux_amd64_exit c /\ (D = Tb0 (Tb0 (Tb1 u1)) /\ abp_kExit W Q c)))")
		(def F abp_codeOk ((P L X C class) (dummy b s k w d j t q y u v set)) wff
			#"((elf_file X /\ abp_kPro X elf_entry) /\ (E. k pr mz (pr mz k) e. P /\ A. k (pr mz (pr mz k) e. P -> E. d pr k (pr mz (pr (pAdd elf_entry (Tb0 (Tb1 u2))) d)) e. C))) /\ (A. b A. s A. k (pr b (pr s k) e. P -> E. w (pr b w e. L /\ E. d pr k (pr s (pr w d)) e. C)) /\ A. j A. t A. q A. d (pr j (pr t (pr q d)) e. C -> ((A. y A. u A. v (pr y u e. t -> pr y v e. t -> u = v) /\ ((pNat q /\ paLT mz d) /\ ((~ paLT q u400000 /\ ~ paLT (x_addr (x_len X)) (pAdd q d)) /\ A. b A. w (pr b w e. L -> ~ (paLT q w /\ paLT w (pAdd q d)))))) /\ abp_kBody P L X C j t q d)))")
		(def F abp_simAt ((P L N R class) (a b set) (dummy e c u p q set)) wff
			#"(run_ub (elf_step N) a -> E. u (abp_simSilentRun (yb_step P L) b u /\ run_ub (yb_step P L) u)) /\ A. e A. c (pr a (pr e c) e. elf_step N -> E. u (abp_simSilentRun (yb_step P L) b u /\ (e = mz /\ pr c u e. R \/ run_ub (yb_step P L) u)) \/ E. u E. p E. q (((abp_simSilentRun (yb_step P L) b u /\ pr u (pr e p) e. yb_step P L) /\ abp_simSilentRun (yb_step P L) p q) /\ (pr c q e. R \/ run_ub (yb_step P L) q)))")
		(def F abp_opOk ((P L N W C class) (dummy a b set)) wff
			#"A. a A. b (((abp_ybStateEnv b /\ pr a b e. abp_rel P L N W C) /\ ~ a = mz) -> abp_simAt P L N (abp_rel P L N W C) a b)")

		# A context is G /\ P1 /\ ... /\ Pd; `(at d i)` proves Pi in it, `(up k)` drops the last k
		(define (up k) (if (= k 1) 'anl (list 'Lsyl (up (- k 1)) 'anl)))
		(define (at d i) (if (= d i) 'anr (list 'Lsyl 'anr (up (- d i)))))
		(define (fst p) (list 'Lsyl 'anl p))
		(define (snd p) (list 'Lsyl 'anr p))
		(define (note p body) (list 'Lmpd p (list 'exp body)))
		(define (el-ex names k) (foldr (λ (x k) (list '!! 'eex x k)) k names))
		(define (uses names p body) (list 'Lmpd p (list 'Lcom12 (el-ex names (list 'Lcom12 (list 'exp body))))))
		(define (ex names p) (foldr (λ (x p) (list 'Lsyl (list '!! 'iex x) p)) p names))
		(define (wits xs body)
			(foldr (λ (x body) (list '!! 'opsUse (car x) (list 'La1i (cadr x)) body)) body xs))
		(define (cong2 a b) (list 'sylc 'xPairEq a b))
		(define Z '(xSetN pZeroNat))
		(define entry
			`(xSetN (pAddNat ,(bkM-nat 4194304) (pAddNat ,(bkM-nat 128) (pAddNat ,(bkM-nat 32) ,(bkM-nat 16))))))

		(theorem F abp_topStC ((P R K K2 class)) #"K = K2 -> elf_state P R K = elf_state P R K2" (proof (by congr)))
		(theorem F abp_topImgC ((K K2 N class)) #"K = K2 -> elf_image K N = elf_image K2 N" (proof (by congr)))
		(theorem F abp_topMemC ((N K M M2 class)) #"M = M2 -> (abp_mem N K M <-> abp_mem N K M2)" (proof (by congr)))
		(theorem F abp_topMemKC ((N K K2 M class)) #"K = K2 -> (abp_mem N K M <-> abp_mem N K2 M)" (proof (by congr)))
		(theorem F abp_topXsC ((X P R R2 class)) #"R = R2 -> (x_state X P R <-> x_state X P R2)" (proof (by congr)))
		(theorem F abp_topCodeC ((C J E A B A2 B2 class))
			#"A = A2 /\ B = B2 -> (pr J (pr mz (pr (pAdd A B) E)) e. C <-> pr J (pr mz (pr (pAdd A2 B2) E)) e. C)"
			(proof (by congr)))
		(theorem F abp_topBodyC ((P L N W C A B A2 B2 class) (bound x y q d h z i w e set))
			#"A = A2 /\ B = B2 -> (A = mz /\ B = mz \/ E. x E. y E. q E. d (((abp_at N W C x y q d \/ abp_pre N W C x y q d) /\ abp_rcx x) /\ E. h E. z E. i E. w ((z = pr x mz /\ w = pr A h) /\ (foldVal z (abp_go N q d) i w /\ ((h = mz /\ B = y \/ E. e (h = pr e mz /\ pr y (pr e B) e. yb_step P L)) /\ abp_agree N A B)))) <-> A2 = mz /\ B2 = mz \/ E. x E. y E. q E. d (((abp_at N W C x y q d \/ abp_pre N W C x y q d) /\ abp_rcx x) /\ E. h E. z E. i E. w ((z = pr x mz /\ w = pr A2 h) /\ (foldVal z (abp_go N q d) i w /\ ((h = mz /\ B2 = y \/ E. e (h = pr e mz /\ pr y (pr e B2) e. yb_step P L)) /\ abp_agree N A2 B2)))))"
			(proof (by congr)))
		(theorem F abp_topRelI ((P L N W C class) (s t set) (bound x y q d h z i w e a b set))
			#"s = mz /\ t = mz \/ E. x E. y E. q E. d (((abp_at N W C x y q d \/ abp_pre N W C x y q d) /\ abp_rcx x) /\ E. h E. z E. i E. w ((z = pr x mz /\ w = pr s h) /\ (foldVal z (abp_go N q d) i w /\ ((h = mz /\ t = y \/ E. e (h = pr e mz /\ pr y (pr e t) e. yb_step P L)) /\ abp_agree N s t)))) -> pr s t e. abp_rel P L N W C"
			(wits '((a xSetS) (b xSetS))
				`(Lsyl (!! xRelI a b xSetS xSetS)
					,(ex '(a b) '(iand (iand anlr anr) (mpbird (Lsyl abp_topBodyC (iand anlr anr)) anll))))))
		(theorem F abp_topRcx ((C Q class) (s m set) (bound p r k set) (hq #"xSet Q"))
			#"C = elf_state Q s m -> pNat (x_reg s x_rcx) -> abp_rcx C"
			(let* ((h1 (fst 'anl)) (h2 (snd 'anl))
					(i1 `(xInjD hq (xSetP xSetS xSetS) xSetS (xSetP xSetS xSetS) (mEqTrd (opsSym ,h1) anr)))
					(i2 `(xInjD xSetS xSetS xSetS xSetS ,(snd i1)))
					(eq `(Lsyl congr_x_reg (iand ,(fst i2) (La1i (! mEqId x_rcx))))))
				`(exp (!! iald p (!! iald r (!! iald k (exp (mpbid (Lsyl bNatCong ,eq) ,h2))))))))
		(theorem F abp_topXsRcx ((X P R class) (bound j set)) #"x_state X P R -> pNat (x_reg R x_rcx)"
			(let* ((lt `(ax_mp (ax_mp ,(bkM-nat 16) ordLtSuccSelf) (ax_mp ,(bkM-lt 1 16) (ax_mp ,(bkM-nat 1) ordTrans))))
					(wb `(iand anrl (mpbird (Lsyl word_ltCongL anrr) (La1i ,lt))))
					(xw `(Lmpd ,wb (Lsyl (!! eal j) (Lsyl anr anl)))))
				`(!! opsUseNat j (La1i ,(bkM-nat 1))
					(mpbid (Lsyl bNatCong (Lsyl congr_x_reg (iand (La1i mEqId) anrr))) (Lsyl anl ,xw)))))
		# The ELF at its entry and the bottom at block 0, related through `abp_pre` with no step taken yet
		(theorem F abp_topRel ((P L N W C class) (s t set) (bound r k j e1 set))
			#"(s = elf_state elf_entry r k /\ t = yb_state mz mz j) /\ (elf_image k N = W /\ (pr j (pr mz (pr (pAdd elf_entry (Tb0 (Tb1 u2))) e1)) e. C /\ (abp_mem N k mz /\ pNat (x_reg r x_rcx)))) -> pr s t e. abp_rel P L N W C"
			(let* ((A (λ (i) (at 11 i))) (H (up 11))
					(hs (fst (fst H))) (ht (snd (fst H))) (hc (fst (snd (snd H)))) (hm (fst (snd (snd (snd H)))))
					(hr (snd (snd (snd (snd H))))))
				(wits `((x xSetS) (y xSetS) (q ,entry) (d (xSetN ,(bkM-nat 10))) (h ,Z) (z (xSetP xSetS ,Z))
						(w (xSetP xSetS xSetS)) (p ,entry) (m ,Z) (g ,Z))
					`(!! opsUse i (La1i emptySet) @ Lsyl (!! abp_topRelI x y q d h z i w e a b) @ orrd
							,(ex '(x y q d)
								`(iand
									(iand (orrd
										(iand (iand ,(A 3) ,(A 4))
											,(ex '(r k j e1)
												`(iand
													(iand
														(iand (mEqTrd ,(A 1) (mEqTrd ,hs (Lsyl xEq1 (opsSym ,(A 3))))) (mEqTrd ,(A 2) ,ht))
														(iand ,(fst (snd H))
															(mpbid (Lsyl abp_topCodeC (iand (opsSym ,(A 3)) (opsSym ,(A 4)))) ,hc)))
													,hm))))
										(Lmpd ,hr (Lsyl (!! abp_topRcx p9 r9 k9 ,entry) (mEqTrd ,(A 1) ,hs))))
									,(ex '(h z i w)
										`(iand (iand ,(A 6) ,(A 7))
											(iand
												(mpbird
													(Lsyl foldR (Lsyl (bi1i mSetEq)
														(mEqTrd ,(A 7) (mEqTrd ,(cong2 `(opsSym ,(A 1)) (A 5)) (opsSym ,(A 6))))))
													(Lsyl foldZero ,(A 11)))
												(iand (orld (iand ,(A 5) (opsSym ,(A 2))))
													,(ex '(p r k m g j)
														`(iand
															(iand (mEqTrd ,hs (Lsyl xEq1 (opsSym ,(A 8))))
																(mEqTrd ,ht ,(cong2 `(opsSym ,(A 9)) `(Lsyl xEq1 (opsSym ,(A 10))))))
															(mpbid (Lsyl abp_topMemC (opsSym ,(A 9))) ,hm)))))))))))))
		(theorem F abp_topCodeF ((P L X C class)) #"abp_codeOk P L X C -> elf_file X"
			(with-dummies (b s k w d j t q y u v) '(Lsyl anl (Lsyl anl anl))))
		(theorem F abp_topCodeK ((P L X C class) (bound k set)) #"abp_codeOk P L X C -> E. k pr mz (pr mz k) e. P"
			(with-dummies (b s w d j t q y u v) '(Lsyl anl (Lsyl anr anl))))
		(theorem F abp_topCodeA ((P L X C class) (bound k d set))
			#"abp_codeOk P L X C -> A. k (pr mz (pr mz k) e. P -> E. d pr k (pr mz (pr (pAdd elf_entry (Tb0 (Tb1 u2))) d)) e. C)"
			(with-dummies (b s w j t q y u v) '(Lsyl anr (Lsyl anr anl))))
		(theorem F abp_topStartAt ((X class) (a set) (bound r set))
			#"a ec. elf_start X <-> E. r ((elf_file X /\ x_state X elf_entry r) /\ a = elf_state elf_entry r (elf_memory X))"
			'(!! mBeta s @ !! exeqd r @ aneq2d @ Lsyl Teqeq1 (bi2i mSetEq)))
		(theorem F abp_topYbStartAt ((P class) (b set) (bound k set))
			#"b ec. yb_start P <-> E. k (pr mz (pr mz k) e. P /\ b = yb_state mz mz k)"
			'(!! mBeta s @ !! exeqd k @ aneq2d @ Lsyl Teqeq1 (bi2i mSetEq)))
		(theorem F abp_topStart ((X class) (bound a set)) #"elf_file X -> E. a a ec. elf_start X"
			`(!! opsUse r (La1i ,Z) @ !! opsUse k (Lsyl abp_startSet anl) @
				!! xPut a (xSetP ,entry (xSetP xSetS xSetS)) @ Lsyl (bi2i abp_topStartAt)
				,(ex '(r)
					`(iand
						(iand ,(up 3) (mpbid (Lsyl abp_topXsC (opsSym ,(at 3 1))) (Lsyl abp_startState ,(up 3))))
						(mEqTrd ,(at 3 3) (Lsyl abp_topStC ,(at 3 2)))))))
		(theorem F abp_topInit ((P L X C class) (s1 set) (bound t1 set))
			#"abp_codeOk P L X C /\ s1 ec. elf_start X -> E. t1 (t1 ec. yb_start P /\ pr s1 t1 e. abp_rel P L (x_len X) X C)"
			(let* ((ef (fst (fst (at 5 1)))) (km (at 5 4)))
				(uses '(r) '(Lsyl (bi1i abp_topStartAt) anr)
					(uses '(n) `(Lsyl abp_topCodeK ,(fst (up 1)))
						(uses '(e1) `(Lmpd anr (Lsyl (!! eal n) (Lsyl abp_topCodeA ,(fst (up 2)))))
							`(!! opsUse k1 (Lsyl abp_startSet ,(fst (fst (at 3 1)))) @ !! xPut t1 (xSetP ,Z (xSetP ,Z xSetS)) @ iand
								(Lsyl (bi2i abp_topYbStartAt) ,(ex '(n) `(iand ,(at 5 2) ,(at 5 5))))
								(Lsyl abp_topRel
									(iand (iand (mEqTrd ,(snd (at 5 1)) (Lsyl abp_topStC (opsSym ,km))) ,(at 5 5))
										(iand (mEqTrd (Lsyl abp_topImgC ,km) (Lsyl elf_imageStart ,(fst (fst ef))))
											(iand ,(at 5 3) (iand (mpbid (Lsyl abp_topMemKC (opsSym ,km)) (Lsyl abp_startMem ,ef))
												(Lsyl (!! abp_topXsRcx j9) ,(snd (fst (at 5 1)))))))))))))))
		(theorem F abp_topStepNe ((N class) (x y z set)) #"pr x (pr y z) e. elf_step N -> ~ x = mz"
			(with-dummies (q r2 k2 d)
				(list 'Lmpd '(!! xRelE s t xSetS (xSetP xSetS xSetS))
					(list 'Lcom12 (el-ex '(s t) (list 'xAnd (el-ex '(p r k e u v) (list 'Lcom12 (list 'exp
						`(mpbird (noteqd (Lsyl Teqeq1 (mEqTrd (opsSym ,(fst (snd 'anl))) ,(fst (fst (fst 'anr))))))
							(La1i (xPairNe xSetS))))))))))))
		(theorem F abp_topAt ((P L N W C class) (bound a b set))
			#"abp_opOk P L N W C /\ ((abp_ybStateEnv b /\ pr a b e. abp_rel P L N W C) /\ ~ a = mz) -> abp_simAt P L N (abp_rel P L N W C) a b"
			'(imp @ Lsyl (!! eal b) (!! eal a)))
		(theorem F abp_topRun ((P L X C class)
				(hop #"yb_layout P L /\ abp_codeOk P L X C -> abp_opOk P L (x_len X) X C"))
			#"yb_layout P L /\ abp_codeOk P L X C -> refines (traces (elf_start X) (elf_step (x_len X))) (traces (yb_start P) (yb_step P L))"
			(let ((sim (λ (ne) `(Lsyl abp_topAt (iand (Lsyl hop ,(up 3)) (iand (iand ,(at 3 1) ,(at 3 2)) ,ne))))))
				(with-dummies (e1 c1 p1 q1 o1)
					`(!! abp_simRefinesEnv a b c e u p q anl
						(exp (Lsyl abp_topStart (Lsyl abp_topCodeF (Lsyl anr anl))))
						(exp (Lsyl abp_topInit (iand (Lsyl anr anl) anr)))
						(exp @ exp @ exp @ Lmpd anr @ Lsyl anl ,(sim '(Lsyl anl anr)))
						(exp @ exp @ exp @ Lmpd anr @ Lsyl (!! eal c) @ Lsyl (!! eal e) @ Lsyl anr ,(sim '(Lsyl abp_topStepNe anr)))))))
		# From the traces of 1 layout to those of the program
		(theorem F abp_topLift ((bound l set) (G (wff l)) (P X class)
				(hr #"G -> refines (traces (elf_start X) (elf_step (x_len X))) (traces (yb_start P) (yb_step P l))")
				(hl #"G -> yb_layout P l") (he #"G -> elf_file X"))
			#"G -> refines (elf_traces X) (yb_traces P)"
			`(iand
				(exp
					,(uses '(a) '(Lsyl abp_topStart (Lsyl he anl))
						(wits '((x (xSetN pZeroNat)))
							'(Lsyl (bi2i (!! df_clel x)) @ Lsyl (!! iex x) @ iand anr (Lsyl xTrace0 (iand (Lsyl anr anl) anr))))))
				(!! iald h0 @ exp @ Lsyl (bi2i xProgramAt) @ Lsyl (!! iex l) @
					iand (Lsyl hl anl) (Lmpd anr (Lsyl (!! eal h0) (Lsyl anr (Lsyl hr anl)))))))

		(theorem F pub abp_backend ((B class) (bound p l x c set)
				(hop #"A. p A. l A. x A. c ((yb_layout p l /\ abp_codeOk p l x c) -> abp_opOk p l (x_len x) x c)")
				(hcode #"A. p A. x (pr p x e. B -> E. l E. c (yb_layout p l /\ abp_codeOk p l x c))"))
			#"yb_elfBackend B"
			'(!! ax_gen p @ !! ax_gen x @ Lsyl
				(!! eex l @ !! eex c @ abp_topLift
					(abp_topRun (ax_mp hop (Lsyl (!! eal c) @ Lsyl (!! eal x) @ Lsyl (!! eal l) (!! eal p))))
					anl (Lsyl abp_topCodeF anr))
				(ax_mp hcode (Lsyl (!! eal x) (!! eal p)))))))
