# The steps of the forms without an operand in memory, from their octets
(define-library (backend amd64-bootstrap proof form)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-ne bkM-add bkM-nat)
		(prefix (only (logic nat peano logic cong) F) logic/nat/peano/logic/cong:)
		(only (backend amd64-bootstrap proof cpu) named-by)
		(prefix (only (backend amd64-bootstrap proof cpu) F) backend/amd64-bootstrap/proof/cpu:)
		(prefix (only (backend amd64-bootstrap proof ea) F) backend/amd64-bootstrap/proof/ea:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/form"))
		(import-unit F logic/nat/peano/logic/cong:F)
		(import-unit F backend/amd64-bootstrap/proof/cpu:F)
		(import-unit F backend/amd64-bootstrap/proof/ea:F)
		(define (p steps) (fold (λ (acc st) (list 'Lsyl st acc)) (car steps) (cdr steps)))
		# the existentials VS of a form, each `(v . kept)`, those not kept dropped
		(define (chain vs inner)
			(cond
				((null? vs) inner)
				((cdar vs) `(!! eximd ,(caar vs) ,(chain (cdr vs) inner)))
				(else `(Lcom12 (!! eex ,(caar vs) (Lcom12 ,(chain (cdr vs) inner)))))))
		# octets X and Y of the same place, of values VX and VY
		(define (clash x y vx vy) `(sylc absurd (La1i ,(bkM-ne vx vy)) (sylc Teqtr3 (Lsyl anr ,x) (Lsyl anr ,y))))
		# OF from the octets at OF-H, then BODY with the context G /\ H /\ cpu_ins /\ form, the form's existentials VS
		(define (of-form of of-h vs body) `(exp (Lmpd (sylc ,of ,of-h anr) ,(chain vs `(exp ,body)))))
		(theorem F abp_set2J ((R S J L V M W class)) #"J = L -> (cpu_set2 R S J V M W <-> cpu_set2 R S L V M W)" (proof (by congr)))
		(theorem F abp_arithJ ((R S J L V class)) #"J = L -> (a64_arith R S J V <-> a64_arith R S L V)" (proof (by congr)))
		(theorem F abp_mov32C ((V P R S J L I U N K2 K class))
			#"J = L /\ I = U -> ((cpu_four V P I /\ x_movEffect R S J (cpu_d4 V P I)) /\ (N = pAdd (pAdd P I) u4 /\ K2 = K) <-> (cpu_four V P U /\ x_movEffect R S L (cpu_d4 V P U)) /\ (N = pAdd (pAdd P U) u4 /\ K2 = K))"
			(proof (by congr)))

		# PUSH imm8 if W is 1, PUSH imm32 if 4
		(define (push-i w)
			(let* ((hit `(iand (iand (sylc ,(if (= w 1) 'abp_imm1 'abp_imm4) ,(p '(anr anl)) ,(p '(anl anr anr anl anl)))
							(mEqTrd ,(p '(anl anr anr anl anr)) (Taddeq2d ,(p '(anr anl)))))
						,(p '(anl anr anr anr))))
					(miss (λ (v) (clash (p '(anl anl anl)) (p '(anr anr)) (if (= v 106) 104 106) v)))
					(arms (if (= w 1) (list hit (miss 104)) (list (miss 106) hit))))
				(of-form (if (= w 1) 'abp_pushIOf 'abp_pushI32Of) 'anl '((we . #f) (x . #t))
					`(Lmpd ,(p '(anr anl)) (eord (exp ,(car arms)) (exp ,(cadr arms)))))))
		(theorem F pub abp_push8 ((V P R K N S K2 class) (bound x set))
			#"a64_at V P mz cpu_x6A -> cpu_ins V P R K N S K2 -> E. x (((x_fetchAt V P u1 /\ cpu_sx (x_codeAt V P u1) u80 x) /\ N = pAdd (pAdd P u1) u1) /\ cpu_push K R x K2 S)"
			(push-i 1))
		(theorem F pub abp_push32 ((V P R K N S K2 class) (bound x set))
			#"a64_at V P mz cpu_x68 -> cpu_ins V P R K N S K2 -> E. x (((cpu_four V P u1 /\ cpu_sx (cpu_d4 V P u1) u80000000 x) /\ N = pAdd (pAdd P u1) u4) /\ cpu_push K R x K2 S)"
			(push-i 4))

		# the case of the third octet V of a form after 2 known ones, the other being O, FIRST if it is the first
		(define (third v o first)
			(let* ((hit (p '(anr anr))) (miss (clash (p '(anl anl anl anr)) (p '(anr anl)) v o)) (arms (if first (list hit miss) (list miss hit))))
				`(eord (exp ,(car arms)) (exp ,(cadr arms)))))
		(define (shift v o first)
			(named-by '(6 4 2 0) (of-form'abp_shiftOf '(Lsyl anl anl) '()
				`(iand ,(p '(anr anl anr)) (iand ,(p '(anr anr anl)) (Lmpd ,(p '(anr anr anr)) ,(third v o first)))))))
		(theorem F pub abp_shl ((V P R K N S K2 class))
			#"(a64_at V P mz x_rexW /\ a64_at V P u1 cpu_xC1) /\ a64_at V P u2 cpu_xE0 -> cpu_ins V P R K N S K2 -> (x_fetchAt V P (Tb1 u1) /\ paLT (x_codeAt V P (Tb1 u1)) u40) /\ ((N = pAdd P u4 /\ K2 = K) /\ a64_arith R S x_rax (a64_wrap (pMul (x_reg R x_rax) (a64_pow2 (x_codeAt V P (Tb1 u1))))))"
			(shift 224 232 #t))
		(theorem F pub abp_shr ((V P R K N S K2 class) (bound q t set))
			#"(a64_at V P mz x_rexW /\ a64_at V P u1 cpu_xC1) /\ a64_at V P u2 cpu_xE8 -> cpu_ins V P R K N S K2 -> (x_fetchAt V P (Tb1 u1) /\ paLT (x_codeAt V P (Tb1 u1)) u40) /\ ((N = pAdd P u4 /\ K2 = K) /\ E. q E. t ((pNat q /\ (pNat t /\ paLT t (a64_pow2 (x_codeAt V P (Tb1 u1))))) /\ (x_reg R x_rax = pAdd (pMul q (a64_pow2 (x_codeAt V P (Tb1 u1)))) t /\ a64_arith R S x_rax q)))"
			(shift 232 224 #f))
		(define (setcc of v o first)
			(of-form of 'anl '((b . #t))
				`(iand (Lmpd ,(p '(anr anr anl)) ,(third v o first)) ,(p '(anr anr anr)))))
		(theorem F pub abp_sete ((V P R K N S K2 class) (bound b set))
			#"a64_at V P mz x_escape /\ a64_at V P u1 cpu_x94 -> cpu_ins V P R K N S K2 -> E. b (cpu_bit (x_reg R x_flags) u40 b /\ ((b = mz \/ b = u1) /\ ((N = pAdd P (Tb1 u1) /\ K2 = K) /\ cpu_low8 R S x_rax b)))"
			(setcc 'abp_seteOf 148 146 #t))
		(theorem F pub abp_setb ((V P R K N S K2 class) (bound b set))
			#"a64_at V P mz x_escape /\ a64_at V P u1 cpu_x92 -> cpu_ins V P R K N S K2 -> E. b (cpu_bit (x_reg R x_flags) u1 b /\ ((b = mz \/ b = u1) /\ ((N = pAdd P (Tb1 u1) /\ K2 = K) /\ cpu_low8 R S x_rax b)))"
			(setcc 'abp_setbOf 146 148 #f))
		(define (movzx v o first)
			(of-form 'abp_movzxOf '(Lsyl anl anl) '((x . #t))
				`(iand ,(p '(anr anr anl)) (iand ,(p '(anr anr anr anl)) (Lmpd ,(p '(anr anr anr anr)) ,(third v o first))))))
		(theorem F pub abp_movzxAl ((V P R K N S K2 class) (bound x set))
			#"(a64_at V P mz x_escape /\ a64_at V P u1 cpu_xB6) /\ a64_at V P u2 cpu_xC0 -> cpu_ins V P R K N S K2 -> E. x ((N = pAdd P (Tb1 u1) /\ K2 = K) /\ (x_movEffect R S x_rax x /\ paRem (x_reg R x_rax) word_mod8 x))"
			(movzx 192 0 #t))
		(theorem F pub abp_movzxInd ((V P R K N S K2 class) (bound x set))
			#"(a64_at V P mz x_escape /\ a64_at V P u1 cpu_xB6) /\ a64_at V P u2 mz -> cpu_ins V P R K N S K2 -> E. x ((N = pAdd P (Tb1 u1) /\ K2 = K) /\ (x_movEffect R S x_rax x /\ mem_raw_loadRel K (x_reg R x_rax) u1 x))"
			(movzx 0 192 #f))

		# POP of register C, 8 for r8; HV the first octet
		(define (pop-r of c)
			(let* ((r8 (= c 8))
					(hv (if r8 65 (+ 88 c)))
					(h-at0 (λ (up) (p (append up (if r8 '(anl anl anl anl) '(anl anl anl))))))
					(arm1-case
						(λ (k)
							(if (= k c)
								`(iand (iand ,(p '(anl anr anr)) ,(p '(anl anl anr anr anl)))
									(mpbird (Lsyl abp_set2J (opsSym anr)) ,(p '(anl anl anr anr anr))))
								`(sylc absurd (La1i ,(bkM-ne (+ 88 k) hv))
									(sylc Teqtr3 (mEqTrd (Lsyl anr ,(p '(anl anr anl anl))) (mEqTrd (Taddeq2d anr) (La1i ,(bkM-add 88 k))))
										(Lsyl anr ,(h-at0 '(anl))))))))
					(arm1 `(Lmpd ,(p '(anr anl anr))
						(eord (eord (exp ,(arm1-case 0)) (exp ,(arm1-case 2))) (eord (exp ,(arm1-case 6)) (exp ,(arm1-case 7))))))
					(arm2 (if r8
						`(iand (iand ,(p '(anr anr anr)) ,(p '(anl anr anr anl)))
							(mpbird (Lsyl abp_set2J (opsSym ,(p '(anr anr anl)))) ,(p '(anl anr anr anr))))
						(clash (h-at0 '()) (p '(anr anl anl)) hv 65))))
				(of-form of 'anl '((je . #f) (x . #t) (t . #t)) `(Lmpd ,(p '(anr anl)) (eord (exp ,arm1) (exp ,arm2))))))
		(theorem F pub abp_popRax ((V P R K N S K2 class) (bound x t set))
			#"a64_at V P mz cpu_x58 -> cpu_ins V P R K N S K2 -> E. x E. t ((N = pAdd P u1 /\ (cpu_pop K R x t /\ K2 = K)) /\ cpu_set2 R S x_rax x cpu_rsp t)"
			(pop-r 'abp_popRaxOf 0))
		(theorem F pub abp_popRdx ((V P R K N S K2 class) (bound x t set))
			#"a64_at V P mz (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 u2))))) -> cpu_ins V P R K N S K2 -> E. x E. t ((N = pAdd P u1 /\ (cpu_pop K R x t /\ K2 = K)) /\ cpu_set2 R S x_rdx x cpu_rsp t)"
			(pop-r 'abp_popRdxOf 2))
		(theorem F pub abp_popRsi ((V P R K N S K2 class) (bound x t set))
			#"a64_at V P mz (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 u2))))) -> cpu_ins V P R K N S K2 -> E. x E. t ((N = pAdd P u1 /\ (cpu_pop K R x t /\ K2 = K)) /\ cpu_set2 R S x_rsi x cpu_rsp t)"
			(pop-r 'abp_popRsiOf 6))
		(theorem F pub abp_popRdi ((V P R K N S K2 class) (bound x t set))
			#"a64_at V P mz (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u2))))) -> cpu_ins V P R K N S K2 -> E. x E. t ((N = pAdd P u1 /\ (cpu_pop K R x t /\ K2 = K)) /\ cpu_set2 R S x_rdi x cpu_rsp t)"
			(pop-r 'abp_popRdiOf 7))
		(theorem F pub abp_popR8 ((V P R K N S K2 class) (bound x t set))
			#"a64_at V P mz cpu_x41 /\ a64_at V P u1 cpu_x58 -> cpu_ins V P R K N S K2 -> E. x E. t ((N = pAdd P u2 /\ (cpu_pop K R x t /\ K2 = K)) /\ cpu_set2 R S cpu_r8 x cpu_rsp t)"
			(pop-r 'abp_popR8Of 8))

		# XOR of edi, or of r9d if R9
		(define (xor r9)
			(let* ((hit `(iand ,(p '(anr anr anr))
						(iand (mpbird (Lsyl abp_arithJ (opsSym ,(p '(anr anr anl)))) ,(p '(anl anr anr anl))) ,(p '(anl anr anr anr)))))
					(miss (clash (p '(anl anl anl)) (p '(anr anl anl)) (if r9 69 49) (if r9 49 69)))
					(arms (if r9 (list miss hit) (list hit miss))))
				(of-form (if r9 'abp_xorR9Of 'abp_xorOf) 'anl '((je . #f)) `(Lmpd ,(p '(anr anl)) (eord (exp ,(car arms)) (exp ,(cadr arms)))))))
		(theorem F pub abp_xorEdi ((V P R K N S K2 class))
			#"a64_at V P mz cpu_x31 -> cpu_ins V P R K N S K2 -> N = pAdd P u2 /\ (a64_arith R S x_rdi mz /\ K2 = K)" (xor #f))
		(theorem F pub abp_xorR9d ((V P R K N S K2 class))
			#"a64_at V P mz cpu_x45 -> cpu_ins V P R K N S K2 -> N = pAdd P (Tb1 u1) /\ (a64_arith R S cpu_r9 mz /\ K2 = K)" (xor #t))

		# MOV of ebx, esp or r10d, 0, 1 or 2
		(define (mov32 of k)
			(let* ((hv (list-ref '(187 188 65) k))
					(h-at0 (λ (up) (p (append up (if (= k 2) '(anl anl anl anl) '(anl anl anl))))))
					(case1 (λ (i)
						(if (= i k)
							`(mpbird (Lsyl abp_mov32C (iand (opsSym ,(p '(anr anr))) (opsSym ,(p '(anl anr anr))))) ,(p '(anl anl anr anr)))
							(clash (h-at0 '(anl)) (p '(anr anl)) hv (list-ref '(187 188) i)))))
					(arm1 `(Lmpd ,(p '(anr anl)) (eord (exp ,(case1 0)) (exp ,(case1 1)))))
					(arm2 (if (= k 2)
						`(mpbird (Lsyl abp_mov32C (iand (opsSym ,(p '(anr anr anl))) (opsSym ,(p '(anr anr anr))))) ,(p '(anl anr anr)))
						(clash (h-at0 '()) (p '(anr anl anl)) hv 65))))
				(of-form of 'anl '((je . #f) (ie . #f)) `(Lmpd ,(p '(anr anl)) (eord (exp ,arm1) (exp ,arm2))))))
		(theorem F pub abp_movEbx ((V P R K N S K2 class))
			#"a64_at V P mz cpu_xBB -> cpu_ins V P R K N S K2 -> (cpu_four V P u1 /\ x_movEffect R S cpu_rbx (cpu_d4 V P u1)) /\ (N = pAdd (pAdd P u1) u4 /\ K2 = K)"
			(mov32 'abp_movEbxOf 0))
		(theorem F pub abp_movEsp ((V P R K N S K2 class))
			#"a64_at V P mz cpu_xBC -> cpu_ins V P R K N S K2 -> (cpu_four V P u1 /\ x_movEffect R S cpu_rsp (cpu_d4 V P u1)) /\ (N = pAdd (pAdd P u1) u4 /\ K2 = K)"
			(mov32 'abp_movEspOf 1))
		(theorem F pub abp_movR10 ((V P R K N S K2 class))
			#"a64_at V P mz cpu_x41 /\ a64_at V P u1 cpu_xBA -> cpu_ins V P R K N S K2 -> (cpu_four V P u2 /\ x_movEffect R S cpu_r10 (cpu_d4 V P u2)) /\ (N = pAdd (pAdd P u2) u4 /\ K2 = K)"
			(mov32 'abp_movR10Of 2))

		# JE: the opcode is 0x84 by the octet, so of the 3 jumps it is JE
		(theorem F pub abp_je ((V P R K N S K2 class) (bound d set))
			#"a64_at V P mz x_escape /\ a64_at V P u1 cpu_x84 -> cpu_ins V P R K N S K2 -> E. d ((cpu_four V P u2 /\ cpu_sx (cpu_d4 V P u2) u80000000 d) /\ ((S = R /\ K2 = K) /\ (cpu_bit (x_reg R x_flags) u40 u1 /\ N = a64_wrap (pAdd (pAdd P (Tb0 (Tb1 u1))) d) \/ cpu_bit (x_reg R x_flags) u40 mz /\ N = pAdd P (Tb0 (Tb1 u1)))))"
			(let* ((o-eq `(sylc Teqtr3 (Lsyl anr ,(p '(anl anl anr anl anr))) (Lsyl anr ,(p '(anl anl anl anl anr)))))
					(no (λ (c) `(sylc absurd (La1i ,(bkM-ne c 132)) (sylc Teqtr3 (Lsyl anl anr) ,o-eq))))
					(pick `(Lmpd ,(p '(anr anl)) (eord (eord (exp ,(no 131)) (exp (Lsyl anr anr))) (exp ,(no 133))))))
				(of-form 'abp_jeOf 'anl '((oe . #f) (d . #t))
					`(iand (sylc abp_imm4 (La1i mEqId) ,(p '(anr anr anl anl)))
						(iand ,(p '(anr anr anl anr))
							(Lmpd ,(p '(anr anr anr))
								(eord (exp (orld (iand ,pick ,(p '(anr anr))))) (exp (orrd (iand ,pick ,(p '(anr anr))))))))))))

		# MOV rax, imm64: REX.W leaves no high bit of the register, and B8 no low ones
		(theorem F abp_rexC ((A B class)) #"A = B -> a64_rex mz A = a64_rex mz B" (proof (by congr)))
		(theorem F abp_gprC ((A B C D class)) #"A = B /\ C = D -> a64_gpr A C = a64_gpr B D" (proof (by congr)))
		(theorem F abp_movEffJ ((R S J L V class)) #"J = L -> (x_movEffect R S J V <-> x_movEffect R S L V)" (proof (by congr)))
		(theorem F pub abp_movRax ((V P R K N S K2 class))
			#"a64_at V P mz x_rexW /\ a64_at V P u1 x_movRax -> cpu_ins V P R K N S K2 -> (x_fetchImm V P /\ N = pAdd P x_lenMov) /\ (x_movEffect R S x_rax (x_imm V P) /\ K2 = K)"
			(let* ((byte (λ (path at) `(sylc Teqtr3 (Lsyl anr ,(p path)) (Lsyl anr ,(p at)))))
					(rex-eq (λ (up) (byte (append up '(anr anr anl anl)) (append up '(anl anl anl anl)))))
					(n-rax `(La1i ,(bkM-nat 184)))
					(l0 `(Lmpd (mEqTrd ,(byte '(anr anr anl anr) '(anl anl anl anr)) (opsSym (Dadd02 ,n-rax)))
						(Lmpd ,n-rax (sylc word_cancel ,(p '(anr anl anr anl)) (La1i pZeroNat)))))
					# REX 49 if h is 1
					(r49 `(mEqTrd (Taddeq2d (mEqTrd (Lsyl Taddeq1 (La1i (Tmul02 ,(bkM-nat 4)))) (La1i (Tadd01 ,(bkM-nat 1)))))
						(La1i ,(bkM-add 72 1))))
					(h1 `(sylc absurd (La1i ,(bkM-ne 73 72))
						(mEqTrd (opsSym ,r49) (mEqTrd (Lsyl abp_rexC (opsSym anr)) ,(rex-eq '(anl))))))
					(h0 `(Lmpd ,(p '(anr anl anl)) (eord (exp anr) (exp ,h1))))
					(gpr `(mEqTrd (Lsyl abp_gprC (iand ,h0 ,l0))
						(mEqTrd (Lsyl Taddeq1 (La1i (Tmul02 ,(bkM-nat 8)))) (La1i (Tadd02 pZeroNat))))))
				(of-form 'abp_movIOf 'anl '()
					`(Lmpd ,(p '(anr anr anl)) ,(chain '((h . #f) (l . #f))
						`(exp (iand (iand ,(p '(anr anr anr anl)) ,(p '(anr anr anr anr anl)))
							(iand (mpbid (Lsyl abp_movEffJ ,gpr) ,(p '(anr anr anr anr anr))) ,(p '(anl anr anr anr))))))))))
		# MOV [rax], cl and RET
		(theorem F pub abp_storeCl ((V P R K N S K2 class) (bound o set))
			#"a64_at V P mz cpu_x88 /\ a64_at V P u1 cpu_x08 -> cpu_ins V P R K N S K2 -> (N = pAdd P u2 /\ S = R) /\ E. o (paRem (x_reg R x_rcx) word_mod8 o /\ mem_raw_storeRel K (x_reg R x_rax) u1 o K2)"
			'(exp @ Lsyl anr @ sylc abp_storeClOf (Lsyl anl anl) anr))
		(theorem F pub abp_ret ((V P R K N S K2 class) (bound x t set))
			#"a64_at V P mz cpu_xC3 -> cpu_ins V P R K N S K2 -> E. x E. t (cpu_pop K R x t /\ ((N = x /\ K2 = K) /\ x_movEffect R S cpu_rsp t))"
			'(exp @ Lsyl anr @ sylc abp_retOf anl anr))))
