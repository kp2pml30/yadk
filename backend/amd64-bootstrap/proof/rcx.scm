# rcx stays a number along the run of the ELF within a code: each instruction of `cpu_ins` and the call keep it so
(define-library (backend amd64-bootstrap proof rcx)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-ne bkM-add)
		(prefix (only (backend amd64-bootstrap proof run) F) backend/amd64-bootstrap/proof/run:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/rcx"))
		(import-unit F backend/amd64-bootstrap/proof/run:F)
		# a context is G /\ P1 /\ ... /\ Pd: `(at d i)` proves Pi, `(up d)` G
		(define (up k) (if (= k 1) 'anl (list 'Lsyl (up (- k 1)) 'anl)))
		(define (at d i) (if (= d i) 'anr (list 'Lsyl 'anr (up (- d i)))))
		(define (fst x) (list 'Lsyl 'anl x))
		(define (snd x) (list 'Lsyl 'anr x))
		(define set1 `(xSetN ,(bkM-nat 1)))
		# CTX -> E. VS M and K of CTX /\ M -> Q, VS not in CTX or Q
		(define (drop path vs k) `(Lmpd ,path (Lcom12 ,(foldr (λ (v e) `(!! eex ,v ,e)) `(Lcom12 (exp ,k)) vs))))
		# the lemma L at the proofs of its hypotheses
		(define (ap l . hs) (fold (λ (acc p) `(Lmpd ,p ,acc)) `(La1i ,l) hs))
		(define (ne n) `(La1i ,(bkM-ne 1 n)))
		(define (rx x e) `(Lsyl congr_x_reg (iand (La1i (! mEqId ,x)) ,e)))
		(define (keep-at ne e) `(mEqTrd (opsSym ,(rx 'S e)) (mEqTrd ,ne ,(rx 'R e))))
		(define (not-j e ne) `(mpbird (noteqd (Lsyl Teqeq1 ,e)) ,ne))
		(theorem F abp_rcKeepJ ((S R J I class) (j set))
			#"(~ j = J -> x_reg S j = x_reg R j) -> j = I -> ~ I = J -> x_reg S I = x_reg R I"
			`(exp @ exp ,(keep-at `(Lmpd ,(not-j (at 2 1) (at 2 2)) ,(up 2)) (at 2 1))))
		(theorem F abp_rcKeep ((S R J I class) (bound j set) (hi #"xSet I"))
			#"A. j (~ j = J -> x_reg S j = x_reg R j) -> ~ I = J -> x_reg S I = x_reg R I"
			'(Lsyl (!! eex j Lid) @ Lmpd (La1i hi) @ Lsyl exim @ alimi abp_rcKeepJ))
		(theorem F abp_rcKeep2J ((S R J L I class) (j set))
			#"(~ j = J -> ~ j = L -> x_reg S j = x_reg R j) -> j = I -> ~ I = J /\ ~ I = L -> x_reg S I = x_reg R I"
			`(exp @ exp ,(keep-at `(Lmpd ,(not-j (at 2 1) (snd (at 2 2))) (Lmpd ,(not-j (at 2 1) (fst (at 2 2))) ,(up 2))) (at 2 1))))
		(theorem F abp_rcKeep2 ((S R J L I class) (bound j set) (hi #"xSet I"))
			#"A. j (~ j = J -> ~ j = L -> x_reg S j = x_reg R j) -> ~ I = J /\ ~ I = L -> x_reg S I = x_reg R I"
			'(Lsyl (!! eex j Lid) @ Lmpd (La1i hi) @ Lsyl exim @ alimi abp_rcKeep2J))
		(theorem F abp_rcSame ((R S class))
			#"pNat (x_reg R x_rcx) -> x_reg S x_rcx = x_reg R x_rcx -> pNat (x_reg S x_rcx)"
			'(exp (mpbid (Lsyl bNatCong (opsSym anr)) anl)))
		(theorem F abp_rcMv ((R S J V class))
			#"pNat (x_reg R x_rcx) -> x_movEffect R S J V -> ~ x_rcx = J -> pNat (x_reg S x_rcx)"
			(with-dummies (j)
				`(exp @ exp @ mpbid (Lsyl bNatCong (opsSym (Lmpd ,(at 2 2) (Lmpd ,(snd (at 2 1)) (La1i (abp_rcKeep ,set1)))))) ,(up 2))))
		(theorem F abp_rcAr ((R S J V class))
			#"pNat (x_reg R x_rcx) -> a64_arith R S J V -> ~ x_rcx = J -> pNat (x_reg S x_rcx)"
			(with-dummies (j)
				`(exp @ exp @ mpbid (Lsyl bNatCong (opsSym (Lmpd (iand ,(at 2 2) ,(ne 16)) (Lmpd ,(snd (at 2 1)) (La1i (abp_rcKeep2 ,set1)))))) ,(up 2))))
		(theorem F abp_rcS2 ((R S J V L W class))
			#"pNat (x_reg R x_rcx) -> cpu_set2 R S J V L W -> ~ x_rcx = J -> ~ x_rcx = L -> pNat (x_reg S x_rcx)"
			(with-dummies (j)
				`(exp @ exp @ exp @ mpbid (Lsyl bNatCong (opsSym (Lmpd (iand ,(at 3 2) ,(at 3 3)) (Lmpd ,(snd (at 3 1)) (La1i (abp_rcKeep2 ,set1)))))) ,(up 3))))
		# from J = C and C not rcx, J is not
		(theorem F abp_rcNe ((J C class)) #"J = C -> ~ x_rcx = C -> ~ x_rcx = J"
			'(exp (mtd anr (exp (mEqTrd anr (Lsyl anl anl))))))
		# CTX -> N1 -> E. VS M -> Q from K of CTX /\ M -> Q
		(define (cases vs k) `(Lcom12 ,(foldr (λ (v e) `(!! eex ,v ,e)) `(Lcom12 (exp ,k)) vs)))
		(define (srr eq) `(Lsyl congr_x_reg (iand ,eq (La1i mEqId))))
		(theorem F abp_rcFl ((R S class) (bound f set))
			#"pNat (x_reg R x_rcx) -> cpu_flagsAny R S -> pNat (x_reg S x_rcx)"
			(cases '(f) (ap 'abp_rcMv 'anl (snd 'anr) (ne 16))))
		(theorem F abp_rcLo ((R S J X class) (bound q o set))
			#"pNat (x_reg R x_rcx) -> cpu_low8 R S J X -> ~ x_rcx = J -> pNat (x_reg S x_rcx)"
			(cases '(q o) `(exp ,(ap 'abp_rcMv (up 2) (snd (at 2 1)) (at 2 2)))))
		(theorem F abp_rcLoC ((R S X class) (bound q o set))
			#"pNat X -> cpu_low8 R S x_rcx X -> pNat (x_reg S x_rcx)"
			(with-dummies (j)
				(cases '(q o) `(mpbird (Lsyl bNatCong ,(fst (snd 'anr)))
					(sylc pAddNat (sylc pMulNat ,(fst (fst (fst 'anr))) (La1i word_mod8Nat)) anl)))))
		(theorem F abp_rcPush ((K R X K2 S class) (bound t set))
			#"pNat (x_reg R x_rcx) -> cpu_push K R X K2 S -> pNat (x_reg S x_rcx)"
			(cases '(t) (ap 'abp_rcMv 'anl (snd (snd 'anr)) (ne 4))))
		(theorem F abp_rcCall ((K R S K2 E class))
			#"elf_syscall K R S K2 E -> pNat (x_reg S x_rcx)"
			(with-dummies (j) (fst (snd (fst (fst 'anl))))))
		(theorem F abp_rcPushM ((V P R K N S K2 class) (bound a j b x t set))
			#"pNat (x_reg R x_rcx) -> cpu_pushM V P R K N S K2 -> pNat (x_reg S x_rcx)"
			(cases '(a j b x) (ap '(!! abp_rcPush t) 'anl (snd (snd (snd 'anr))))))
		(theorem F abp_rcPopM ((V P R K N S K2 class) (bound a j b x t set))
			#"pNat (x_reg R x_rcx) -> cpu_popM V P R K N S K2 -> pNat (x_reg S x_rcx)"
			(cases '(a j b x t) (ap 'abp_rcMv 'anl (snd (fst (snd (snd 'anr)))) (ne 4))))
		(theorem F abp_rcMovCl ((V P R K N S K2 class) (bound a j x q o set))
			#"pNat (x_reg R x_rcx) -> cpu_movCl V P R K N S K2 -> pNat (x_reg S x_rcx)"
			(cases '(a j x) (ap '(!! abp_rcLoC q o) (fst (snd (fst (snd (fst (snd (snd 'anr))))))) (snd (snd (snd 'anr))))))
		(theorem F abp_rcSubE ((R S X class) (bound y set))
			#"pNat (x_reg R x_rcx) -> E. y ((x_word y /\ a64_wrap (pAdd y X) = x_reg R x_rax) /\ a64_arith R S x_rax y) -> pNat (x_reg S x_rcx)"
			(cases '(y) (ap 'abp_rcAr 'anl (snd 'anr) (ne 0))))
		(theorem F abp_rcCmpE ((R S A B class) (bound f set))
			#"pNat (x_reg R x_rcx) -> E. f (cpu_cmpFlags f A B /\ x_movEffect R S x_flags f) -> pNat (x_reg S x_rcx)"
			(cases '(f) (ap 'abp_rcMv 'anl (snd 'anr) (ne 16))))
		(theorem F abp_rcShiftE ((R S Z class) (bound q t set))
			#"pNat (x_reg R x_rcx) -> E. q E. t ((pNat q /\ (pNat t /\ paLT t (a64_pow2 Z))) /\ (x_reg R x_rax = pAdd (pMul q (a64_pow2 Z)) t /\ a64_arith R S x_rax q)) -> pNat (x_reg S x_rcx)"
			(cases '(q t) (ap 'abp_rcAr 'anl (snd (snd 'anr)) (ne 0))))
		(theorem F abp_rcQuad ((V P R K N S K2 class) (bound a x y f set))
			#"pNat (x_reg R x_rcx) -> cpu_quad V P R K N S K2 -> pNat (x_reg S x_rcx)"
			(let* ((bi (at 2 2)) (n1 (up 2)) (rest (snd bi))
					(c1 (ap 'abp_rcMv n1 (fst rest) (ne 0)))
					(c2 (ap 'abp_rcSame n1 (srr (snd (snd bi)))))
					(c3 (ap 'abp_rcAr n1 (fst rest) (ne 0)))
					(c4 (ap '(!! abp_rcSubE y) n1 (fst rest)))
					(c5 (ap '(!! abp_rcCmpE f) n1 (fst rest))))
				(cases '(a x) `(Lmpd anr (eord (eord (eord (eord (exp ,c1) (exp ,c2)) (exp ,c3)) (exp ,c4)) (exp ,c5))))))
		(theorem F abp_rcQuadImm ((V P R K N S K2 class) (bound a x y f set))
			#"pNat (x_reg R x_rcx) -> cpu_quadImm V P R K N S K2 -> pNat (x_reg S x_rcx)"
			(let* ((bi (at 2 2)) (rest (snd bi))
					(c1 (ap '(!! abp_rcFl f) (up 2) (snd rest)))
					(c2 (ap '(!! abp_rcCmpE f) (up 2) (fst rest))))
				(cases '(a x y) `(Lmpd anr (eord (exp ,c1) (exp ,c2))))))
		(theorem F abp_rcPushI ((V P R K N S K2 class) (bound w x t set))
			#"pNat (x_reg R x_rcx) -> cpu_pushI V P R K N S K2 -> pNat (x_reg S x_rcx)"
			(cases '(w x) (ap '(!! abp_rcPush t) 'anl (snd (snd 'anr)))))
		(theorem F abp_rcRexC ((A B class)) #"A = B -> a64_rex mz A = a64_rex mz B" (proof (by congr)))
		(theorem F abp_rcGprC ((A B C D class)) #"A = B /\ C = D -> a64_gpr A C = a64_gpr B D" (proof (by congr)))
		# MOV rax, imm64 has REX.W and B8, so h and l are 0
		(theorem F abp_rcGpr ((V P class) (h l set))
			#"a64_at V P mz x_rexW /\ a64_at V P u1 x_movRax -> (a64_bit h /\ a64_low l) /\ (a64_at V P mz (a64_rex mz h) /\ a64_at V P u1 (pAdd x_movRax l)) -> ~ x_rcx = a64_gpr h l"
			(let* ((o (up 2)) (bl (at 2 1)) (at1 (fst (snd bl))) (at2 (snd (snd bl))) (n184 `(La1i ,(bkM-nat 184)))
					(rex-eq `(sylc Teqtr3 (Lsyl anr ,at1) (Lsyl anr ,(fst o))))
					(e2 `(sylc Teqtr3 (Lsyl anr ,at2) (Lsyl anr ,(snd o))))
					(l0 `(Lmpd (mEqTrd ,e2 (opsSym (Dadd02 ,n184))) (Lmpd ,n184 (sylc word_cancel ,(fst (snd (fst bl))) (La1i pZeroNat)))))
					(r49 `(mEqTrd (Taddeq2d (mEqTrd (Lsyl Taddeq1 (La1i (Tmul02 ,(bkM-nat 4)))) (La1i (Tadd01 ,(bkM-nat 1)))))
						(La1i ,(bkM-add 72 1))))
					(h1 `(sylc absurd (La1i ,(bkM-ne 73 72)) (mEqTrd (opsSym ,r49) (mEqTrd (Lsyl abp_rcRexC (opsSym anr)) ,rex-eq))))
					(gpr `(mEqTrd (Lsyl abp_rcGprC (iand anr ,l0))
						(mEqTrd (Lsyl Taddeq1 (La1i (Tmul02 ,(bkM-nat 8)))) (La1i (Tadd02 pZeroNat)))))
					(h0 (ap 'abp_rcNe gpr (ne 0))))
				`(exp @ Lmpd ,(fst (fst 'anr)) (eord (exp ,h0) (exp ,h1)))))
		(theorem F abp_rcMovI ((V P R K N S K2 class) (bound h l set))
			#"pNat (x_reg R x_rcx) -> cpu_movI V P R K N S K2 -> pNat (x_reg S x_rcx)"
			(let* ((mh (at 2 2)) (o (fst (at 2 1)))
					(nej (ap 'abp_rcGpr o `(iand ,(fst mh) ,(fst (snd mh))))))
				`(exp ,(drop (fst (snd 'anr)) '(h l) (ap 'abp_rcMv (up 2) (snd (snd (snd (snd mh)))) nej)))))
		(theorem F abp_rcJcc ((V P R K N S K2 class) (bound o d set))
			#"pNat (x_reg R x_rcx) -> cpu_jcc V P R K N S K2 -> pNat (x_reg S x_rcx)"
			(cases '(o d) (ap 'abp_rcSame 'anl (srr (fst (snd (fst (snd 'anr))))))))
		(theorem F abp_rcShift ((V P R K N S K2 class) (bound u v set))
			#"pNat (x_reg R x_rcx) -> cpu_shift V P R K N S K2 -> pNat (x_reg S x_rcx)"
			(let* ((bi (at 2 2))
					(c1 (ap 'abp_rcAr (up 2) (snd bi) (ne 0)))
					(c2 (ap '(!! abp_rcShiftE u v) (up 2) (snd bi))))
				`(exp (Lmpd ,(snd (snd 'anr)) (eord (exp ,c1) (exp ,c2))))))
		(theorem F abp_rcSetcc ((V P R K N S K2 class) (bound b q o set))
			#"pNat (x_reg R x_rcx) -> cpu_setcc V P R K N S K2 -> pNat (x_reg S x_rcx)"
			(cases '(b) (ap '(!! abp_rcLo q o) 'anl (snd (snd (snd (snd 'anr)))) (ne 0))))
		(theorem F abp_rcMovzx ((V P R K N S K2 class) (bound x set))
			#"pNat (x_reg R x_rcx) -> cpu_movzx V P R K N S K2 -> pNat (x_reg S x_rcx)"
			(cases '(x) (ap 'abp_rcMv 'anl (fst (snd (snd 'anr))) (ne 0))))
		(theorem F abp_rcStoreCl ((V P R K N S K2 class))
			#"pNat (x_reg R x_rcx) -> cpu_storeCl V P R K N S K2 -> pNat (x_reg S x_rcx)"
			(with-dummies (o) `(exp ,(ap 'abp_rcSame 'anl (srr (snd (fst (snd 'anr))))))))
		(theorem F abp_rcPopR ((V P R K N S K2 class) (bound j x t set))
			#"pNat (x_reg R x_rcx) -> cpu_popR V P R K N S K2 -> pNat (x_reg S x_rcx)"
			(let* ((d1 (at 2 2)) (jd (snd (fst d1)))
					(arm (λ (n) (ap 'abp_rcNe (at 3 3) (ne n))))
					(c1 `(Lmpd ,jd (eord (eord (exp ,(arm 0)) (exp ,(arm 2))) (eord (exp ,(arm 6)) (exp ,(arm 7))))))
					(c2 (ap 'abp_rcNe (fst (snd d1)) (ne 8)))
					(nej `(Lmpd ,(fst 'anr) (eord (exp ,c1) (exp ,c2)))))
				(cases '(j x t) (ap 'abp_rcS2 'anl (snd (snd 'anr)) nej (ne 4)))))
		(theorem F abp_rcXor ((V P R K N S K2 class) (bound j set))
			#"pNat (x_reg R x_rcx) -> cpu_xor V P R K N S K2 -> pNat (x_reg S x_rcx)"
			(let* ((arm (λ (n) (ap 'abp_rcNe (fst (snd (at 2 2))) (ne n))))
					(nej `(Lmpd ,(fst 'anr) (eord (exp ,(arm 7)) (exp ,(arm 9))))))
				(cases '(j) (ap 'abp_rcAr 'anl (fst (snd 'anr)) nej))))
		(theorem F abp_rcMov32 ((V P R K N S K2 class) (bound j i set))
			#"pNat (x_reg R x_rcx) -> cpu_mov32 V P R K N S K2 -> pNat (x_reg S x_rcx)"
			(let* ((bi (at 2 2)) (arm (λ (n) (ap 'abp_rcNe (snd (at 3 3)) (ne n))))
					(c1 `(Lmpd ,(fst bi) (eord (exp ,(arm 3)) (exp ,(arm 4)))))
					(c2 (ap 'abp_rcNe (fst (snd bi)) (ne 10)))
					(nej `(Lmpd ,(fst 'anr) (eord (exp ,c1) (exp ,c2)))))
				(cases '(j i) (ap 'abp_rcMv 'anl (snd (fst (snd 'anr))) nej))))
		(theorem F abp_rcRet ((V P R K N S K2 class) (bound x t set))
			#"pNat (x_reg R x_rcx) -> cpu_ret V P R K N S K2 -> pNat (x_reg S x_rcx)"
			`(exp ,(drop (snd 'anr) '(x t) (ap 'abp_rcMv (up 2) (snd (snd (at 2 2))) (ne 4)))))
		(theorem F abp_rcIns ((V P R K N S K2 class) (bound b1 b2 b3 b4 b5 set))
			#"pNat (x_reg R x_rcx) -> cpu_ins V P R K N S K2 -> pNat (x_reg S x_rcx)"
			(let* ((i (λ (l . ns) (ap `(!! ,l ,@ns) 'anl)))
					(i1 (i 'abp_rcPushM 'b1 'b2 'b3 'b4 'b5)) (i2 (i 'abp_rcPopM 'b1 'b2 'b3 'b4 'b5))
					(i3 (i 'abp_rcMovCl 'b1 'b2 'b3 'b4 'b5)) (i4 (i 'abp_rcQuad 'b1 'b2 'b3 'b4))
					(i5 (i 'abp_rcQuadImm 'b1 'b2 'b3 'b4)) (i6 (i 'abp_rcPushI 'b1 'b2 'b3)) (i7 (i 'abp_rcMovI 'b1 'b2))
					(i8 (i 'abp_rcJcc 'b1 'b2)) (i9 (i 'abp_rcShift 'b1 'b2)) (i10 (i 'abp_rcSetcc 'b1 'b2 'b3))
					(i11 (i 'abp_rcMovzx 'b1)) (i12 (i 'abp_rcStoreCl)) (i13 (i 'abp_rcPopR 'b1 'b2 'b3))
					(i14 (i 'abp_rcXor 'b1)) (i15 (i 'abp_rcMov32 'b1 'b2)) (i16 (i 'abp_rcRet 'b1 'b2)))
				`(exp (Lmpd anr (eord (eord (eord (eord ,i1 ,i2) (eord ,i3 ,i4)) (eord (eord ,i5 ,i6) (eord ,i7 ,i8)))
					(eord (eord (eord ,i9 ,i10) (eord ,i11 ,i12)) (eord (eord ,i13 ,i14) (eord ,i15 ,i16))))))))
		(define (sh k x) (if (= k 0) x `(Lsyl ,x ,(up k))))
		# as `drop`, with the context cut to CP: the E. of the path must not occur in it
		(define (drop2 path vs cp k) `(sylc ,(foldr (λ (v e) `(!! eex ,v ,e)) `(Lcom12 (exp ,k)) vs) ,path ,cp))
		(theorem F abp_rcxC ((A B class)) #"A = B -> (abp_rcx A <-> abp_rcx B)" (proof (by congr)))
		(theorem F abp_rcOf ((C class) (q s m set) (bound p r k set))
			#"C = elf_state q s m -> pNat (x_reg s x_rcx) -> abp_rcx C"
			(let* ((h1 (fst 'anl)) (h2 (snd 'anl))
					(i1 `(xInjD xSetS (xSetP xSetS xSetS) xSetS (xSetP xSetS xSetS) (mEqTrd (opsSym ,h1) anr)))
					(i2 `(xInjD xSetS xSetS xSetS xSetS ,(snd i1)))
					(eq `(Lsyl congr_x_reg (iand ,(fst i2) (La1i (! mEqId x_rcx))))))
				`(exp (!! iald p (!! iald r (!! iald k (exp (mpbid (Lsyl bNatCong ,eq) ,h2))))))))
		(theorem F abp_rcMz ((C class) (bound p r k set))
			#"C = mz -> abp_rcx C"
			'(!! iald p (!! iald r (!! iald k (exp (sylc absurd (La1i (xPairNe xSetS)) (mEqTrd (opsSym anr) anl)))))))
		(theorem F abp_rcInC ((A p r k P R K class))
			#"(p = P /\ r = R) /\ k = K -> ((A = elf_state p r k -> pNat (x_reg r x_rcx)) <-> (A = elf_state P R K -> pNat (x_reg R x_rcx)))"
			(proof (by congr)))
		(theorem F abp_rcXJ ((A P R K class) (p r k set))
			#"(A = elf_state p r k -> pNat (x_reg r x_rcx)) -> k = K -> r = R -> p = P -> (A = elf_state P R K -> pNat (x_reg R x_rcx))"
			`(exp @ exp @ exp @ mpbid (Lsyl abp_rcInC (iand (iand ,(at 3 3) ,(at 3 2)) ,(at 3 1))) ,(up 3)))
		(define (inst hv p) `(Lsyl (eex Lid) (Lmpd (La1i ,hv) (Lsyl exim (alimi ,p)))))
		(theorem F abp_rcX ((A P R K class) (hp #"xSet P") (hr #"xSet R") (hk #"xSet K"))
			#"abp_rcx A -> A = elf_state P R K -> pNat (x_reg R x_rcx)"
			(with-dummies (p r k) (inst 'hp (inst 'hr (inst 'hk 'abp_rcXJ)))))
		(theorem F abp_rcStepK ((N a e c class) (bound s t p0 r0 k0 x0 u0 v0 q0 r1 k1 b1 b2 b3 b4 b5 set)
				(ha #"xSet a") (he #"xSet e") (hc #"xSet c"))
			#"abp_rcx a -> pr a (pr e c) e. elf_step N -> abp_rcx c"
			(let* ((h1 (sh 2 'anl))
					(sa (sh 1 (fst 'anr))) (tp (sh 1 (snd 'anr)))
					(ses (fst (fst (fst 'anr)))) (tp0 (snd (fst (fst 'anr)))) (alt (snd 'anr))
					(a-es `(mEqTrd (opsSym ,sa) ,ses))
					(nat0 (ap '(abp_rcX xSetS xSetS xSetS) h1 a-es))
					(cu (snd `(xInjD he hc xSetS xSetS (mEqTrd (opsSym ,tp) ,tp0))))
					(case2 (ap '(!! abp_rcMz b1 b2 b3) `(mEqTrd ,(sh 1 cu) ,(snd (snd (snd 'anr))))))
					(case1 (drop2 'anr '(q0 r1 k1) `(iand ,(sh 1 nat0) ,(sh 1 cu))
						(let* ((nat (fst 'anl)) (cu (snd 'anl)) (disj (fst (snd 'anr)))
								(nX (ap '(!! abp_rcIns b1 b2 b3 b4 b5) (sh 1 nat) (fst (snd 'anr))))
								(nY (ap 'abp_rcCall (snd 'anr)))
								(n1 `(Lmpd ,disj (eord (exp ,nX) (exp ,nY)))))
							(ap '(!! abp_rcOf b1 b2 b3) `(mEqTrd ,cu ,(fst 'anr)) n1))))
					(body `(Lmpd ,alt (eord (exp ,case1) (exp ,case2)))))
				(with-dummies (d) `(exp ,(drop (ap '(!! xRelE s t ha (xSetP he hc)) 'anr) '(s t)
					(drop2 (snd 'anr) '(p0 r0 k0 x0 u0 v0) `(iand anl ,(fst 'anr)) body))))))
		(theorem F pub abp_rcxStep ((N class) (a e c set))
			#"abp_rcx a -> pr a (pr e c) e. elf_step N -> abp_rcx c"
			(with-dummies (s t p0 r0 k0 x0 u0 v0 q0 r1 k1 b1 b2 b3 b4 b5) '(abp_rcStepK xSetS xSetS xSetS)))
		(def F local abp_rcInv ((dummy xc s0 h0 set)) class #"{xc | E. s0 E. h0 (xc = pr s0 h0 /\ abp_rcx s0)}")
		(theorem F abp_rcInvAt ((x set) (bound s0 h0 set)) #"x ec. abp_rcInv <-> E. s0 E. h0 (x = pr s0 h0 /\ abp_rcx s0)"
			'(!! mBeta xc @ !! exeqd s0 @ !! exeqd h0 @ aneq1d @ Lsyl Teqeq1 (bi2i mSetEq)))
		(theorem F abp_rcOut ((C H class) (w set) (bound s0 h0 set) (hH #"xSet H"))
			#"xSet C -> w = pr C H -> abp_rcx C -> w ec. abp_rcInv"
			(let* ((eS (snd 'anl)) (eH 'anr)
					(weq `(mEqTrd ,(sh 2 (at 2 1)) (sylc xPairEq (opsSym ,eS) (opsSym ,eH))))
					(rc `(mpbid (Lsyl abp_rcxC (opsSym ,eS)) ,(sh 2 (at 2 2)))))
				`(exp (exp (Lsyl (bi2i abp_rcInvAt)
					(Lmpd ,(up 2) (!! eximd s0 (exp (!! xPut h0 hH (iand ,weq ,rc))))))))))
		(theorem F abp_rcStepInv ((N Q D class) (v w set) (bound s0 h0 s1 h1 e1 p1 r1 k1 c1 c2 set))
			#"v ec. abp_rcInv -> iterEdge v w (abp_go N Q D) -> w ec. abp_rcInv"
			(let* ((hc '(xSetP xSetS (xSetP xSetS xSetS)))
					(vs0 (fst (snd 'anl))) (rc0 (snd (snd 'anl)))
					(vs1 (fst (fst 'anr))) (stp (snd (fst 'anr))) (disj (snd (snd 'anr)))
					(s01 (fst `(xInjD xSetS xSetS xSetS xSetS (mEqTrd (opsSym ,vs0) ,vs1))))
					(rc1 `(mpbid (Lsyl abp_rcxC ,s01) ,rc0))
					(rcc (ap `(abp_rcStepK xSetS xSetS ,hc) rc1 stp))
					(xs `(La1i ,hc))
					(o1 (ap '(!! abp_rcOut c1 c2 xSetS) xs (snd 'anr) (sh 1 rcc)))
					(o2 (ap '(!! abp_rcOut c1 c2 (xSetP xSetS xSetS)) xs (snd 'anr) (sh 1 rcc))))
				(with-dummies (t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29 t30 t31 t32)
					`(exp ,(drop (ap '(bi1i (!! abp_rcInvAt s0 h0)) 'anl) '(s0 h0)
						(drop (ap '(!! abp_goE s1 h1 e1 p1 r1 k1) (snd 'anl)) '(s1 h1 e1 p1 r1 k1)
							`(Lmpd ,disj (eord (exp ,o1) (exp ,o2)))))))))
		(theorem F abp_rcGoS ((N Q D A class) (a h set) (bound zz ii ww s0 h0 v0 w0 c1 c2 set))
			#"xSet A -> abp_goRun N Q D A a h -> abp_rcx A -> abp_rcx a"
			(let* ((zeq (fst (fst 'anr))) (weq (snd (fst 'anr))) (fold (snd 'anr))
					(zin (ap '(!! abp_rcOut c1 c2 (xSetN pZeroNat)) (sh 1 (up 2)) zeq (sh 1 (at 2 2))))
					(step (ap 'abp_rcStepInv (snd 'anl) 'anr))
					(reach `(Lsyl (!! xReach v0 w0 ,step) (iand (iand (La1i tru) ,zin) ,fold)))
					(xi `(xInjD xSetS xSetS xSetS xSetS (mEqTrd (opsSym ,(sh 1 weq)) ,(fst 'anr))))
					(fin `(mpbid (Lsyl abp_rcxC (opsSym ,(fst xi))) ,(snd 'anr))))
				(with-dummies (t1 t2 t3 t4 t5 t6 t7 t8 t9 t10)
					`(exp (exp ,(drop (at 2 1) '(zz ii ww) (drop (ap '(bi1i (!! abp_rcInvAt s0 h0)) reach) '(s0 h0) fin)))))))
		(theorem F abp_rcSpec ((P Q class) (c set) (bound x set)) #"A. x (x ec. P <-> x ec. Q) -> (c ec. P <-> c ec. Q)"
			'(!! get x @ bi1d @ bieqd xClel xClel))
		(theorem F abp_rcNoEl ((e c set) (bound x set)) #"e = mz -> ~ c es. e"
			'(mtd (La1i mNoBits) (syld (La1i (bi2i mMember)) (bi1d (Lsyl abp_rcSpec (bi1i (!! df_cleq x)))))))
		(theorem F abp_rcSetPr ((A class) (a h set) (bound y e0 x x2 set))
			#"pr A mz = pr a h -> xSet A"
			(let* ((e0mz (snd 'anl)) (nel (λ (d) (ap '(!! abp_rcNoEl x2) (sh d e0mz))))
					(f1 `(Lmpd ,(nel 0) (La1i absurd)))
					(f2 '(Lmpd (mtd anr (La1i (!! iex y))) (La1i absurd)))
					(m1 `(Lsyl (bi2i (!! xMemC y)) (orld (!! iald y (ibid ,f1 ,f2)))))
					(m2 `(mpbid (Lsyl (Lsyl abp_rcSpec (bi1i (!! df_cleq x))) ,(fst 'anl)) ,m1))
					(e1 `(sylc absurd ,(nel 1) (mpbird (Lsyl (!! xSingleC y) anr) (La1i mEqId))))
					(e2 `(sylc absurd ,(nel 1) (mpbird (Lsyl (!! xDoubleC y) anr) (orld (La1i mEqId)))))
					(d `(Lmpd (Lsyl (bi1i (!! xMemC y)) ,m2) (eord (exp ,e1) (exp ,e2)))))
				`(!! opsUse e0 (La1i (xSetN pZeroNat)) (Lmpd (La1i em) (eord (exp anr) (exp ,d))))))
		(def F local abp_rcZ ((z set) (dummy xc s0 h0 set)) class #"{xc | xc = z \/ E. s0 E. h0 z = pr s0 h0}")
		(theorem F abp_rcZAt ((z x set) (bound s0 h0 set)) #"x ec. abp_rcZ z <-> (x = z \/ E. s0 E. h0 z = pr s0 h0)"
			'(!! mBeta xc @ oreq1d @ Lsyl Teqeq1 (bi2i mSetEq)))
		(theorem F abp_rcZEx ((z s h set) (bound s0 h0 set))
			#"z = pr s h -> E. s0 E. h0 z = pr s0 h0"
			`(!! xPut s0 xSetS (!! xPut h0 xSetS
				(mEqTrd ,(fst 'anl) (sylc xPairEq (opsSym ,(snd 'anl)) (opsSym anr))))))
		(theorem F abp_rcZStep ((N Q D class) (z x y set) (bound s0 h0 s1 h1 e1 p1 r1 k1 u1 u2 set))
			#"x ec. abp_rcZ z -> iterEdge x y (abp_go N Q D) -> y ec. abp_rcZ z"
			(let* ((vs1 (fst (fst 'anr)))
					(arms `(Lmpd ,(ap '(bi1i (!! abp_rcZAt u1 u2)) (fst 'anl))
						(eord (exp ,(ap '(!! abp_rcZEx u1 u2) `(mEqTrd (opsSym anr) ,(sh 1 vs1)))) (exp anr)))))
				`(exp ,(drop (ap '(!! abp_goE s1 h1 e1 p1 r1 k1) 'anr) '(s1 h1 e1 p1 r1 k1)
					`(Lsyl (bi2i (!! abp_rcZAt u1 u2)) (orrd ,arms))))))
		(theorem F abp_rcSetOf ((N Q D A class) (a h set) (bound zz ii ww v0 w0 u1 u2 y1 y2 y3 y4 set))
			#"abp_goRun N Q D A a h -> xSet A"
			(let* ((zeq (fst (fst 'anr))) (weq (snd (fst 'anr))) (fold (snd 'anr))
					(zin `(Lsyl (bi2i (!! abp_rcZAt u1 u2)) (orld (La1i mEqId))))
					(step (ap 'abp_rcZStep (snd 'anl) 'anr))
					(reach `(Lsyl (!! xReach v0 w0 ,step) (iand (iand (La1i tru) ,zin) ,fold)))
					(set-of (λ (e) (ap '(!! abp_rcSetPr y1 y2 y3 y4) e)))
					(arm-a (set-of `(mEqTrd (mEqTrd (opsSym ,(sh 1 zeq)) (opsSym anr)) ,(sh 1 weq))))
					(arm-b (drop2 'anr '(u1 u2) (sh 1 zeq) (set-of '(mEqTrd (opsSym anl) anr)))))
				(with-dummies (t1 t2 t3 t4 t5 t6 t7 t8 t9 t10)
					(drop 'Lid '(zz ii ww)
						`(Lmpd ,(ap '(bi1i (!! abp_rcZAt u1 u2)) reach) (eord (exp ,arm-a) (exp ,arm-b)))))))
		(theorem F pub abp_rcxGo ((N Q D A class) (a h set))
			#"abp_goRun N Q D A a h -> abp_rcx A -> abp_rcx a"
			(with-dummies (t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20)
				`(exp ,(ap 'abp_rcGoS (ap 'abp_rcSetOf 'anl) 'anl 'anr))))
		))
