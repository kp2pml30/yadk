# What the ELF does within the code of a comparison: each step from a state of the op, and the result after its last
(define-library (backend amd64-bootstrap proof opcmp)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-add bkM-lt bkM-ne)
		(prefix (only (backend amd64-bootstrap proof opadd) F) backend/amd64-bootstrap/proof/opadd:)
		(prefix (only (backend amd64-bootstrap proof steps) F) backend/amd64-bootstrap/proof/steps:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/opcmp"))
		(import-unit F backend/amd64-bootstrap/proof/opadd:F)
		(import-unit F backend/amd64-bootstrap/proof/steps:F)
		# a context is G /\ P1 /\ ... /\ Pd: `(at d i)` proves Pi, `(up d)` G
		(define (up k) (if (= k 1) 'anl (list 'Lsyl (up (- k 1)) 'anl)))
		(define (at d i) (if (= d i) 'anr (list 'Lsyl 'anr (up (- d i)))))
		(define (fst x) (list 'Lsyl 'anl x))
		(define (snd x) (list 'Lsyl 'anr x))
		(define same '(La1i mEqId))
		(define (nat n) `(La1i ,(bkM-nat n)))
		(define (exps n e) (if (= n 0) e `(exp ,(exps (- n 1) e))))
		# CTX -> E. VS M -> Q by K at CTX /\ M, VS not in CTX or Q
		(define (cases vs k) `(Lcom12 ,(foldr (λ (v e) `(!! eex ,v ,e)) `(Lcom12 (exp ,k)) vs)))
		# CTX -> E. VS M -> E. VS Q by K at CTX /\ M
		(define (under vs k) (foldr (λ (v e) `(!! eximd ,v ,e)) `(exp ,k) vs))
		# CTX -> E. VS M by PATH, then Q at CTX /\ M by K, VS not in Q
		(define (drop path vs k) `(Lmpd ,path (Lcom12 ,(foldr (λ (v e) `(!! eex ,v ,e)) `(Lcom12 (exp ,k)) vs))))
		# the predecessor of a natural successor is a natural
		(theorem F abp_msNat ((bound x n i set)) #"pNat (ms x) -> pNat x"
			(let ((zs `(!! iald i @ bitrd (La1i (bicom mMember)) @ bitrd (Lsyl (!! eal i) ,(snd 'anr)) (La1i mSuccBit))))
				`(!! opsUseNat n Lid @ Lsyl indNatCv (sylc finitePred ,zs ,(fst 'anr)))))
		# the remainder by a nonzero natural is a natural
		(theorem F abp_remNat ((T M class) (bound x d n1 i1 set)) #"pNat M -> ~ M = mz -> paRem T M x -> pNat x"
			(let* ((fd (fst (at 3 3))) (ed (snd (at 3 3)))
					(nz `(mpbird (noteqd (Lsyl Teqeq1 ,ed)) ,(at 3 1)))
					(npa `(mpbird (Lsyl abp_natC ,ed) ,(up 3))))
				`(exp @ exp @ !! opsUse d ,(fst (at 2 2)) @
					Lsyl (!! abp_msNat x n1 i1) @ Lmpd ,npa @ sylc pAddNatL ,nz (Lsyl indNatCv ,fd))))
		(define (reg-ne a b) `(La1i ,(bkM-ne a b)))
		(define (reg-set n) `(xSetN ,(bkM-nat n)))
		(define (kept n ne fr) `(Lmpd ,ne (Lsyl (abp_regKeep ,(reg-set n)) ,fr)))
		(theorem F abp_cmpRaxE ((R S A B class) (bound f set))
			#"E. f (cpu_cmpFlags f A B /\ x_movEffect R S x_flags f) -> x_reg S x_rax = x_reg R x_rax"
			(with-dummies (j) `(!! eex f ,(kept 0 (reg-ne 0 16) '(Lsyl anr anr)))))
		# CMP keeps rax
		(theorem F abp_cmpKeep ((V P R K N S K2 class) (bound a x d f set))
			#"abp_cCmp V P -> cpu_ins V P R K N S K2 -> x_reg S x_rax = x_reg R x_rax"
			`(exp ,(drop `(sylc (!! abp_cmpCell a x d f) ,(up 1) ,(at 1 1)) '(a x d)
				`(Lsyl (!! abp_cmpRaxE f) ,(fst (snd (snd 'anr)))))))
		# MOVZX of al gives a natural below 256
		(theorem F abp_movzxNat ((V P R K N S K2 class) (bound x d1 n1 i1 set))
			#"abp_cMovzx V P -> cpu_ins V P R K N S K2 -> pNat (x_reg S x_rax) /\ paLT (x_reg S x_rax) word_mod8"
			(let* ((e (fst (fst (snd 'anr)))) (pr (snd (snd 'anr)))
					(nx `(Lmpd ,pr (Lmpd ,(reg-ne 256 0) (Lsyl (!! abp_remNat x d1 n1 i1) (La1i word_mod8Nat))))))
				(with-dummies (j j2) `(exp ,(drop `(sylc (!! abp_movzxAl x) ,(up 1) ,(at 1 1)) '(x)
					`(iand (mpbird (Lsyl abp_natC ,e) ,nx) (mpbird (Lsyl word_ltCongL ,e) ,(fst pr))))))))
		(define (ap f a . bs) (fold (λ (acc b) `(Lmpd ,b ,acc)) `(Lsyl ,f ,a) bs))
		# the remainder `R` of `T` by `M`, from its quotient `Q`
		(theorem F abp_remMk ((Q M R T class) (bound n set))
			#"pNat Q -> pAdd (pMul Q M) R = T -> paLT R M -> paRem T M R"
			`(exp (exp (iand ,(at 2 2) (!! opsUseNat n ,(up 2)
				(Lsyl (!! iex n) (iand ,(fst 'anr) (mEqTrd (sylc pAddEq (sylc pMulEq ,(snd 'anr) ,same) ,same) ,(at 3 1)))))))))
		# the bit of a number is not both 0 and 1
		(theorem F abp_bitUniq ((F P class))
			#"pNat P -> cpu_bit F P u1 -> cpu_bit F P mz -> u1 = mz"
			(let* ((nq1(fst (fst (at 4 3)))) (nq2 (fst (fst (at 4 4))))
					(wit (λ (i s) (let ((m (at 5 i)) (f (at 5 5)))
						`(Lmpd ,(fst (snd (fst (at 4 i)))) (!! eximd ,s (exp (iand (iand ,(fst f)
							(mpbird (Lsyl word_ltCongL ,(snd f)) ,(snd (snd (fst m)))))
								(mEqTrd (Lsyl Taddeq2 ,(snd f)) (opsSym ,(snd m))))))))))
					(nQ1 `(sylc pAddNat (sylc pMulNat ,(nat 2) ,nq1) ,(nat 1)))
					(nQ2 `(sylc pAddNat (sylc pMulNat ,(nat 2) ,nq2) (La1i pZeroNat)))
					(qr `(!! word_quoUniqueD s1 s2 ,(up 4) ,nQ1 ,nQ2 ,(wit 3 's1) ,(wit 4 's2)))
					(rem1 (ap '(!! abp_remMk n1) nq1 `(Lsyl Taddeq1 (Dmulcom ,nq1 ,(nat 2))) `(La1i ,(bkM-lt 1 2))))
					(rem2 (ap '(!! abp_remMk n2) nq2 `(mEqTrd (Lsyl Taddeq1 (Dmulcom ,nq2 ,(nat 2))) (opsSym ,qr)) `(La1i ,(bkM-lt 0 2))))
					(body (ap 'word_remUnique (nat 2) (nat 1) '(La1i pZeroNat) rem1 rem2)))
				`(exp (exp ,(drop (at 2 1) '(q1 r1) (drop (at 3 2) '(q2 r2) body))))))
		(theorem F abp_bitNat ((B class)) #"(B = mz \/ B = u1) -> pNat B"
			`(eori (mpbird (Lsyl bNatCong Lid) (La1i pZeroNat)) (mpbird (Lsyl bNatCong Lid) (La1i ,(bkM-nat 1)))))
		(theorem F abp_bitLt ((B class)) #"(B = mz \/ B = u1) -> paLT B word_mod8"
			`(eori (mpbird (Lsyl word_ltCongL Lid) (La1i ,(bkM-lt 0 256))) (mpbird (Lsyl word_ltCongL Lid) (La1i ,(bkM-lt 1 256)))))
		# SETcc leaves a number in the register
		(theorem F abp_lowNat ((R S J B class))
			#"cpu_low8 R S J B -> (B = mz \/ B = u1) -> pNat (x_reg S J)"
			(with-dummies (j) `(exp ,(drop (up 1) '(q o) `(mpbird (Lsyl abp_natC ,(fst (snd (at 2 2))))
				(sylc pAddNat (sylc pMulNat ,(fst (fst (fst (at 2 2)))) (La1i word_mod8Nat)) (Lsyl abp_bitNat ,(at 2 1))))))))
		# and the remainder of that by 256 is the bit
		(theorem F abp_lowRem ((R S J B Z class))
			#"cpu_low8 R S J B -> (B = mz \/ B = u1) -> paRem (x_reg S J) word_mod8 Z -> pNat Z -> Z = B"
			(let* ((m (at 4 4))
					(rem (ap '(!! abp_remMk n) (fst (fst (fst m))) `(opsSym ,(fst (snd m))) `(Lsyl abp_bitLt ,(at 4 1)))))
				(with-dummies (j) `(exp (exp (exp ,(drop (up 3) '(q o) (ap 'word_remUnique '(La1i word_mod8Nat) (at 4 3) `(Lsyl abp_bitNat ,(at 4 1)) (at 4 2) rem))))))))
		(define (bit-as d lit e) `(mpbird (Lsyl congr_cpu_bit (iand ,same (iand ,same (opsSym ,e)))) ,(at d 1)))
		# the bit that is 1 is `B`, where `B` is a bit, and the same for 0
		(theorem F abp_bitU1 ((F P B class))
			#"pNat P -> cpu_bit F P B -> (B = mz \/ B = u1) -> cpu_bit F P u1 -> B = u1"
			`(exp (exp (exp (Lmpd ,(at 3 2) (eord
				(exp (mEqTrd ,(at 4 4) (opsSym ,(ap 'abp_bitUniq (up 4) (at 4 3) (bit-as 4 0 (at 4 4))))))
				(exp ,(at 4 4))))))))
		(theorem F abp_bitU0 ((F P B class))
			#"pNat P -> cpu_bit F P B -> (B = mz \/ B = u1) -> cpu_bit F P mz -> B = mz"
			`(exp (exp (exp (Lmpd ,(at 3 2) (eord
				(exp ,(at 4 4))
				(exp (mEqTrd ,(at 4 4) ,(ap 'abp_bitUniq (up 4) (bit-as 4 1 (at 4 4)) (at 4 3))))))))))
		# the flags of a CMP say that ZF is `A = C`, and the bit of ZF that SETE reads is 1 just then
		(theorem F abp_eqBit ((F A C B class))
			#"cpu_cmpFlags F A C -> cpu_bit F u40 B -> (B = mz \/ B = u1) -> A = C /\ B = u1 \/ ~ A = C /\ B = mz"
			`(exp (exp (Lmpd ,(snd (snd (up 2))) (eord
				(exp (orld (iand ,(fst (at 3 3)) ,(ap 'abp_bitU1 (nat 64) (at 3 1) (at 3 2) (snd (at 3 3))))))
				(exp (orrd (iand ,(fst (at 3 3)) ,(ap 'abp_bitU0 (nat 64) (at 3 1) (at 3 2) (snd (at 3 3)))))))))))
		(theorem F abp_ltBit ((F A C B class))
			#"cpu_cmpFlags F A C -> cpu_bit F u1 B -> (B = mz \/ B = u1) -> paLT A C /\ B = u1 \/ ~ paLT A C /\ B = mz"
			`(exp (exp (Lmpd ,(fst (snd (up 2))) (eord
				(exp (orld (iand ,(fst (at 3 3)) ,(ap 'abp_bitU1 (nat 1) (at 3 1) (at 3 2) (snd (at 3 3))))))
				(exp (orrd (iand ,(fst (at 3 3)) ,(ap 'abp_bitU0 (nat 1) (at 3 1) (at 3 2) (snd (at 3 3)))))))))))
		(define (ld m k e) `(mpbid (Lsyl congr_mem_raw_loadRel (iand ,m (iand ,same (iand ,same ,e)))) ,k))
		# the values of the 2 cells are the numbers that CMP compared
		(theorem F abp_cmpVal ((K M1 Y Z V0 FL class) (bound t x y set))
			#"mem_raw_loadRel K (abp_cell Y) u8 V0 -> M1 = K -> E. t (mem_raw_loadRel M1 (abp_cell Z) u8 t /\ cpu_cmpFlags FL V0 t) -> E. x E. y ((mem_raw_loadRel K (abp_cell Y) u8 x /\ mem_raw_loadRel K (abp_cell Z) u8 y) /\ cpu_cmpFlags FL x y)"
			(let* ((ex (at 4 3)) (ey (at 4 4)) (v (at 4 2))
					(k4 `(iand (iand ,(ld same (up 4) `(opsSym ,ex)) ,(ld (at 4 1) (fst v) `(opsSym ,ey)))
						(mpbid (Lsyl congr_cpu_cmpFlags (iand ,same (iand (opsSym ,ex) (opsSym ,ey)))) ,(snd v)))))
				`(exp ,(cases '(t) `(Lmpd (Lsyl (!! abp_natEx x) ,(fst (snd (fst (snd (up 2))))))
					(!! eximd x @ exp @ !! xPut y xSetS ,k4))))))
		# SETcc and MOVZX of the flags of CMP put the bit of the comparison in the cell
		(define (fin-proof lem)
			(let* ((c (at 7 7))
					(cell (ld same (at 7 6) `(mEqTrd ,(ap 'abp_lowRem (at 7 3) (at 7 2) (at 7 4) (at 7 5)) ,(snd c)))))
				(exps 6 `(Lmpd ,(ap lem (up 6) (at 6 1) (at 6 2))
					(eord (exp (orld (iand ,(fst c) ,cell))) (exp (orrd (iand ,(fst c) ,cell))))))))
		(theorem F abp_eqFin ((FL x y R S K2 X Z class) (b set))
			#"cpu_cmpFlags FL x y -> cpu_bit FL u40 b -> (b = mz \/ b = u1) -> cpu_low8 R S x_rax b -> paRem (x_reg S x_rax) word_mod8 Z -> pNat Z -> mem_raw_loadRel K2 (abp_cell X) u8 Z -> x = y /\ mem_raw_loadRel K2 (abp_cell X) u8 u1 \/ ~ x = y /\ mem_raw_loadRel K2 (abp_cell X) u8 mz"
			(fin-proof 'abp_eqBit))
		(theorem F abp_ltFin ((FL x y R S K2 X Z class) (b set))
			#"cpu_cmpFlags FL x y -> cpu_bit FL u1 b -> (b = mz \/ b = u1) -> cpu_low8 R S x_rax b -> paRem (x_reg S x_rax) word_mod8 Z -> pNat Z -> mem_raw_loadRel K2 (abp_cell X) u8 Z -> paLT x y /\ mem_raw_loadRel K2 (abp_cell X) u8 u1 \/ ~ paLT x y /\ mem_raw_loadRel K2 (abp_cell X) u8 mz"
			(fin-proof 'abp_ltBit))))
