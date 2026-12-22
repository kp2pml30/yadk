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
					`(iand (mpbird (Lsyl abp_natC ,e) ,nx) (mpbird (Lsyl word_ltCongL ,e) ,(fst pr))))))))))
