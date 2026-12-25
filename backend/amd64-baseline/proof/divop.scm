# The quotient and the rest of 2 registers. The old rdx waits in the register of the result
(define-library (backend amd64-baseline proof divop)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) fst snd pth at up)
		(only (model amd64 mem sem) bkM-ne)
		(only (bootstrap sx lib context) tr mp* sym)
		(only (backend amd64-bootstrap proof sx lits) nat lt)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(only (backend amd64-baseline proof does) c-i c-p c-sets c-code raw)
		(only (backend amd64-baseline proof doesconst) octet rest)
		(only (backend amd64-baseline proof shiftop) two-lit)
		(only (backend amd64-baseline proof maskop) num8)
		(prefix (only (logic word lia) F) logic/word/lia:)
		(prefix (only (backend amd64-baseline proof mulop) F) backend/amd64-baseline/proof/mulop:))
	(export F kept has no-free reg named value mov8B)
	(begin
		(define F (unit "backend/amd64-baseline/proof/divop"))
		(import-unit F backend/amd64-baseline/proof/mulop:F)
		(import-unit F logic/word/lia:F)
		(define same '(La1i mEqId))
		(define (ands ps) (foldr (λ (p q) (if q (list 'iand p q) p)) #f ps))
		(define (cg f . ps) `(Lsyl ,f ,(ands ps)))
		(define (n k) `(La1i ,(nat k)))
		(define (ne a b) `(La1i ,(bkM-ne a b)))
		(define (binds rule vs e) (foldr (λ (v e) `(!! ,rule ,v ,e)) e vs))
		(define (cases-ex p xs body) `(Lmpd ,p (Lcom12 ,(binds 'eex xs `(Lcom12 (exp ,body))))))
		(define (put x p e) `(!! abl_put ,x (Lsyl abl_natSet ,p) ,e))
		(define (hc . path) `(Lsyl ,(apply pth path) hc))
		(define (flip p) `(mtd ,p (exp (opsSym anr))))

		# -- The instruction

		(def F abl_divOp ((R S B class) (dummy h l t set)) wff
			(string-append #"E. h E. l (((x_word h /\ x_word l) /\ E. t (a64_arith R t x_rax l /\ x_movEffect t S x_rdx h)) /\ "
				#"(paLT h B /\ pAdd (pMul (x_reg R x_rdx) word_mod64) (x_reg R x_rax) = pAdd (pMul l B) h))"))
		(theorem F abl_divOpI ((R S B class) (bound h l t set))
			(string-append #"((x_word h /\ x_word l) /\ E. t (a64_arith R t x_rax l /\ x_movEffect t S x_rdx h)) /\ "
				#"(paLT h B /\ pAdd (pMul (x_reg R x_rdx) word_mod64) (x_reg R x_rax) = pAdd (pMul l B) h) -> abl_divOp R S B")
			'(Lsyl (!! iex h) (!! iex l)))
		(theorem F abl_divBy ((R S B C class)) #"B = C -> (abl_divOp R S B <-> abl_divOp R S C)" '(:steps (by congr)))
		(theorem F abl_divSumBy ((X L H B C class)) #"B = C -> (paLT H B /\ X = pAdd (pMul L B) H <-> paLT H C /\ X = pAdd (pMul L C) H)" '(:steps (by congr)))
		(theorem F abl_twoDiv ((V P class)) #"a64_at V P mz x_rexW /\ a64_at V P u2 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 u1))))))) -> cpu_two V P u2 cpu_xC0 (Tb0 (Tb1 u1)) u1"
			(two-lit 192 6 1))
		(theorem F pub abl_goDiv ((G wff) (N X W class) (p r k set) (bound s s3 set) (hw #"G -> abl_atCode N W p k")
				(hc #"G -> a64_at W p u1 cpu_xF7 /\ cpu_two W p u2 cpu_xC0 (Tb0 (Tb1 u1)) u1")
				(hs #"G -> E. s3 abl_divOp r s3 (x_reg r u1)")
				(hx #"G /\ abl_divOp r s (x_reg r u1) -> abl_go N X (pAdd p (Tb1 u1)) s k"))
			#"G -> abl_go N X p r k"
			(let ((regs `(Lsyl (ax_mp ,(nat 192) abl_twoOne) (iand ,(pth 'anr 'anl 'anl 'anr) (Lsyl ,(hc 'anr) ,(pth 'anl 'anl))))))
				(with-dummies (t)
					`(!! abl_goKeep q s m q2 s2 m2 s3 hw (sylc pAddNat (Lsyl anr hw) ,(n 3)) hs
						(orld (orrd (orld (orrd ,(put 'g (n 6) (put 'b (n 1) `(Lmpd ,(at 3 1) (!! eximd h (!! eximd l (exp (iand
							(iand (iand (Lsyl ,(hc 'anl) ,(up 4)) (mpbird ,(cg 'congr_cpu_two same same same same (at 4 2) (at 4 3)) (Lsyl ,(hc 'anr) ,(up 4))))
								(iand ,same ,same))
							(iand ,(pth 'anr 'anl) (orrd (iand ,(at 4 2) (mpbird (Lsyl abl_divSumBy ,(cg 'congr_x_reg same (at 4 3))) ,(pth 'anr 'anr))))))))))))))))
						,(cases-ex `(Lmpd anr (Lsyl abl_regWideOf (iand (Lsyl hc anl) ,(ne 6 7)))) '(g b h l)
							`(iand ,(pth 'anr 'anl 'anr) (Lmpd ,(pth 'anr 'anr 'anr) (eord
								(exp (sylc absurd ,(ne 4 6) ,(tr '(opsSym (Lsyl anl anr)) `(Lsyl ,(fst regs) anl))))
								(exp (Lsyl (!! abl_divOpI h l t2) (iand (Lsyl ,(pth 'anr 'anr 'anl) anl)
									(mpbid (Lsyl abl_divSumBy ,(cg 'congr_x_reg same `(Lsyl ,(snd regs) anl))) (Lsyl anr anr)))))))))
						hx))))
		(theorem F abl_doDiv ((G wff) (N X V E L T J class) (r k set) (bound s s3 set)
				(hs #"G -> E. s3 abl_divOp r s3 (x_reg r u1)") (hx #"G /\ abl_divOp r s (x_reg r u1) -> abl_does N X V E L T J s k"))
			(string-append "G -> abl_does N X V E L T (ab_raw (sx_Cons (sx_B0 (sx_B0 (sx_B0 (sx_B1 (sx_B0 (sx_B0 (sx_B1 sx_Z)))))))"
				" (sx_Cons (sx_B1 (sx_B1 (sx_B1 (sx_B0 (sx_B1 (sx_B1 (sx_B1 (sx_B1 sx_Z))))))))"
				" (sx_Cons (sx_B1 (sx_B0 (sx_B0 (sx_B0 (sx_B1 (sx_B1 (sx_B1 (sx_B1 sx_Z)))))))) sx_Nil))) J) r k")
			(let* ((rw (raw 'abl_raw3)) (obs (fst rw)))
				`(!! abl_doesI i p (!! abl_goDiv s s3 ,c-code
					(iand ,(octet 1 (fst (snd obs)) (sxb-natv #xF7)) (Lsyl abl_twoDiv (iand ,(octet 0 (fst obs) (sxb-natv #x48)) ,(octet 2 (snd (snd obs)) (sxb-natv #xF1)))))
					(Lsyl hs anl)
					,(rest (n 3) (snd rw) same '(Lsyl hx (iand (Lsyl anl anl) anr)))))))

		# -- What it leaves

		(theorem F abl_movAt ((R S J V class) (bound i set)) #"x_movEffect R S J V /\ ~ i = J -> x_reg S i = x_reg R i" '(Lmpd anr (Lsyl (!! eal i) (Lsyl anr anl))))
		(theorem F abl_arithAt ((R S J V class) (bound i set)) #"a64_arith R S J V /\ (~ i = J /\ ~ i = x_flags) -> x_reg S i = x_reg R i"
			`(Lmpd ,(pth 'anr 'anr) (Lmpd ,(pth 'anr 'anl) (Lsyl (!! eal i) (Lsyl anr anl)))))
		# all but rax, rdx and the flags are the same
		(def F local abl_mid ((R S class) (dummy i set)) wff #"A. i ((~ i = mz /\ (~ i = u2 /\ ~ i = x_flags)) -> x_reg S i = x_reg R i)")
		(theorem F abl_notsOf ((I J class)) #"I = J -> (~ I = mz /\ (~ I = u2 /\ ~ I = x_flags) <-> ~ J = mz /\ (~ J = u2 /\ ~ J = x_flags))" '(:steps (by congr)))
		(theorem F abl_midAt ((R S I class) (bound i set)) #"abl_mid R S /\ (pNat I /\ (~ I = mz /\ (~ I = u2 /\ ~ I = x_flags))) -> x_reg S I = x_reg R I"
			`(!! opsUse i (Lsyl abl_natSet ,(pth 'anr 'anl)) ,(tr '(Lsyl abl_regOf (opsSym anr))
				`(Lmpd (mpbird (Lsyl abl_notsOf anr) (Lsyl ,(pth 'anr 'anr) anl)) (Lsyl (!! eal i) (Lsyl anl anl))) '(Lsyl abl_regOf anr))))
		(theorem F abl_midMov ((R S T V class) (bound i set)) #"abl_mid R S /\ x_movEffect S T mz V -> abl_mid R T"
			`(Lmpd anl (!! alimd i (exp (exp ,(tr `(Lsyl abl_movAt (iand (Lsyl anr ,(up 2)) ,(pth 'anr 'anl))) '(Lmpd anr (Lsyl anr anl))))))))
		(define left-by
			#"abl_mid R S /\ ((x_word (x_reg S mz) /\ x_word (x_reg S u2)) /\ (paLT (x_reg S u2) B /\ pAdd (pMul (x_reg R u2) word_mod64) (x_reg R mz) = pAdd (pMul (x_reg S mz) B) (x_reg S u2)))")
		(theorem F abl_divSteps ((R S B H L class) (t set) (bound i set))
			(string-append #"a64_arith R t x_rax L /\ x_movEffect t S x_rdx H -> (x_word H /\ x_word L) /\ "
				#"(paLT H B /\ pAdd (pMul (x_reg R x_rdx) word_mod64) (x_reg R x_rax) = pAdd (pMul L B) H) -> " left-by)
			(let* ((rem `(Lsyl abl_movHas ,(pth 'anl 'anr)))
					(quo (tr `(Lsyl abl_movKeep (iand ,(pth 'anl 'anr) (iand (La1i pZeroNat) ,(ne 0 2)))) `(Lsyl abl_arithHas ,(pth 'anl 'anl)))))
				`(exp (iand
					(!! ialda i ,(tr `(Lsyl abl_movAt (iand ,(pth 'anl 'anl 'anr) ,(pth 'anr 'anr 'anl)))
						`(Lsyl abl_arithAt (iand ,(pth 'anl 'anl 'anl) (iand ,(pth 'anr 'anl) ,(pth 'anr 'anr 'anr))))))
					(iand (iand (mpbird (Lsyl abl_wordIs ,quo) ,(pth 'anr 'anl 'anr)) (mpbird (Lsyl abl_wordIs ,rem) ,(pth 'anr 'anl 'anl)))
						(iand (mpbird (Lsyl word_ltCongL ,rem) ,(pth 'anr 'anr 'anl))
							,(tr (pth 'anr 'anr 'anr) (sym `(sylc pAddEq (sylc pMulEq ,quo ,same) ,rem)))))))))
		(theorem F abl_divOf ((R S B class) (bound h l t set)) (string-append "abl_divOp R S B -> " left-by)
			'(!! eex h (!! eex l (Lmpd (iand (Lsyl anl anl) anr) (Lsyl (!! eex t (!! abl_divSteps i)) (Lsyl anr anl))))))
		(theorem F abl_exDiv ((B L H class) (r set) (bound h l t s set))
			#"(x_word L /\ x_word H) /\ (paLT H B /\ pAdd (pMul L B) H = pAdd (pMul (x_reg r u2) word_mod64) (x_reg r mz)) -> E. s abl_divOp r s B"
			`(!! opsUse h (Lsyl abl_natSet ,(pth 'anl 'anr 'anl)) (!! opsUse l (Lsyl (Lsyl abl_natSet ,(pth 'anl 'anl 'anl)) anl)
				,(cases-ex `(La1i (ax_mp (iani (iani (xSetN pZeroNat) ,(bkM-ne 0 16)) xSetS) (!! abl_exArith j v t))) '(t)
					`(Lmpd (La1i (!! abp_movSet s xSetS (xSetN ,(nat 2)) xSetS)) (!! eximd s (exp (Lsyl (!! iex h) (Lsyl (!! iex l) (iand
						(iand (iand (mpbird (Lsyl abl_wordIs ,(at 4 1)) (Lsyl ,(pth 'anl 'anr) ,(up 4))) (mpbird (Lsyl abl_wordIs ,(at 4 2)) (Lsyl ,(pth 'anl 'anl) ,(up 4))))
							(Lsyl (!! iex t) (iand ,(at 4 3) anr)))
						(iand (mpbird (Lsyl word_ltCongL ,(at 4 1)) (Lsyl ,(pth 'anr 'anl) ,(up 4)))
							,(sym (tr `(sylc pAddEq (sylc pMulEq ,(at 4 2) ,same) ,(at 4 1)) `(Lsyl ,(pth 'anr 'anr) ,(up 4)))))))))))))))

		# -- The registers before it, from R, and after it

		(def F local abl_butRdx ((D R S class) (dummy i set)) wff #"A. i (~ abl_free i D -> ~ i = u2 -> x_reg S i = x_reg R i)")
		# J has the old rdx
		(def F local abl_saved ((J R S class)) wff #"(~ J = u2 -> x_reg S J = x_reg R u2) /\ abl_butRdx J R S")
		(def F local abl_setup ((J A B R S class)) wff
			#"((x_reg S mz = A /\ x_reg S u1 = B) /\ x_reg S u2 = mz) /\ abl_saved J R S")
		(define (kept mov k no) `(Lsyl abl_movKeep (iand ,mov (iand ,k ,no))))
		(define (has mov) `(Lsyl abl_movHas ,mov))
		# I is not the K-th of `abl_free`, from NOT that it is one
		(define (no-free not k) `(mtd ,not (exp ,(let loop ((k k)) (cond ((= k 0) '(orld anr)) ((= k 3) '(orrd (orrd (orrd anr)))) (else (list 'orrd (loop (- k 1)))))))))
		(theorem F abl_setupOf ((J A B R S T P Q class) (bound i set))
			(string-append #"(pNat J /\ (~ J = mz /\ ~ J = u1)) /\ ((x_movEffect R S u1 B /\ x_movEffect S T mz A) /\ (x_movEffect T P J (x_reg T u2) /\ x_movEffect P Q u2 mz))"
				" -> abl_setup J A B R Q")
			(let* ((m (λ (k d) `(Lsyl ,(apply pth (list-ref '((anr anl anl) (anr anl anr) (anr anr anl) (anr anr anr)) (- k 1))) ,(up d))))
					(j0 (pth 'anl 'anr 'anl)) (j1 (pth 'anl 'anr 'anr)) (moved (λ (k no) `(Lsyl abl_movAt (iand ,(m k 2) ,no)))) (not '(Lsyl anr anl)))
				`(iand (iand
						(iand ,(tr (kept (m 4 0) '(La1i pZeroNat) (ne 0 2)) (kept (m 3 0) '(La1i pZeroNat) (flip j0)) (has (m 2 0)))
							,(tr (kept (m 4 0) (n 1) (ne 1 2)) (kept (m 3 0) (n 1) (flip j1)) (kept (m 2 0) (n 1) (ne 1 0)) (has (m 1 0))))
						,(has (m 4 0)))
					(iand (exp ,(tr (kept (m 4 1) (pth 'anl 'anl 'anl) 'anr) (has (m 3 1)) (kept (m 2 1) (n 2) (ne 2 0)) (kept (m 1 1) (n 2) (ne 2 1))))
						(!! ialda i (exp ,(tr (moved 4 'anr) (moved 3 (no-free not 0)) (moved 2 (no-free not 1)) (moved 1 (no-free not 2)))))))))
		(theorem F abl_swapped ((J R S T P Q class) (bound i set))
			(string-append #"((pNat J /\ (~ J = mz /\ ~ J = x_flags)) /\ abl_saved J R S) /\ ((abl_mid S T /\ pNat (x_reg T mz)) /\ (x_movEffect T P u2 (x_reg T J) /\ x_movEffect P Q J (x_reg P mz)))"
				#" -> abl_spare J R Q /\ x_reg Q J = x_reg T mz")
			(let* ((g (λ (d . path) `(Lsyl ,(apply pth path) ,(up d)))) (nJ (λ (d) (g d 'anl 'anl 'anl))) (j0 (λ (d) (g d 'anl 'anl 'anr 'anl)))
					(m1 (λ (d) (g d 'anr 'anr 'anl))) (m2 (λ (d) (g d 'anr 'anr 'anr)))
					(rax (kept (m1 0) '(La1i pZeroNat) (ne 0 2))) (not '(Lsyl anr anl))
					# where i is rdx, J is not
					(j2 `(mtd ,(no-free not 0) (exp ,(tr '(Lsyl anr anl) '(opsSym anr))))))
				`(iand (Lsyl (bi2i (!! abl_spareIs i)) (iand
						(!! ialda i (casesda
							,(tr '(Lsyl abl_regOf anr) (kept (m2 2) (n 2) (flip j2)) (has (m1 2))
								`(Lsyl (!! abl_midAt i) (iand ,(g 2 'anr 'anl 'anl) (iand ,(nJ 2) (iand ,(j0 2) (iand ,j2 ,(g 2 'anl 'anl 'anr 'anr))))))
								`(Lmpd ,j2 ,(g 2 'anl 'anr 'anl)) '(Lsyl abl_regOf (opsSym anr)))
							,(tr `(Lsyl abl_movAt (iand ,(m2 2) ,(no-free not 0))) `(Lsyl abl_movAt (iand ,(m1 2) anr))
								`(Lmpd (iand ,(no-free not 1) (iand anr ,(no-free not 3))) (Lsyl (!! eal i) ,(g 2 'anr 'anl 'anl)))
								`(Lmpd anr (Lmpd ,not (Lsyl (!! eal i) ,(g 2 'anl 'anr 'anr)))))))
						(a1d (mpbird (Lsyl bNatCong ,(tr (kept (m2 0) '(La1i pZeroNat) (flip (j0 0))) rax)) ,(g 0 'anr 'anl 'anr)))))
					,(tr (has (m2 0)) rax))))

		# -- The numbers

		(theorem F abl_sumPart ((P Q H N class)) #"((pNat P /\ pNat Q) /\ (pNat H /\ pNat N)) /\ paLT (pAdd (pAdd P Q) H) N -> paLT Q N" (proof (by lia :cert ((0 1)))))
		(theorem F abl_quoBound ((Q B H N class) (bound d set)) #"((pNat Q /\ pNat B) /\ (pNat H /\ pNat N)) /\ (paLT H B /\ paLT (pAdd (pMul Q B) H) N) -> paLT Q N"
			(let* ((g (λ path `(Lsyl ,(apply pth path) anl))) (nq (g 'anl 'anl 'anl)) (nh (g 'anl 'anr 'anl)) (nd `(Lsyl indNatCv ,(pth 'anr 'anl))) (rest `(sylc pAddNat ,nh ,nd)))
				`(!! opsUse d ,(pth 'anr 'anl) (Lsyl abl_sumPart (iand (iand (iand (sylc pMulNat ,nq ,rest) ,nq) ,(g 'anl 'anr))
					(mpbid (Lsyl word_ltCongL (sylc pAddEq ,(tr `(sylc pMulEq ,same ,(tr (sym (pth 'anr 'anr)) `(DaddS1 ,nh ,nd))) `(sylc pMulS ,nq ,rest)) ,same)) ,(g 'anr 'anr)))))))
		(theorem F abl_noHigh ((P Q A class)) #"pNat A /\ (P = mz /\ Q = A) -> pAdd (pMul P word_mod64) Q = A"
			(tr `(sylc pAddEq ,(tr `(sylc pMulEq ,(pth 'anr 'anl) ,same) `(Dmul01 ,(n (expt 2 64)))) ,(pth 'anr 'anr)) '(Dadd01 anl)))
		(define words (list (pth 'anl 'anl) (pth 'anl 'anr) (pth 'anr 'anl 'anl) (pth 'anr 'anl 'anr)))
		(define (word k) (list-ref words k))
		(theorem F abl_quoIs ((A B U Q H class) (bound r s set)) #"(pNat B /\ pNat U) /\ ((pNat Q /\ pNat H) /\ (word_div A B U /\ (paLT H B /\ A = pAdd (pMul Q B) H))) -> Q = U"
			(mp* '(!! abp_divUniq r s) (word 0) (word 2) (word 1) (mp* '(!! abp_divI r) (word 3) (pth 'anr 'anr 'anr 'anl) (sym (pth 'anr 'anr 'anr 'anr))) (pth 'anr 'anr 'anl)))
		(theorem F abl_quoI ((A B H class) (bound q set)) #"finiteNat q /\ pAdd (pMul q B) H = A -> paQuo A B H" '(!! iex q))
		(theorem F abl_restIs ((A B U Q H class) (bound q set)) #"(pNat B /\ pNat U) /\ ((pNat Q /\ pNat H) /\ (paRem A B U /\ (paLT H B /\ A = pAdd (pMul Q B) H))) -> H = U"
			(mp* 'word_remUnique (word 0) (word 3) (word 1)
				`(iand ,(pth 'anr 'anr 'anr 'anl) (!! opsUseNat q ,(word 2) (Lsyl (!! abl_quoI q) (iand (Lsyl anl anr)
					,(tr `(sylc pAddEq (sylc pMulEq (Lsyl anr anr) ,same) ,same) (sym `(Lsyl ,(pth 'anr 'anr 'anr 'anr) anl)))))))
				(pth 'anr 'anr 'anl)))

		# -- The code

		(define (h d . path) `(Lsyl (Lsyl ,(apply pth path) hr) ,(up d)))
		(define (reg k) (fst (num8 k)))
		(theorem F abl_movBy ((R S J K V W class)) #"J = K /\ V = W -> (x_movEffect R S J V <-> x_movEffect R S K W)" '(:steps (by congr)))
		# the effect P with the registers' numbers as terms: the target J and the value V
		(define (named j v p) `(mpbid (Lsyl abl_movBy (iand ,j ,v)) ,p))
		(define (value k) (cg 'congr_x_reg same (sxb-natv k)))
		(define (not-j k p) `(Lsyl ,(pth 'anr 'anl k) ,p))
		(define mov8B "(bl_rr (sx_B1 (sx_B1 (sx_B0 (sx_B1 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z))))))))")
		(define div "(ab_raw (sx_Cons (sx_B0 (sx_B0 (sx_B0 (sx_B1 (sx_B0 (sx_B0 (sx_B1 sx_Z))))))) (sx_Cons (sx_B1 (sx_B1 (sx_B1 (sx_B0 (sx_B1 (sx_B1 (sx_B1 (sx_B1 sx_Z)))))))) (sx_Cons (sx_B1 (sx_B0 (sx_B0 (sx_B0 (sx_B1 (sx_B1 (sx_B1 (sx_B1 sx_Z)))))))) sx_Nil)))")
		(theorem F abl_doDivide ((G wff) (N X V E L T Q D Y Z A B U H J class) (r k set) (bound d s set)
				(hr #"G -> (abl_clear Q D /\ (abl_has L Q r k Y A /\ abl_has L Q r k Z B)) /\ sx_isNat Y")
				(hu #"G -> (x_word U /\ x_word H) /\ (paLT H B /\ pAdd (pMul U B) H = A)")
				(hx #"G /\ (abl_setup (natv D) A B r d /\ abl_divOp d s B) -> abl_does N X V E L T J s k"))
			(string-append "G -> abl_does N X V E L T (bl_mov Q (sx_B1 sx_Z) Z (bl_mov Q sx_Z Y " mov8B " D (sx_B0 (sx_B1 sx_Z)) (bl_const (sx_B0 (sx_B1 sx_Z)) sx_Z " div " J))))) r k")
			(let* ((home (λ (d) (h d 'anl 'anl 'anl))) (d (λ (k) `(Lsyl anl ,(home k)))) (word (λ (k side) (h k 'anl 'anr side 'anl))) (hu4 (λ path `(Lsyl (Lsyl ,(apply pth path) hu) ,(up 4))))
					(moved `(Lsyl abl_spareMov (iand (iand (orrd (orrd (orld ,(sxb-natv 1)))) (Lsyl anl ,(word 1 'anr))) anr)))
					(setup `(Lsyl (!! abl_setupOf i) (iand (iand (Lsyl natvNat (Lsyl anl ,(d 4))) (Lsyl ,(pth 'anr 'anl) ,(home 4)))
						(iand (iand ,(named (sxb-natv 1) same (at 4 1)) ,(named (sxb-natv 0) same (at 4 2)))
							(iand ,(named same (value 2) (at 4 3)) ,(named (sxb-natv 2) (sxb-natv 0) (at 4 4)))))))
					(setup-at (λ path `(Lsyl ,(apply pth path) ,setup))) (by-b `(Lsyl abl_divBy ,(setup-at 'anl 'anl 'anr))))
				`(!! abl_doOpMov a (iand ,(reg 1) (Lsyl ,(pth 'anl 'anr 'anr) hr))
					(!! abl_doOpMov b (iand ,(reg 0) (Lsyl abl_hasSpare (iand (iand ,(h 1 'anl 'anl) ,(h 1 'anr)) (iand ,moved ,(h 1 'anl 'anr 'anl)))))
						(!! abl_doMov c (iand ,(d 2) ,(reg 2))
							(!! abl_doConst d (iand ,(reg 2) (iand (La1i ,(sxb-isnat 0)) (mpbird (Lsyl word_ltCongL ,(sxb-natv 0)) (La1i ,(lt 0 (expt 2 64))))))
								(!! abl_doDiv s s3
									(mpbird (!! exeqd s3 ,by-b) (Lsyl (!! abl_exDiv h l t s3) (iand ,(hu4 'anl) (iand ,(hu4 'anr 'anl)
										,(tr (hu4 'anr 'anr) (sym `(Lsyl abl_noHigh (iand (Lsyl anl ,(word 4 'anl)) (iand ,(setup-at 'anl 'anr) ,(setup-at 'anl 'anl 'anl))))))))))
									(Lsyl hx (iand ,(up 5) (iand (Lsyl ,setup anl) (mpbid (Lsyl ,by-b anl) anr)))))))))))
		(theorem F abl_doSwap ((G wff) (N X V E L T Q D J class) (r d t k set) (bound m set)
				(hr #"G -> (abl_clear Q D /\ abl_saved (natv D) r d) /\ (abl_mid d t /\ pNat (x_reg t mz))")
				(hx #"G /\ (abl_spare (natv D) r m /\ x_reg m (natv D) = x_reg t mz) -> abl_does N X V E L T J m k"))
			(string-append "G -> abl_does N X V E L T " mov8B " (sx_B0 (sx_B1 sx_Z)) D " mov8B " D sx_Z J)) t k")
			(let ((home (λ (d) (h d 'anl 'anl 'anl))))
				`(!! abl_doMov u (iand ,(reg 2) (Lsyl anl ,(home 0)))
					(!! abl_doMov m (iand (Lsyl anl ,(home 1)) ,(reg 0))
						(Lsyl hx (iand ,(up 2) (Lsyl (!! abl_swapped i) (iand
							(iand (iand (Lsyl natvNat (Lsyl anl (Lsyl anl ,(home 2)))) (iand (Lsyl ,(pth 'anr 'anl 'anl) ,(home 2)) (Lsyl abl_numFlags (Lsyl anl ,(home 2))))) ,(h 2 'anl 'anr))
							(iand ,(h 2 'anr) (iand ,(named (sxb-natv 2) same (at 2 1)) ,(named same (value 0) (at 2 2))))))))))))

		# the context G /\ (r /\ _) of what the division says, and in it what the registers have after the instruction
		(define (wide . path) `(Lsyl (Lsyl ,(apply pth path) hr) anl))
		(define (left d . path) `(Lsyl ,(apply pth path) (Lsyl (!! abl_divOf h l i) (Lsyl ,(pth 'anr 'anr) ,(up d)))))
		(define (start d . path) `(Lsyl ,(apply pth path) (Lsyl ,(pth 'anr 'anl) ,(up d))))
		(define (sum d) `(iand ,(left d 'anr 'anr 'anl) ,(tr (sym `(Lsyl abl_noHigh (iand (Lsyl ,(wide 'anl 'anr 'anl 'anl 'anl) (Lsyl anl ,(up d))) (iand ,(start d 'anl 'anr) ,(start d 'anl 'anl 'anl))))) (left d 'anr 'anr 'anr))))
		(define (result lemma d)
			`(Lsyl ,lemma (iand (iand (Lsyl ,(wide 'anl 'anr 'anr 'anl 'anl) (Lsyl anl ,(up d))) (Lsyl ,(wide 'anr 'anr 'anl) (Lsyl anl ,(up d))))
				(iand (iand ,(left d 'anr 'anl 'anl 'anl) ,(left d 'anr 'anl 'anr 'anl)) (iand (Lsyl (Lsyl hu anl) (Lsyl anl ,(up d))) ,(sum d))))))
		(theorem F pub abl_toDivu ((G wff) (N X V E L T Q D Y Z A B U class) (r k set) (bound m set)
				(hr #"G -> (abl_clear Q D /\ (abl_has L Q r k Y A /\ abl_has L Q r k Z B)) /\ (sx_isNat Y /\ x_word U)")
				(hu #"G -> word_div A B U")
				(hx #"G /\ (abl_spare (natv D) r m /\ x_reg m (natv D) = U) -> abl_does N X V E L T sx_Nil m k"))
			#"G -> abl_does N X V E L T (bl_to Q D (sx_bDivu Y Z)) r k"
			`(mpbird (Lsyl abl_doesOf (La1i abl_toIsDivu)) ,(cases-ex 'hu '(q)
				(let ((nq `(Lsyl indNatCv ,(pth 'anr 'anl 'anl))) (lt (pth 'anr 'anl 'anr)))
					`(!! abl_doDivide d s (iand ,(wide 'anl) ,(wide 'anr 'anl))
						(iand (iand ,(wide 'anr 'anr) (iand ,nq ,(mp* 'ordTrans nq lt (wide 'anl 'anr 'anr 'anl 'anr)))) (iand ,lt ,(pth 'anr 'anr)))
						(!! abl_doSwap m (iand (iand (Lsyl ,(wide 'anl 'anl) anl) (Lsyl anr (Lsyl anl anr))) (iand ,(left 0 'anl) ,(left 0 'anr 'anl 'anl 'anl)))
							(Lsyl hx (iand (Lsyl anl (Lsyl anl anl)) (iand (Lsyl anl anr) ,(tr '(Lsyl anr anr) (result '(!! abl_quoIs h l) 1)))))))))))
		(theorem F pub abl_toRemu ((G wff) (N X V E L T Q D Y Z A B U class) (r k set) (bound m set)
				(hr #"G -> (abl_clear Q D /\ (abl_has L Q r k Y A /\ abl_has L Q r k Z B)) /\ (sx_isNat Y /\ x_word U)")
				(hu #"G -> paRem A B U")
				(hx #"G /\ (abl_spare (natv D) r m /\ x_reg m (natv D) = U) -> abl_does N X V E L T sx_Nil m k"))
			#"G -> abl_does N X V E L T (bl_to Q D (sx_bRemu Y Z)) r k"
			`(mpbird (Lsyl abl_doesOf (La1i abl_toIsRemu)) ,(cases-ex '(Lsyl anr hu) '(q)
				(let* ((nq `(Lsyl indNatCv (Lsyl anl anr))) (lt '(Lsyl (Lsyl anl hu) anl)) (mov (λ (d) (named (sxb-natv 0) (value 2) (at d 1)))) (rax (λ (d) (has (mov d)))))
					`(!! abl_doDivide d s (iand ,(wide 'anl) ,(wide 'anr 'anl))
						(iand (iand (iand ,nq (Lsyl (!! abl_quoBound i) (iand (iand (iand ,nq ,(wide 'anl 'anr 'anr 'anl 'anl)) (iand ,(wide 'anr 'anr 'anl) ,(n (expt 2 64))))
								(iand ,lt (mpbird (Lsyl word_ltCongL (Lsyl anr anr)) ,(wide 'anl 'anr 'anl 'anl 'anr)))))) ,(wide 'anr 'anr)) (iand ,lt (Lsyl anr anr)))
						(!! abl_doMov t (iand ,(reg 0) ,(reg 2))
							(!! abl_doSwap m (iand (iand (Lsyl ,(wide 'anl 'anl) ,(up 2)) (Lsyl ,(pth 'anr 'anl 'anr) anl))
									(iand (Lsyl (!! abl_midMov i) (iand ,(left 1 'anl) ,(mov 1))) (mpbird (Lsyl bNatCong ,(rax 1)) ,(left 1 'anr 'anl 'anr 'anl))))
								(Lsyl hx (iand (Lsyl anl ,(up 3)) (iand (Lsyl anl anr) ,(tr '(Lsyl anr anr) (rax 2) (result '(!! abl_restIs h) 2))))))))))))
))
