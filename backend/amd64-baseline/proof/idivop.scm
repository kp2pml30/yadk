# The quotient and the rest of 2 numbers with a sign, by CQO and IDIV
(define-library (backend amd64-baseline proof idivop)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) fst snd pth at up)
		(only (model amd64 mem sem) bkM-ne)
		(only (bootstrap sx lib context) tr mp* sym)
		(only (backend amd64-bootstrap proof sx lits) nat lt suc)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(only (backend amd64-baseline proof does) c-code raw)
		(only (backend amd64-baseline proof doesconst) octet rest)
		(only (backend amd64-baseline proof shiftop) two-lit)
		(only (backend amd64-baseline proof divop) kept has no-free reg named value mov8B)
		(prefix (only (backend amd64-baseline proof idivs) F) backend/amd64-baseline/proof/idivs:)
		(prefix (only (backend amd64-baseline proof sxop) F) backend/amd64-baseline/proof/sxop:)
		(prefix (only (backend amd64-baseline proof split) F) backend/amd64-baseline/proof/split:)
		(prefix (only (backend amd64-baseline proof divop) F) backend/amd64-baseline/proof/divop:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/idivop"))
		(import-unit F backend/amd64-baseline/proof/idivs:F)
		(import-unit F backend/amd64-baseline/proof/sxop:F)
		(import-unit F backend/amd64-baseline/proof/split:F)
		(import-unit F backend/amd64-baseline/proof/divop:F)
		(define same '(La1i mEqId))
		(define (st . xs) (apply string-append xs))
		(define (ands ps) (foldr (λ (p q) (if q (list 'iand p q) p)) #f ps))
		(define (cg f . ps) `(Lsyl ,f ,(ands ps)))
		(define (n k) `(La1i ,(nat k)))
		(define (ne a b) `(La1i ,(bkM-ne a b)))
		(define (binds rule vs e) (foldr (λ (v e) `(!! ,rule ,v ,e)) e vs))
		(define (cases-ex p xs body) `(Lmpd ,p (Lcom12 ,(binds 'eex xs `(Lcom12 (exp ,body))))))
		(define (exs xs p) (foldr (λ (x e) `(Lsyl (!! iex ,x) ,e)) p xs))
		(define (put x p e) `(!! abl_put ,x (Lsyl abl_natSet ,p) ,e))
		(define (hc . path) `(Lsyl ,(apply pth path) hc))
		(define (h d . path) `(Lsyl (Lsyl ,(apply pth path) hr) ,(up d)))
		(define (flip p) `(mtd ,p (exp (opsSym anr))))
		(define zero '(La1i pZeroNat))

		# -- CQO

		(def F abl_cqoOp ((R S class) (dummy y set)) wff #"E. y (abl_fills (x_reg R x_rax) y /\ x_movEffect R S x_rdx y)")
		(theorem F abl_cqoOpI ((R S class) (bound y set)) #"abl_fills (x_reg R x_rax) y /\ x_movEffect R S x_rdx y -> abl_cqoOp R S" '(!! iex y))
		(theorem F pub abl_goCqo ((G wff) (N X W class) (p r k set) (bound s s3 set) (hw #"G -> abl_atCode N W p k")
				(hc #"G -> a64_at W p mz x_rexW /\ a64_at W p u1 cpu_x99") (hs #"G -> E. s3 abl_cqoOp r s3")
				(hx #"G /\ abl_cqoOp r s -> abl_go N X (pAdd p u2) s k"))
			#"G -> abl_go N X p r k"
			`(!! abl_goKeep q s m q2 s2 m2 s3 hw (sylc pAddNat (Lsyl anr hw) ,(n 2)) hs
				(orrd (orrd (orrd (orld (Lmpd anr (!! eximd y (exp (iand (Lsyl hc ,(up 2)) (iand anr (iand ,same ,same))))))))))
				,(cases-ex '(Lmpd anr (Lsyl abl_cqoOf (Lsyl hc anl))) '(y) `(iand ,(pth 'anr 'anr 'anr) (Lsyl (!! abl_cqoOpI y) ,(pth 'anr 'anr 'anl))))
				hx))
		(theorem F abl_exFill ((A class) (bound y set)) #"T. -> E. y abl_fills A y"
			`(casesd
				(exp ,(put 'y (n (- (expt 2 64) 1)) `(orrd (iand (Lsyl anr anl) (mEqTrd (Lsyl Tsuceq anr) (La1i ,(suc (- (expt 2 64) 1))))))))
				(exp ,(put 'y zero '(orld (iand (Lsyl anr anl) anr))))))
		(theorem F abl_exCqo ((r set) (bound y s set)) #"T. -> E. s abl_cqoOp r s"
			(cases-ex '(!! abl_exFill y) '(y) `(Lmpd (La1i (!! abp_movSet s xSetS (xSetN ,(nat 2)) xSetS)) (!! eximd s (exp (Lsyl (!! abl_cqoOpI y) (iand (Lsyl anr anl) anr)))))))

		# -- IDIV

		(define by-l #"E. t (a64_arith R t x_rax l /\ x_movEffect t S x_rdx h)")
		(def F abl_idivOp ((R S B class) (dummy h l t set)) wff (st "E. h E. l (abl_idivs (x_reg R x_rdx) (x_reg R x_rax) B l h /\\ " by-l ")"))
		(theorem F abl_idivOpI ((R S B class) (bound h l t set)) (st "abl_idivs (x_reg R x_rdx) (x_reg R x_rax) B l h /\\ " by-l " -> abl_idivOp R S B") (exs '(h l) 'Lid))
		(theorem F abl_idivsBy ((D A B E C K L H class)) #"D = E /\ (A = C /\ B = K) -> (abl_idivs D A B L H <-> abl_idivs E C K L H)" '(:steps (by congr)))
		(theorem F abl_idivPutCpu ((V P R K N S K2 class) (bound b m d q r h l t set))
			(st #"((a64_at V P u1 cpu_xF7 /\ cpu_two V P u2 cpu_xC0 (Tb1 (Tb1 u1)) b) /\ (N = pAdd P (Tb1 u1) /\ K2 = K)) /\ "
				#"(((cpu_abs (pAdd (pMul (x_reg R x_rdx) word_mod64) (x_reg R x_rax)) (pMul u8000000000000000 word_mod64) m /\ cpu_abs (x_reg R b) u8000000000000000 d) /\ "
				#"((pNat q /\ (pNat r /\ paLT r d)) /\ m = pAdd (pMul q d) r)) /\ "
				#"((cpu_fits (~ (cpu_neg (x_reg R x_rdx) <-> cpu_neg (x_reg R b))) q l /\ cpu_fits (cpu_neg (x_reg R x_rdx)) r h) /\ " by-l ")) -> cpu_regIdiv V P R K N S K2")
			(exs '(b m d q r h l) 'Lid))
		(theorem F abl_twoIdiv ((V P class)) #"a64_at V P mz x_rexW /\ a64_at V P u2 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 u1))))))) -> cpu_two V P u2 cpu_xC0 (Tb1 (Tb1 u1)) u1"
			(two-lit 192 7 1))
		(theorem F pub abl_goIdiv ((G wff) (N X W class) (p r k set) (bound s s3 set) (hw #"G -> abl_atCode N W p k")
				(hc #"G -> a64_at W p u1 cpu_xF7 /\ cpu_two W p u2 cpu_xC0 (Tb1 (Tb1 u1)) u1")
				(hs #"G -> E. s3 abl_idivOp r s3 (x_reg r u1)")
				(hx #"G /\ abl_idivOp r s (x_reg r u1) -> abl_go N X (pAdd p (Tb1 u1)) s k"))
			#"G -> abl_go N X p r k"
			(let ((by-b (λ (e) `(Lsyl abl_idivsBy (iand ,same (iand ,same ,(cg 'congr_x_reg same e)))))))
					`(!! abl_goKeep q s m q2 s2 m2 s3 hw (sylc pAddNat (Lsyl anr hw) ,(n 3)) hs
						(orrd (orrd (orrd (orrd (!! opsUse b (Lsyl abl_natSet ,(n 1)) ,(cases-ex (at 2 1) '(h l)
							(cases-ex `(mpbird ,(by-b (at 3 2)) (Lsyl anl anr)) '(m1 d q1 r1)
								`(Lsyl (!! abl_idivPutCpu b m1 d q1 r1 h l t2) (iand
									(iand (iand (Lsyl ,(hc 'anl) ,(up 4)) (mpbird ,(cg 'congr_cpu_two same same same same same (at 4 2)) (Lsyl ,(hc 'anr) ,(up 4))))
										(iand ,same ,same))
									(iand ,(pth 'anr 'anl) (iand ,(pth 'anr 'anr) (Lsyl anr ,(at 4 3)))))))))))))
						,(cases-ex '(Lmpd anr (Lsyl abl_regIdivOf (Lsyl hc anl))) '(b m1 d q1 r1 h l)
							`(iand ,(pth 'anr 'anl 'anr) (Lsyl (!! abl_idivOpI h l t2) (iand
								(mpbid ,(by-b (snd `(Lsyl (ax_mp ,(nat 192) abl_twoOne) (iand ,(pth 'anr 'anl 'anl 'anr) (Lsyl ,(hc 'anr) ,(pth 'anl 'anl))))))
									(Lsyl (!! abl_idivPut m1 d q1 r1 l h) (iand ,(pth 'anr 'anr 'anl) ,(pth 'anr 'anr 'anr 'anl))))
								,(pth 'anr 'anr 'anr 'anr)))))
						hx)))
		(theorem F abl_exIdiv ((B class) (r set) (bound h l t s set)) #"abl_idivAny (x_reg r x_rdx) (x_reg r x_rax) B -> E. s abl_idivOp r s B"
			(cases-ex 'Lid '(l h) (cases-ex `(La1i (ax_mp (iani (iani (xSetN pZeroNat) ,(bkM-ne 0 16)) xSetS) (!! abl_exArith j v t))) '(t)
				`(Lmpd (La1i (!! abp_movSet s xSetS (xSetN ,(nat 2)) xSetS)) (!! eximd s (exp (Lsyl (!! abl_idivOpI h l t) (iand ,(at 3 1) (Lsyl (!! iex t) (iand ,(at 3 2) anr))))))))))
))
