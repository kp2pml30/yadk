# `bl_sx`: a name of 32 or 64 bits with its sign in 64 bits of a register
(define-library (backend amd64-baseline proof sxop)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) fst snd pth at up)
		(only (bootstrap sx lib context) tr mp* sym)
		(only (backend amd64-bootstrap proof sx lits) nat lt)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(only (backend amd64-baseline proof does) c-code raw two)
		(only (backend amd64-baseline proof doesconst) octet rest branch)
		(prefix (only (backend amd64-baseline proof signcpu) F) backend/amd64-baseline/proof/signcpu:)
		(prefix (only (backend amd64-baseline proof aluop) F) backend/amd64-baseline/proof/aluop:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/sxop"))
		(import-unit F backend/amd64-baseline/proof/signcpu:F)
		(import-unit F backend/amd64-baseline/proof/aluop:F)
		(define same '(La1i mEqId))
		(define (st . xs) (apply string-append xs))
		(define (ands ps) (foldr (λ (p q) (if q (list 'iand p q) p)) #f ps))
		(define (cg f . ps) `(Lsyl ,f ,(ands ps)))
		(define (n k) `(La1i ,(nat k)))
		(define (binds rule vs e) (foldr (λ (v e) `(!! ,rule ,v ,e)) e vs))
		(define (cases-ex p xs body) `(Lmpd ,p (Lcom12 ,(binds 'eex xs `(Lcom12 (exp ,body))))))
		(define (exs xs p) (foldr (λ (x e) `(Lsyl (!! iex ,x) ,e)) p xs))
		(define (put x p e) `(!! abl_put ,x (Lsyl abl_natSet ,p) ,e))
		(define (hc . path) `(Lsyl ,(apply pth path) hc))
		(define (h d . path) `(Lsyl (Lsyl ,(apply pth path) hr) ,(up d)))
		(define self (λ (p) p))

		# -- The instruction

		(define (sx-of j b t x) (st "((pNat " t " /\\ paRem (x_reg R " b ") u100000000 " t ") /\\ (cpu_sx " t " u80000000 " x " /\\ x_movEffect R S " j " " x "))"))
		(def F abl_sxOp ((R S J B class) (dummy t x set)) wff (st "E. t E. x " (sx-of "J" "B" "t" "x")))
		(theorem F abl_sxBy ((R S J B K C T X class)) (st "J = K /\\ B = C -> (" (sx-of "J" "B" "T" "X") " <-> " (sx-of "K" "C" "T" "X") ")") '(:steps (by congr)))
		(theorem F abl_sxOpI ((R S J B class) (bound t x set)) (st (sx-of "J" "B" "t" "x") " -> abl_sxOp R S J B") (exs '(t x) 'Lid))
		(theorem F pub abl_goSx ((G wff) (N X W J B class) (p r k set) (bound s s3 set) (hw #"G -> abl_atCode N W p k")
				(hc #"G -> (a64_at W p u1 cpu_x63 /\ cpu_two W p u2 cpu_xC0 J B) /\ (pNat J /\ pNat B)")
				(hs #"G -> E. s3 abl_sxOp r s3 J B")
				(hx #"G /\ abl_sxOp r s J B -> abl_go N X (pAdd p (Tb1 u1)) s k"))
			#"G -> abl_go N X p r k"
			`(!! abl_goKeep q s m q2 s2 m2 s3 hw (sylc pAddNat (Lsyl anr hw) ,(n 3)) hs
				(orrd (orrd (orld ,(put 'j `(Lsyl ,(hc 'anr 'anl) anl) (put 'b `(Lsyl ,(hc 'anr 'anr) ,(up 2))
					`(Lmpd ,(at 3 1) (!! eximd t (!! eximd x (exp (iand
						(iand (Lsyl ,(hc 'anl 'anl) ,(up 4)) (mpbird ,(cg 'congr_cpu_two same same same same (at 4 2) (at 4 3)) (Lsyl ,(hc 'anl 'anr) ,(up 4))))
						(iand (mpbird (Lsyl abl_sxBy (iand ,(at 4 2) ,(at 4 3))) anr) (iand ,same ,same))))))))))))
				,(cases-ex '(Lmpd anr (Lsyl abl_regSxOf (Lsyl (Lsyl anl hc) anl))) '(j b t x)
					`(iand ,(pth 'anr 'anr 'anr) (Lsyl (!! abl_sxOpI t x) (mpbid (Lsyl abl_sxBy
						(Lsyl (ax_mp ,(nat 192) abl_twoOne) (iand ,(pth 'anr 'anl 'anr) (Lsyl ,(hc 'anl 'anr) ,(pth 'anl 'anl))))) ,(pth 'anr 'anr 'anl)))))
				hx))
		(theorem F abl_exSx ((J B class) (r set) (bound j t x s set)) #"pNat J /\ pNat (x_reg r B) -> E. s abl_sxOp r s J B"
			`(!! opsUse j (Lsyl abl_natSet anl) ,(cases-ex `(Lsyl (ax_mp ,(lt 0 (expt 2 32)) (ax_mp ,(nat (expt 2 32)) (!! word_remTotal t))) (Lsyl anr anl)) '(t)
				(let ((nt `(Lsyl indNatCv ,(pth 'anr 'anl)))) (cases-ex `(Lsyl (!! abl_sxEx x) ,nt) '(x)
					`(Lmpd (La1i (!! abp_movSet s xSetS xSetS xSetS)) (!! eximd s (exp ,(exs '(t x) `(iand (iand (Lsyl ,nt ,(up 2)) (Lsyl anr ,(at 4 2)))
						(iand ,(at 4 3) (mpbid ,(cg 'congr_x_movEffect same same (at 4 1) same) anr))))))))))))

		# -- What it leaves

		(theorem F abl_othersTrans ((J R S T class) (bound i set)) #"abl_others J R S /\ abl_others J S T -> abl_others J R T"
			(with-dummies (y z) `(iand (!! ialda i (mEqTrd (Lmpd anr (Lsyl (!! eal i) ,(pth 'anl 'anr 'anl))) (Lmpd anr (Lsyl (!! eal i) ,(pth 'anl 'anl 'anl)))))
				(exp (Lmpd (Lmpd anr ,(pth 'anl 'anl 'anr)) ,(pth 'anl 'anr 'anr))))))
		(theorem F abl_wideBy ((W V T A X Y class)) #"W = V /\ (T = A /\ X = Y) -> (abp_wideOf W T X <-> abp_wideOf V A Y)" '(:steps (by congr)))
		(theorem F abl_bitsBy ((W V A class)) #"W = V -> (yb_bits W A <-> yb_bits V A)" '(:steps (by congr)))
		(theorem F abl_wideSame ((A class)) #"pNat A -> abp_wideOf u40 A A" `(iand Lid (casesda (orrd (iand anr ,same)) (orld (iand anr ,same)))))
		(theorem F abl_sxLeaves ((R S J B A class) (bound t x set)) #"yb_bits u20 A /\ (x_reg R B = A /\ abl_sxOp R S J B) -> abl_others J R S /\ abp_wideOf u20 A (x_reg S J)"
			(cases-ex (pth 'anr 'anr) '(t x)
				(let* ((nt (pth 'anr 'anl 'anl)) (nA (pth 'anl 'anl 'anr 'anl)) (M (n (expt 2 32))) (wide `(Lsyl abl_sxWide (iand ,nt ,(pth 'anr 'anr 'anl)))) (mov (pth 'anr 'anr 'anr))
						(is (mp* 'word_remUnique M nt nA `(mpbid (Lsyl abw_remsBy (iand ,(pth 'anl 'anr 'anl) ,same)) ,(pth 'anr 'anl 'anr))
							(mp* 'word_remSmall M nA `(mpbid (La1i abl_to32) ,(pth 'anl 'anl 'anr 'anr))))))
					`(iand (Lsyl abl_othersOf (iand (iand ,mov ,same) (Lsyl anl ,wide)))
						(mpbid (Lsyl abl_wideBy (iand ,same (iand ,is ,(sym `(Lsyl abl_movHas ,mov))))) ,wide)))))

		# -- The code

		(theorem F abl_doSxReg ((G wff) (N X V E L T R B J class) (r k set) (bound s s3 set) (hr #"G -> abl_num R /\ abl_num B")
				(hs #"G -> E. s3 abl_sxOp r s3 (natv R) (natv B)")
				(hx #"G /\ abl_sxOp r s (natv R) (natv B) -> abl_does N X V E L T J s k"))
			#"G -> abl_does N X V E L T (bl_rr (sx_B1 (sx_B1 (sx_B0 (sx_B0 (sx_B0 (sx_B1 (sx_B1 sx_Z))))))) R B J) r k"
			(let* ((hn (λ path `(Lsyl (Lsyl ,(apply pth path) hr) anl))) (rw (raw 'abl_raw3)) (obs (fst rw)))
				`(!! abl_doesI i p (!! abl_goSx s s3 ,c-code
					(iand (iand ,(octet 1 (fst (snd obs)) (sxb-natv #x63)) ,(two 192 2 '(Lsyl hr anl) (fst obs) (snd (snd obs))))
						(iand (Lsyl natvNat ,(hn 'anl 'anl)) (Lsyl natvNat ,(hn 'anr 'anl))))
					(Lsyl hs anl)
					,(rest (n 3) (snd rw) same '(Lsyl hx (iand (Lsyl anl anl) anr)))))))
		(theorem F pub abl_doSx ((G wff) (N X V E L T Q W D Y J A class) (r k set) (bound s set)
				(hr #"G -> (abl_num D /\ abl_has L Q r k Y A) /\ ((sx_isNat W /\ yb_wide (natv W)) /\ yb_bits (natv W) A)")
				(hx #"G /\ (abl_others (natv D) r s /\ abp_wideOf (natv W) A (x_reg s (natv D))) -> abl_does N X V E L T J s k"))
			#"G -> abl_does N X V E L T (bl_sx Q W D Y J) r k"
			(let* ((num (λ (d) (h d 'anl 'anl))) (nat-a (λ (d) (h d 'anr 'anr 'anr 'anl))) (is32 `(La1i ,(sxb-isnat 32))) (nW (h 1 'anr 'anl 'anl)) (eqv `(sylc sxa_eqV ,nW ,is32))
					# in G /\ the width's comparison
					(w32 (tr `(Lsyl natvEq (mpbid ,eqv anr)) (sxb-natv 32)))
					(w64 `(Lmpd ,(h 1 'anr 'anl 'anr) (eord
						(exp (sylc absurd ,(at 2 1) (mpbird (Lsyl ,eqv anl) ,(mp* 'natvInj `(Lsyl ,nW anl) is32 (tr 'anr (sym (sxb-natv 32))))))) (exp anr))))
					(left `(Lsyl (!! abl_sxLeaves t x) (iand (Lsyl (mpbid (Lsyl abl_bitsBy ,w32) ,(h 1 'anr 'anr)) ,(up 2)) (iand (Lsyl ,(pth 'anr 'anr 'anr) anl) anr)))))
				`(casesd
					,(branch 'ws_ifT self `(!! abl_doOpLoad u (iand ,(num 1) ,(h 1 'anl 'anr))
						(!! abl_doSxReg s s3 (iand ,(num 2) ,(pth 'anr 'anr 'anl))
							(Lsyl (!! abl_exSx j t x s3) (iand (Lsyl natvNat (Lsyl anl ,(num 2))) (mpbird (Lsyl bNatCong ,(pth 'anr 'anr 'anr)) ,(nat-a 2))))
							(Lsyl hx (iand ,(up 3) (iand
								(Lsyl (!! abl_othersTrans i) (iand ,(pth 'anl 'anr 'anl) (Lsyl anl ,left)))
								(mpbird (Lsyl abl_wideBy (iand (Lsyl ,w32 ,(up 2)) (iand ,same ,same))) (Lsyl anr ,left))))))))
					,(branch 'ws_ifF self `(!! abl_doOpMov s (iand ,(num 1) ,(h 1 'anl 'anr))
						(Lsyl hx (iand ,(up 2) (iand
							(Lsyl abl_othersOf (iand (iand anr ,same) ,(nat-a 2)))
							(mpbird (Lsyl abl_wideBy (iand (Lsyl ,w64 anl) (iand ,same (Lsyl abl_movHas anr)))) (Lsyl abl_wideSame ,(nat-a 2)))))))))))
))
