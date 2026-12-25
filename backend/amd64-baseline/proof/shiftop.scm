# The shifts of a register by a number
(define-library (backend amd64-baseline proof shiftop)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) fst snd pth at up)
		(only (model amd64 mem sem) bkM-ne)
		(only (bootstrap sx lib context) tr mp* sym)
		(only (backend amd64-bootstrap proof sx lits) nat add mul lt)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(only (backend amd64-baseline proof does) c-i c-p c-sets c-code raw two)
		(only (backend amd64-baseline proof doesconst) octet rest)
		(prefix (only (backend amd64-baseline proof immop) F) backend/amd64-baseline/proof/immop:))
	(export F two-lit)
	(begin
		(define F (unit "backend/amd64-baseline/proof/shiftop"))
		(import-unit F backend/amd64-baseline/proof/immop:F)
		(define same '(La1i mEqId))
		(define (ands ps) (foldr (λ (p q) (if q (list 'iand p q) p)) #f ps))
		(define (cg f . ps) `(Lsyl ,f ,(ands ps)))
		(define (n k) `(La1i ,(nat k)))
		(define (binds rule vs e) (foldr (λ (v e) `(!! ,rule ,v ,e)) e vs))
		(define (cases-ex p xs body) `(Lmpd ,p (Lcom12 ,(binds 'eex xs `(Lcom12 (exp ,body))))))
		(define (put x p e) `(!! abl_put ,x (Lsyl abl_natSet ,p) ,e))
		(define (hc . path) `(Lsyl ,(apply pth path) hc))

		(def F abl_shOp ((R S G J C class) (dummy q t set)) wff
			#"G = u4 /\ a64_arith R S J (a64_wrap (pMul (x_reg R J) (a64_pow2 C))) \/ G = Tb1 u2 /\ E. q E. t ((pNat q /\ (pNat t /\ paLT t (a64_pow2 C))) /\ (x_reg R J = pAdd (pMul q (a64_pow2 C)) t /\ a64_arith R S J q))")
		(theorem F abl_shCg ((R S G J C M B D class)) #"G = M /\ (J = B /\ C = D) -> (abl_shOp R S G J C <-> abl_shOp R S M B D)" '(:steps (by congr)))

		# -- Of rax by 48 C1 E0 and 48 C1 E8, which `cpu_shift` has

		(def F local abl_shRax((V P G class)) wff
			#"a64_at V P mz x_rexW /\ (G = u4 /\ a64_at V P u2 cpu_xE0 \/ G = Tb1 u2 /\ a64_at V P u2 cpu_xE8)")
		# `cpu_two` of the registers L and B below 8 at the octets 48 and MOD + 8 L + B
		(define (two-lit mod l b)
			(let ((num (λ (e m k) (tr e `(La1i ,(add m k))))))
				(put 'h (n 0) (put 'l (n l) (put 'g (n 0) (put 'm (n b) `(iand
					(iand (iand (orld ,(at 4 1)) (mpbird (Lsyl congr_a64_low ,(at 4 2)) (La1i (iani ,(nat l) ,(lt l 8)))))
						(iand (orld ,(at 4 3)) (mpbird (Lsyl congr_a64_low ,(at 4 4)) (La1i (iani ,(nat b) ,(lt b 8))))))
					(iand
						(iand (mpbird ,(cg 'congr_a64_at same same same (num `(sylc pAddEq ,same ,(num `(sylc pAddEq ,(tr `(sylc pMulEq ,same ,(at 4 1)) `(La1i ,(mul 4 0))) ,(at 4 3)) 0 0)) 72 0))
								(Lsyl anl ,(up 4)))
							(mpbird ,(cg 'congr_a64_at same same same (num `(sylc pAddEq ,same ,(num `(sylc pAddEq ,(tr `(sylc pMulEq ,same ,(at 4 2)) `(La1i ,(mul 8 l))) ,(at 4 4)) (* 8 l) b)) mod (+ (* 8 l) b)))
								(Lsyl anr ,(up 4))))
						(iand ,(sym (num `(sylc pAddEq ,(tr `(sylc pMulEq ,same ,(at 4 1)) `(La1i ,(mul 8 0))) ,(at 4 2)) 0 l))
							,(sym (num `(sylc pAddEq ,(tr `(sylc pMulEq ,same ,(at 4 3)) `(La1i ,(mul 8 0))) ,(at 4 4)) 0 b)))))))))))
		(theorem F abl_twoShl ((V P class)) #"a64_at V P mz x_rexW /\ a64_at V P u2 cpu_xE0 -> cpu_two V P u2 cpu_xC0 u4 mz" (two-lit 192 4 0))
		(theorem F abl_twoShr ((V P class)) #"a64_at V P mz x_rexW /\ a64_at V P u2 cpu_xE8 -> cpu_two V P u2 cpu_xC0 (Tb1 u2) mz" (two-lit 192 5 0))
		(theorem F abl_shIsRax ((V P G B class))
			#"cpu_two V P u2 cpu_xC0 G B /\ (a64_at V P mz x_rexW /\ (a64_at V P u2 cpu_xE0 \/ a64_at V P u2 cpu_xE8)) -> B = mz /\ abl_shRax V P G"
			(let* ((of (λ (l) `(Lsyl (ax_mp ,(nat 192) abl_twoOne) (iand ,(pth 'anl 'anl) (Lsyl ,l (iand ,(pth 'anl 'anr 'anl) anr))))))
					(side (λ (l or-in) `(exp (iand ,(snd (of l)) (iand ,(pth 'anl 'anr 'anl) (,or-in (iand ,(fst (of l)) anr))))))))
				`(Lmpd ,(pth 'anr 'anr) (eord ,(side 'abl_twoShl 'orld) ,(side 'abl_twoShr 'orrd)))))

		# G /\ `abl_shOp` of 4 or of 5: what it does
		(define (not-other a b) `(sylc absurd (La1i ,(bkM-ne a b)) ,(tr (sym '(Lsyl anl anl)) '(Lsyl anl anr))))
		(theorem F abl_shLeft ((R S G J C class)) #"G = u4 /\ abl_shOp R S G J C -> a64_arith R S J (a64_wrap (pMul (x_reg R J) (a64_pow2 C)))"
			(with-dummies (q t) `(Lmpd anr (eord (exp (Lsyl anr anr)) (exp ,(not-other 4 5))))))
		(theorem F abl_shRight ((R S G J C class) (bound q t set))
			#"G = Tb1 u2 /\ abl_shOp R S G J C -> E. q E. t ((pNat q /\ (pNat t /\ paLT t (a64_pow2 C))) /\ (x_reg R J = pAdd (pMul q (a64_pow2 C)) t /\ a64_arith R S J q))"
			`(Lmpd anr (eord (exp ,(not-other 5 4)) (exp (Lsyl anr anr)))))
		(theorem F abl_shNo ((R S G J C class)) #"abl_shOp R S G J C -> ~ G = Tb1 (Tb1 u1)"
			(let ((no (λ (k) `(mpbird (noteqd (Lsyl Teqeq1 anl)) (La1i ,(bkM-ne k 7)))))) (with-dummies (q t) `(eori ,(no 4) ,(no 5)))))
		(define (count p) `(Lsyl anr ,p))
		(theorem F abl_shiftOld ((V P R K N S K2 G C class))
			#"((a64_at V P u1 cpu_xC1 /\ a64_at V P (Tb1 u1) C) /\ abl_shRax V P G) /\ cpu_ins V P R K N S K2 -> (N = pAdd P u4 /\ K2 = K) /\ abl_shOp R S G mz C"
			(let* ((form `(Lmpd anr (Lsyl abp_shiftOf (Lsyl (iand ,(pth 'anr 'anl) ,(pth 'anl 'anl)) anl)))) (c-is (count (pth 'anl 'anl 'anr)))
					# the 2 sides of ABL_SHRAX, in each those of the form: the third octet says which
					(oct (pth 'anl 'anr 'anr)) (other (λ (a b) `(exp (sylc absurd (La1i ,(bkM-ne a b)) (bkM_atFun ,oct ,(pth 'anr 'anl))))))
					(side (λ (or-in) `(exp (mpbid (Lsyl abl_shCg (iand ,same (iand ,same (Lsyl ,c-is ,(up 2))))) (,or-in (iand ,(pth 'anl 'anr 'anl) (Lsyl anr anr))))))))
				(with-dummies (q t a b c d e f) `(iand ,(fst (snd form)) (Lmpd ,(pth 'anl 'anr 'anr) (eord
					(exp (Lmpd (Lsyl ,(snd (snd form)) anl) (eord ,(side 'orld) ,(other 224 232))))
					(exp (Lmpd (Lsyl ,(snd (snd form)) anl) (eord ,(other 232 224) ,(side 'orrd))))))))))
		(theorem F abl_shiftOldI ((V P R K S G C class))
			#"((a64_at V P u1 cpu_xC1 /\ (a64_at V P (Tb1 u1) C /\ paLT C u40)) /\ abl_shRax V P G) /\ abl_shOp R S G mz C -> cpu_ins V P R K (pAdd P u4) S K"
			(let* ((at3 (pth 'anl 'anl 'anr 'anl)) (c-is (count at3))
					(op `(mpbird (Lsyl abl_shCg (iand ,same (iand ,same ,c-is))) anr))
					(side (λ (lemma) `(Lsyl ,lemma (iand (Lsyl anl anr) (Lsyl ,op anl))))))
				(with-dummies (q t)
					`(orrd (orld (orld (orld (iand (iand (iand ,(pth 'anl 'anr 'anl) ,(pth 'anl 'anl 'anl)) (iand (Lsyl anl ,at3) (mpbird (Lsyl word_ltCongL ,c-is) ,(pth 'anl 'anl 'anr 'anr))))
						(iand (iand ,same ,same) (Lmpd ,(pth 'anl 'anr 'anr) (orimd
							(exp (iand (Lsyl anr anr) ,(side 'abl_shLeft))) (exp (iand (Lsyl anr anr) ,(side 'abl_shRight))))))))))))))

		# -- Of any register

		(define next `(sylc pAddNat (Lsyl anr hw) ,(n 4)))
		(theorem F abl_goShiftRax ((G wff) (N X W M B C class) (p r k set) (bound s s3 set) (hw #"G -> abl_atCode N W p k")
				(hc #"G -> ((a64_at W p u1 cpu_xC1 /\ cpu_two W p u2 cpu_xC0 M B) /\ (a64_at W p (Tb1 u1) C /\ paLT C u40)) /\ (pNat M /\ (pNat B /\ pNat C))")
				(hs #"G -> E. s3 abl_shOp r s3 M B C") (hx #"G /\ abl_shOp r s M B C -> abl_go N X (pAdd p u4) s k")
				(rax #"G -> B = mz /\ abl_shRax W p M"))
			#"G -> abl_go N X p r k"
			(let ((rax-is `(Lsyl abl_shCg (iand ,same (iand (Lsyl (Lsyl anl rax) anl) ,same)))))
				`(!! abl_goKeepIns q s m q2 s2 m2 s3 hw (Lsyl (abl_noCall ,(bkM-ne 15 72)) (Lsyl ,(pth 'anr 'anl) rax)) ,next hs
					(Lsyl abl_shiftOldI (iand (Lsyl (iand (iand ,(hc 'anl 'anl 'anl) ,(hc 'anl 'anr)) (Lsyl anr rax)) anl) (mpbid ,rax-is anr)))
					(Lmpd (Lsyl abl_shiftOld (iand (Lsyl (iand (iand ,(hc 'anl 'anl 'anl) ,(hc 'anl 'anr 'anl)) (Lsyl anr rax)) anl) anr))
						(exp (iand (Lsyl anl anr) (mpbird (Lsyl ,rax-is anl) (Lsyl anr anr)))))
					hx)))
		(theorem F abl_goShiftNew ((G wff) (N X W M B C class) (p r k set) (bound s s3 set) (hw #"G -> abl_atCode N W p k")
				(hc #"G -> ((a64_at W p u1 cpu_xC1 /\ cpu_two W p u2 cpu_xC0 M B) /\ (a64_at W p (Tb1 u1) C /\ paLT C u40)) /\ (pNat M /\ (pNat B /\ pNat C))")
				(hs #"G -> E. s3 abl_shOp r s3 M B C") (hx #"G /\ abl_shOp r s M B C -> abl_go N X (pAdd p u4) s k")
				(ne #"G -> ~ (a64_at W p mz x_rexW /\ (a64_at W p u2 cpu_xE0 \/ a64_at W p u2 cpu_xE8))"))
			#"G -> abl_go N X p r k"
			(let* ((g (λ (p) `(Lsyl ,p ,(up 4)))) (its (λ path (apply pth (cons 'anr path)))) (given (λ (p) `(Lsyl ,p ,(pth 'anl 'anl))))
					(regs `(Lsyl (ax_mp ,(nat 192) abl_twoOne) (iand ,(its 'anl 'anl 'anr) ,(given (hc 'anl 'anl 'anr)))))
					(c `(bkM_atFun ,(its 'anl 'anr 'anr 'anl) ,(given (hc 'anl 'anr 'anl)))))
				(with-dummies (a t a2 t2)`(!! abl_goKeep q s m q2 s2 m2 s3 hw ,next hs
					(orld (orld (orrd (orld (orrd ,(put 'g `(Lsyl ,(hc 'anr 'anl) anl) (put 'b `(Lsyl ,(hc 'anr 'anr 'anl) ,(up 2)) (put 'c `(Lsyl ,(hc 'anr 'anr 'anr) ,(up 3))
						`(iand (iand (iand ,(g (hc 'anl 'anl 'anl)) (mpbird ,(cg 'congr_cpu_two same same same same (at 3 1) (at 3 2)) ,(g (hc 'anl 'anl 'anr))))
								(iand ,(g 'ne) (iand (mpbird ,(cg 'congr_a64_at same same same (at 3 3)) ,(g (hc 'anl 'anr 'anl))) (mpbird (Lsyl word_ltCongL ,(at 3 3)) ,(g (hc 'anl 'anr 'anr))))))
							(iand (iand ,same ,same) (mpbird (Lsyl abl_shCg (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))) (Lsyl anr ,(up 3)))))))))))))
					,(cases-ex `(Lmpd anr (Lsyl abl_regShiftOf (iand (Lsyl ,(hc 'anl 'anl) anl) (Lsyl (Lmpd hs (La1i (!! eex s3 abl_shNo))) anl)))) '(g b c)
						`(iand ,(its 'anr 'anl) (mpbid (Lsyl abl_shCg (iand ,(fst regs) (iand ,(snd regs) ,c))) ,(its 'anr 'anr))))
					hx))))
		(theorem F pub abl_goShift ((G wff) (N X W M B C class) (p r k set) (bound s s3 set) (hw #"G -> abl_atCode N W p k")
				(hc #"G -> ((a64_at W p u1 cpu_xC1 /\ cpu_two W p u2 cpu_xC0 M B) /\ (a64_at W p (Tb1 u1) C /\ paLT C u40)) /\ (pNat M /\ (pNat B /\ pNat C))")
				(hs #"G -> E. s3 abl_shOp r s3 M B C") (hx #"G /\ abl_shOp r s M B C -> abl_go N X (pAdd p u4) s k"))
			#"G -> abl_go N X p r k"
			`(casesda
				(!! abl_goShiftRax s s3 (Lsyl hw anl) (Lsyl hc anl) (Lsyl hs anl) (Lsyl hx (iand (Lsyl anl anl) anr)) (Lsyl abl_shIsRax (iand (Lsyl ,(hc 'anl 'anl 'anr) anl) anr)))
				(!! abl_goShiftNew s s3 (Lsyl hw anl) (Lsyl hc anl) (Lsyl hs anl) (Lsyl hx (iand (Lsyl anl anl) anr)) anr)))

		(theorem F pub abl_doShift ((G wff) (N X V E L T M R C J class) (r k set) (bound s s3 set)
				(hr #"G -> ((abl_num M /\ nat_lt M (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z)))) = sx_True) /\ abl_num R) /\ (sx_isNat C /\ paLT (natv C) u40)")
				(hs #"G -> E. s3 abl_shOp r s3 (natv M) (natv R) (natv C)")
				(hx #"G /\ abl_shOp r s (natv M) (natv R) (natv C) -> abl_does N X V E L T J s k"))
			#"G -> abl_does N X V E L T (bl_shift M R C J) r k"
			(let* ((h (λ path `(Lsyl (Lsyl ,(apply pth path) hr) anl))) (rw (raw 'abl_raw4)) (num-m (h 'anl 'anl 'anl)) (num-r (h 'anl 'anr)) (obs (fst rw))
					(rex `(mpbid (sylc abs_wObCg ,same (Lsyl abl_rexLow ,(h 'anl))) ,(fst obs))))
				`(!! abl_doesI i p (!! abl_goShift s s3 ,c-code
					(iand (iand (iand ,(octet 1 (fst (snd obs)) (sxb-natv #xC1)) ,(two 192 2 `(iand ,num-m ,num-r) rex (fst (snd (snd obs)))))
							(iand ,(octet 3 (snd (snd (snd obs))) same) ,(h 'anr 'anr)))
						(iand (Lsyl natvNat (Lsyl anl ,num-m)) (iand (Lsyl natvNat (Lsyl anl ,num-r)) (Lsyl natvNat ,(h 'anr 'anl)))))
					(Lsyl hs anl)
					,(rest (n 4) (snd rw) same '(Lsyl hx (iand (Lsyl anl anl) anr)))))))))
