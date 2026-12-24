# The octets that name registers, REX and ModRM, from the numbers of the registers
(define-library (backend amd64-baseline proof number)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) fst snd pth at up)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (bootstrap sx lib context) tr mp* sym)
		(only (backend amd64-bootstrap proof sx lits) nat suc add mul)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(prefix (only (backend amd64-bootstrap proof sx oexit) F) backend/amd64-bootstrap/proof/sx/oexit:)
		(prefix (only (backend amd64-baseline proof export select) F) backend/amd64-baseline/proof/export/select:)
		(prefix (only (backend amd64-baseline proof regop) F) backend/amd64-baseline/proof/regop:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/number"))
		(import-unit F backend/amd64-bootstrap/proof/sx/oexit:F)
		(import-unit F backend/amd64-baseline/proof/export/select:F)
		(import-unit F backend/amd64-baseline/proof/regop:F)
		(define F (congr-lemmas F '((a64_bit 1 #t) (a64_low 1 #t))))
		(define same '(La1i mEqId))
		(define (n k) `(La1i ,(nat k)))
		(define (is k) `(La1i ,(sxb-isnat k)))
		(def F abl_num ((R class)) wff #"sx_isNat R /\ paLT (natv R) u10")
		(def F abl_hi ((R class)) class #"natv (nat_shr R (sx_B1 (sx_B1 sx_Z)))")
		(def F abl_lo ((R class)) class #"natv (nat_low R (sx_B1 (sx_B1 sx_Z)))")
		(theorem F abl_hiNat ((R class)) #"abl_num R -> pNat (abl_hi R)" `(Lsyl natvNat (sylc nat_shrTy anl ,(is 3))))
		(theorem F abl_loNat ((R class)) #"abl_num R -> pNat (abl_lo R)" `(Lsyl natvNat (sylc nat_lowTy anl ,(is 3))))
		(theorem F abl_numIs ((R class)) #"abl_num R -> pAdd (pMul u8 (abl_hi R)) (abl_lo R) = natv R"
			(tr `(sylc pAddEq (Dmulcom ,(n 8) abl_hiNat) ,same) '(Lsyl abs_lowP3 anl)))
		# A below 2 is a bit
		(theorem F abl_bitOf ((A class)) #"pNat A /\ paLT A (Tb0 u1) -> a64_bit A"
			`(Lmpd (Lmpd (mpbird (La1i (ax_mp ,(suc 1) ordLtCongR)) anr) (sylc rec_ltS anl ,(n 1)))
				(eord (exp (orld (sylc ordLtOne (Lsyl anl anl) (mpbid (La1i (ax_mp Tb10 ordLtCongR)) anr)))) (exp (orrd anr)))))
		(theorem F pub abl_numParts ((R class)) #"abl_num R -> (a64_bit (abl_hi R) /\ a64_low (abl_lo R)) /\ natv R = a64_gpr (abl_hi R) (abl_lo R)"
			`(iand (iand
				(Lsyl abl_bitOf (iand abl_hiNat ,(mp* 'abs_ltDiv 'abl_loNat 'abl_hiNat (n 2) (n 8)
					`(mpbird (Lsyl word_ltCongL ,(tr `(Daddcom abl_loNat (sylc pMulNat ,(n 8) abl_hiNat)) 'abl_numIs))
						(mpbird (La1i (ax_mp ,(mul 8 2) ordLtCongR)) anr)))))
				(iand abl_loNat (Lsyl abs_lowLt3 anl))) (Lsyl Teqcom abl_numIs)))

		# whether R is below 8 tells its high bit
		(theorem F abl_hiZ ((R class)) #"abl_num R /\ nat_lt R (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z)))) = sx_True -> abl_hi R = mz"
			`(Lmpd (Lsyl anl (Lsyl anl (Lsyl abl_numParts anl))) (eord (La1i Lid) (exp
				(sylc absurd (sylc abs_ltNo ,(n 8) (Lsyl abl_loNat ,(up 2)))
					(mpbird (Lsyl word_ltCongL ,(tr `(Daddcom (Lsyl abl_loNat ,(up 2)) ,(n 8)) `(sylc pAddEq ,(tr (sym `(La1i ,(mul 8 1))) `(sylc pMulEq ,same ,(sym 'anr))) ,same)
							`(Lsyl abl_numIs ,(up 2))))
						(mpbid (Lsyl ordLtCongR ,(sxb-natv 8)) (mpbid (sylc sxa_ltV (Lsyl anl ,(up 2)) ,(is 8)) ,(at 1 0)))))))))
		(theorem F abl_hiOne ((R class)) #"abl_num R /\ ~ nat_lt R (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z)))) = sx_True -> abl_hi R = u1"
			`(Lmpd (Lsyl anl (Lsyl anl (Lsyl abl_numParts anl))) (eord (exp
				(sylc absurd ,(at 1 0) (mpbird (sylc sxa_ltV (Lsyl anl ,(up 2)) ,(is 8)) (mpbird (Lsyl ordLtCongR ,(sxb-natv 8))
					(mpbid (Lsyl word_ltCongL ,(tr (sym '(Dadd01 (Lsyl abl_loNat (Lsyl anl anl))))
							`(sylc pAddEq ,(tr (sym `(La1i ,(mul 8 0))) `(sylc pMulEq ,same ,(sym 'anr))) ,same) `(Lsyl abl_numIs ,(up 2))))
						(Lsyl abs_lowLt3 (Lsyl anl ,(up 2)))))))) (La1i Lid))))
		(theorem F abl_rexCg ((H G A B class)) #"H = A /\ G = B -> a64_rex H G = a64_rex A B"
			`(sylc pAddEq ,same (sylc pAddEq (sylc pMulEq ,same anl) anr)))
		(theorem F pub abl_rexV ((R B class)) #"abl_num R /\ abl_num B -> natv (bl_rex R B) = a64_rex (abl_hi R) (abl_hi B)"
			(let* ((of (λ (x lt?) `(Lsyl ,(if lt? 'abl_hiZ 'abl_hiOne) (iand (Lsyl ,(if (eq? x 'R) 'anl 'anr) ,(up 2)) ,(at 2 (if (eq? x 'R) 1 2))))))
					(leaf (λ (r b)
						(let ((h (if r 0 1)) (g (if b 0 1)))
							(tr `(Lsyl natvEq ,(tr `(Lsyl ,(if r 'ws_ifT 'ws_ifF) ,(at 2 1)) `(Lsyl ,(if b 'ws_ifT 'ws_ifF) ,(at 2 2))))
								(sxb-natv (+ 72 (* 4 h) g))
								(sym (tr `(Lsyl abl_rexCg (iand ,(of 'R r) ,(of 'B b)))
									`(sylc pAddEq ,same (sylc pAddEq (La1i ,(mul 4 h)) ,same))
									`(sylc pAddEq ,same (La1i ,(add (* 4 h) g))) `(La1i ,(add 72 (+ (* 4 h) g))))))))))
				(define (cases k) `(casesd (exp ,(k #t)) (exp ,(k #f))))
				(cases (λ (r) (cases (λ (b) (leaf r b)))))))
		(theorem F pub abl_modrmV ((M R B class))
			#"sx_isNat M /\ (abl_num R /\ abl_num B) -> natv (bl_modrm M R B) = pAdd (natv M) (pAdd (pMul u8 (abl_lo R)) (abl_lo B))"
			(let* ((low (λ (side) `(sylc nat_lowTy (Lsyl anl ,(pth 'anr side)) ,(is 3)))) (l8 `(Lsyl nat_8Ty ,(low 'anl))))
				(tr `(sylc sxa_addV anl (sylc nat_addTy ,l8 ,(low 'anr)))
					`(sylc pAddEq ,same ,(tr `(sylc sxa_addV ,l8 ,(low 'anr)) `(sylc pAddEq (Lsyl abs_ox8V ,(low 'anl)) ,same))))))
		(theorem F pub abl_twoAt ((V J I M R B class))
			#"(pNat J /\ pNat I) /\ (sx_isNat M /\ (abl_num R /\ abl_num B)) -> abs_ob V (pAdd J mz) (natv (bl_rex R B)) /\ abs_ob V (pAdd J I) (natv (bl_modrm M R B)) -> cpu_two V (x_addr J) I (natv M) (natv R) (natv B)"
			(let* ((g (λ (p) `(Lsyl ,p ,(up 5)))) (part (λ (side) `(Lsyl abl_numParts ,(pth 'anl 'anr 'anr side))))
					(set (λ (d f side) `(Lsyl ,f (Lsyl ,(pth 'anl 'anr 'anr side) ,(up d)))))
					(put (λ (d x f side e) `(!! abl_put ,x (Lsyl abl_natSet ,(set d f side)) ,e)))
					(cg (λ (l . ps) `(Lsyl ,l ,(foldr (λ (p q) (if q (list 'iand p q) p)) #f ps))))
					(ob (λ (side i v) (mp* 'abs_a64 (pth 'anl 'anl 'anl) i `(mpbid (sylc abs_wObCg ,same ,v) (Lsyl ,side anr))))))
				`(exp ,(put 0 'h 'abl_hiNat 'anl (put 1 'l 'abl_loNat 'anl (put 2 'g 'abl_hiNat 'anr (put 3 'm 'abl_loNat 'anr
					`(iand (iand (iand (mpbird ,(cg 'congr_a64_bit (at 4 1)) (Lsyl ,(fst (fst (part 'anl))) ,(up 4)))
								(mpbird ,(cg 'congr_a64_low (at 4 2)) (Lsyl ,(snd (fst (part 'anl))) ,(up 4))))
							(iand (mpbird ,(cg 'congr_a64_bit (at 4 3)) (Lsyl ,(fst (fst (part 'anr))) ,(up 4)))
								(mpbird ,(cg 'congr_a64_low (at 4 4)) (Lsyl ,(snd (fst (part 'anr))) ,(up 4)))))
						(iand
							(iand (mpbird ,(cg 'congr_a64_at same same same `(Lsyl abl_rexCg (iand ,(at 4 1) ,(at 4 3))))
									(Lsyl ,(ob 'anl '(La1i pZeroNat) `(Lsyl abl_rexV ,(pth 'anl 'anr 'anr))) ,(up 4)))
								(mpbird ,(cg 'congr_a64_at same same same `(sylc pAddEq ,same (sylc pAddEq (sylc pMulEq ,same ,(at 4 2)) ,(at 4 4))))
									(Lsyl ,(ob 'anr (pth 'anl 'anl 'anr) `(Lsyl abl_modrmV ,(pth 'anl 'anr))) ,(up 4))))
							(iand (mEqTrd (Lsyl ,(snd (part 'anl)) ,(up 4)) (sylc pAddEq (sylc pMulEq ,same ,(sym (at 4 1))) ,(sym (at 4 2))))
								(mEqTrd (Lsyl ,(snd (part 'anr)) ,(up 4)) (sylc pAddEq (sylc pMulEq ,same ,(sym (at 4 3))) ,(sym (at 4 4))))))))))))))
))
