# What the code of a comparison, a copy and a shift leaves in its register
(define-library (backend amd64-baseline proof valop)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) fst snd pth at up)
		(only (bootstrap sx lib context) tr mp* sym)
		(only (backend amd64-bootstrap proof sx lits) nat)
		(only (bootstrap sx-compiler decode bridge) sxb-natv)
		(only (backend amd64-baseline proof maskop) num8)
		(prefix (only (backend amd64-bootstrap proof valshift) F) backend/amd64-bootstrap/proof/valshift:)
		(prefix (only (backend amd64-baseline proof aluop) F) backend/amd64-baseline/proof/aluop:)
		(prefix (only (backend amd64-baseline proof bitop) F) backend/amd64-baseline/proof/bitop:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/valop"))
		(import-unit F backend/amd64-bootstrap/proof/valshift:F)
		(import-unit F backend/amd64-baseline/proof/aluop:F)
		(import-unit F backend/amd64-baseline/proof/bitop:F)
		(define same '(La1i mEqId))
		(define (h d . path) `(Lsyl (Lsyl ,(apply pth path) hr) ,(up d)))
		(define (num d) `(Lsyl anl (Lsyl abl_numAt ,(h d 'anl 'anl))))

		# -- Comparisons

		(theorem F pub abl_spareWide ((D R S class)) #"abl_spare x_rax R S -> abl_spare D R S"
			`(Lsyl (bi2i (!! abl_spareIs i)) (iand
				(Lmpd (Lsyl anl (bi1i (!! abl_spareIs i)))
					(!! alimd i (exp (exp (Lmpd (mtd anr (exp (Lmpd anr (eord (exp (orrd (orld anr))) (exp (orrd anr)))))) (Lsyl anr anl))))))
				abl_spareRax)))
		(theorem F abl_bitCg ((F P U V class)) #"U = V -> (cpu_bit F P U <-> cpu_bit F P V)" '(:steps (by congr)))
		# the flag of a comparison is its result
		(theorem F abl_bitIs ((p wff) (F P U class)) #"(p /\ cpu_bit F P u1 \/ ~ p /\ cpu_bit F P mz) /\ (p /\ U = u1 \/ ~ p /\ U = mz) -> cpu_bit F P U /\ (U = mz \/ U = u1)"
			(let ((no (λ (yes not) `(sylc absurd ,not ,yes))))
				`(Lmpd anl (eord
					(exp (Lmpd (Lsyl anr anl) (eord
						(exp (iand (mpbird (Lsyl abl_bitCg (Lsyl anr anr)) (Lsyl anr (Lsyl anr anl))) (orrd (Lsyl anr anr))))
						(exp ,(no '(Lsyl anl (Lsyl anr anl)) '(Lsyl anl anr))))))
					(exp (Lmpd (Lsyl anr anl) (eord
						(exp ,(no '(Lsyl anl anr) '(Lsyl anl (Lsyl anr anl))))
						(exp (iand (mpbird (Lsyl abl_bitCg (Lsyl anr anr)) (Lsyl anr (Lsyl anr anl))) (orld (Lsyl anr anr)))))))))))
		(theorem F abl_ccOf ((O P F B class)) #"O = P -> (abl_cc O F B <-> abl_cc P F B)" '(:steps (by congr)))
		(theorem F abl_ccNat ((O F B class)) #"abl_cc O F B -> pNat B"
			`(Lmpd anr (eord (exp (mpbird (Lsyl bNatCong anr) (La1i pZeroNat))) (exp (mpbird (Lsyl bNatCong anr) (La1i ,(nat 1)))))))
		(theorem F abl_toCmp ((G wff) (N X V E L T Q D Y Z O A B U class) (r k set) (bound s t m set)
				(hr #"G -> (abl_clear Q D /\ (abl_has L Q r k Y A /\ abl_has L Q r k Z B)) /\ pNat (x_reg r x_rax)")
				(hc #"G /\ cpu_cmpFlags (x_reg s x_flags) A B -> abl_cc (natv O) (x_reg s x_flags) U")
				(hx #"G /\ (abl_spare (natv D) r m /\ x_reg m (natv D) = U) -> abl_does N X V E L T sx_Nil m k"))
			#"G -> abl_does N X V E L T (bl_cmp Q Y Z (bl_bit O D)) r k"
			(let ((cc (λ (d) `(Lsyl hc (iand ,(up d) (Lsyl anl (Lsyl anr ,(at d 1))))))) (spare (λ (d) `(Lsyl anl ,(at d 1)))))
				`(!! abl_doCmp s (Lsyl ,(pth 'anl 'anr) hr)
					(!! abl_doBit t m (iand ,(num 1) (iand ,(cc 1) (Lmpd ,(h 1 'anr) (Lsyl abl_spareRax ,(spare 1)))))
						(Lsyl hx (iand ,(up 2) (iand
							(Lsyl abl_spareTrans (iand (Lsyl abl_spareWide ,(spare 2)) (Lsyl abl_spareTrans (iand
								(Lsyl abl_spareOthers (iand (orrd (orld ,same)) (Lsyl anl anr)))
								(Lsyl abl_spareMov (iand (iand (orld ,same) (Lsyl abl_ccNat ,(cc 2))) (Lsyl anr anr)))))))
							(Lsyl abl_movHas (Lsyl anr anr)))))))))
		(theorem F pub abl_toEq ((G wff) (N X V E L T Q D Y Z A B U class) (r k set) (bound m set)
				(hr #"G -> (abl_clear Q D /\ (abl_has L Q r k Y A /\ abl_has L Q r k Z B)) /\ pNat (x_reg r x_rax)")
				(hu #"G -> A = B /\ U = u1 \/ ~ A = B /\ U = mz")
				(hx #"G /\ (abl_spare (natv D) r m /\ x_reg m (natv D) = U) -> abl_does N X V E L T sx_Nil m k"))
			#"G -> abl_does N X V E L T (bl_to Q D (sx_bEq Y Z)) r k"
			(let ((bit `(Lsyl abl_bitIs (iand (Lsyl (Lsyl anr anr) anr) (Lsyl hu anl)))))
				`(mpbird (Lsyl abl_doesOf (La1i abl_toIsEq)) (!! abl_toCmp s t m hr
					(mpbird (Lsyl abl_ccOf ,(sxb-natv #x94)) (iand (orld (iand ,same ,(fst bit))) ,(snd bit))) hx))))
		(theorem F pub abl_toLtu ((G wff) (N X V E L T Q D Y Z A B U class) (r k set) (bound m set)
				(hr #"G -> (abl_clear Q D /\ (abl_has L Q r k Y A /\ abl_has L Q r k Z B)) /\ pNat (x_reg r x_rax)")
				(hu #"G -> paLT A B /\ U = u1 \/ ~ paLT A B /\ U = mz")
				(hx #"G /\ (abl_spare (natv D) r m /\ x_reg m (natv D) = U) -> abl_does N X V E L T sx_Nil m k"))
			#"G -> abl_does N X V E L T (bl_to Q D (sx_bLtu Y Z)) r k"
			(let ((bit `(Lsyl abl_bitIs (iand (Lsyl (Lsyl anl anr) anr) (Lsyl hu anl)))))
				`(mpbird (Lsyl abl_doesOf (La1i abl_toIsLtu)) (!! abl_toCmp s t m hr
					(mpbird (Lsyl abl_ccOf ,(sxb-natv #x92)) (iand (orrd (iand ,same ,(fst bit))) ,(snd bit))) hx))))

		# -- Copies

		(define (moved d) `(Lsyl abl_spareMov (iand (iand (orld ,same) (Lsyl anl ,(h d 'anl 'anr 'anl))) ,(at d 1))))
		(def F abl_copies ((F Y class) (dummy i set)) wff #"(E. i F = sx_bZext i Y \/ F = sx_bWord Y) \/ E. i F = sx_bCode i Y")
		(theorem F pub abl_toCopy ((G wff) (N X V E L T Q D F Y U class) (r k set) (bound m set)
				(hr #"G -> (abl_clear Q D /\ abl_has L Q r k Y U) /\ abl_copies F Y")
				(hx #"G /\ (abl_spare (natv D) r m /\ x_reg m (natv D) = U) -> abl_does N X V E L T sx_Nil m k"))
			#"G -> abl_does N X V E L T (bl_to Q D F) r k"
			(let ((is (λ (form) `(mpbird (Lsyl abl_doesOf ,(tr (mp* 'bl_toEq same same 'anr) `(La1i ,form)))
						(!! abl_doOpMov m (iand (Lsyl ,(num 0) anl) (Lsyl (Lsyl ,(pth 'anl 'anr) hr) anl))
							(Lsyl hx (iand (Lsyl anl anl) (iand (Lsyl ,(moved 1) (iand (Lsyl anl anl) anr)) (Lsyl abl_movHas anr)))))))))
				`(Lmpd (Lsyl anr hr) (eord (eord (!! opsElim i (exp ,(is 'abl_toIsZext))) (exp ,(is 'abl_toIsWord))) (!! opsElim i (exp ,(is 'abl_toIsCode)))))))

		# -- Shifts

		(theorem F abl_downShl ((A K M S U class) (bound c set))
			#"((pNat A /\ pNat K) /\ (pNat M /\ pNat U)) /\ (paRem (pMul A (pow2 K)) (pow2 M) U /\ abl_down (a64_wrap (pMul A (a64_pow2 K))) M S) -> S = U"
			(let ((down (pth 'anr 'anr)) (g 'anl))
				(with-dummies (t) `(Lmpd (Lsyl (bi1i (!! abl_downIs c)) (Lsyl anr anr)) (Lcom12 (!! eex c (Lcom12 (exp
					,(mp* 'word_remUnique '(La1i word_powNat) `(Lsyl anl ,down) (pth g 'anl 'anr 'anr)
						(mp* 'abp_shDownShl (pth g 'anl 'anl 'anl) (pth g 'anl 'anl 'anr) (pth 'anr 'anl 'anl) (pth g 'anl 'anr 'anl) (pth 'anr 'anl 'anr) down)
						(pth g 'anr 'anl))))))))))
		(theorem F abl_shiftedOf ((A C P class)) #"A = C -> a64_wrap (pMul A P) = a64_wrap (pMul C P)" '(:steps (by congr)))
		(theorem F abl_wrapNat ((X class)) #"pNat (a64_wrap X)" (with-dummies (r) 'pTheNat))
		(define (shift d) (at d 2))
		(define (left d) `(Lsyl abl_shLeft (iand ,same (mpbid (Lsyl abl_shOpG ,(sxb-natv 4)) ,(shift d)))))
		(define (has-left d) (tr `(Lsyl abl_arithHas ,(left d)) `(Lsyl abl_shiftedOf (Lsyl abl_movHas ,(at d 1)))))
		(theorem F pub abl_toShl ((G wff) (N X V E L T Q D I C Y A U class) (r k set) (bound m set)
				(hr #"G -> (abl_clear Q D /\ abl_has L Q r k Y A) /\ ((sx_isNat I /\ yb_bits (natv I) U) /\ (sx_isNat C /\ paLT (natv C) u40))")
				(hu #"G -> paRem (pMul A (pow2 (natv C))) (pow2 (natv I)) U")
				(hx #"G /\ (abl_spare (natv D) r m /\ x_reg m (natv D) = U) -> abl_does N X V E L T sx_Nil m k"))
			#"G -> abl_does N X V E L T (bl_to Q D (sx_bShl I C Y)) r k"
			(let* ((bits (λ (d . path) (apply h (append (list d 'anr 'anl 'anr) path)))) (count (λ (d) `(Lsyl natvNat ,(h d 'anr 'anr 'anl)))) (nat-a (λ (d) `(Lsyl anl ,(h d 'anl 'anr 'anl))))
					(wrap `(sylc pMulNat ,(nat-a 2) (mpbird (Lsyl bNatCong (Lsyl abp_pow2Eq ,(count 2))) (La1i word_powNat)))))
				`(mpbird (Lsyl abl_doesOf (La1i abl_toIsShl))
					(!! abl_doOpMov u (iand ,(num 0) (Lsyl ,(pth 'anl 'anr) hr))
						(!! abl_doShift s s3 (iand (iand ,(num8 4) ,(num 1)) ,(h 1 'anr 'anr))
							(mpbird (!! exeqd s3 (Lsyl abl_shOpG ,(sxb-natv 4))) (Lsyl (!! abl_exShl s3) (Lsyl abl_destOf ,(num 1))))
							(!! abl_doMask m (iand (iand ,(num 2) (mpbird (Lsyl abl_wordIs ,(has-left 2)) (Lsyl abp_wrapW ,wrap)))
									(iand ,(h 2 'anr 'anl 'anl) (iand ,(bits 2 'anl 'anl 'anr) ,(bits 2 'anl 'anr))))
								(Lsyl hx (iand ,(up 3) (iand
									(Lsyl abl_spareTrans (iand ,(moved 3) (Lsyl abl_spareTrans (iand
										(Lsyl abl_spareArith (iand (iand (orld ,same) (La1i abl_wrapNat)) ,(left 3))) (Lsyl anl anr)))))
									(Lsyl (!! abl_downShl c) (iand (iand (iand ,(nat-a 3) ,(count 3)) (iand ,(bits 3 'anl 'anl 'anl) ,(bits 3 'anr 'anl)))
										(iand (Lsyl hu ,(up 3)) (mpbid (Lsyl abl_downFrom ,(has-left 3)) (Lsyl anr anr))))))))))))))
		(theorem F abl_shrIs ((R S A K U J class) (bound q t set))
			#"((pNat K /\ pNat U) /\ word_div A (pow2 K) U) /\ (x_reg R J = A /\ abl_shOp R S (Tb1 u2) J K) -> abl_spare J R S /\ x_reg S J = U"
			(let* ((g 'anl) (lt (pth 'anr 'anl 'anr 'anr)) (sum (pth 'anr 'anr 'anl)) (arith (pth 'anr 'anr 'anr)) (nK (pth g 'anl 'anl 'anl))
					(part `(mpbid (Lsyl abp_shrEqC (Lsyl abp_pow2Eq ,nK)) (iand ,lt ,(tr (sym (pth g 'anr 'anl)) sum)))))
				(with-dummies (w e o) `(Lmpd (Lsyl (!! abl_shRight q t) (iand ,same (Lsyl anr anr))) (Lcom12 (!! eex q (!! eex t (Lcom12 (exp (iand
					(Lsyl abl_spareArith (iand (iand (orld ,same) ,(pth 'anr 'anl 'anl)) ,arith))
					,(tr `(Lsyl abl_arithHas ,arith)
						(mp* 'abp_divUniq '(La1i word_powNat) (pth 'anr 'anl 'anl) (pth g 'anl 'anl 'anr) (mp* 'abp_divI (pth 'anr 'anl 'anr 'anl) (fst part) (sym (snd part))) (pth g 'anl 'anr)))))))))))))
		(theorem F pub abl_toLshr ((G wff) (N X V E L T Q D C Y A U class) (r k set) (bound m set)
				(hr #"G -> (abl_clear Q D /\ abl_has L Q r k Y A) /\ (pNat U /\ (sx_isNat C /\ paLT (natv C) u40))")
				(hu #"G -> word_div A (pow2 (natv C)) U")
				(hx #"G /\ (abl_spare (natv D) r m /\ x_reg m (natv D) = U) -> abl_does N X V E L T sx_Nil m k"))
			#"G -> abl_does N X V E L T (bl_to Q D (sx_bLshr C Y)) r k"
			(let* ((count (λ (d) `(Lsyl natvNat ,(h d 'anr 'anr 'anl)))) (has `(Lsyl abl_movHas ,(at 2 1)))
					(did `(Lsyl (!! abl_shrIs q t) (iand (iand (iand ,(count 2) ,(h 2 'anr 'anl)) (Lsyl hu ,(up 2))) (iand ,has (mpbid (Lsyl abl_shOpG ,(sxb-natv 5)) anr))))))
				`(mpbird (Lsyl abl_doesOf (La1i abl_toIsLshr))
					(!! abl_doOpMov u (iand ,(num 0) (Lsyl ,(pth 'anl 'anr) hr))
						(!! abl_doShift m s3 (iand (iand ,(num8 5) ,(num 1)) ,(h 1 'anr 'anr))
							(mpbird (!! exeqd s3 (Lsyl abl_shOpG ,(sxb-natv 5))) (Lsyl (!! abl_exShr s3) (iand (Lsyl abl_destOf ,(num 1))
								(iand (mpbird (Lsyl bNatCong (Lsyl abl_movHas anr)) (Lsyl anl ,(h 1 'anl 'anr 'anl))) ,(count 1)))))
							(Lsyl hx (iand ,(up 2) (iand (Lsyl abl_spareTrans (iand ,(moved 2) ,(fst did))) ,(snd did)))))))))
))
