# What an op leaves as it was
(define-library (backend amd64-baseline proof rest)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) fst snd pth)
		(only (model amd64 mem sem) bkM-ne)
		(only (bootstrap sx lib context) tr mp* sym)
		(only (backend amd64-bootstrap proof sx lits) nat)
		(prefix (only (backend amd64-baseline proof operand) F) backend/amd64-baseline/proof/operand:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/rest"))
		(import-unit F backend/amd64-baseline/proof/operand:F)
		(define same '(La1i mEqId))
		(define (some-d body) `(Lcom12 (!! eex d (Lcom12 (exp ,body)))))

		(def F abl_free ((I D class)) wff #"I = D \/ (I = x_rax \/ (I = u1 \/ I = x_flags))")
		(def F abl_spare ((D R S class) (dummy i set)) wff #"A. i (~ abl_free i D -> x_reg S i = x_reg R i) /\ (pNat (x_reg R x_rax) -> pNat (x_reg S x_rax))")
		(theorem F pub abl_spareSame ((D R class)) #"abl_spare D R R" '(iani (!! ax_gen i (a1i mEqId)) Lid))
		(theorem F abl_transAt ((P wff) (X Y Z class)) #"(P -> Y = X) -> (P -> Z = Y) -> (P -> Z = X)"
			`(exp (exp ,(tr '(Lmpd anr (Lsyl anr anl)) '(Lmpd anr (Lsyl anl anl))))))
		(theorem F pub abl_spareTrans ((D R S T class)) #"abl_spare D R S /\ abl_spare D S T -> abl_spare D R T"
			(with-dummies (a b) `(iand (Lmpd ,(pth 'anr 'anl) (Lsyl (!! al2imi i abl_transAt) ,(pth 'anl 'anl)))
				(exp (Lmpd (Lmpd anr ,(pth 'anl 'anl 'anr)) ,(pth 'anl 'anr 'anr))))))
		(theorem F abl_freeCg ((I J D class)) #"I = J -> (abl_free I D <-> abl_free J D)" '(:steps (by congr)))
		(theorem F pub abl_spareOthers ((J D R S class)) #"abl_free J D /\ abl_others J R S -> abl_spare D R S"
			(with-dummies (j) `(iand (Lmpd ,(pth 'anr 'anl) (!! alimd i (exp (exp (Lmpd
					(mtd anr (exp (mpbird (Lsyl abl_freeCg anr) ,(pth 'anl 'anl 'anl 'anl)))) ,(pth 'anl 'anr))))))
				,(pth 'anr 'anr))))
		(theorem F pub abl_spareMov ((J D V R S class)) #"(abl_free J D /\ pNat V) /\ x_movEffect R S J V -> abl_spare D R S"
			`(Lsyl abl_spareOthers (iand ,(pth 'anl 'anl) (Lsyl abl_othersOf (iand (iand anr ,same) ,(pth 'anl 'anr))))))
		(theorem F abl_arithHas ((R S J V class)) #"a64_arith R S J V -> x_reg S J = V" (with-dummies (j) '(Lsyl anl anl)))
		(theorem F abl_arithKeep ((R S J V I class)) #"a64_arith R S J V /\ (pNat I /\ (~ I = J /\ ~ I = x_flags)) -> x_reg S I = x_reg R I"
			(let ((not-it (λ side `(mpbird (noteqd (Lsyl Teqeq1 anr)) (Lsyl ,(apply pth (append '(anr anr) side)) anl)))))
				`(!! opsUse i (Lsyl abl_natSet ,(pth 'anr 'anl)) ,(tr '(Lsyl abl_regOf (opsSym anr))
					`(Lmpd ,(not-it 'anr) (Lmpd ,(not-it 'anl) (Lsyl (!! eal i) (Lsyl ,(pth 'anl 'anr) anl)))) '(Lsyl abl_regOf anr)))))
		(theorem F pub abl_spareArith ((J D V R S class)) #"(abl_free J D /\ pNat V) /\ a64_arith R S J V -> abl_spare D R S"
			`(iand (Lmpd ,(pth 'anr 'anr) (!! alimd i (exp (exp
						(Lmpd (mtd anr (exp (orrd (orrd (orrd anr))))) (Lmpd (mtd anr (exp (mpbird (Lsyl abl_freeCg anr) ,(pth 'anl 'anl 'anl 'anl 'anl)))) ,(pth 'anl 'anr)))))))
				(exp (casesda
					(mpbird (Lsyl bNatCong ,(tr `(Lsyl congr_x_reg (iand ,same anr)) `(Lsyl abl_arithHas ,(pth 'anl 'anl 'anr)))) ,(pth 'anl 'anl 'anl 'anr))
					(mpbird (Lsyl bNatCong (Lsyl abl_arithKeep (iand ,(pth 'anl 'anl 'anr) (iand (La1i pZeroNat) (iand anr (La1i ,(bkM-ne 0 16))))))) ,(pth 'anl 'anr))))))

		(theorem F abl_numFlags ((D class)) #"abl_num D -> ~ natv D = x_flags"
			`(mtd (La1i (ax_mp ,(nat 16) ordIrrefl)) (exp (mpbid (Lsyl word_ltCongL anr) ,(pth 'anl 'anr)))))
		(theorem F abl_spareReg ((E D R S class)) #"abl_spare D R S /\ (abl_home E /\ ~ natv E = D) -> x_reg S (natv E) = x_reg R (natv E)"
			(let* ((e (pth 'anl 'anr 'anl)) (no (λ (p) `(mpbird (noteqd (Lsyl Teqeq1 anr)) (Lsyl ,p anl)))))
				`(!! opsUse i (Lsyl abl_natSet (Lsyl natvNat (Lsyl anl (Lsyl anl (Lsyl anl anr))))) ,(tr '(Lsyl abl_regOf (opsSym anr))
					`(Lmpd (mpbird (La1i notor) (iand ,(no (pth 'anr 'anr)) (mpbird (La1i notor) (iand ,(no (pth 'anr 'anl 'anr 'anl 'anl))
							(mpbird (La1i notor) (iand ,(no (pth 'anr 'anl 'anr 'anl 'anr)) ,(no `(Lsyl abl_numFlags ,(pth 'anr 'anl 'anl)))))))))
						(Lsyl (!! eal i) ,(pth 'anl 'anl 'anl)))
					'(Lsyl abl_regOf anr)))))
		(theorem F pub abl_spareHeld ((P L R S K Y U D class))
			#"(abl_spare D R S /\ (sx_head P = sym_pReg -> ~ natv (sx_arg1 P) = D)) /\ abl_held P L R K Y U -> abl_held P L S K Y U"
			(with-dummies (e) `(Lmpd anr (eord (eord ,(some-d `(orld (orld (Lsyl (!! iex d) (iand (Lsyl anl anr) (iand ,(pth 'anr 'anr 'anl) ,(tr
						`(Lsyl abl_spareReg (iand ,(pth 'anl 'anl 'anl) (iand ,(pth 'anr 'anr 'anl)
							(mpbid (noteqd (Lsyl Teqeq1 (Lsyl natvEq ,(tr '(Lsyl sxx_arg1Eq (Lsyl anl anr)) '(La1i sx_arg1Node)))))
								(Lmpd ,(tr '(Lsyl sx_headEq (Lsyl anl anr)) '(La1i sx_headNode)) ,(pth 'anl 'anl 'anr))))))
						(pth 'anr 'anr 'anr))))))))
					(exp (orld (orrd anr)))) (exp (orrd anr))))))))
