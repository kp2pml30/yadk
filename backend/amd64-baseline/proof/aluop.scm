# What the code of a sum, a difference and a truncation leaves in its register
(define-library (backend amd64-baseline proof aluop)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) fst snd pth at up)
		(only (model amd64 mem sem) bkM-ne)
		(only (bootstrap sx lib context) tr mp* sym)
		(only (backend amd64-bootstrap proof sx lits) nat)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(only (backend amd64-baseline proof maskop) num8)
		(prefix (only (logic word arith unique) F) logic/word/arith/unique:)
		(prefix (only (backend amd64-baseline proof letop) F) backend/amd64-baseline/proof/letop:)
		(prefix (only (backend amd64-baseline proof maskop) F) backend/amd64-baseline/proof/maskop:)
		(prefix (only (backend amd64-baseline proof toeqs) F) backend/amd64-baseline/proof/toeqs:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/aluop"))
		(import-unit F logic/word/arith/unique:F)
		(import-unit F backend/amd64-baseline/proof/letop:F)
		(import-unit F backend/amd64-baseline/proof/maskop:F)
		(import-unit F backend/amd64-baseline/proof/toeqs:F)
		(define same '(La1i mEqId))
		(define (is k) `(La1i ,(sxb-isnat k)))
		(define (n k) `(La1i ,(nat k)))

		(def F abl_has ((L Q R K Y A class)) wff #"x_word A /\ abl_held (bl_place Q Y) L R K Y A")
		(def F abl_clear ((Q D class)) wff #"abl_home D /\ abl_vacant Q (natv D)")
		(theorem F abl_vacantCg ((Q Y Z D class))
			#"Y = Z -> ((sx_isNat Y /\ sx_head (bl_place Q Y) = sym_pReg -> ~ natv (sx_arg1 (bl_place Q Y)) = D) <-> (sx_isNat Z /\ sx_head (bl_place Q Z) = sym_pReg -> ~ natv (sx_arg1 (bl_place Q Z)) = D))"
			'(:steps (by congr)))
		(theorem F abl_vacantAt ((Q D Y class) (bound n set)) #"abl_vacant Q D /\ sx_isNat Y -> sx_head (bl_place Q Y) = sym_pReg -> ~ natv (sx_arg1 (bl_place Q Y)) = D"
			`(!! opsUse n (Lsyl sx_indSet anr) (exp (Lmpd (iand ,(pth 'anl 'anl 'anr) anr)
				(mpbid (Lsyl abl_vacantCg ,(pth 'anl 'anr)) (Lsyl (!! eal n) (Lsyl (bi1i (!! abl_vacantIs n)) ,(pth 'anl 'anl 'anl))))))))
		(theorem F pub abl_hasSpare ((L Q D R S K Y A class)) #"(abl_clear Q D /\ sx_isNat Y) /\ (abl_spare (natv D) R S /\ abl_has L Q R K Y A) -> abl_has L Q S K Y A"
			`(iand ,(pth 'anr 'anr 'anl) (Lsyl abl_spareHeld (iand (iand ,(pth 'anr 'anl) (Lsyl (!! abl_vacantAt n) (iand ,(pth 'anl 'anl 'anr) ,(pth 'anl 'anr)))) ,(pth 'anr 'anr 'anr)))))

		# -- What the mask leaves

		(theorem F abl_downIs ((V M S class) (bound c set)) #"abl_down V M S <-> E. c ((pNat c /\ pAdd c M = u40) /\ abp_shDown V c S)" 'biid)
		(define pow '(La1i word_powNat))
		(theorem F abl_downRest ((V M S class) (bound c set)) #"(pNat V /\ pNat M) /\ abl_down V M S -> pNat S /\ paRem V (pow2 M) S"
			(let ((down (pth 'anr 'anr)))
				(with-dummies (t) `(Lmpd (Lsyl (bi1i (!! abl_downIs c)) anr) (Lcom12 (!! eex c (Lcom12 (exp
					(iand (Lsyl anl ,down) ,(mp* 'abp_shDownRem (pth 'anl 'anl 'anl) (pth 'anr 'anl 'anl) (pth 'anl 'anl 'anr) (pth 'anr 'anl 'anr) down))))))))))
		(theorem F abl_downWrap ((A B M S class) (bound c set)) #"((pNat A /\ pNat B) /\ pNat M) /\ abl_down (a64_wrap (pAdd A B)) M S -> pNat S /\ paRem (pAdd A B) (pow2 M) S"
			(let ((down (pth 'anr 'anr)))
				(with-dummies (t) `(Lmpd (Lsyl (bi1i (!! abl_downIs c)) anr) (Lcom12 (!! eex c (Lcom12 (exp
					(iand (Lsyl anl ,down) ,(mp* 'abp_shDownAdd (pth 'anl 'anl 'anl 'anl) (pth 'anl 'anl 'anl 'anr) (pth 'anr 'anl 'anl) (pth 'anl 'anl 'anr) (pth 'anr 'anl 'anr) down))))))))))
		(theorem F abl_downDiff ((A B V M S class) (bound c set))
			#"(((pNat A /\ pNat B) /\ pNat M) /\ (paLT A (pow2 M) /\ (x_word V /\ a64_wrap (pAdd V B) = A))) /\ abl_down V M S -> paRem (pAdd S B) (pow2 M) A"
			(let ((down (pth 'anr 'anr)) (g 'anl))
				`(Lmpd (Lsyl (bi1i (!! abl_downIs c)) anr) (Lcom12 (!! eex c (Lcom12 (exp
					,(mp* 'abp_shDownSub (pth g 'anl 'anl 'anl 'anl) (pth g 'anl 'anl 'anl 'anr) (pth 'anr 'anl 'anl) (pth g 'anl 'anl 'anr) (pth 'anr 'anl 'anr)
						(pth g 'anl 'anr 'anr 'anl) (pth g 'anl 'anr 'anr 'anr) down (pth g 'anl 'anr 'anl)))))))))
		(theorem F pub abl_downAdd ((A B M S U class))
			#"((pNat A /\ pNat B) /\ (pNat M /\ pNat U)) /\ (paRem (pAdd A B) (pow2 M) U /\ abl_down (a64_wrap (pAdd A B)) M S) -> S = U"
			(let ((left `(Lsyl (!! abl_downWrap c) (iand (iand ,(pth 'anl 'anl) ,(pth 'anl 'anr 'anl)) ,(pth 'anr 'anr)))))
				(mp* 'word_remUnique pow (fst left) (pth 'anl 'anr 'anr) (snd left) (pth 'anr 'anl))))
		(theorem F pub abl_downRem ((V M S U class)) #"((pNat V /\ pNat M) /\ pNat U) /\ (paRem V (pow2 M) U /\ abl_down V M S) -> S = U"
			(let ((left `(Lsyl (!! abl_downRest c) (iand ,(pth 'anl 'anl) ,(pth 'anr 'anr)))))
				(mp* 'word_remUnique pow (fst left) (pth 'anl 'anr) (snd left) (pth 'anr 'anl))))
		(theorem F pub abl_downSub ((A B V M S U class))
			#"(((pNat A /\ pNat B) /\ (pNat M /\ pNat U)) /\ (paLT U (pow2 M) /\ paRem (pAdd U B) (pow2 M) A)) /\ ((x_word V /\ a64_wrap (pAdd V B) = A) /\ abl_down V M S) -> S = U"
			(let* ((a (pth 'anl 'anl 'anl 'anl)) (b (pth 'anl 'anl 'anl 'anr)) (m (pth 'anl 'anl 'anr 'anl)) (rem (pth 'anl 'anr 'anr)) (down (pth 'anr 'anr))
					(left `(Lsyl (!! abl_downRest c) (iand (iand ,(pth 'anr 'anl 'anl 'anl) ,m) ,down)))
					(diff `(Lsyl (!! abl_downDiff c) (iand (iand (iand (iand ,a ,b) ,m) (iand (Lsyl anl ,rem) ,(pth 'anr 'anl))) ,down))))
				(list 'word_subUniqueD pow a (fst left) (pth 'anl 'anl 'anr 'anr) b `(Lsyl anl ,(snd left)) (pth 'anl 'anr 'anl) diff rem)))

		# -- A name to the register, an operation with another name, and the mask

		(theorem F abl_numAt ((Q D class)) #"abl_clear Q D -> abl_num D /\ ~ natv D = u1" `(iand ,(pth 'anl 'anl) ,(pth 'anl 'anr 'anl 'anr)))
		(theorem F abl_stillHas ((R S T D A class)) #"((abl_num D /\ ~ natv D = u1) /\ x_movEffect R S (natv D) A) /\ abl_others u1 S T -> x_reg T (natv D) = A"
			(tr `(Lsyl abl_othersAt (iand anr (iand (Lsyl natvNat ,(pth 'anl 'anl 'anl 'anl)) ,(pth 'anl 'anl 'anr)))) `(Lsyl abl_movHas ,(pth 'anl 'anr))))
		(theorem F abl_toAlu ((G wff) (N X V E L T Q D I Y Z O M A B U class) (r k set) (bound u t s s3 m set)
				(hr #"G -> (abl_clear Q D /\ (abl_has L Q r k Y A /\ abl_has L Q r k Z B)) /\ (sx_isNat Z /\ (sx_isNat I /\ yb_bits (natv I) U))")
				(hm #"G -> (abl_num M /\ nat_lt M (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z)))) = sx_True) /\ (sx_isNat O /\ abl_group (natv M) (natv O))")
				(hs #"G /\ x_reg t (natv D) = A -> E. s3 cpu_quadOp t s3 (natv O) (natv D) B")
				(hd #"G /\ (x_reg t (natv D) = A /\ cpu_quadOp t s (natv O) (natv D) B) -> x_word (x_reg s (natv D)) /\ abl_spare (natv D) t s")
				(hu #"G /\ ((x_reg t (natv D) = A /\ cpu_quadOp t s (natv O) (natv D) B) /\ abl_down (x_reg s (natv D)) (natv I) (x_reg m (natv D))) -> x_reg m (natv D) = U")
				(hx #"G /\ (abl_spare (natv D) r m /\ x_reg m (natv D) = U) -> abl_does N X V E L T sx_Nil m k"))
			#"G -> abl_does N X V E L T (bl_mov Q D Y (bl_alu Q O M D Z (bl_mask I D sx_Nil))) r k"
			(let* ((h (λ (d . path) `(Lsyl (Lsyl ,(apply pth path) hr) ,(up d)))) (clear (λ (d) (h d 'anl 'anl))) (num (λ (d) `(Lsyl abl_numAt ,(clear d))))
					# what holds over D hypotheses, the second of which is the first instruction and the third the operation
					(moved (λ (d) `(Lsyl abl_spareMov (iand (iand (orld ,same) ,(h d 'anl 'anr 'anl 'anl 'anl)) ,(at d 1)))))
					(alu (λ (d) (at d 2)))
					(done (λ (d) `(iand (Lsyl abl_stillHas (iand (iand ,(num d) ,(at d 1)) (Lsyl anl ,(alu d)))) (Lsyl anr ,(alu d)))))
					(did (λ (d) `(Lsyl hd (iand ,(up d) ,(done d))))))
				`(!! abl_doOpMov u (iand ,(fst (num 0)) (Lsyl ,(pth 'anl 'anr 'anl) hr))
					(!! abl_doOpAlu t s s3
						(iand (iand (Lsyl hm anl) ,(fst (num 1))) (Lsyl abl_hasSpare (iand (iand ,(clear 1) ,(h 1 'anr 'anl)) (iand ,(moved 1) ,(h 1 'anl 'anr 'anr)))))
						(Lsyl hs (iand ,(up 2) (Lsyl abl_stillHas (iand (iand ,(num 2) ,(at 2 1)) anr))))
						(!! abl_doMask m
							(iand (iand ,(fst (num 2)) ,(fst (did 2))) (iand ,(h 2 'anr 'anr 'anl) (iand ,(h 2 'anr 'anr 'anr 'anl 'anl 'anr) ,(h 2 'anr 'anr 'anr 'anl 'anr))))
							(Lsyl hx (iand ,(up 3) (iand
								(Lsyl abl_spareTrans (iand ,(moved 3) (Lsyl abl_spareTrans (iand
									(Lsyl abl_spareOthers (iand (orrd (orrd (orld ,same))) (Lsyl anl ,(alu 3))))
									(Lsyl abl_spareTrans (iand ,(snd (did 3)) ,(pth 'anr 'anl)))))))
								(Lsyl hu (iand ,(up 3) (iand ,(done 3) ,(pth 'anr 'anr))))))))))))

		(theorem F abl_opAs ((R S O P J X class)) #"O = P -> (cpu_quadOp R S O J X <-> cpu_quadOp R S P J X)" '(:steps (by congr)))
		(define (no k v) `(Lsyl (absurd ,(bkM-ne k v)) anl))
		(theorem F abl_addOf ((R S J X class)) #"cpu_quadOp R S cpu_x03 J X -> a64_arith R S J (a64_wrap (pAdd (x_reg R J) X))"
			(with-dummies (y f) `(eori (eori ,(no 3 139) anr) (eori ,(no 3 43) (eori ,(no 3 35) (eori ,(no 3 11) ,(no 3 59)))))))
		(theorem F abl_subOf ((R S J X class) (bound y set)) #"cpu_quadOp R S cpu_x2B J X -> E. y ((x_word y /\ a64_wrap (pAdd y X) = x_reg R J) /\ a64_arith R S J y)"
			(with-dummies (f) `(eori (eori ,(no 43 139) ,(no 43 3)) (eori anr (eori ,(no 43 35) (eori ,(no 43 11) ,(no 43 59)))))))
		(theorem F abl_sumOf ((A C B class)) #"A = C -> a64_wrap (pAdd A B) = a64_wrap (pAdd C B)" '(:steps (by congr)))
		(theorem F abl_addDoes ((R S J A B class))
			#"(pNat A /\ pNat B) /\ (x_reg R J = A /\ cpu_quadOp R S (natv (sx_B1 (sx_B1 sx_Z))) J B) -> (x_word (x_reg S J) /\ abl_spare J R S) /\ x_reg S J = a64_wrap (pAdd A B)"
			(let* ((is-add `(Lsyl abl_addOf (mpbid (Lsyl abl_opAs ,(sxb-natv 3)) ,(pth 'anr 'anr)))) (sum `(Lsyl abl_sumOf ,(pth 'anr 'anl)))
					(has (tr `(Lsyl abl_arithHas ,is-add) sum)) (word `(Lsyl abp_wrapW (sylc pAddNat ,(pth 'anl 'anl) ,(pth 'anl 'anr)))))
				`(iand (iand (mpbird (Lsyl abl_wordIs ,has) ,word)
						(Lsyl abl_spareArith (iand (iand (orld ,same) (mpbird (Lsyl bNatCong ,sum) (Lsyl anl ,word))) ,is-add)))
					,has)))
		(theorem F abl_subDoes ((R S J A B class) (bound y set))
			#"x_reg R J = A /\ cpu_quadOp R S (natv (sx_B1 (sx_B1 (sx_B0 (sx_B1 (sx_B0 (sx_B1 sx_Z))))))) J B -> (x_word (x_reg S J) /\ abl_spare J R S) /\ a64_wrap (pAdd (x_reg S J) B) = A"
			(let ((has `(Lsyl abl_arithHas ,(pth 'anr 'anr))))
				`(Lmpd (Lsyl (!! abl_subOf y) (mpbid (Lsyl abl_opAs ,(sxb-natv 43)) anr)) (Lcom12 (!! eex y (Lcom12 (exp
					(iand (iand (mpbird (Lsyl abl_wordIs ,has) ,(pth 'anr 'anl 'anl))
							(Lsyl abl_spareArith (iand (iand (orld ,same) ,(pth 'anr 'anl 'anl 'anl)) ,(pth 'anr 'anr))))
						,(tr `(Lsyl abl_sumOf ,has) (pth 'anr 'anl 'anr) (pth 'anl 'anl))))))))))
		(theorem F abl_downFrom ((V W M S class)) #"V = W -> (abl_down V M S <-> abl_down W M S)" '(:steps (by congr)))

		(define (h d . path) `(Lsyl (Lsyl ,(apply pth path) hr) ,(up d)))
		(define word-a '(anl anr anl anl)) (define word-b '(anl anr anr anl))
		(define (hp d path . more) (apply h (cons d (append path more))))
		(define dest `(Lsyl abl_destOf (Lsyl anl (Lsyl abl_numAt ,(h 1 'anl 'anl)))))
		(define (nats d) `(iand (iand ,(hp d word-a 'anl) ,(hp d word-b 'anl)) (iand ,(h d 'anr 'anr 'anr 'anl 'anl 'anl) ,(h d 'anr 'anr 'anr 'anr 'anl))))
		(theorem F pub abl_toAdd ((G wff) (N X V E L T Q D I Y Z A B U class) (r k set) (bound m set)
				(hr #"G -> (abl_clear Q D /\ (abl_has L Q r k Y A /\ abl_has L Q r k Z B)) /\ (sx_isNat Z /\ (sx_isNat I /\ yb_bits (natv I) U))")
				(hu #"G -> paRem (pAdd A B) (pow2 (natv I)) U")
				(hx #"G /\ (abl_spare (natv D) r m /\ x_reg m (natv D) = U) -> abl_does N X V E L T sx_Nil m k"))
			#"G -> abl_does N X V E L T (bl_to Q D (sx_bAdd I Y Z)) r k"
			(let ((did (λ (g op) `(Lsyl abl_addDoes (iand (iand (Lsyl ,(hp 0 word-a 'anl) ,g) (Lsyl ,(hp 0 word-b 'anl) ,g)) ,op)))))
				`(mpbird (Lsyl abl_doesOf (La1i abl_toIsAdd)) (!! abl_toAlu u t s s3 m hr
					(iand ,(num8 0) (iand ,(is 3) (orld (orld (iand ,(sxb-natv 0) ,(sxb-natv 3))))))
					(mpbird (!! exeqd s3 (Lsyl abl_opAs ,(sxb-natv 3))) (Lsyl (!! abl_exAdd s3) ,dest))
					,(fst (did 'anl 'anr))
					(Lsyl abl_downAdd (iand ,(nats 1) (iand (Lsyl hu anl) (mpbid (Lsyl abl_downFrom ,(snd (did 'anl '(Lsyl anl anr)))) ,(pth 'anr 'anr)))))
					hx))))
		(theorem F pub abl_toSub ((G wff) (N X V E L T Q D I Y Z A B U class) (r k set) (bound m set)
				(hr #"G -> (abl_clear Q D /\ (abl_has L Q r k Y A /\ abl_has L Q r k Z B)) /\ (sx_isNat Z /\ (sx_isNat I /\ yb_bits (natv I) U))")
				(hu #"G -> paRem (pAdd U B) (pow2 (natv I)) A")
				(hx #"G /\ (abl_spare (natv D) r m /\ x_reg m (natv D) = U) -> abl_does N X V E L T sx_Nil m k"))
			#"G -> abl_does N X V E L T (bl_to Q D (sx_bSub I Y Z)) r k"
			(let ((did '(Lsyl (!! abl_subDoes y) (Lsyl anl anr))))
				`(mpbird (Lsyl abl_doesOf (La1i abl_toIsSub)) (!! abl_toAlu u t s s3 m hr
					(iand ,(num8 5) (iand ,(is 43) (orrd (orld (iand ,(sxb-natv 5) ,(sxb-natv 43))))))
					(mpbird (!! exeqd s3 (Lsyl abl_opAs ,(sxb-natv 43))) (Lsyl (!! abl_exSub s3) (iand ,dest (iand (mpbird (Lsyl abl_wordIs anr) ,(hp 1 word-a)) ,(hp 1 word-b)))))
					(Lsyl anl (Lsyl (!! abl_subDoes y) anr))
					(Lsyl abl_downSub (iand (iand ,(nats 1) (iand ,(h 1 'anr 'anr 'anr 'anr 'anr) (Lsyl hu anl)))
						(iand (iand (Lsyl ,(pth 'anl 'anl) ,did) (Lsyl anr ,did)) ,(pth 'anr 'anr))))
					hx))))

		(theorem F pub abl_toTrunc ((G wff) (N X V E L T Q D I Y A U class) (r k set) (bound m set)
				(hr #"G -> (abl_clear Q D /\ abl_has L Q r k Y A) /\ (sx_isNat I /\ yb_bits (natv I) U)")
				(hu #"G -> paRem A (pow2 (natv I)) U")
				(hx #"G /\ (abl_spare (natv D) r m /\ x_reg m (natv D) = U) -> abl_does N X V E L T sx_Nil m k"))
			#"G -> abl_does N X V E L T (bl_to Q D (sx_bTrunc I Y)) r k"
			(let* ((num (λ (d) `(Lsyl anl (Lsyl abl_numAt ,(h d 'anl 'anl))))) (word (λ (d) (h d 'anl 'anr 'anl))) (bits (λ (d . path) (apply h (append (list d 'anr 'anr) path)))) (has (λ (d) `(Lsyl abl_movHas ,(at d 1)))))
				`(mpbird (Lsyl abl_doesOf (La1i abl_toIsTrunc))
					(!! abl_doOpMov u (iand ,(num 0) (Lsyl ,(pth 'anl 'anr) hr))
						(!! abl_doMask m (iand (iand ,(num 1) (mpbird (Lsyl abl_wordIs ,(has 1)) ,(word 1))) (iand ,(h 1 'anr 'anl) (iand ,(bits 1 'anl 'anl 'anr) ,(bits 1 'anl 'anr))))
							(Lsyl hx (iand ,(up 2) (iand
								(Lsyl abl_spareTrans (iand (Lsyl abl_spareMov (iand (iand (orld ,same) (Lsyl anl ,(word 2))) ,(at 2 1))) (Lsyl anl anr)))
								(Lsyl abl_downRem (iand (iand (iand (Lsyl anl ,(word 2)) ,(bits 2 'anl 'anl 'anl)) ,(bits 2 'anr 'anl))
									(iand (Lsyl hu ,(up 2)) (mpbid (Lsyl abl_downFrom ,(has 2)) (Lsyl anr anr)))))))))))))
))
