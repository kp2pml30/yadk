# The moves whose sources wait in cells until all are read
(define-library (backend amd64-baseline proof movevia)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up pth fst snd)
		(backend amd64-baseline proof tac)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (bootstrap sx lib context) tr sym mp*)
		(prefix (only (backend amd64-baseline proof bank) F) backend/amd64-baseline/proof/bank:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/movevia"))
		(import-unit F backend/amd64-baseline/proof/bank:F)
		(define same '(La1i mEqId))

		(theorem F pub abl_elAt ((T class) (x set)) #"x e. T -> x ec. T" '(!! eex v (mpbid (Lsyl rec_ecEq (Lsyl (bi1i mSetEq) anl)) anr)))
		(def F abl_except ((Z W S class) (dummy i set)) wff #"A. i (sx_isList (abl_noTo i) W -> x_reg S i = x_reg Z i)")
		(def F abl_done ((N X V E L T J Z W P I K class) (dummy s m set)) wff
			#"A. s A. m (abl_except Z W s /\ (m e. P /\ abl_cells I K m) -> abl_does N X V E L T J s m)")
		(theorem F abl_doneCg ((N X V E L T J Z W P I K R S M H class))
			#"R = S /\ M = H -> ((abl_except Z W R /\ (M e. P /\ abl_cells I K M) -> abl_does N X V E L T J R M) <-> (abl_except Z W S /\ (H e. P /\ abl_cells I K H) -> abl_does N X V E L T J S H))"
			'(:steps (by congr)))
		(theorem F pub abl_doneAt ((N X V E L T J Z W P I K class) (s m set))
			#"abl_done N X V E L T J Z W P I K -> abl_except Z W s /\ (m e. P /\ abl_cells I K m) -> abl_does N X V E L T J s m"
			`(Lsyl (!! get q (bi1d (Lsyl abl_doneCg (iand ,same (bi2i mSetEq))))) (!! get t (bi1d (!! aleqd q (Lsyl abl_doneCg (iand (bi2i mSetEq) ,same)))))))
		(theorem F abl_doneOf ((N X V E L T J Z W P I I2 K class)) #"I = I2 -> (abl_done N X V E L T J Z W P I K <-> abl_done N X V E L T J Z W P I2 K)" '(:steps (by congr)))

		(def F abl_viaHas ((R Z P M Q W K class)) wff
			#"((sx_isNat Q /\ ~ sx_head Q = sym_Z) /\ paLT (pAdd (natv Q) (natv (list_len M))) abl_seats) /\ (abl_par2 R Z M W /\ K e. P)")
		(def F local abl_viaRun ((N X V E L T J Z P M Q W R K class)) wff
			#"abl_viaHas R Z P M Q W K /\ abl_done N X V E L T J Z W P (abl_slot Q) K -> abl_does N X V E L T (bl_via M Q J) R K")
		(def F local abl_viaAll ((N X V E L T Z P M R class) (dummy n w k j set)) wff #"A. n A. w A. k A. j abl_viaRun N X V E L T j Z P M n w R k")
		(theorem F abl_viaAllEq ((N X V E L T Z P M Q R class)) #"M = Q -> (abl_viaAll N X V E L T Z P M R <-> abl_viaAll N X V E L T Z P Q R)" '(:steps (by congr)))
		(theorem F abl_viaCg ((N X V E L T Z P M R Q W K J Q2 W2 K2 J2 class))
			#"(Q = Q2 /\ W = W2) /\ (K = K2 /\ J = J2) -> (abl_viaRun N X V E L T J Z P M Q W R K <-> abl_viaRun N X V E L T J2 Z P M Q2 W2 R K2)" '(:steps (by congr)))
		(theorem F abl_viaGet ((N X V E L T Z P M R class) (a b k c set))
			#"abl_viaAll N X V E L T Z P M R -> abl_viaRun N X V E L T c Z P M a b R k"
			(let* ((new '(bi2i mSetEq)) (cg (λ (q w k j) `(Lsyl abl_viaCg (iand (iand ,q ,w) (iand ,k ,j))))))
				`(Lsyl (!! get j (bi1d ,(cg same same same new))) (Lsyl (!! get h (bi1d (!! aleqd j ,(cg same same new same))))
					(Lsyl (!! get w (bi1d (!! aleqd h (!! aleqd j ,(cg same new same same)))))
						(!! get n (bi1d (!! aleqd w (!! aleqd h (!! aleqd j ,(cg new same same same)))))))))))
		(theorem F abl_viaHere ((N X V E L T Z P M R Q W J class) (k set))
			#"abl_viaAll N X V E L T Z P M R /\ ((ws_isSet Q /\ ws_isSet W) /\ ws_isSet J) -> abl_viaRun N X V E L T J Z P M Q W R k"
			`(!! opsUse a ,(pth 'anr 'anl 'anl) (!! opsUse b (Lsyl ,(pth 'anr 'anl 'anr) anl) (!! opsUse c (Lsyl ,(pth 'anr 'anr) ,(up 2))
				(mpbid (Lsyl abl_viaCg (iand (iand ,(at 3 1) ,(at 3 2)) (iand ,same ,(at 3 3)))) (Lsyl abl_viaGet (Lsyl anl ,(up 3))))))))

		(theorem F abl_loadAt ((K A B X class)) #"A = B -> (mem_raw_loadRel K A u8 X <-> mem_raw_loadRel K B u8 X)" '(:steps (by congr)))
		(theorem F abl_storeAt ((K A B X M class)) #"A = B -> (mem_raw_storeRel K A u8 X M <-> mem_raw_storeRel K B u8 X M)" '(:steps (by congr)))
		(theorem F abl_cellOf ((A B class)) #"A = B -> abp_cell A = abp_cell B" '(:steps (by congr)))
		(define (slot-cell q) `(Lsyl abl_cellOf (Lsyl abl_slotV ,q)))
		# a source fetched from its cell, to the target of X
		(theorem F abl_viaFetch ((N X0 V E L T J Z W P X Q K H class) (r set))
			#"((abl_moveOk r Z X /\ ws_isSet X) /\ ((sx_isNat Q /\ ~ sx_head Q = sym_Z) /\ paLT (natv Q) u1000)) /\ (mem_raw_storeRel K (abp_cell (abl_slot Q)) u8 (x_reg r (natv (sx_arg2 X))) H /\ abl_done N X0 V E L T J Z W P (abl_slot Q) K) -> abl_done N X0 V E L T (bl_fetch (sx_arg1 X) Q J) Z (sx_Cons X W) P (ms (abl_slot Q)) H"
			(let* ((ok (pth 'anl 'anl 'anl)) (nQ (pth 'anl 'anr 'anl 'anl)) (nS `(Lsyl anl (Lsyl abl_slotIn (iand ,nQ ,(pth 'anl 'anr 'anr))))) (store (pth 'anr 'anl))
					(in (λ (p) `(Lsyl ,p anl))) (cells (pth 'anr 'anr 'anr))
					# in the context /\ the state before /\ the move, then /\ no move of W is to i /\ whether X is
					(first (λ (d) `(Lsyl (Lsyl ,ok ,(up 2)) ,(up d))))
					(no `(sylc sx_isList_Cons (sylc abl_noToI (Lsyl ,(pth 'anl 'anl 'anr) ,(up 4)) (mtd anr (exp (opsSym anr)))) (Lsyl anr anl))))
				`(!! iald s (!! ialda m (mpbird (Lsyl abl_doesOf (Lsyl abl_fetchS ,(in (pth 'anl 'anr 'anl 'anr))))
					(!! abl_doGet t
						(iand ,(in `(Lsyl ,(pth 'anl 'anr 'anl 'anl) ,ok)) ,(in `(Lsyl abl_slotCell (iand ,nQ ,(pth 'anl 'anr 'anr)))))
						(iand (La1i abl_regSet) (mpbird (Lsyl abl_loadAt ,(in (slot-cell nQ))) (Lsyl abl_cellsKept (iand (iand ,(in nS) ,(in store)) (iand (La1i abl_regSet) ,cells)))))
						(Lmpd (iand
								(!! ialda i (casesd
									(exp ,(tr '(Lsyl abl_regOf anr) `(Lsyl (Lsyl abl_movHas anr) ,(up 2)) (sym `(Lsyl ,(pth 'anr 'anl) ,(first 2))) '(Lsyl abl_regOf (opsSym anr))))
									(exp ,(tr `(Lmpd anr (Lsyl (!! eal i) (Lsyl anr (Lsyl anr ,(up 2))))) `(Lmpd ,no (Lsyl (!! eal i) (Lsyl (Lsyl anl (Lsyl anr anl)) ,(up 2))))))))
								(Lsyl (iand ,(pth 'anr 'anr 'anl) (Lsyl abl_cellsStore (iand (iand ,(in nS) ,(in store)) ,cells))) anl))
							(Lsyl abl_doneAt (Lsyl ,(pth 'anr 'anr) ,(up 2))))))))))

		(theorem F abl_fitsNext ((Q X M class)) #"sx_isNat Q /\ sx_isList sxt_Move (sx_Cons X M) -> pNat (natv (list_len M)) /\ pAdd (natv Q) (natv (list_len (sx_Cons X M))) = pAdd (natv (nat_inc Q)) (natv (list_len M))"
			(let* ((lT '(sylc list_lenTy (Lsyl anr (Lsyl abl_listCons anr)) (La1i sxt_MoveSized))) (nL `(Lsyl natvNat ,lT)) (nQ '(Lsyl natvNat anl)))
				`(iand ,nL ,(tr `(sylc pAddEq ,same ,(tr '(Lsyl natvEq (Lsyl abl_lenCons anr)) `(Lsyl sxa_incV ,lT)))
					(sym (tr `(sylc pAddEq (Lsyl sxa_incV anl) ,same) `(DaddS1 ,nQ ,nL) (sym `(DaddS2 ,nQ ,nL))))))))
		(theorem F abl_incHead ((Q class)) #"sx_isNat Q -> ~ sx_head (nat_inc Q) = sym_Z"
			(let ((ne (λ (c) `(exp (mtbird (Teqeq1d (Lsyl anl anr)) (La1i ,(sx-sym-ne c 'Z)))))))
				`(Lmpd (Lsyl sx_isNatInv nat_incTy) (eord (eord
						(exp (sylc absurd (Lsyl pPeano1 (Lsyl natvNat anl)) ,(tr '(opsSym (Lsyl sxa_incV anl)) '(Lsyl natvEq anr) '(La1i natv_Z)))) ,(ne 'B0)) ,(ne 'B1)))))

		(define has (pth 'anr 'anl))
		(define par `(Lsyl ,(pth 'anr 'anl) ,has))
		(define ok `(Lsyl abl_moverIs (Lsyl anl (Lsyl abl_listCons (Lsyl anl (Lsyl abl_parLists ,par))))))
		(define full `(Lsyl abl_moverTy (Lsyl anl (Lsyl abl_parLists ,par))))
		(define nQ `(Lsyl ,(pth 'anl 'anl 'anl) ,has))
		(define fits `(Lsyl abl_fitsNext (iand ,nQ ,full)))
		(define seat `(abp_leLt (Lsyl natvNat ,nQ) (Lsyl natvNat (sylc list_lenTy ,full (La1i sxt_MoveSized))) ,same (Lsyl ,(pth 'anl 'anr) ,has)))
		(define low `(Lsyl abl_seatsIn (iand (Lsyl natvNat ,nQ) ,seat)))
		(define nums `(Lsyl ,(pth 'anl 'anr 'anl) ,ok))
		# the only move, straight to its target
		(theorem F abl_viaLast ((N X V E L T Z P class) (x l n w r k j set))
			#"(l = sx_Nil /\ abl_bank P) /\ (abl_viaHas r Z P (sx_Cons x l) n w k /\ abl_done N X V E L T j Z w P (abl_slot n) k) -> abl_does N X V E L T (bl_via (sx_Cons x l) n j) r k"
			(let ((one `(sylc sx_Cons_eq ,same ,(pth 'anl 'anl))))
				`(mpbird (Lsyl abl_doesOf ,(tr (mp* 'bl_viaEq one same same) (mp* 'abl_viaOne `(mpbid (Lsyl sx_indCong ,one) ,full) '(La1i xSetS) '(La1i xSetS))))
					(!! abl_doMov s ,nums (Lmpd (iand
							(!! ialda i (opsSym (Lmpd (iand (mpbird (Lsyl sx_indCong (Lsyl ,(pth 'anl 'anl) ,(up 2))) (La1i sx_isList_Nil)) anr)
								(Lsyl (!! eal i) (Lsyl (Lsyl (!! abl_parStep i) (iand (Lsyl ,par anl) anr)) anl)))))
							(iand (Lsyl ,(pth 'anr 'anr) (Lsyl ,has anl)) (La1i abl_cellsRefl)))
						(Lsyl abl_doneAt (Lsyl ,(pth 'anr 'anr) anl)))))))
		# a source to its cell, the others, and the source from there
		(theorem F abl_viaFirst ((N X V E L T Z P class) (x l n w r k j set))
			#"((~ sx_head l = sym_Nil /\ abl_bank P) /\ abl_viaAll N X V E L T Z P l r) /\ (abl_viaHas r Z P (sx_Cons x l) n w k /\ abl_done N X V E L T j Z w P (abl_slot n) k) -> abl_does N X V E L T (bl_via (sx_Cons x l) n j) r k"
			(let* ((in (λ (p) `(Lsyl ,p anl))) (slot `(Lsyl abl_slotSeat (iand ,nQ ,seat))) (store `(mpbid (Lsyl abl_storeAt ,(in (slot-cell nQ))) anr))
					(kP `(Lsyl abl_elAt (Lsyl ,(pth 'anr 'anr) ,has))))
				`(mpbird (Lsyl abl_doesOf ,(tr (mp* 'abl_viaCons full '(La1i xSetS) '(La1i xSetS) (pth 'anl 'anl 'anl)) `(Lsyl abl_keepS (Lsyl ,(pth 'anl 'anl 'anr) ,has))))
					(!! abl_doStore m (iand (iand (Lsyl anr ,nums) (Lsyl ,(pth 'anr 'anr) ,ok)) (Lsyl abl_slotCell (iand ,nQ ,low)))
						(Lmpd (iand
								(iand (iand (iand ,(in `(Lsyl nat_incTy ,nQ)) ,(in `(Lsyl abl_incHead ,nQ))) ,(in `(mpbid (Lsyl word_ltCongL ,(snd fits)) (Lsyl ,(pth 'anl 'anr) ,has))))
									(iand ,(in `(Lsyl abl_parLate ,par)) (Lsyl sx_elOf (Lsyl abl_bankAt (iand (iand ,(in (pth 'anl 'anl 'anr)) ,(in kP)) (iand ,(in slot) (iand (La1i abl_regSet) ,store)))))))
								(mpbird (Lsyl abl_doneOf ,(in `(Lsyl abl_slotInc ,nQ))) (Lsyl abl_viaFetch (iand
									(iand ,(in `(iand ,ok (La1i xSetS))) ,(in `(iand (Lsyl ,(pth 'anl 'anl) ,has) ,low))) (iand ,store ,(in (pth 'anr 'anr)))))))
							(Lsyl abl_viaHere (iand ,(in (pth 'anl 'anr)) (iand
								(iand ,(in `(Lsyl sx_indSet (Lsyl nat_incTy ,nQ))) (La1i (ax_mp xSetS (ax_mp xSetS sx_Cons_set))))
								,(in (mp* 'bl_fetchSet `(Lsyl sx_indSet (Lsyl ,(pth 'anl 'anl) ,nums)) '(La1i xSetS) '(La1i xSetS)))))))))))
		(theorem F abl_viaNone((N X V E L T Z P class) (n w r k j set))
			#"abl_viaHas r Z P sx_Nil n w k /\ abl_done N X V E L T j Z w P (abl_slot n) k -> abl_does N X V E L T (bl_via sx_Nil n j) r k"
			`(mpbird (Lsyl abl_doesOf ,(mp* 'abl_viaNil '(La1i sx_isList_Nil) '(La1i xSetS) '(La1i xSetS)))
				(Lmpd (iand (!! ialda i (opsSym (Lmpd (iand (La1i sx_isList_Nil) anr) (Lsyl (!! eal i) (Lsyl (Lsyl anr ,(pth 'anl 'anr 'anl)) anl)))))
					(iand ,(pth 'anl 'anr 'anr) (La1i abl_cellsRefl))) (Lsyl abl_doneAt anr))))
		(theorem F abl_viaIs ((N X V E L T Z P M class) (r set)) #"abl_bank P -> sx_isList sxt_Move M -> abl_viaAll N X V E L T Z P M r"
			(let ((all (λ (p) `(!! iald n (!! iald w (!! iald k (!! iald j ,p)))))))
				(by-list 'abl_viaAllEq (all '(La1i abl_viaNone))
					(all `(exp (Lmpd (Lsyl sx_isListInv ,(at 4 2)) (eord
						(exp (Lsyl abl_viaLast (iand (iand anr ,(up 5)) ,(at 5 4))))
						(exp (Lsyl abl_viaFirst (iand (iand (iand (mtbird (Teqeq1d (Lsyl anl anr)) (La1i ,(sx-sym-ne 'Cons 'Nil))) ,(up 5)) (Lsyl ,(ih 'abl_viaAllEq 3) ,(up 2))) ,(at 5 4)))))))))))
		(theorem F pub abl_viaDoes ((N X V E L T J Z P M Q W class) (r k set))
			#"abl_bank P -> sx_isList sxt_Move M -> ((ws_isSet Q /\ ws_isSet W) /\ ws_isSet J) /\ (abl_viaHas r Z P M Q W k /\ abl_done N X V E L T J Z W P (abl_slot Q) k) -> abl_does N X V E L T (bl_via M Q J) r k"
			'(exp (exp (Lmpd (Lsyl anr anr) (Lsyl abl_viaHere (iand (Lsyl (imp abl_viaIs) anl) (Lsyl anl anr)))))))
))
