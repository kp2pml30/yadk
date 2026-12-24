# The cells where sources wait, and the memories that differ only there
(define-library (backend amd64-baseline proof bank)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up pth fst snd)
		(only (bootstrap sx lib context) tr sym mp*)
		(only (backend amd64-bootstrap proof sx lits) nat add mul lt)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(prefix (only (backend amd64-baseline proof movesort) F) backend/amd64-baseline/proof/movesort:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/bank"))
		(import-unit F backend/amd64-baseline/proof/movesort:F)
		(define (n k) `(La1i ,(nat k)))

		(def F abl_seats () class #"Tb1 (Tb0 (Tb1 u1))")
		(def F abl_bank ((P class) (dummy k y x m set)) wff
			#"A. k A. y A. x A. m ((k ec. P /\ (pNat y /\ (~ paLT y u1000 /\ paLT y (pAdd u1000 abl_seats)))) /\ mem_raw_storeRel k (abp_cell y) u8 x m -> m ec. P)")
		(theorem F abl_bankCg ((P Y U X W class) (k m set))
			#"Y = U /\ X = W -> (((k ec. P /\ (pNat Y /\ (~ paLT Y u1000 /\ paLT Y (pAdd u1000 abl_seats)))) /\ mem_raw_storeRel k (abp_cell Y) u8 X m) <-> ((k ec. P /\ (pNat U /\ (~ paLT U u1000 /\ paLT U (pAdd u1000 abl_seats)))) /\ mem_raw_storeRel k (abp_cell U) u8 W m))"
			'(:steps (by congr)))
		(theorem F abl_storeTo ((K A X M H class)) #"M = H -> (mem_raw_storeRel K A u8 X M <-> mem_raw_storeRel K A u8 X H)" '(:steps (by congr)))
		(theorem F abl_storeOn ((K L A X M class)) #"K = L -> (mem_raw_storeRel K A u8 X M <-> mem_raw_storeRel L A u8 X M)" '(:steps (by congr)))
		(theorem F abl_bankGet((P class) (k m c d set))
			#"abl_bank P -> (k ec. P /\ (pNat c /\ (~ paLT c u1000 /\ paLT c (pAdd u1000 abl_seats)))) /\ mem_raw_storeRel k (abp_cell c) u8 d m -> m ec. P"
			(let ((m-eq '(imeqd (aneqd (La1i Lbiid) (Lsyl abl_storeTo (bi2i mSetEq))) rec_ecEq))
					(cg '(imeqd (Lsyl abl_bankCg (iand (bi2i mSetEq) (La1i mEqId))) (La1i Lbiid))) (cg2 '(imeqd (Lsyl abl_bankCg (iand (La1i mEqId) (bi2i mSetEq))) (La1i Lbiid)))
					(k-eq '(imeqd (aneqd (aneqd rec_ecEq (La1i Lbiid)) (Lsyl abl_storeOn (bi2i mSetEq))) (La1i Lbiid))))
				`(Lsyl (!! get m2 (bi1d ,m-eq)) (Lsyl (!! get x (bi1d (!! aleqd m2 ,cg2))) (Lsyl (!! get y (bi1d (!! aleqd x (!! aleqd m2 ,cg))))
					(!! get k2 (bi1d (!! aleqd y (!! aleqd x (!! aleqd m2 ,k-eq))))))))))
		(theorem F pub abl_bankAt ((P Y X class) (k m set))
			#"(abl_bank P /\ k ec. P) /\ ((pNat Y /\ (~ paLT Y u1000 /\ paLT Y (pAdd u1000 abl_seats))) /\ (xSet X /\ mem_raw_storeRel k (abp_cell Y) u8 X m)) -> m ec. P"
			`(!! opsUse c (Lsyl abl_natSet ,(pth 'anr 'anl 'anl)) (!! opsUse d (Lsyl ,(pth 'anr 'anr 'anl) anl)
				(Lmpd (mpbird (Lsyl abl_bankCg (iand ,(at 2 1) ,(at 2 2)))
						(Lsyl (iand (iand ,(pth 'anl 'anr) ,(pth 'anr 'anl)) ,(pth 'anr 'anr 'anr)) ,(up 2)))
					(Lsyl abl_bankGet (Lsyl ,(pth 'anl 'anl) ,(up 2)))))))

		(def F abl_cells ((I K M class) (dummy y x set)) wff
			#"A. y A. x ((pNat y /\ paLT y I) /\ mem_raw_loadRel K (abp_cell y) u8 x -> mem_raw_loadRel M (abp_cell y) u8 x)")
		(theorem F abl_cellsCg ((I K M Y U X W class))
			#"Y = U /\ X = W -> (((pNat Y /\ paLT Y I) /\ mem_raw_loadRel K (abp_cell Y) u8 X -> mem_raw_loadRel M (abp_cell Y) u8 X) <-> ((pNat U /\ paLT U I) /\ mem_raw_loadRel K (abp_cell U) u8 W -> mem_raw_loadRel M (abp_cell U) u8 W))"
			'(:steps (by congr)))
		(theorem F abl_cellsGet ((I K M class) (c d set))
			#"abl_cells I K M -> (pNat c /\ paLT c I) /\ mem_raw_loadRel K (abp_cell c) u8 d -> mem_raw_loadRel M (abp_cell c) u8 d"
			'(Lsyl (!! get x (bi1d (Lsyl abl_cellsCg (iand (La1i mEqId) (bi2i mSetEq))))) (!! get y (bi1d (!! aleqd x (Lsyl abl_cellsCg (iand (bi2i mSetEq) (La1i mEqId))))))))
		(theorem F pub abl_cellsAt ((I K M Y X class))
			#"abl_cells I K M /\ ((pNat Y /\ paLT Y I) /\ (xSet X /\ mem_raw_loadRel K (abp_cell Y) u8 X)) -> mem_raw_loadRel M (abp_cell Y) u8 X"
			`(Lmpd (iand (Lsyl anl anr) (Lsyl anr (Lsyl anr anr))) (!! opsUse c (Lsyl abl_natSet ,(pth 'anr 'anl 'anl)) (!! opsUse d (Lsyl ,(pth 'anr 'anr 'anl) anl)
				(mpbid (Lsyl abl_cellsCg (iand ,(at 2 1) ,(at 2 2))) (Lsyl abl_cellsGet (Lsyl anl ,(up 2))))))))
		(theorem F pub abl_cellsRefl ((I K class)) #"abl_cells I K K" '(!! ax_gen y (!! ax_gen x anr)))
		(theorem F pub abl_cellsStore ((I K X H M class))
			#"(pNat I /\ mem_raw_storeRel K (abp_cell I) u8 X H) /\ abl_cells (ms I) H M -> abl_cells I K M"
			`(!! iald y (!! ialda x (Lsyl abl_cellsAt (iand (Lsyl anr anl) (iand
				(iand ,(pth 'anr 'anl 'anl) (Lmpd (Lsyl ordLtSuccSelf,(pth 'anl 'anl 'anl)) (Lmpd ,(pth 'anr 'anl 'anr) (Lsyl ordTrans ,(pth 'anr 'anl 'anl)))))
				(iand (La1i xSetS) (Lmpd ,(pth 'anr 'anr) (Lsyl abl_cellKeep (iand
					(iand (iand ,(pth 'anl 'anl 'anl) ,(pth 'anr 'anl 'anl)) (mtd (Lsyl ordIrrefl ,(pth 'anl 'anl 'anl)) (exp (mpbid (Lsyl word_ltCongL anr) (Lsyl ,(pth 'anr 'anl 'anr) anl)))))
					,(pth 'anl 'anl 'anr)))))))))))
		(theorem F pub abl_cellsKept ((I K X H M class))
			#"(pNat I /\ mem_raw_storeRel K (abp_cell I) u8 X H) /\ (xSet X /\ abl_cells (ms I) H M) -> mem_raw_loadRel M (abp_cell I) u8 X"
			'(Lsyl abl_cellsAt (iand (Lsyl anr anr) (iand (iand (Lsyl anl anl) (Lsyl ordLtSuccSelf(Lsyl anl anl))) (iand (Lsyl anl anr) (Lsyl abl_cellGet anl))))))

		(def F abl_slot ((N class)) class #"pAdd (natv N) u1000")
		(theorem F pub abl_slotV ((N class))
			#"sx_isNat N -> natv (nat_add N (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z)))))))))))))) = abl_slot N"
			(tr `(sylc sxa_addV Lid (La1i ,(sxb-isnat 4096))) `(sylc pAddEq (La1i mEqId) ,(sxb-natv 4096))))
		(theorem F pub abl_slotInc ((N class)) #"sx_isNat N -> abl_slot (nat_inc N) = ms (abl_slot N)"
			(tr '(sylc pAddEq sxa_incV (La1i mEqId)) `(DaddS1 natvNat ,(n 4096))))
		(theorem F pub abl_slotIn ((N class))
			#"sx_isNat N /\ paLT (natv N) u1000 -> pNat (abl_slot N) /\ (~ paLT (abl_slot N) u1000 /\ paLT (abl_slot N) u2000)"
			(let ((nN '(Lsyl natvNat anl)))
				`(iand (sylc pAddNat ,nN ,(n 4096)) (iand
					(mtbird (Lsyl word_ltCongL (Daddcom ,nN ,(n 4096))) (sylc ordAddNot ,(n 4096) ,nN))
					(mpbird (Lsyl word_ltCongL (Daddcom ,nN ,(n 4096))) (mpbid (Lsyl ordLtCongR (La1i ,(add 4096 4096)))
						(Lmpd anr (sylc ordAddL ,nN ,(n 4096)))))))))
		(theorem F pub abl_seatsIn ((A class)) #"pNat A /\ paLT A abl_seats -> paLT A u1000" (mp* 'ordTrans 'anl 'anr `(La1i ,(lt 13 4096))))
		(theorem F pub abl_slotSeat ((N class))
			#"sx_isNat N /\ paLT (natv N) abl_seats -> pNat (abl_slot N) /\ (~ paLT (abl_slot N) u1000 /\ paLT (abl_slot N) (pAdd u1000 abl_seats))"
			(let* ((nN '(Lsyl natvNat anl)) (in `(Lsyl abl_slotIn (iand anl (Lsyl abl_seatsIn (iand ,nN anr))))))
				`(iand ,(fst in) (iand ,(pth in 'anr 'anl) (mpbird (Lsyl word_ltCongL (Daddcom ,nN ,(n 4096))) (Lmpd anr (sylc ordAddL ,nN ,(n 4096))))))))
		(theorem F pub abl_slotCell((N class))
			#"sx_isNat N /\ paLT (natv N) u1000 -> abl_cellNo (nat_add N (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z))))))))))))))"
			`(iand (sylc nat_addTy anl (La1i ,(sxb-isnat 4096))) (mpbird (Lsyl word_ltCongL (Lsyl abl_slotV anl)) (Lsyl anr (Lsyl anr abl_slotIn)))))
))
