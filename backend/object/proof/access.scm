# The accesses of the program to its objects, in the arena
(define-library (backend object proof access)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(prefix (only (backend object proof heapset) F) backend/object/proof/heapset:)
		(prefix (only (backend amd64-bootstrap proof prog) F) backend/amd64-bootstrap/proof/prog:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/access"))
		(import-unit F backend/object/proof/heapset:F)
		(import-unit F backend/amd64-bootstrap/proof/prog:F)
		(define F (congr-lemmas F '((obl_heap 6 #t) (obl_within 4 #t))))
		(define V 'xSetS)
		(define (mps f . args) (fold (λ (acc a) `(Lmpd ,a ,acc)) `(Lsyl ,f ,(car args)) (cdr args)))
		(define (all names p) (foldr (λ (x p) `(!! iald ,x ,p)) p names))
		(define (elim names p) (foldr (λ (x p) `(!! opsElim ,x ,p)) `(exp ,p) names))
		(define (congr name . eqs) `(Lsyl ,name ,(foldr (λ (p q) (if q (list 'iand p q) p)) #f eqs)))

		# --`mz` has no slot and no octet
		(theorem F obl_noBelow ((A R class)) #"pNat A /\ R = mz -> ~ paLT A R" (proof (by lia :cert ((0 1)))))
		(theorem F obl_slotNn ((W L A H P N class) (bound o k r b s d p set))
			#"obl_heap W L A H P N /\ yo_has H o k r b s d -> pNat p /\ paLT p r -> ~ o = mz"
			`(exp (Lmpd ,(mps 'obl_cellsAt '(Lsyl (Lsyl anr anlr) anll) 'anlr) (eord
				(exp (sylc absurd (Lsyl obl_noBelow (iand (Lsyl anl anlr) (Lsyl anll (Lsyl anr anr)))) (Lsyl anr anlr)))
				(exp anrl)))))
		(theorem F obl_someBelow1 ((P K class)) #"pNat P /\ K = u1 -> paLT mz (pAdd P K)" (proof (by lia :cert ((0 -1)))))
		(theorem F obl_someBelow8 ((P K class)) #"pNat P /\ K = u8 -> paLT mz (pAdd P K)" (proof (by lia :cert ((0 -1)))))
		(theorem F obl_noSlice () #"bytes_slice mz mz mz = mz" '(ax_mp bytes_emptySeq bytes_endSlice))
		(theorem F obl_noOctets ((D Q K class)) #"D = mz /\ pNat Q -> ~ (mem_raw_size K /\ mem_raw_readable D Q K)"
			`(casesd (exp (sylc absurd
					,(mps 'obl_sliceBound '(iand anlr (La1i pZeroNat)) 'anrl
						`(mpbid ,(congr 'congr_mem_raw_readable '(mEqTrd anll (opsSym (La1i obl_noSlice))) same same) anrr))
					(Lmpd anrl (eord (exp (Lsyl obl_someBelow1 (iand (Lsyl anlr anl) anr))) (exp (Lsyl obl_someBelow8 (iand (Lsyl anlr anl) anr)))))))
				idd))
		(theorem F obl_octetsNn ((W L A H P N Q K class) (bound o k r b s d set))
			#"obl_heap W L A H P N /\ yo_has H o k r b s d -> pNat Q -> mem_raw_size K /\ mem_raw_readable d Q K -> ~ o = mz"
			`(exp (exp (Lmpd ,(mps 'obl_cellsAt '(Lsyl (Lsyl anr anlr) (Lsyl anl anll)) '(Lsyl anr anll)) (eord
				(exp (sylc absurd (Lsyl obl_noOctets (iand (Lsyl anr (Lsyl anr anr)) (Lsyl anlr anl))) anlr))
				(exp anrl))))))

		# --Slots, in ((heap /\ has) /\ ((at /\ slot) /\ below))
		(define at '(Lsyl anl anrl))
		(define slot '(Lsyl anr anrl))
		(define nn `(iand ,at ,(mps 'obl_slotNn 'anl `(iand (Lsyl anll ,slot) anrr))))
		(define body `(Lsyl anl (sylc obl_heapBody anl ,nn)))
		(theorem F obl_slotNn2 ((W L A H P N class) (bound o k r b s d v p q set))
			#"(obl_heap W L A H P N /\ yo_has H o k r b s d) /\ ((pr o v e. A /\ obl_slotAt v p q) /\ paLT p r) -> (pr o v e. A /\ ~ o = mz) /\ obl_body W L A v r b s d"
			`(iand ,nn ,body))
		(theorem F pub obl_slotGet ((W L A H P N class) (bound o k r b s d v p x q y set))
			#"obl_heap W L A H P N /\ yo_has H o k r b s d -> (pr o v e. A /\ obl_slotAt v p q) /\ (paLT p r /\ pr p x e. s) -> E. y (obl_any L A x y /\ mem_raw_loadRel W q u8 y)"
			`(exp ,(mps '(!! obl_slotsAt p x q y) '(Lsyl anl (Lsyl anr (Lsyl anr (Lsyl obl_slotNn2 (iand anl (iand anrl (Lsyl anl anrr))))))) '(Lsyl anl anrr) '(Lsyl anr anrr) slot)))
		(theorem F obl_slotLow ((V R B U N I Q class))
			#"obl_region V R B U N -> obl_slotAt V I Q -> paLT I R -> (pNat Q /\ pNat u8) /\ (~ paLT Q U /\ ~ paLT (pAdd U (pMul u8 R)) (pAdd Q u8))"
			(proof (by lia :cert (#false (((0 1) (2 -1) (3 8)) ((2 1) (0 -1)))))))
		(theorem F pub obl_slotFits ((W L A H P N class) (bound o k r b s d v p q set))
			#"obl_heap W L A H P N /\ yo_has H o k r b s d -> (pr o v e. A /\ obl_slotAt v p q) /\ paLT p r -> mem_raw_readable W q u8"
			`(exp (Lmpd (Lsyl anl (Lsyl anr obl_slotNn2)) ,(elim '(u n) (let ((in (mps 'obl_slotLow 'anrl (pth 'anl 'anr 'anl 'anr) (pth 'anl 'anr 'anr))) (u-n '(Lsyl obl_regionNat anrl)))
				(mps 'abp_winRead (fst u-n) (fst (fst in)) (snd (fst in)) (fst (snd in)) (snd (snd in)) (pth 'anr 'anr 'anl)))))))
		(theorem F pub obl_slotPut ((W L A H P N W2 class) (bound o k r b s d v p q set) (x y set))
			#"obl_heap W L A H P N /\ yo_has H o k r b s d -> (pr o v e. A /\ obl_slotAt v p q) /\ paLT p r -> obl_any L A x y /\ mem_raw_storeRel W q u8 y W2 -> obl_heap W2 L A (yb_set H o (yo_object k r b (yb_set s p x) d)) P N"
			(let ((nn '(Lsyl obl_slotNn2 anl)) (slot (pth 'anlr 'anl 'anr)) (below (snd 'anlr)))
				`(exp (exp (!! opsUse t (La1i (abp_setSet ,V ,(pS V V))) (mpbid
					,(congr 'congr_obl_heap same same same (congr 'congr_yb_set same same (congr 'congr_yo_object same same same 'anr same)) same same)
					,(mps '(!! obl_heapSet o k r b v) `(Lsyl (iand anll ,(fst nn)) anl)
						`(iand (iand ,(all '(u n) `(exp ,(mps 'obl_slotIn 'anr `(Lsyl ,slot anll) `(Lsyl ,below anll)))) (Lsyl anrr anl))
							(mpbird ,(congr 'congr_obl_body same same same same same same 'anr same)
								(Lsyl ,(mps `(obl_bodySlot ,V ,V ,V) (snd nn) `(iand (iand ,slot ,below) anr)) anl))))))))))

		# --Octets
		(theorem F obl_octetsNn2 ((W L A H P N Q K class) (bound o k r b s d v set))
			#"((obl_heap W L A H P N /\ yo_has H o k r b s d) /\ (pr o v e. A /\ pNat Q)) /\ (mem_raw_size K /\ mem_raw_readable d Q K) -> (pr o v e. A /\ ~ o = mz) /\ (obl_body W L A v r b s d /\ pNat Q)"
			(let ((nn `(iand (Lsyl anl anlr) ,(mps 'obl_octetsNn 'anll '(Lsyl anr anlr) 'anr))))
				`(iand ,nn (iand (Lsyl anl (sylc obl_heapBody anll ,nn)) (Lsyl anr anlr)))))
		(define win '(Lsyl obl_octetsNn2 (iand anl (Lsyl anl anr))))
		(theorem F pub obl_octetsGet ((W L A H P N Q K X class) (bound o k r b s d v set))
			#"obl_heap W L A H P N /\ yo_has H o k r b s d -> pr o v e. A /\ pNat Q -> mem_raw_loadRel d Q K X -> mem_raw_loadRel W (pAdd v Q) K X"
			`(exp (exp (sylc obl_octetsLoad ,(snd win) anr))))
		(theorem F pub obl_octetsFits ((W L A H P N Q K X class) (bound o k r b s d v set) (e set))
			#"obl_heap W L A H P N /\ yo_has H o k r b s d -> pr o v e. A /\ pNat Q -> mem_raw_storeRel d Q K X e -> mem_raw_readable W (pAdd v Q) K"
			`(exp (exp (Lsyl anr (Lsyl anl (Lsyl anl (sylc obl_octetsStore ,(snd win) anr)))))))
		(theorem F pub obl_octetsPut ((W L A H P N Q K X W2 class) (bound o k r b s d v q set) (e set))
			#"obl_heap W L A H P N /\ yo_has H o k r b s d -> pr o v e. A /\ (pNat Q /\ pAdd v Q = q) -> mem_raw_storeRel d Q K X e /\ mem_raw_storeRel W q K X W2 -> obl_heap W2 L A (yb_set H o (yo_object k r b s e)) P N"
			(let* ((win `(Lsyl ,win (iand (iand anll (iand (Lsyl anl anlr) (Lsyl anl (Lsyl anr anlr)))) anrl)))
					(in `(Lsyl obl_octetsIn1 (iand ,(snd win) (Lsyl anl anrl)))) (q-is '(Lsyl anr (Lsyl anr anlr))))
				`(exp (exp ,(mps '(!! obl_heapSet o k r b v) `(iand anll ,(fst win))
					`(iand
						(iand ,(all '(u n) `(exp (mpbid ,(congr 'congr_obl_within `(Lsyl ,q-is anl) same same same)
								,(mps 'obl_octetsIn 'anr `(Lsyl (iand (Lsyl anr anll) (Lsyl anl anlr)) (Lsyl ,in anl)) `(Lsyl (Lsyl anr ,in) anl))))) anrr)
						(mpbird ,(congr 'congr_obl_body `(mEqTrd ,(pth 'anrr 'anr 'anr) ,(congr 'congr_seq_write same `(opsSym ,q-is) same same)) same same same same same same same)
							(Lsyl anr (sylc obl_octetsStore ,(snd win) anrl)))))))))))
