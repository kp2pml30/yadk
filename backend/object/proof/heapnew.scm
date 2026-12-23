# The store of the program with a new object
(define-library (backend object proof heapnew)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(backend object proof tac)
		(prefix (only (backend object proof bump) F) backend/object/proof/bump:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/heapnew"))
		(import-unit F backend/object/proof/bump:F)
		(define V 'xSetS)
		(define obj (pS V V V V V))
		(define (mps f . args) (fold (λ (acc a) `(Lmpd ,a ,acc)) `(Lsyl ,f ,(car args)) (cdr args)))
		(define (all names p) (foldr (λ (x p) `(!! iald ,x ,p)) p names))
		(define (elim names p) (foldr (λ (x p) `(!! opsElim ,x ,p)) `(exp ,p) names))
		(define (congr name . eqs) `(Lsyl ,name ,(foldr (λ (p q) (if q (list 'iand p q) p)) #f eqs)))
		# the entry that P has of a map set at 1 name, by cases: NEW with its equations, OLD with it as an entry before
		(define (cases p new old) `(Lmpd (Lsyl (bi1i (obl_setAt ,V ,V)) ,p) (eord (exp ,new) (exp ,old))))
		(define (cases-obj p new old) `(Lmpd (Lsyl (bi1i (obl_setAt ,V ,obj)) ,p) (eord (exp ,new) (exp ,old))))

		# --An old object
		(theorem F obl_moreOf ((A C class) (o v set)) #"obl_more A C -> pr o v e. A -> pr o v e. C"
			(of-names `((o1 ,V) (v1 ,V)) '(imp (obl_more A C) (imp (wcel (pr o1 v1) A) (wcel (pr o1 v1) C))) '(!! obl_moreAt o1 v1)))
		(theorem F obl_offLess ((V R B P N T K class)) #"(pNat P /\ pNat N) /\ obl_within T K P N -> obl_off V R B P N -> obl_off V R B T K"
			`(exp ,(all '(u n) `(exp ,(mps 'obl_clearIn '(iand (Lsyl obl_regionNat anr) (Lsyl anl anll)) '(Lsyl obl_withinAll (Lsyl obl_regionNat anr))
				'(Lsyl anr anll) '(sylc (!! obl_offAt u n) anlr anr))))))
		(theorem F obl_cellMore ((W L A C P N T K R B S D class) (o set) (bound w set))
			#"obl_more A C /\ ((pNat P /\ pNat N) /\ obl_within T K P N) -> obl_cell W L A P N o R B S D -> obl_cell W L C T K o R B S D"
			`(eord (exp (orld anr)) (exp (orrd (iand anrl (Lsyl
				(imp (!! eximd w (exp (iand (sylc obl_moreOf anll (Lsyl anl anr)) (iand
					(sylc obl_bodyMore anll (Lsyl anl (Lsyl anr anr))) (sylc obl_offLess (Lsyl anr anl) (Lsyl anr (Lsyl anr anr))))))))
				(iand anl anrr)))))))
		(theorem F obl_zoneOff ((W L A H P N class) (bound i w f c set)) #"obl_heap W L A H P N -> obl_zone H A i w f c -> obl_off w f c P N"
			`(exp (Lmpd (Lsyl anr anrr) ,(elim '(k s d) `(Lsyl anr ,(mps '(!! obl_heapBody i k f c s d w) '(iand anll anr) '(iand (Lsyl anl (Lsyl anrr anl)) (Lsyl anrl anl))))))))

		# --Zones: that of the new object is known
		(theorem F obl_zoneNew ((H A class) (k v r b s d set) (bound i w f c set))
			#"obl_zone (yb_set H v (yo_object k r b s d)) (yb_set A v v) i w f c -> (i = v /\ (w = v /\ (f = r /\ c = b))) \/ obl_zone H A i w f c"
			`(Lmpd (Lsyl anr anr) ,(elim '(k2 s2 d2) (cases '(Lsyl anl (Lsyl anr anl))
				(cases-obj 'anlr
					'(orld (iand anrl (iand (Lsyl anr anlr) (Lsyl anl (Lsyl obl_objInj anrr)))))
					'(sylc absurd anrl (Lsyl anl anlr)))
				(cases-obj 'anlr
					'(sylc absurd (Lsyl anl anlr) anrl)
					`(orrd (iand (Lsyl anl (Lsyl anl anll)) (iand (Lsyl anr anlr) ,(put-names '() `((k1 ,V) (s1 ,V) (d1 ,V)) (λ (lf eq)
						(lf '(yo_has H i k1 f c s1 d1) 'anrr)))))))))))
		# in a context of P1 and P2 at Z1 and Z2, for each a zone, the one that has the new object and the other that has not
		(define (both z1 z2 new-new new-old old-new old-old)
			`(Lmpd (Lsyl obl_zoneNew ,z1) (eord
				(exp (Lmpd (Lsyl obl_zoneNew (Lsyl ,z2 anl)) (eord (exp ,new-new) (exp ,new-old))))
				(exp (Lmpd (Lsyl obl_zoneNew (Lsyl ,z2 anl)) (eord (exp ,old-new) (exp ,old-old)))))))
		(define (eqs-of p) (list (fst (snd p)) (fst (snd (snd p))) (snd (snd (snd p)))))
		(theorem F obl_zonesNew ((W L A H P N J K M class) (k v r b s d set))
			#"obl_heap W L A H P N /\ obl_bump P N J K M v r b -> obl_zones (yb_set H v (yo_object k r b s d)) (yb_set A v v)"
			(let* ((g (up 5)) (heap (fst g)) (new `(iand ,(snd g) (Lsyl (Lsyl anl (Lsyl anl anl)) ,heap)))
					(far (λ (z) (mps 'obl_newDisjoint new (mps 'obl_zoneOff heap z)))))
				(all '(i j f c l m n p) `(exp (exp (exp ,(both (at 3 1) (at 3 2)
					`(sylc absurd ,(at 5 3) (mEqTrd ,(fst (at 5 4)) (opsSym ,(fst (at 5 5)))))
					`(mpbird ,(apply congr (cons 'congr_obl_disjoint (append (eqs-of (at 5 4)) (list same same same))))
						(Lsyl obl_disjointSym ,(far (at 5 5))))
					`(mpbird ,(apply congr (cons 'congr_obl_disjoint (append (list same same same) (eqs-of (at 5 5)))))
						,(far (at 5 4)))
					(mps '(!! obl_zonesAt i j f c l m n p) `(Lsyl (Lsyl anl anr) ,heap) (at 5 4) (at 5 5) (at 5 3)))))))))

		# --Names and addresses
		(theorem F obl_aboveNat ((A B class) (bound e set)) #"pNat A -> paLT A B -> pNat B"
			`(exp (Lmpd anr ,(elim '(e) `(mpbid (Lsyl congr_pNat (Lsyl anr anr)) (sylc pAddNat (Lsyl pSuccNat anll) (Lsyl indNatCv (Lsyl anl anr))))))))
		(theorem F obl_aboveMore_ ((P J I class)) #"(pNat P /\ pNat J) /\ pNat I -> paLT (pAdd P J) I -> paLT P I" (proof (by lia :cert ((0 1)))))
		(theorem F obl_aboveMore ((P J I class)) #"pNat P /\ pNat J -> paLT (pAdd P J) I -> paLT P I"
			`(exp ,(mps 'obl_aboveMore_ `(iand anl ,(mps '(!! obl_aboveNat e) '(Lsyl (imp pAddNat) anl) 'anr)) 'anr)))
		(theorem F obl_bumpName ((V R B P M J class)) #"obl_region V R B P M /\ (pNat J /\ ~ paLT J M) -> ~ paLT (pAdd P J) V" (proof (by lia :cert ((1 -1) (2 1)))))
		(theorem F obl_bumpRest ((J K N class)) #"(pNat J /\ pNat K) /\ pAdd J K = N -> ~ paLT N (pAdd J K)" (proof (by lia :cert ((0 1)))))
		(theorem F obl_freshNew ((H P J U class) (v set))
			#"obl_fresh H P /\ (pNat P /\ pNat J) -> ~ paLT (pAdd P J) v -> obl_fresh (yb_set H v U) (pAdd P J)"
			`(exp ,(all '(i e) `(exp ,(cases 'anr
				`(mpbird (noteqd (Lsyl congr_paLT (iand ,same anrl))) (Lsyl anlr anl))
				`(mtd ,(mps '(!! obl_freshAt i e) '(Lsyl anl (Lsyl anl anll)) 'anrr) (Lsyl obl_aboveMore (Lsyl anr (Lsyl anl anll)))))))))
		(theorem F obl_addrsNew ((H A U class) (v set) (hU #"xSet U")) #"obl_addrs H A /\ ~ v = mz -> obl_addrs (yb_set H v U) (yb_set A v v)"
			`(iand (mpbird (La1i (obl_setAt ,(num 0) ,(num 0))) (orrd (iand (mtd anr (exp (opsSym anr))) (Lsyl obl_addrNull anl))))
				(iand
					,(all '(i j m) `(exp (exp ,(cases 'anlr
						(cases '(Lsyl anr anl) '(mEqTrd (Lsyl anr anlr) (opsSym anrr)) '(sylc absurd anrl (Lsyl anl anlr)))
						(cases '(Lsyl anr anl) '(sylc absurd (Lsyl anl anlr) anrl)
							(mps '(!! obl_addrFun i j m) `(Lsyl anl ,(up 4)) '(Lsyl anr anlr) 'anrr))))))
					,(all '(i j) `(exp ,(cases 'anr
						'(Lsyl (obl_setDom hU) anrl)
						`(Lmpd ,(mps '(!! obl_addrDom i j f) '(Lsyl anl anll) 'anrr)
							(!! eximd f (exp (mpbird (La1i (obl_setAt ,V ,V)) (orrd (iand (Lsyl anl anlr) anr))))))))))))

		(define (g p) (list 'Lsyl p '(Lsyl anl anl)))
		(define bump '(Lsyl anr anl))
		(define space (g '(Lsyl anl anl)))
		(define addrs (g '(Lsyl anr anr)))
		(define name (mps '(!! obl_newName e u) '(Lsyl anl anl) bump))
		(define more `(Lsyl (!! obl_moreSet u) ,(snd name)))
		(define jk (fst (snd bump)))
		(define j-fit `(iand ,(fst jk) ,(fst (snd (snd bump)))))
		(define jk-all `(iand ,jk ,(snd (snd (snd bump)))))
		(define nats (fst space))
		(define free `(iand ,nats (Lsyl obl_bumpFree (iand ,(fst nats) ,jk-all))))
		(define new-body (mps 'obl_newBody `(iand (Lsyl obl_addrNull ,addrs) ,space) bump 'anr))
		(theorem F pub obl_heapNew ((W L A H P N J K M class) (k v r b s d set))
			#"obl_heap W L A H P N -> obl_bump P N J K M v r b -> obl_empty r b s d -> obl_heap W L (yb_set A v v) (yb_set H v (yo_object k r b s d)) (pAdd P J) K"
			`(exp (exp (iand
				(iand
					,(mps 'obl_spaceIn space `(iand ,jk (Lsyl obl_bumpRest ,jk-all)))
					(iand
						,(mps 'obl_freshNew `(iand ,(g '(Lsyl anl (Lsyl anr anl))) (iand ,(fst nats) ,(fst jk)))
							`(Lsyl obl_bumpName (iand ,(fst bump) ,j-fit)))
						,(all '(i j f c m l) `(exp ,(cases-obj 'anr
							(let ((eqs '(Lsyl obl_objInj anrr)))
								`(mpbird ,(congr 'congr_obl_cell same same same same same 'anrl (fst (fst eqs)) (snd (fst eqs)) (fst (snd eqs)) (snd (snd eqs)))
									(Lsyl (orrd (iand (Lsyl obl_regionNz ,(fst bump)) ,(put-names '() `((v1 ,V)) (λ (lf eq)
										(lf '(and (wcel (pr v v1) (yb_set A v v)) (and (obl_body W L (yb_set A v v) v1 r b s d) (obl_off v1 r b (pAdd P J) K)))
											`(iand (mpbird (La1i (obl_setAt ,V ,V)) (orld (iand ,same ,same)))
												(iand ,(mps 'obl_bodyMore more new-body) (Lsyl obl_newOff ,bump)))))))) ,(up 2))))
							(mps '(!! obl_cellMore w) `(Lsyl (iand ,more ,free) ,(up 2))
								(mps '(!! obl_cellsAt i j f c m l) `(Lsyl ,(g '(Lsyl anr (Lsyl anr anl))) ,(up 2)) 'anrr)))))))
				(iand (Lsyl obl_zonesNew anl)
					(Lsyl (obl_addrsNew ,obj) (iand ,addrs (Lsyl obl_regionNz ,(fst bump)))))))))
		))
