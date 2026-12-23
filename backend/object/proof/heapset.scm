# A store to an object of the arena
(define-library (backend object proof heapset)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(backend object proof tac)
		(prefix (only (backend object proof heap) F) backend/object/proof/heap:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/heapset"))
		(import-unit F backend/object/proof/heap:F)
		(define V 'xSetS)
		(define obj (pS V V V V V))
		(define (mps f . args) (fold (λ (acc a) `(Lmpd ,a ,acc)) `(Lsyl ,f ,(car args)) (cdr args)))
		(define (all names p) (foldr (λ (x p) `(!! iald ,x ,p)) p names))
		(define (elim names p) (foldr (λ (x p) `(!! opsElim ,x ,p)) `(exp ,p) names))
		(define (congr name . eqs) `(Lsyl ,name ,(foldr (λ (p q) (if q (list 'iand p q) p)) #f eqs)))

		# --The window
		(def F obl_inside ((V R B Q K class) (dummy u n set)) wff #"A. u A. n (obl_region V R B u n -> obl_within Q K u n)")
		(theorem F obl_insideAt ((V R B Q K class) (bound u n set)) #"obl_inside V R B Q K -> obl_region V R B u n -> obl_within Q K u n"
			'(Lsyl (!! eal n) (!! eal u)))
		(theorem F obl_insideNat ((W V R B Q K class)) #"obl_held W V R B /\ obl_inside V R B Q K -> pNat Q /\ pNat K"
			`(Lmpd anl ,(elim '(u n) `(Lsyl anl ,(mps '(!! obl_insideAt u n) (at 2 1) 'anrl)))))
		(theorem F obl_insideClear ((W V R B Q K P N class))
			#"(obl_held W V R B /\ obl_inside V R B Q K) /\ (pNat P /\ pNat N) -> obl_off V R B P N -> obl_clear Q K P N"
			`(exp (Lmpd (Lsyl anl anll) ,(elim '(u n)
				(mps 'obl_clearIn '(iand (Lsyl obl_regionNat anrl) (Lsyl anr anll)) (mps '(!! obl_insideAt u n) '(Lsyl anr (Lsyl anl anll)) 'anrl)
					'(Lsyl obl_withinAll (Lsyl anr anll)) (mps '(!! obl_offAt u n) 'anlr 'anrl))))))
		(theorem F obl_insideOff ((W V R B Q K V2 R2 B2 class))
			#"obl_held W V R B /\ obl_inside V R B Q K -> obl_disjoint V2 R2 B2 V R B -> obl_off V2 R2 B2 Q K"
			`(exp (Lmpd anll ,(elim '(u n) (all '(i j) `(exp
				,(let ((nats '(Lsyl obl_regionNat anr)) (reg '(Lsyl anrl anl)))
					(mps 'obl_clearIn `(iand ,nats (Lsyl obl_regionNat ,reg)) `(Lsyl obl_withinAll ,nats) (mps '(!! obl_insideAt u n) '(Lsyl anr (Lsyl anll anl)) reg)
						(mps '(!! obl_offAt i j) (mps '(!! obl_disjointAt u n) '(Lsyl anlr anl) reg) 'anr)))))))))

		# --The parts of the store
		(theorem F obl_spaceSet ((W P N Q K X W2 class))
			#"obl_space W P N /\ mem_raw_storeRel W Q K X W2 -> pNat Q /\ obl_clear Q K P N -> obl_space W2 P N"
			`(exp (iand (Lsyl anl anll) (iand ,(mps 'abp_readKeep 'anrl 'anlr '(Lsyl anl (Lsyl anr anll)))
				(mEqTrd ,(congr 'congr_bytes_slice '(Lsyl anr (Lsyl anr anlr)) same same) (mEqTrd
					,(mps 'abp_sliceKeep 'anrl '(Lsyl anl (Lsyl anl anll)) 'anrr) (Lsyl anr (Lsyl anr anll))))))))
		(theorem F obl_objInj ((k r b s d k2 r2 b2 s2 d2 set))
			#"yo_object k r b s d = yo_object k2 r2 b2 s2 d2 -> (r = r2 /\ b = b2) /\ (s = s2 /\ d = d2)"
			(let* ((inj (λ (n p) (let ((rest (apply pS (map (λ (i) V) (iota 0 1 n))))) `(xInjD ,V ,rest ,V ,rest ,p))))
					(r (snd (inj 4 'Lid))) (b (snd (inj 3 r))) (s (snd (inj 2 b))))
				`(iand (iand ,(fst (inj 3 r)) ,(fst (inj 2 b))) (xInjD ,V ,V ,V ,V ,s))))
		(theorem F obl_zoneSet ((H A class) (bound o k r b s d v i f c set) (t e set))
			#"yo_has H o k r b s d -> obl_zone (yb_set H o (yo_object k r b t e)) A i v f c -> obl_zone H A i v f c"
			`(exp (iand anrl (iand (Lsyl anl anrr) (Lmpd (Lsyl anr anrr) ,(elim '(k2 s2 d2)
				`(Lmpd (Lsyl (bi1i (obl_setAt ,V ,obj)) anr) (eord
					(exp ,(let ((eqs '(Lsyl anl (Lsyl obl_objInj anrr))))
						(put-names '() `((k1 ,V) (s1 ,V) (d1 ,V)) (λ (lf eq) (lf '(yo_has H i k1 f c s1 d1)
							`(mpbird ,(congr 'congr_yo_has same 'anrl same (fst eqs) (snd eqs) same same) ,(up 3)))))))
					(exp ,(put-names '() `((k1 ,V) (s1 ,V) (d1 ,V)) (λ (lf eq) (lf '(yo_has H i k1 f c s1 d1) 'anrr))))))))))))
		(theorem F obl_setDom ((H U class) (i o set) (bound f set) (hU #"xSet U")) #"i = o -> E. f pr i f e. yb_set H o U"
			(put-names '() '((f hU)) (λ (lf eq) (lf '(wcel (pr i f) (yb_set H o U)) `(mpbird (La1i (obl_setAt ,V hU)) (orld (iand Lid ,same)))))))
		(theorem F obl_addrsSet((H A U class) (o set) (hU #"xSet U")) #"obl_addrs H A -> obl_addrs (yb_set H o U) A"
			(named `(iand obl_addrNull (iand anrl ,(all '(i v) `(exp (Lmpd ,(mps '(!! obl_addrDom i v f) 'anl 'anr) (casesd
				(exp (exp (Lsyl (obl_setDom hU) anlr)))
				(exp (!! eximd f (exp (mpbird (La1i (obl_setAt ,V ,V)) (orrd (iand anlr anr))))))))))))))
		(theorem F obl_freshAt ((H P class) (bound o e set)) #"obl_fresh H P -> pr o e e. H -> ~ paLT P o" '(Lsyl (!! eal e) (!! eal o)))
		(theorem F obl_freshOf ((H P C class) (o set) (hC #"xSet C")) #"obl_fresh H P /\ pr o C e. H -> ~ paLT P o"
			`(!! opsUse o1 (La1i ,V) (!! opsUse e1 (La1i hC) (mpbid (noteqd (Lsyl congr_paLT (iand ,same anlr)))
,(mps '(!! obl_freshAt o1 e1) '(Lsyl anl anll) `(sylc xElL (opsSym (Lsyl congr_pr (iand anlr anr))) (Lsyl anr anll)))))))
		(theorem F obl_freshSet ((H P C U class) (o set) (bound e set) (hC #"xSet C"))
			#"obl_fresh H P -> pr o C e. H -> obl_fresh (yb_set H o U) P"
			`(exp ,(all '(i e) `(exp (Lmpd (Lsyl (bi1i (obl_setAt ,V ,V)) anr) (eord
				(exp (mpbird (noteqd (Lsyl congr_paLT (iand ,same anrl))) (Lsyl (obl_freshOf hC) anll)))
				(exp ,(mps '(!! obl_freshAt i e) (up 3) 'anrr))))))))
		(theorem F obl_cellOther
			((bound v set) (G wff) (W L A P N O R B S D Q K X W2 class) (hc #"G -> obl_cell W L A P N O R B S D")
				(hs #"G -> (pNat Q /\ pNat K) /\ mem_raw_storeRel W Q K X W2") (ho #"G -> ~ O = mz -> pr O v e. A -> obl_off v R B Q K"))
			#"G -> obl_cell W2 L A P N O R B S D"
			`(Lmpd hc (eord (La1i orl) (exp (orrd (iand anrl (Lmpd anrr (!! eximd v (exp (iand anrl (iand
				,(mps 'obl_bodyKeep '(Lsyl anl anrr) `(iand (Lsyl (Lsyl anl hs) ,(up 2)) (iand
					,(mps 'ho (up 2) '(Lsyl anrl anl) 'anrl) (Lsyl (Lsyl anr hs) ,(up 2)))))
				(Lsyl anr anrr))))))))))))
		# in G, the premises of the theorem below as 1, the zone and the region of the object that changes
		(define g-heap '(Lsyl anl (Lsyl anl anl)))
		(define g-has '(Lsyl anr (Lsyl anl anl)))
		(define g-at '(Lsyl anr anl))
		(define g-in '(Lsyl anl (Lsyl anl anr)))
		(define g-store '(Lsyl anr (Lsyl anl anr)))
		(define g-body '(Lsyl anr anr))
		(define g-zone `(Lsyl obl_zoneOf (iand ,g-heap (iand ,g-has ,g-at))))
		(define g-win `(iand ,(snd g-zone) ,g-in))
		(define old-body `(Lsyl (imp obl_heapBody) (iand (iand ,g-heap ,g-has) ,g-at)))
		(theorem F obl_heapSet1 ((W L A H P N Q K X W2 class) (bound o k r b s d v set) (t e set))
			#"(obl_heap W L A H P N /\ yo_has H o k r b s d) /\ (pr o v e. A /\ ~ o = mz) -> (obl_inside v r b Q K /\ mem_raw_storeRel W Q K X W2) /\ obl_body W2 L A v r b t e -> obl_heap W2 L A (yb_set H o (yo_object k r b t e)) P N"
			`(exp (iand
				(iand
					,(mps 'obl_spaceSet `(iand (Lsyl anl (Lsyl anl ,g-heap)) ,g-store)
						`(iand (Lsyl anl (Lsyl obl_insideNat ,g-win))
							,(mps 'obl_insideClear `(iand ,g-win (Lsyl anl (Lsyl anl (Lsyl anl ,g-heap)))) (snd old-body))))
					(iand (sylc (!! obl_freshSet w ,obj) (Lsyl anl (Lsyl anr (Lsyl anl ,g-heap))) ,g-has) ,(all '(i j f c m l) `(exp (Lmpd (Lsyl (bi1i (obl_setAt ,V ,obj)) anr) (eord
						(exp ,(let ((eqs '(Lsyl obl_objInj anrr)))
							`(mpbird ,(congr 'congr_obl_cell same same same same same 'anrl (fst (fst eqs)) (snd (fst eqs)) (fst (snd eqs)) (snd (snd eqs)))
								(Lsyl (orrd (iand (Lsyl anr ,g-at) ,(put-names '() `((v1 ,V)) (λ (lf eq)
									(lf '(and (wcel (pr o v1) A) (and (obl_body W2 L A v1 r b t e) (obl_off v1 r b P N)))
										`(iand (Lsyl anl ,g-at) (iand ,g-body ,(snd old-body)))))))) ,(up 2)))))
						(exp (!! obl_cellOther w
							,(mps '(!! obl_cellsAt i j f c m l) `(Lsyl (Lsyl anr (Lsyl anr (Lsyl anl ,g-heap))) ,(up 2)) 'anrr)
							(Lsyl (iand (Lsyl obl_insideNat ,g-win) ,g-store) ,(up 2))
							(exp (exp ,(mps 'obl_insideOff `(Lsyl ,g-win ,(up 4))
								(mps '(!! obl_zonesAt i w f c o v r b) `(Lsyl (Lsyl anl (Lsyl anr ,g-heap)) ,(up 4))
									(mps 'obl_zoneI '(Lsyl anrr anll) '(iand anr anlr)) `(Lsyl ,(fst g-zone) ,(up 4)) '(Lsyl anrl anll)))))))))))))
				(iand
					,(all '(i j f c l m n p) `(exp (exp (exp
						,(mps '(!! obl_zonesAt i j f c l m n p) `(Lsyl (Lsyl anl (Lsyl anr ,g-heap)) ,(up 3))
							(mps '(!! obl_zoneSet o k r b s d j i f c) `(Lsyl ,g-has ,(up 3)) (at 3 1))
							(mps '(!! obl_zoneSet o k r b s d m l n p) `(Lsyl ,g-has ,(up 3)) (at 3 2)) 'anr)))))
					(Lsyl (obl_addrsSet ,obj) (Lsyl anr (Lsyl anr ,g-heap)))))))
		# the content before may be that after
		(theorem F pub obl_heapSet ((W L A H P N Q K X W2 class) (bound o k r b v set) (s d t e set))
			#"(obl_heap W L A H P N /\ yo_has H o k r b s d) /\ (pr o v e. A /\ ~ o = mz) -> (obl_inside v r b Q K /\ mem_raw_storeRel W Q K X W2) /\ obl_body W2 L A v r b t e -> obl_heap W2 L A (yb_set H o (yo_object k r b t e)) P N"
			(of-names `((s1 ,V) (d1 ,V))
				'(imp (and (and (obl_heap W L A H P N) (yo_has H o k r b s1 d1)) (and (wcel (pr o v) A) (not (= o (mz)))))
					(imp (and (and (obl_inside v r b Q K) (mem_raw_storeRel W Q K X W2)) (obl_body W2 L A v r b t e))
						(obl_heap W2 L A (yb_set H o (yo_object k r b t e)) P N)))
				'(!! obl_heapSet1 o k r b s1 d1 v)))))
