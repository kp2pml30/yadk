# A new object at the start of the free part of the arena
(define-library (backend object proof bump)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (model amd64 mem sem) bkM-nat)
		(backend object proof tac)
		(prefix (only (backend object proof grow) F) backend/object/proof/grow:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/bump"))
		(import-unit F backend/object/proof/grow:F)
		(define F (congr-lemmas F '((obl_space 3 #t))))
		(define V 'xSetS)
		(define obj (pS V V V V V))
		(define (mps f . args) (fold (λ (acc a) `(Lmpd ,a ,acc)) `(Lsyl ,f ,(car args)) (cdr args)))
		(define (all-names names p) (foldr (λ (x p) `(!! iald ,x ,p)) p names))
		(define (elim names p) (foldr (λ (x p) `(!! opsElim ,x ,p)) `(exp ,p) names))
		(define (congr name . eqs) `(Lsyl ,name ,(foldr (λ (p q) (if q (list 'iand p q) p)) #f eqs)))

		(def F obl_bump ((P N J K M class) (v r b set)) wff #"obl_region v r b P M /\ ((pNat J /\ pNat K) /\ (~ paLT J M /\ pAdd J K = N))")
		(def F obl_empty ((r b s d set)) wff #"s = seq_rep (yo_ofObj mz) r /\ d = seq_rep mz b")

		# --Sizes. A region at V is that of the bump
		(theorem F obl_bumpAbove ((P M V R B class)) #"obl_region V R B P M -> paLT P V" (proof (by lia :cert ((0 1)))))
		(theorem F obl_bumpFree_ ((P N J K class)) #"pNat P /\ ((pNat J /\ pNat K) /\ pAdd J K = N) -> (pNat (pAdd P J) /\ pNat K) /\ (~ paLT (pAdd P J) P /\ ~ paLT (pAdd P N) (pAdd (pAdd P J) K))"
			(proof (by lia :cert (#false (#false ((0 1)))))))
		(theorem F obl_bumpFree ((P N J K class)) #"pNat P /\ ((pNat J /\ pNat K) /\ pAdd J K = N) -> obl_within (pAdd P J) K P N" 'obl_bumpFree_)
		(theorem F obl_bumpIn_ ((V R B P M J K N U L class))
			#"obl_region V R B P M /\ ((pNat J /\ pNat K) /\ (~ paLT J M /\ pAdd J K = N)) -> obl_region V R B U L -> (pNat U /\ pNat L) /\ (~ paLT U P /\ ~ paLT (pAdd P N) (pAdd U L))"
			(proof (by lia :cert (#false (((0 1) (3 -1)) ((4 1) (1 -1) (5 1) (2 1)))))))
		(theorem F obl_bumpIn ((V R B P M J K N U L class))
			#"obl_region V R B P M /\ ((pNat J /\ pNat K) /\ (~ paLT J M /\ pAdd J K = N)) -> obl_region V R B U L -> obl_within U L P N" 'obl_bumpIn_)
		(theorem F obl_bumpOff ((V R B P M J U L class))
			#"obl_region V R B P M /\ (pNat J /\ ~ paLT J M) -> obl_region V R B U L -> ~ paLT (pAdd P J) (pAdd U L)" (proof (by lia :cert ((3 1) (1 -1) (4 1)))))
		(theorem F obl_bumpSlot ((V R B P M I Q D N class))
			#"obl_region V R B P M /\ (pNat N /\ ~ paLT N M) -> obl_slotAt V I Q -> pNat D /\ pAdd (ms I) D = R -> ~ paLT N (pAdd (pMul u8 D) u8) /\ pAdd P (pMul u8 D) = Q"
			(proof (by lia :cert (((3 8) (0 1) (1 -1) (4 1)) ((2 -1) (0 1) (3 8))))))
		(theorem F obl_bumpOctets ((V R B P M N class))
			#"obl_region V R B P M /\ (pNat N /\ ~ paLT N M) -> ~ paLT N (pAdd (pAdd (pMul u8 R) u8) B) /\ pAdd P (pAdd (pMul u8 R) u8) = V" (proof (by lia :cert (((0 1) (1 -1) (2 1)) ((0 1))))))
		(theorem F obl_bumpFit ((J K M N class)) #"(pNat J /\ pNat K) /\ (~ paLT J M /\ pAdd J K = N) -> pNat M -> ~ paLT N M" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F obl_bumpAll ((P N M class)) #"(pNat P /\ pNat N) /\ (pNat M /\ ~ paLT N M) -> ~ paLT N (pAdd mz M) /\ pAdd P mz = P" (proof (by lia :cert (((0 1)) #false))))
		(theorem F obl_bumpHas ((W P N J K M class) (v r b set))
			#"obl_space W P N /\ obl_bump P N J K M v r b -> obl_region v r b P M /\ (pNat N /\ ~ paLT N M)"
			`(iand anrl (iand (Lsyl (Lsyl anr anl) anl) ,(mps 'obl_bumpFit 'anrr '(Lsyl anr (Lsyl obl_regionNat anrl))))))

		# --What is in the new object
		(theorem F obl_spaceAt ((W P N J K T class)) #"obl_space W P N -> (pNat J /\ pNat K) /\ (~ paLT N (pAdd J K) /\ pAdd P J = T) -> obl_space W T K"
			`(exp (mpbid ,(congr 'congr_obl_space same '(Lsyl anr anrr) same) (sylc obl_spaceIn anl (iand anrl (Lsyl anl anrr))))))
		(theorem F obl_repEl ((X N class) (i x set) (bound j y set)) #"pr i x e. seq_rep X N -> word_below N i /\ x = X"
			`(Lsyl (!! eex j (!! eex y (mpbid (aneqd (aneqd (Lsyl bFin (Lsyl (bi1i mSetEq) (Lsyl anl anl))) (Lsyl word_ltCongL (Lsyl anl anl))) (Lsyl Teqeq1 (Lsyl anr anl))) anr)))
				(!! xRelE j y ,V ,V)))
		(theorem F obl_heldI ((W V R B U N class)) #"obl_region V R B U N /\ mem_raw_readable W U N -> obl_held W V R B"
			`(!! opsUseNat u1 (Lsyl (Lsyl anl obl_regionNat) anl) (!! opsUseNat n1 (Lsyl (Lsyl anr obl_regionNat) anll)
				,(put-names '((u1 . (Lsyl anr anlr)) (n1 . (Lsyl anr anr))) `((u ,V) (n ,V)) (λ (lf eq)
					(lf '(and (obl_region V R B u n) (mem_raw_readable W u n))
						`(mpbird (aneqd ,(congr 'congr_obl_region same same same '(Lsyl anr anlr) '(Lsyl anr anr)) ,(congr 'congr_mem_raw_readable same '(Lsyl anr anlr) '(Lsyl anr anr))) anll)))))))
		(theorem F obl_newAny ((L A X class)) #"pr mz mz e. A /\ X = yo_ofObj mz -> obl_any L A X mz"
			`(mpbird ,(congr 'congr_obl_any same same 'anr same) (Lsyl (obl_valObjI ,(num 0) ,(num 0)) (iand (La1i obl_zeroBits) anl))))
		(theorem F obl_addrHas ((H A class) (o v set) (bound e set)) #"obl_addrs H A -> pr o v e. A -> E. e pr o e e. H"
			(of-names `((o1 ,V) (v1 ,V)) '(imp (obl_addrs H A) (imp (wcel (pr o1 v1) A) (ex e (wcel (pr o1 e) H)))) '(!! obl_addrDom o1 v1 e)))
		(theorem F pub obl_newName ((W L A H P N J K M class) (v r b set) (bound e u set))
			#"obl_heap W L A H P N -> obl_bump P N J K M v r b -> ~ E. e pr v e e. H /\ ~ E. u pr v u e. A"
			(let ((not-in (λ (p) `(Lmpd (Lsyl obl_bumpAbove (Lsyl anl anr)) (Lsyl Lcon2 ,p))))
					(old '(!! opsElim e (exp (Lsyl (obl_freshOf xSetS) (iand (Lsyl (Lsyl anl (Lsyl anr (Lsyl anl anl))) anl) anr))))))
				`(exp (iand
					,(not-in old)
					(mtd ,(not-in old) (!! opsElim u (exp ,(mps '(!! obl_addrHas e) '(Lsyl anrr anll) 'anr))))))))
		(theorem F pub obl_newBody ((W L A P N J K M class) (v r b s d set))
			#"pr mz mz e. A /\ obl_space W P N -> obl_bump P N J K M v r b -> obl_empty r b s d -> obl_body W L A v r b s d"
			(let* ((space (λ (d) (pth (up (- d 1)) 'anr))) (has (λ (d) `(Lsyl obl_bumpHas (iand ,(space d) ,(at d 2))))) (reg (λ (d) (fst (has d))))
					(nats (λ (d) (fst (reg d)))) (r-nat (λ (d) (pth (nats d) 'anl 'anr))) (b-nat (λ (d) (pth (nats d) 'anr 'anl)))
					(u8-nat `(La1i ,(bkM-nat 8))) (by8 (λ (n) `(sylc pMulNat ,u8-nat ,n))) (at-d '(Lsyl indNatCv (Lsyl anl anr)))
					(all `(Lsyl obl_bumpAll (iand ,(fst (space 3)) (iand (Lsyl anr (Lsyl obl_regionNat ,(reg 3))) ,(pth (has 3) 'anr 'anr)))))
					(slot (mps 'obl_bumpSlot (has 7) (at 7 6) `(iand ,at-d (Lsyl anr anr))))
					(octets `(Lsyl obl_bumpOctets ,(has 3))))
				`(exp (exp (iand
					(Lsyl obl_heldI (iand ,(reg 3) (Lsyl anrl ,(mps 'obl_spaceAt (space 3) `(iand (iand (La1i pZeroNat) (Lsyl anr (Lsyl obl_regionNat ,(reg 3)))) ,all)))))
					(iand
						,(all-names '(i x q) `(exp (exp (exp (Lmpd ,(at 6 4) ,(elim '(e)
							(put-names '() `((y ,(num 0))) (λ (lf eq) (lf '(and (obl_any L A x y) (mem_raw_loadRel W q (u8) y))
								`(iand
									(Lsyl obl_newAny (iand ,(pth (up 6) 'anl) (Lsyl anr (Lsyl (!! obl_repEl j z) (sylc xElR ,(pth (at 7 3) 'anl) ,(at 7 5))))))
									(Lsyl obl_spaceLoad ,(mps 'obl_spaceAt (space 7) `(iand (iand ,(by8 at-d) ,u8-nat) ,slot)))))))))))))
						(mEqTrd (Lsyl anrr ,(mps 'obl_spaceAt (space 3) `(iand (iand (sylc pAddNat ,(by8 (r-nat 3)) ,u8-nat) ,(b-nat 3)) ,octets)))
							(opsSym ,(pth (at 3 3) 'anr)))))))))

		# --Windows of it, of the others and of what is free
		(theorem F pub obl_newOff ((P N J K M class) (v r b set)) #"obl_bump P N J K M v r b -> obl_off v r b (pAdd P J) K"
			(all-names '(u n) `(exp (orld ,(mps 'obl_bumpOff '(iand (Lsyl anl anl) (iand (Lsyl anll (Lsyl anr anl)) (Lsyl anl (Lsyl anrr anl)))) 'anr)))))
		(theorem F pub obl_newDisjoint ((P N J K M V R B class) (v r b set))
			#"obl_bump P N J K M v r b /\ (pNat P /\ pNat N) -> obl_off V R B P N -> obl_disjoint V R B v r b"
			`(exp ,(all-names '(u n) `(exp ,(all-names '(i j) `(exp ,(mps 'obl_clearIn
				'(iand (Lsyl obl_regionNat anr) (Lsyl anr (Lsyl anll anl)))
				'(Lsyl obl_withinAll (Lsyl obl_regionNat anr))
				(mps 'obl_bumpIn '(Lsyl anl (Lsyl anll anl)) 'anlr)
				(mps '(!! obl_offAt i j) '(Lsyl anlr anl) 'anr))))))))
		(theorem F pub obl_disjointSym ((V R B W C F class)) #"obl_disjoint V R B W C F -> obl_disjoint W C F V R B"
			(all-names '(u n) `(exp ,(all-names '(i j) `(exp (Lsyl obl_clearSym
				,(mps '(!! obl_offAt u n) (mps '(!! obl_disjointAt i j) 'anll 'anr) 'anlr)))))))
		))
