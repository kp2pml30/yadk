# The store of the program in the arena
(define-library (backend object proof heap)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(prefix (only (backend object proof octets) F) backend/object/proof/octets:)
		(prefix (only (backend object proof ops) F) backend/object/proof/ops:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/heap"))
		(import-unit F backend/object/proof/octets:F)
		(import-unit F backend/object/proof/ops:F)
		(define V 'xSetS)
		(define (mps f . args) (fold (λ (acc a) `(Lmpd ,a ,acc)) `(Lsyl ,f ,(car args)) (cdr args)))
		(define (all names p) (foldr (λ (x p) `(!! iald ,x ,p)) p names))
		(define (inst names) (fold (λ (p x) (if p `(Lsyl (!! eal ,x) ,p) `(!! eal ,x))) #f names))
		(define (elim names p) (foldr (λ (x p) `(!! opsElim ,x ,p)) `(exp ,p) names))
		(define (congr name . eqs) `(Lsyl ,name ,(foldr (λ (p q) (if q (list 'iand p q) p)) #f eqs)))

		(def F obl_space ((W P N class)) wff #"(pNat P /\ pNat N) /\ (mem_raw_readable W P N /\ bytes_slice W P N = seq_rep mz N)")
		(def F obl_placed ((W L A P N O R B S D class) (dummy v set)) wff
			#"E. v (pr O v e. A /\ (obl_body W L A v R B S D /\ obl_off v R B P N))")
		(def F obl_cell ((W L A P N O R B S D class)) wff
			#"O = mz /\ ((R = mz /\ B = mz) /\ D = mz) \/ ~ O = mz /\ obl_placed W L A P N O R B S D")
		(def F obl_cells ((W L A H P N class) (dummy o k r b s d set)) wff
			#"A. o A. k A. r A. b A. s A. d (yo_has H o k r b s d -> obl_cell W L A P N o r b s d)")
		(def F obl_disjoint ((V R B W C F class) (dummy u n set)) wff #"A. u A. n (obl_region W C F u n -> obl_off V R B u n)")
		(def F obl_sized ((H O R B class) (dummy k s d set)) wff #"E. k E. s E. d yo_has H O k R B s d")
		(def F obl_zone ((H A O V R B class)) wff #"~ O = mz /\ (pr O V e. A /\ obl_sized H O R B)")
		(def F obl_zones ((H A class) (dummy o v r b e w c f set)) wff
			#"A. o A. v A. r A. b A. e A. w A. c A. f (obl_zone H A o v r b -> obl_zone H A e w c f -> ~ o = e -> obl_disjoint v r b w c f)")
		(def F obl_addrs ((H A class) (dummy o v w e set)) wff
			#"pr mz mz e. A /\ (A. o A. v A. w (pr o v e. A -> pr o w e. A -> v = w) /\ A. o A. v (pr o v e. A -> E. e pr o e e. H))")
		(def F obl_fresh ((H P class) (dummy o e set)) wff #"A. o A. e (pr o e e. H -> ~ paLT P o)")
		(def F obl_heap ((W L A H P N class)) wff #"(obl_space W P N /\ (obl_fresh H P /\ obl_cells W L A H P N)) /\ (obl_zones H A /\ obl_addrs H A)")
		(define F (congr-lemmas F '((obl_off 5 #t) (obl_disjoint 6 #t) (obl_cell 10 #t))))

		(theorem F obl_cellsAt ((W L A H P N class) (bound o k r b s d set)) #"obl_cells W L A H P N -> yo_has H o k r b s d -> obl_cell W L A P N o r b s d"
			(inst '(o k r b s d)))
		(theorem F obl_zonesAt ((H A class) (bound o v r b e w c f set))
			#"obl_zones H A -> obl_zone H A o v r b -> obl_zone H A e w c f -> ~ o = e -> obl_disjoint v r b w c f" (inst '(o v r b e w c f)))
		(theorem F obl_addrNull ((H A class)) #"obl_addrs H A -> pr mz mz e. A" (named 'anl))
		(theorem F obl_addrFun((H A class) (bound o v w set)) #"obl_addrs H A -> pr o v e. A -> pr o w e. A -> v = w"
			(named `(Lsyl ,(inst '(o v w)) anrl)))
		(theorem F obl_addrDom ((H A class) (bound o v e set)) #"obl_addrs H A -> pr o v e. A -> E. e pr o e e. H" (named `(Lsyl ,(inst '(o v)) anrr)))
		(define addrs '(Lsyl anr anr))
		(theorem F pub obl_heapBody ((W L A H P N class) (bound o k r b s d v set))
			#"obl_heap W L A H P N /\ yo_has H o k r b s d -> pr o v e. A /\ ~ o = mz -> obl_body W L A v r b s d /\ obl_off v r b P N"
			(let ((is (mps 'obl_addrFun `(Lsyl ,addrs (Lsyl anl (Lsyl anl anll))) 'anrl '(Lsyl anl (Lsyl anr anll)))))
				`(exp (Lmpd ,(mps 'obl_cellsAt '(Lsyl (Lsyl anr anlr) anll) 'anlr) (eord (exp (sylc absurd (Lsyl anr anlr) (Lsyl anl anr)))
					(exp (Lmpd (Lsyl anr anr) ,(elim '(w)
						`(iand
							(mpbid ,(congr 'congr_obl_body same same same is same same same same) (Lsyl anl anrr))
							(mpbid ,(congr 'congr_obl_off is same same same same) (Lsyl anr anrr)))))))))))

		# --Addresses of objects
		(theorem F obl_zoneI ((H A class) (o k r b s d v set)) #"yo_has H o k r b s d -> pr o v e. A /\ ~ o = mz -> obl_zone H A o v r b"
			`(exp (iand anrr (iand anrl ,(put-names '() `((k1 ,V) (s1 ,V) (d1 ,V)) (λ (lf eq) (lf '(yo_has H o k1 r b s1 d1) 'anl)))))))
		(theorem F obl_regionNz ((V R B U N class)) #"obl_region V R B U N -> ~ V = mz" (proof (by lia :cert (gt ((0 1))))))
		(theorem F obl_heldNz ((W V R B class)) #"obl_held W V R B -> ~ V = mz" '(!! eex u (!! eex n (Lsyl obl_regionNz anl))))
		(theorem F obl_disjointAt ((V R B W C F class) (bound u n set)) #"obl_disjoint V R B W C F -> obl_region W C F u n -> obl_off V R B u n" (inst '(u n)))
		(theorem F obl_disjointNe((W V R B V2 R2 B2 class)) #"obl_held W V R B /\ obl_held W V2 R2 B2 -> obl_disjoint V R B V2 R2 B2 -> ~ V = V2"
			`(exp (Lmpd anll (!! opsElim u (!! opsElim n (exp (Lmpd (Lsyl anr anll) (!! opsElim i (!! opsElim j (exp
				,(mps 'obl_clearNe '(Lsyl anl anlr) 'anrl
					(mps '(!! obl_offAt u n) (mps '(!! obl_disjointAt i j) '(Lsyl anr anll) 'anrl) '(Lsyl anl anlr)))))))))))))
		(theorem F obl_mzAddr ((H A class) (bound o v set)) #"obl_addrs H A -> pr o v e. A -> o = mz -> v = mz"
			`(exp (exp (!! opsUse z (La1i ,(num 0)) (mEqTrd
				,(mps '(!! obl_addrFun o v z) '(Lsyl anll anl) '(Lsyl anlr anl)
					'(sylc xElL (Lsyl congr_pr (iand (opsSym anlr) (opsSym anr))) (Lsyl obl_addrNull (Lsyl anll anl))))
				anr)))))
		(theorem F obl_zoneOf ((W L A H P N class) (bound o k r b s d v set))
			#"obl_heap W L A H P N /\ (yo_has H o k r b s d /\ (pr o v e. A /\ ~ o = mz)) -> obl_zone H A o v r b /\ obl_held W v r b"
			`(iand (Lsyl (imp obl_zoneI) anr) (Lsyl anl (Lsyl anl (sylc obl_heapBody (iand anl anrl) anrr)))))
		# the premises of the theorem below as 1, and the parts of it from HERE
		(define (parts here)
			(list (pth here 'anl 'anl 'anl) (pth here 'anl 'anl 'anr 'anl) (pth here 'anl 'anl 'anr 'anr) (pth here 'anl 'anr 'anl)
				(pth here 'anl 'anr 'anr) (pth here 'anr)))
		(theorem F obl_nullOther ((W L A H P N class) (bound o v e i c f t g w set))
			#"obl_heap W L A H P N /\ yo_has H e i c f t g -> (pr o v e. A /\ pr e w e. A) /\ v = w -> o = mz -> e = mz"
			(let ((at-e (pth (up 2) 'anr 'anl)))
				`(exp (exp (casesd idd (exp (sylc absurd
					(Lsyl obl_heldNz (Lsyl anr (Lsyl obl_zoneOf (iand ,(pth (up 3) 'anl) (iand ,(pth (up 3) 'anr) (iand (Lsyl anr ,at-e) anr))))))
					(mEqTrd (opsSym ,(pth (up 2) 'anr 'anr)) ,(mps 'obl_mzAddr `(Lsyl ,addrs ,(pth (up 3) 'anl)) `(Lsyl anl ,at-e) 'anlr)))))))))
		(theorem F pub obl_heapSame ((W L A H P N class) (bound o k r b s d v e i c f t g w set))
			#"obl_heap W L A H P N -> yo_has H o k r b s d /\ yo_has H e i c f t g -> pr o v e. A /\ pr e w e. A -> v = w -> o = e"
			(let* ((other (λ (here h a b eq) (mps 'obl_nullOther `(iand ,(pth here 'anl 'anl 'anl) ,h) `(iand (iand ,a ,b) ,eq) 'anr)))
					(of (λ (k f) (apply f (parts (up k)))))
					(z1 (of 3 (λ (h h1 h2 a1 a2 eq) `(Lsyl obl_zoneOf (iand ,h (iand ,h1 (iand ,a1 ,(at 3 1))))))))
					(z2 (of 3 (λ (h h1 h2 a1 a2 eq) `(Lsyl obl_zoneOf (iand ,h (iand ,h2 (iand ,a2 ,(at 3 2)))))))))
				`(exp (exp (exp (casesd
					(exp (mEqTrd anr (opsSym ,(of 1 (λ (h h1 h2 a1 a2 eq) (other (up 1) h2 a1 a2 eq))))))
					(exp (casesd
						(exp (mEqTrd ,(of 2 (λ (h h1 h2 a1 a2 eq) (other (up 2) h1 a2 a1 `(opsSym ,eq)))) (opsSym anr)))
						(exp (casesd idd (exp (sylc absurd
							,(mps 'obl_disjointNe `(iand ,(snd z1) ,(snd z2))
								(mps 'obl_zonesAt (of 3 (λ (h h1 h2 a1 a2 eq) (pth h 'anr 'anl))) (fst z1) (fst z2) 'anr))
							,(of 3 (λ (h h1 h2 a1 a2 eq) eq))))))))))))))))
