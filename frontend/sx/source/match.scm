# A match gives 1 environment and keeps it a map, a spine has 1 body at a number, which is as good as the spine, and so 1 row
# of a table is the first that matches
(define-library (frontend sx source match)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(frontend sx source tac)
		(prefix (only (logic word lia) F) logic/word/lia:)
		(prefix (only (frontend sx source good) F) frontend/sx/source/good:))
	(export F ind-by hyp-in)
	(begin
		(define F (unit "frontend/sx/source/match"))
		(import-unit F frontend/sx/source/good:F)
		(import-unit F logic/word/lia:F)

		# -- Induction for a property OK of classes with the congruence C, STEP: what all of a set have is had by an edge from it
		(define (ind-by c step)
			`(Lsyl (!! sx_abE x o ,c) (!! sx_indInd2 i y z (exp (Lsyl (bi2i (!! mBeta x (Lsyl ,c (bi2i mSetEq)))) ,step)))))
		(theorem F srdHyp ((bound z set) (P T class) (i set)) #"A. z (z es. i -> z ec. P) /\ T e. i -> T e. P"
			(open '(Lsyl (bi1i (!! df_clel u)) anr)
				(list '(u) `(sylc xElL ,(fst 'anr) (Lsyl sx_elOf (sylc (!! sx_hypAt z) ,(down 'anl) (Lsyl (bi1i mMember) ,(snd 'anr))))))))
		(define (hyp-in c) `(Lsyl (!! sx_abE x o ,c) (!! srdHyp z)))

		# -- Matches
		(def F local srdBindOk ((Y class) (dummy q v g h u set)) wff
			#"A. q A. v A. g A. h A. u (Y = sxm_bind q v g h -> (sxm_binds q v g u -> h = u) /\ (srd_map g -> srd_map h))")
		(theorem F srdBindOkC ((X Y class)) #"X = Y -> (srdBindOk X <-> srdBindOk Y)" (all* '(q v g h u) '(imeq1d Teqeq1)))
		(define binds
			`((() (v1 g1) (((0 . 0) . v1) g1 . g1)) (() (x1 v1 g1) (((1 . x1) . v1) g1 . ,(the 'e '(smSetSet xSetS (xSetP xSetS xSetS)))))
				(#true (t1 q1 v1 g1 h1) (((2 t1 . q1) . (t1 . v1)) g1 . h1)) (() (g1) (((3 . 0) . 0) g1 . g1))
				(#true (q1 r1 v1 w1 g1 h1 k1) (((4 q1 . r1) . (v1 . w1)) g1 . h1))))
		(define (bind-inst g ok)
			(inst '(q1 v1 g1 h1 u1) `(q v ,g h u) ok
				(λ (p)
					(let ((e (λ (i) (at 5 i))))
						`(mpbid (aneqd (imeqd (Lsyl smBindC (iand (iand ,(e 1) ,(e 2)) (iand ,(e 3) ,(e 5)))) (sylc sxrEqC ,(e 4) ,(e 5)))
								(imeqd (Lsyl srdMapC ,(e 3)) (Lsyl srdMapC ,(e 4))))
							(Lmpd (sylc xPairEq (sylc xPairEq ,(sym (e 1)) ,(sym (e 2))) (sylc xPairEq ,(sym (e 3)) ,(sym (e 4)))) ,p))))))
		(theorem F srdBindIH ((bound x z set) (i q v g h u set))
			#"A. z (z es. i -> z ec. {x | srdBindOk x}) /\ sxm_bind q v g h e. i -> (sxm_binds q v g u -> h = u) /\ (srd_map g -> srd_map h)"
			(bind-inst 'g (hyp-in 'srdBindOkC)))
		(theorem F srdBindKeep ((bound x z set) (i q v g h set))
			#"A. z (z es. i -> z ec. {x | srdBindOk x}) /\ sxm_bind q v g h e. i -> srd_map g -> srd_map h" '(Lsyl anr (! srdBindIH x z i q v g h g)))
		# the 2 halves of a case, from the equations F and the premises M of the edge: DET from a match with the case's pattern and
		# value to u, KEEP from a map
		(define (bind-case c det keep)
			(lets ((l (at-of (meet '((q . v) g . h) (caddr c) (tr2 (at 2 1) (if (eq? (car c) #true) (snd 'anr) 'anr)))))
					(b `(mpbid (Lsyl smBindC (iand (iand ,(down (l 'q)) ,(down (l 'v))) (iand ,(down (l 'g)) ,refl))) anr))
					(hyp (λ (d p) `(iand ,(downs d '(Lsyl anl (Lsyl anl anl))) ,(downs d (list 'Lsyl p 'anr))))))
				(list (cadr c)
					`(iand (exp ,(det b (λ (d) (downs d (down (l 'h)))) hyp))
						(exp (mpbird (Lsyl srdMapC ,(down (l 'h))) ,(keep `(mpbid (Lsyl srdMapC ,(down (l 'g))) anr) hyp)))))))
		(define S 'xSetS)
		(define SS '(xSetP xSetS xSetS))
		(theorem F srdBindStep ((bound x z set) (i y set))
			#"A. z (z es. i -> z ec. {x | srdBindOk x}) /\ iterEdge i y sxm_bindRule -> srdBindOk y"
			(lets ((c binds)
					(use (λ (d hyp p v= m) `(Lmpd (mpbird (Lsyl smBindC (iand (iand ,refl ,v=) (iand ,refl ,refl))) ,m) (Lsyl anl (Lsyl (!! srdBindIH x z) ,(hyp d p))))))
					(kept (λ (m h) `(Lmpd ,m (Lsyl (!! srdBindKeep x z) ,h)))))
				(ialds '(q v g h u)
					`(exp ,(open '(Lsyl (bi1i (!! smRuleAt q1 r1 v1 w1 g1 h1 k1 t1 x1)) (Lsyl anr anl))
						(bind-case (lref c 0) (λ (b h hyp) (to (h 0) `(Lsyl srdBindAny ,b))) (λ (m hyp) m))
						(bind-case (lref c 1) (λ (b h hyp) (to (h 0) `(Lsyl (bi1i (smBindVar ,S ,S ,S)) ,b))) (λ (m hyp) `(Lsyl srdMapSet ,m)))
						(bind-case (lref c 2)
							(λ (b h hyp)
								(open `(Lsyl (bi1i (!! smBindCon v2 ,S ,S ,SS ,S)) ,b)
									(list '(v2) (tr (h 1) (use 2 hyp 'anl (snd `(xInjD ,S ,S ,S ,S ,(fst 'anr))) (snd 'anr))))))
							(λ (m hyp) (kept m (hyp 1 'anl))))
						(bind-case (lref c 3) (λ (b h hyp) (to (h 0) (snd `(Lsyl (bi1i (smBindNil (xSetN pZeroNat) xSetS)) ,b)))) (λ (m hyp) m))
						(bind-case (lref c 4)
							(λ (b h hyp)
								(open `(Lsyl (bi1i (!! smBindArg v2 w2 k2 ,S ,S ,SS ,S)) ,b)
									(list '(v2 w2 k2)
										(let ((i (list 'xInjD S S S S (fst 'anr))))
											(note (use 2 hyp '(Lsyl anl anl) (fst i) (fst (snd 'anr)))
												(tr (h 2)
													`(Lmpd (mpbird (Lsyl smBindC (iand (iand ,refl ,(down (snd i))) (iand anr ,refl))) ,(down (snd (snd 'anr))))
														(Lsyl anl (Lsyl (!! srdBindIH x z) ,(hyp 3 '(Lsyl anr anl)))))))))))
							(λ (m hyp) (kept (kept m (hyp 1 '(Lsyl anl anl))) (hyp 1 '(Lsyl anr anl))))))))))
		(theorem F srdBind ((Y class)) #"sx_ind sxm_bindRule Y -> srdBindOk Y" (ind-by 'srdBindOkC '(!! srdBindStep x z)))
		(theorem F srdBinds ((q v g h u set)) #"sxm_binds q v g h -> (sxm_binds q v g u -> h = u) /\ (srd_map g -> srd_map h)"
			(bind-inst 'g 'srdBind))
		(theorem F srdBinds0 ((q v h u set)) #"sxm_binds q v mz h -> (sxm_binds q v mz u -> h = u) /\ (srd_map mz -> srd_map h)"
			(bind-inst 0 'srdBind))
		(theorem F srdBinds0Map ((q v h set)) #"sxm_binds q v mz h -> srd_map h" '(sylc (Lsyl anr (! srdBinds0 q v h h)) Lid (La1i srdMapZ)))
		(theorem F srdBindsMap ((q v g h set)) #"sxm_binds q v g h -> srd_map g -> srd_map h" '(Lsyl anr (! srdBinds q v g h g)))

		# -- The bodies of a spine
		(def F local srdNthOk ((Y class) (dummy j b a u set)) wff
			#"A. j A. b A. a A. u (Y = pr j (pr b a) -> (sxm_nth j b u -> a = u) /\ (srdGood b -> srdGood a))")
		(theorem F srdNthOkC ((X Y class)) #"X = Y -> (srdNthOk X <-> srdNthOk Y)" (all* '(j b a u) '(imeq1d Teqeq1)))
		(define (nth-inst ok)
			(inst '(j1 b1 a1 u1) '(j b a u) ok
				(λ (p)
					(let ((e (λ (i) (at 4 i))))
						`(mpbid (aneqd (imeqd (Lsyl smNthC (iand (iand ,(e 1) ,(e 2)) ,(e 4))) (sylc sxrEqC ,(e 3) ,(e 4)))
								(imeqd (Lsyl sx_indCong ,(e 2)) (Lsyl sx_indCong ,(e 3))))
							(Lmpd (sylc xPairEq ,(sym (e 1)) (sylc xPairEq ,(sym (e 2)) ,(sym (e 3)))) ,p))))))
		(theorem F srdNthIH ((bound x z set) (i j b a u set))
			#"A. z (z es. i -> z ec. {x | srdNthOk x}) /\ pr j (pr b a) e. i -> (sxm_nth j b u -> a = u) /\ (srdGood b -> srdGood a)"
			(nth-inst (hyp-in 'srdNthOkC)))
		(theorem F srdNthKeep ((bound x z set) (i j b a set))
			#"A. z (z es. i -> z ec. {x | srdNthOk x}) /\ pr j (pr b a) e. i -> srdGood b -> srdGood a" '(Lsyl anr (! srdNthIH x z i j b a a)))
		(theorem F srdNthStep ((bound x z set) (i y set)) #"A. z (z es. i -> z ec. {x | srdNthOk x}) /\ iterEdge i y sxm_nthRule -> srdNthOk y"
			(let ((case
						(λ (names t prem? det keep)
							(let ((l (at-of (meet '(j b . a) t (tr2 (at 2 1) (if prem? (snd 'anr) 'anr))))))
								(list names
									`(iand (exp ,(tr (down (l 'a)) (det `(mpbid (Lsyl smNthC (iand (iand ,(down (l 'j)) ,(down (l 'b))) ,refl)) anr))))
										(exp (mpbird (Lsyl sx_indCong ,(down (l 'a)))
											,(keep `(Lsyl srdGoodArg (mpbid (Lsyl sx_indCong ,(down (l 'b))) anr))))))))))
					(hyp `(iand ,(down '(Lsyl anl (Lsyl anl anl))) ,(down (fst 'anr)))))
				(ialds '(j b a u)
					`(exp ,(open '(Lsyl (bi1i (!! smBodyAt j1 a1 b1 c1)) (Lsyl anr anl))
						(case '(a1 b1) '(0 (6 a1 . b1) . a1) #false (λ (n) (sym `(Lsyl srdNth0 ,n))) fst)
						(case '(j1 a1 b1 c1) `(,(the 'i 'smMsSet) (6 c1 . b1) . a1) #true
							(λ (n) `(Lmpd (Lsyl srdNthS ,n) (Lsyl anl (Lsyl (!! srdNthIH x z) ,hyp))))
							(λ (g) `(Lmpd ,(snd g) (Lsyl (!! srdNthKeep x z) ,hyp)))))))))
		(theorem F srdNth ((Y class)) #"sx_ind sxm_nthRule Y -> srdNthOk Y" (ind-by 'srdNthOkC '(!! srdNthStep x z)))
		(theorem F srdNths ((j b a u set)) #"sxm_nth j b a -> (sxm_nth j b u -> a = u) /\ (srdGood b -> srdGood a)" (nth-inst 'srdNth))
		(theorem F srdNthGood ((j b a set)) #"sxm_nth j b a -> srdGood b -> srdGood a" '(Lsyl anr (! srdNths j b a a)))

		# -- The first row
		(def F local srdNone ((R V G N class) (dummy m p k h set)) wff
			#"A. m A. p A. k (paLT m N -> pr m (pr p k) e. R -> ~ E. h sxm_binds p V G h)")
		(theorem F srdNoneAt ((r v g n m p k h set) (Q wff)) #"srdNone r v g n /\ ((paLT m n /\ pr m (pr p k) e. r) /\ sxm_binds p v g h) -> Q"
			(inst '(m1 p1 k1) '(m p k) 'anl
				(λ (no)
					(let ((e (λ (i) (sym (at 3 i)))))
						`(sylc absurd
							(Lmpd (sylc xElL (sylc xPairEq ,(e 1) (sylc xPairEq ,(e 2) ,(e 3))) ,(downs 3 (snd (fst 'anr))))
								(Lmpd (mpbid (Lsyl word_ltCongL ,(e 1)) ,(downs 3 (fst (fst 'anr)))) ,no))
							(!! xPut h1 (! xSetS h) (mpbid (Lsyl smBindC (iand (iand ,(down (e 2)) ,refl) (iand ,refl ,(sym 'anr)))) ,(downs 4 (snd 'anr)))))))))
		(theorem F srdApart ((G wff) (r v g n m p k h set) (none #"G -> srdNone r v g n") (row #"G -> pr m (pr p k) e. r") (fits #"G -> sxm_binds p v g h"))
			#"G -> ~ paLT m n"
			'(inotda (Lsyl srdNoneAt (iand (Lsyl none anl) (iand (iand anr (Lsyl row anl)) (Lsyl fits anl))))))
		(theorem F srdFirstE ((r v g j h set) (bound n q set))
			#"sxm_first r v g j h -> E. n E. q ((pr n (pr q j) e. r /\ sxm_binds q v g h) /\ srdNone r v g n)"
			'(!! eximi n @ !! eximi q @ iand (iand anl (Lsyl anl anr)) @ Lsyl
				(bi1i (ax_mp tru (!! aleqd m @ !! aleqd p @ !! aleqd k @ imeq2d @ imeq2d @ noteqd @ !! exeqd i biidd))) (Lsyl anr anr)))
		(theorem F srdFirstMap ((r v g j h set)) #"sxm_first r v g j h -> srd_map g -> srd_map h"
			(open '(!! srdFirstE n1 q1) (list '(n1 q1) `(Lsyl srdBindsMap ,(snd (fst 'anr))))))
		(theorem F srdLe ((A B class)) #"(pNat A /\ pNat B) /\ ~ paLT B A -> A = B \/ paLT A B" (proof (by lia :cert ((0 1)))))
		(theorem F srdTri ((A B class)) #"((pNat A /\ pNat B) /\ ~ paLT A B) /\ ~ paLT B A -> A = B"
			'(Lmpd (Lsyl srdLe (iand anll anr)) (eord (La1i Lid) (Lsyl absurd anlr))))
		(theorem F srdFirst ((r v g j h k i set))
			#"srdTable r /\ (sxm_first r v g j h /\ sxm_first r v g k i) -> j = k /\ h = i"
			(open `(Lsyl (!! srdFirstE n1 q1) ,(fst 'anr))
				(list '(n1 q1)
					(open (down `(Lsyl (!! srdFirstE n2 q2) ,(snd 'anr)))
						(list '(n2 q2)
							(lets ((r1 (fst (fst (at 2 1)))) (r2 (fst (fst 'anr))) (table (fst (up 2)))
									(key (λ (row) `(Lsyl (srdTableNat ,SS) (iand ,table ,row)))))
								(note
									`(Lsyl srdTri (iand (iand (iand ,(key r1) ,(key r2)) (srdApart ,(snd 'anr) ,r1 ,(snd (fst (at 2 1)))))
										(srdApart ,(snd (at 2 1)) ,r2 ,(snd (fst 'anr)))))
									(note
										`(xInjD xSetS xSetS xSetS xSetS
											(Lsyl (srdMapE ,SS ,SS) (iand (Lsyl srdTableMap ,(down table))
												(iand (sylc xElL (sylc xPairEq anr ,refl) ,(down r1)) ,(down r2)))))
										`(iand ,(snd 'anr)
											(Lmpd (mpbird (Lsyl smBindC (iand (iand ,(fst 'anr) ,refl) (iand ,refl ,refl))) ,(downs 2 (snd (fst 'anr))))
												(Lsyl anl (Lsyl srdBinds ,(downs 2 (snd (fst (at 2 1))))))))))))))))))
