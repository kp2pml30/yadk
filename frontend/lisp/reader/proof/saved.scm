# What a frame saves is what the block that it goes on at takes, and the names of that block are below its next free one
(define-library (frontend lisp reader proof saved)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp push ops) use-all)
		(only (frontend lisp push over) over-classes)
		(only (frontend sx source tac) tset the meet at-of)
		(only (frontend sx source match) ind-by)
		(only (frontend lisp reader proof fines) env cont value)
		(prefix (only (frontend lisp reader proof fines) F) frontend/lisp/reader/proof/fines:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/saved"))
		(import-unit F frontend/lisp/reader/proof/fines:F)
		(define q "(ms (ms (ms J)))")
		(define (held c) `(Lsyl (Lsyl (!! sx_abE x o ,c) (!! lraMemberHas z)) (iand ,(down 'anl) ,(fst 'anr))))
		(define at-set '(smSetAt xSetS xSetS))
		(define (each names p) (foldr (λ (x p) `(!! iald ,x ,p)) `(exp ,p) names))

		# -- The names that the block of a frame begins with
		(def F local lrgFrameIs ((N I T class)) wff
			#"paLT I N /\ ((I = u1 /\ T = ll_env \/ I = u2 /\ T = ll_cont) \/ (~ I = u1 /\ ~ I = u2) /\ T = ll_value)")
		(theorem F lrgFrameIsC ((N I T J S class)) #"I = J /\ T = S -> (lrgFrameIs N I T <-> lrgFrameIs N J S)" (proof (by congr)))
		(theorem F lrgFrameAt ((N class) (i t set)) "pr i t e. blv_frameTypes N <-> lrgFrameIs N i t"
			`(bitr (ax_mp xEdge bicom) (!! relationAt i1 t1 (exp (Lsyl lrgFrameIsC (iand ,(eqs 'anl) ,(eqs 'anr)))))))
		(define F (fold (over-classes '(N)) F (list (list 'lrgFrameAt '(i t) "pr i t e. blv_frameTypes N <-> lrgFrameIs N i t"))))
		(theorem F lrgThree1 ((J class)) (str "pNat J -> paLT u1 " q) (proof (by lia)))
		(theorem F lrgThree2 ((J class)) (str "pNat J -> paLT u2 " q) (proof (by lia)))
		(theorem F lrgFrameUnder ((N class)) "pNat N -> lrgUnders (blv_frameTypes N) N"
			(each '(x1 t1) `(iand (Lsyl lrlBelowSet (iand anl (Lsyl anl (Lsyl (bi1i lrgFrameAt) anr)))) (Lsyl anl (Lsyl (bi1i lrgFrameAt) anr)))))
		(theorem F lrgFrameHold ((J class)) (str "pNat J -> lrgHold (blv_frameTypes " q ") u1 u2 " q)
			(let ((at (λ (n type p) `(Lsyl (bi2i (lrgFrameAtAt ,(tset n) ,(tset type))) ,p))) (nat '(Lsyl pSuccNat (Lsyl pSuccNat pSuccNat))))
				`(iand (iand ,nat (Lsyl lrgFrameUnder ,nat))
					(iand ,(at 1 env `(iand lrgThree1 (orld (orld (iand ,refl ,refl))))) ,(at 2 cont `(iand lrgThree2 (orld (orrd (iand ,refl ,refl)))))))))
		(theorem F lrgOverMore ((I N class)) #"paLT I N /\ (pNat I /\ pNat N) -> paLT I (ms N)" (proof (by lia :cert ((0 1)))))
		(def F local lrgSubAt ((C D X T class)) wff "pr X T e. C -> pr X T e. D")
		(def F local lrgSub ((C D class) (dummy x t set)) wff "A. x A. t lrgSubAt C D x t")
		(theorem F lrgSubAtC ((C D X T Y S class)) #"X = Y /\ T = S -> (lrgSubAt C D X T <-> lrgSubAt C D Y S)" (proof (by congr)))
		(theorem F lrgSubSet ((C D class) (x t set)) "lrgSub C D -> lrgSubAt C D x t" (use-all '(x1 t1) '(x t) 'lrgSubAtC))
		(define F (fold (over-classes '(C D)) F (list (list 'lrgSubSet '(x t) "lrgSub C D -> lrgSubAt C D x t"))))
		(theorem F lrgFrameMore ((N class)) "pNat N -> lrgSub (blv_frameTypes N) (blv_frameTypes (ms N))"
			(each '(x1 t1)
				(let ((is '(Lsyl (bi1i lrgFrameAt) anr)))
					`(Lsyl (bi2i lrgFrameAt) (iand (Lsyl lrgOverMore (iand ,(fst is) (iand (Lsyl lrlBelowSet (iand anl ,(fst is))) anl))) ,(snd is))))))

		# -- Values in C are values in a D with all names of C
		(def F local lrgValsIn ((D Y class)) wff "sx_ind (lrgValsRule D) Y")
		(def F local lrgValsIs ((C D Y class)) wff "lrgSub C D -> lrgValsIn D Y")
		(theorem F lrgValsInC ((D Y X class)) "Y = X -> (lrgValsIn D Y <-> lrgValsIn D X)" (proof (by congr)))
		(theorem F lrgValsIsC ((C D Y X class)) "Y = X -> (lrgValsIs C D Y <-> lrgValsIs C D X)" (proof (by congr)))
		(theorem F lrgValsBack ((C D class) (i y set) (bound x z set))
			#"A. z (z es. i -> z ec. {x | lrgValsIs C D x}) /\ iterEdge i y (lrgValsRule C) -> lrgValsIs C D y"
			(open '(Lsyl (bi1i lrgValsAt) anr)
				(list '() '(exp (mpbird (Lsyl lrgValsInC (Lsyl anr anl)) (La1i lrgValsNil))))
				(list '(w1 x1 k1)
					`(exp (mpbird (Lsyl lrgValsInC ,(down (snd 'anr))) (Lsyl lrgValsPut (iand
						(iand ,(down (snd (fst (fst 'anr)))) (Lmpd ,(down (snd (fst 'anr))) (Lsyl (lrgSubSetAt xSetS ,(tset value)) anr)))
						(Lmpd anr (Lsyl (Lsyl (!! sx_abE x o lrgValsIsC) (!! lraMemberHas z)) ,(down `(iand ,(down 'anl) ,(fst (fst (fst 'anr))))))))))))))
		(theorem F lrgValsAll ((C D Y class) (bound x o i y z set)) "sx_ind (lrgValsRule C) Y -> lrgValsIs C D Y" (ind-by 'lrgValsIsC '(!! lrgValsBack x z)))
		(theorem F lrgValsMove ((C D W K class)) #"lrgSub C D /\ lrgVals C W K -> lrgVals D W K" '(Lmpd anl (Lsyl (!! lrgValsAll x1 o1 i1 y1 z1) anr)))

		# -- The keys of A are the numbers from J up to H, each with 1 thing
		(def F local lrgSpan ((J H I class)) wff #"(pNat I /\ ~ paLT I J) /\ paLT I H")
		(def F local lrgHas ((A I class) (dummy w set)) wff "E. w lwxOnly I A w")
		(def F local lrgRowIn ((A J H I W class)) wff "pr I W e. A -> lrgSpan J H I")
		(def F local lrgRowHas ((A J H I class)) wff "lrgSpan J H I -> lrgHas A I")
		(def F local lrgRowIns ((A J H class) (dummy i w set)) wff "A. i A. w lrgRowIn A J H i w")
		(def F local lrgRowAll ((A J H class) (dummy i set)) wff "A. i lrgRowHas A J H i")
		(def F local lrgRow ((A J H class)) wff #"lrgRowIns A J H /\ lrgRowAll A J H")
		(theorem F lrgSpanC ((J H I K class)) "I = K -> (lrgSpan J H I <-> lrgSpan J H K)" (proof (by congr)))
		(theorem F lrgHasC ((A I K class)) "I = K -> (lrgHas A I <-> lrgHas A K)" (proof (by congr)))
		(theorem F lrgRowInC ((A J H I W K V class)) #"I = K /\ W = V -> (lrgRowIn A J H I W <-> lrgRowIn A J H K V)" (proof (by congr)))
		(theorem F lrgRowHasC ((A J H I K class)) "I = K -> (lrgRowHas A J H I <-> lrgRowHas A J H K)" (proof (by congr)))
		(theorem F lrgRowC ((A B J K H L class)) #"A = B /\ (J = K /\ H = L) -> (lrgRow A J H <-> lrgRow B K L)" (proof (by congr)))
		(theorem F lrgRowInOf ((A J H class) (i w set)) "lrgRowIns A J H -> lrgRowIn A J H i w" (use-all '(i1 w1) '(i w) 'lrgRowInC))
		(theorem F lrgRowInSet ((A J H class) (i w set)) #"lrgRow A J H /\ pr i w e. A -> lrgSpan J H i" `(Lmpd anr (Lsyl lrgRowInOf ,(fst 'anl))))
		(theorem F lrgRowHasOf ((A J H class) (i set)) "lrgRowAll A J H -> lrgRowHas A J H i" (use-all '(i1) '(i) 'lrgRowHasC))
		(theorem F lrgRowHasSet ((A J H class) (i set)) #"lrgRow A J H /\ lrgSpan J H i -> lrgHas A i" `(Lmpd anr (Lsyl lrgRowHasOf ,(snd 'anl))))
		(theorem F lrgHasWithC ((A I W V class)) "W = V -> (lwxOnly I A W <-> lwxOnly I A V)" (proof (by congr)))
		(theorem F lrgHasBy ((A I class) (v set)) "lwxOnly I A v -> lrgHas A I" '(!! xPut w1 xSetS (mpbird (Lsyl lrgHasWithC anr) anl)))
		(theorem F lrgHasPut ((A class) (i j x set)) #"~ i = j /\ lrgHas A i -> lrgHas (yb_set A j x) i"
			(open 'anr (list '(w1) `(Lsyl lrgHasBy (Lsyl (lraOnlyMiss xSetS) (iand ,(down 'anl) anr))))))
		(define nats #"((pNat J /\ pNat H) /\ ")
		(theorem F lrgSpanEnd ((J H class)) (str nats "~ paLT H J) -> lrgSpan J (ms H) H") `(iand (iand ,(snd 'anl) anr) (Lsyl (Lsyl anr lrgHere) ,(snd 'anl))))
		(theorem F lrgSpanUp ((J H I class)) #"pNat H /\ lrgSpan J H I -> lrgSpan J (ms H) I"
			`(iand ,(fst 'anr) (Lsyl anr (Lsyl lrgLess (iand anl (iand ,(fst (fst 'anr)) ,(snd 'anr)))))))
		(theorem F lrgBelowBoth ((I H class)) #"(pNat I /\ pNat H) /\ paLT (ms I) (ms H) -> paLT I H" (proof (by lia :cert ((0 1)))))
		(theorem F lrgSucSame ((V W class)) #"(pNat V /\ pNat W) /\ ms V = ms W -> V = W" (proof (by lia :cert ((0 1)))))
		(theorem F lrgLast ((H I class)) #"((pNat H /\ pNat I) /\ paLT I (ms H)) /\ ~ paLT I H -> I = H"
			(let ((i (snd (fst 'anl))) (h (fst (fst 'anl))))
				(cases* `(sylc ordSuccBound ,i ,(snd 'anl)) `(Lsyl lrgSucSame (iand ,(down `(iand ,i ,h)) anr))
					`(sylc absurd ,(down 'anr) (Lsyl lrgBelowBoth (iand ,(down `(iand ,i ,h)) anr))))))
		(theorem F lrgUnderSame ((A B N class)) "A = B -> (paLT A N <-> paLT B N)" (proof (by congr)))
		(theorem F lrgLessNot ((H I class)) #"pNat H /\ paLT I H -> ~ I = H"
			'(Lsyl inot (exp (sylc absurd (Lsyl lrgNoLess (Lsyl anl anl)) (mpbid (Lsyl lrgUnderSame anr) (Lsyl anr anl))))))
		(theorem F lrgRowEnd ((A class) (j n x set)) #"((pNat j /\ pNat n) /\ ~ paLT n j) /\ lrgRow A j n -> lrgRow (yb_set A n x) j (ms n)"
			(let ((n (snd (fst 'anl))))
				`(iand
					,(each '(i1 w1)
						(cases* `(Lsyl (bi1i ,at-set) anr)
							`(mpbird (Lsyl lrgSpanC ,(fst 'anr)) (Lsyl lrgSpanEnd ,(downs 2 'anl)))
							`(Lsyl lrgSpanUp (iand ,(downs 2 n) (Lsyl lrgRowInSet (iand ,(downs 2 'anr) ,(snd 'anr)))))))
					,(each '(i1)
						(cases* '(La1i em)
							`(Lsyl lrgHasPut (iand (Lsyl lrgLessNot (iand ,(downs 2 n) anr))
								(Lsyl lrgRowHasSet (iand ,(downs 2 'anr) (iand ,(down (fst 'anr)) anr)))))
							`(Lsyl lrgHasBy (Lsyl (lraOnlyHere xSetS) (Lsyl lrgLast (iand (iand (iand ,(downs 2 n) ,(down (fst (fst 'anr)))) ,(down (snd 'anr))) anr)))))))))
		(theorem F lrgSpanFront ((J H class)) #"pNat J /\ paLT J H -> lrgSpan J H J" '(iand (iand anl (Lsyl lrgNoLess anl)) anr))
		(theorem F lrgNotUp ((I J class)) #"(pNat J /\ pNat I) /\ ~ paLT I (ms J) -> ~ paLT I J" (proof (by lia :cert ((0 1)))))
		(theorem F lrgSpanDown ((J H I class)) #"pNat J /\ lrgSpan (ms J) H I -> lrgSpan J H I"
			`(iand (iand ,(fst (fst 'anr)) (Lsyl lrgNotUp (iand (iand anl ,(fst (fst 'anr))) ,(snd (fst 'anr))))) ,(snd 'anr)))
		(theorem F lrgFirst ((I J class)) #"((pNat J /\ pNat I) /\ paLT I (ms J)) /\ ~ paLT I J -> I = J" 'lrgLast)
		(theorem F lrgNotFirst ((I J class)) #"pNat J /\ ~ paLT I (ms J) -> ~ I = J"
			`(Lsyl inot (exp (sylc absurd ,(down 'anr) (mpbird (Lsyl lrgUnderSame anr) (Lsyl (Lsyl anr lrgHere) ,(down 'anl)))))))
		(theorem F lrgRowFront ((A class) (j h x set)) #"(pNat j /\ paLT j h) /\ lrgRow A (ms j) h -> lrgRow (yb_set A j x) j h"
			(let ((j (fst 'anl)))
				`(iand
					,(each '(i1 w1)
						(cases* `(Lsyl (bi1i ,at-set) anr)
							`(mpbird (Lsyl lrgSpanC ,(fst 'anr)) (Lsyl lrgSpanFront ,(downs 2 'anl)))
							`(Lsyl lrgSpanDown (iand ,(downs 2 j) (Lsyl lrgRowInSet (iand ,(downs 2 'anr) ,(snd 'anr)))))))
					,(each '(i1)
						(cases* '(La1i em)
							`(Lsyl lrgHasBy (Lsyl (lraOnlyHere xSetS) (Lsyl lrgFirst (iand (iand (iand ,(downs 2 j) ,(down (fst (fst 'anr)))) anr) ,(down (snd (fst 'anr)))))))
							`(Lsyl lrgHasPut (iand (Lsyl lrgNotFirst (iand ,(downs 2 j) anr))
								(Lsyl lrgRowHasSet (iand ,(downs 2 'anr) (iand (iand ,(down (fst (fst 'anr))) anr) ,(down (snd 'anr))))))))))))
		(theorem F lrgNoneSpan ((J I class)) #"lrgSpan J J I -> mz = u1" `(sylc absurd ,(snd 'anl) anr))
		(theorem F lrgRowNone ((j set)) "lrgRow mz j j"
			`(iani (!! ax_gen i1 (!! ax_gen w1 (sylc absurd (La1i lnNot0) Lid))) (!! ax_gen i1 (sylc absurd (La1i ,(ne 0 1)) lrgNoneSpan))))

		# as `blv_row` has it, for E numbers
		(theorem F lrgGapLess ((M N class)) #"pNat M /\ (pNat N /\ ~ paLT N M) -> paLT M (ms N)" (proof (by lia :cert ((0 1)))))
		(theorem F lrgGapDown ((M N K class)) #"(pNat M /\ (pNat N /\ pNat K)) /\ pAdd (ms M) K = ms N -> pAdd M K = N" (proof (by lia :cert ((0 1)))))
		(theorem F lrgGap ((m n set) (bound d set)) #"pNat m /\ (pNat n /\ ~ paLT n m) -> E. d (pNat d /\ pAdd m d = n)"
			(let ((nat-d `(Lsyl indNatCv ,(fst 'anr))))
				`(Lmpd (Lsyl lrgGapLess Lid) (!! eximd d (exp
					(iand ,nat-d (Lsyl lrgGapDown (iand (iand ,(fst 'anl) (iand ,(fst (snd 'anl)) ,nat-d)) ,(snd 'anr)))))))))
		(theorem F lrgPlaceIn ((J K E I class)) #"((pNat J /\ pNat K) /\ pNat E) /\ (pAdd J K = I /\ paLT I (pAdd J E)) -> paLT K E" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F lrgPlaceNot ((J K class)) #"pNat J /\ pNat K -> ~ paLT (pAdd J K) J" (proof (by lia)))
		(theorem F lrgPlaceUnder ((J K E class)) #"((pNat J /\ pNat K) /\ pNat E) /\ paLT K E -> paLT (pAdd J K) (pAdd J E)" (proof (by lia :cert ((0 1)))))
		(theorem F lrgPlaceSpan ((J K E class)) #"((pNat J /\ pNat K) /\ pNat E) /\ paLT K E -> lrgSpan J (pAdd J E) (pAdd J K)"
			`(iand (iand (sylc pAddNat ,(fst (fst 'anl)) ,(snd (fst 'anl))) (Lsyl lrgPlaceNot ,(fst 'anl))) lrgPlaceUnder))
		(theorem F lrgRowGives ((A class) (j e set)) #"(pNat j /\ pNat e) /\ lrgRow A j (pAdd j e) -> blv_row A j e"
			(with-dummies (t1) `(iand
				,(each '(i1 w1)
					(let ((span '(Lsyl lrgRowInSet (iand (Lsyl anr anl) anr))))
						`(Lmpd (Lsyl (!! lrgGap k1) (iand ,(down (fst 'anl)) ,(fst span))) (!! eximd k1 (exp
							(iand (Lsyl lrgPlaceIn (iand (iand (iand ,(downs 2 (fst 'anl)) ,(fst 'anr)) ,(downs 2 (snd 'anl))) (iand ,(snd 'anr) ,(down (snd span)))))
								,(sym (snd 'anr))))))))
				,(each '(k1)
					`(!! opsUse i1 (La1i blm_addSet) (mpbid (Lsyl lrgHasC anr) ,(let ((k `(Lsyl lrlBelowSet (iand ,(downs 2 (snd 'anl)) ,(down 'anr)))))
						`(Lsyl lrgRowHasSet (iand ,(downs 2 'anr) (mpbird (Lsyl lrgSpanC anr)
							(Lsyl lrgPlaceSpan (iand (iand (iand ,(downs 2 (fst 'anl)) ,k) ,(downs 2 (snd 'anl))) ,(down 'anr)))))))))))))

		# -- What a frame saves: the environment G, the continuation K, and values
		(def F local lrgArg ((C G K P X class)) wff #"(P = u1 /\ X = G \/ P = u2 /\ X = K) \/ (~ P = u1 /\ ~ P = u2) /\ pr X ll_value e. C")
		(def F local lrgArgIf ((C G K A P X class)) wff "pr P X e. A -> lrgArg C G K P X")
		(def F local lrgArgs ((C G K A class) (dummy p x set)) wff "A. p A. x lrgArgIf C G K A p x")
		(theorem F lrgArgC ((C G K P X S Y class)) #"P = S /\ X = Y -> (lrgArg C G K P X <-> lrgArg C G K S Y)" (proof (by congr)))
		(theorem F lrgArgIfC ((C G K A P X S Y class)) #"P = S /\ X = Y -> (lrgArgIf C G K A P X <-> lrgArgIf C G K A S Y)" (proof (by congr)))
		(theorem F lrgArgsOf ((C G K A class) (p x set)) "lrgArgs C G K A -> lrgArgIf C G K A p x" (use-all '(p1 x1) '(p x) 'lrgArgIfC))
		(theorem F lrgArgsSet ((C G K A class) (p x set)) #"lrgArgs C G K A /\ pr p x e. A -> lrgArg C G K p x" '(Lmpd anr (Lsyl lrgArgsOf anl)))
		(theorem F lrgArgTyped ((C N class) (g k p x t set))
			#"(lrgArg C g k p x /\ (pr g ll_env e. C /\ pr k ll_cont e. C)) /\ lrgFrameIs N p t -> pr x t e. C" (proof (by decide)))
		(theorem F lrgArgsNone ((C G K class)) "lrgArgs C G K mz" '(!! ax_gen p1 (!! ax_gen x1 (sylc absurd (La1i lnNot0) Lid))))
		(theorem F lrgArgsPut ((C G K A class) (p x set)) #"lrgArg C G K p x /\ lrgArgs C G K A -> lrgArgs C G K (yb_set A p x)"
			(each '(p1 x1) (cases* `(Lsyl (bi1i ,at-set) anr) `(mpbird (Lsyl lrgArgC anr) ,(downs 2 'anl)) `(Lsyl lrgArgsSet (iand ,(downs 2 'anr) ,(snd 'anr))))))
		(def F local lrgSaved ((C G K A Q R J class)) wff
			(str #"((pNat J /\ Q = " q #") /\ (lrgRow A u1 Q /\ lrgArgs C G K A)) /\ lrgVals (blv_frameTypes Q) R J"))
		(theorem F lrgSavedC ((C G K A Q R J B P S I class))
			#"A = B /\ (Q = P /\ (R = S /\ J = I)) -> (lrgSaved C G K A Q R J <-> lrgSaved C G K B P S I)" (proof (by congr)))
		(define F
			(fold (over-classes '(A)) F
				(list (list 'lrgRowEnd '(j n x) #"((pNat j /\ pNat n) /\ ~ paLT n j) /\ lrgRow A j n -> lrgRow (yb_set A n x) j (ms n)"))))
		(define F (fold (over-classes '()) F (list (list 'lrgRowNone '(j) "lrgRow mz j j"))))

		# the frame of no values
		(theorem F lrgNumbers1 () #"((pNat u1 /\ pNat u1) /\ ~ paLT u1 u1)" `(iani (iani ,(nat 1) ,(nat 1)) (ax_mp ,(nat 1) lrgNoLess)))
		(theorem F lrgNumbers2 () #"((pNat u1 /\ pNat u2) /\ ~ paLT u2 u1)" `(iani (iani ,(nat 1) ,(nat 2)) (ax_mp tru lrlTwoNot1)))
		(theorem F lrgRowTwo ((g k set)) "lrgRow (yb_set (yb_set mz u1 g) u2 k) u1 (Tb1 u1)"
			(let*
				((next (λ (n p) `(ax_mp ,p (bi1i (ax_mp (iani mEqId (iani mEqId ,(suc n))) lrgRowC)))))
					(one (next 1 `(ax_mp (iani lrgNumbers1 (lrgRowNoneAt ,(num-set 1))) (lrgRowEndAt ,(num-set 1) ,(num-set 1) xSetS)))))
				(next 2 `(ax_mp (iani lrgNumbers2 ,one) (lrgRowEndAt ,(num-set 1) ,(num-set 2) xSetS)))))
		(theorem F lrgArgEnv ((C class) (g k set)) "lrgArg C g k u1 g" `(ax_mp (ax_mp (iani mEqId mEqId) orl) orl))
		(theorem F lrgArgCont ((C class) (g k set)) "lrgArg C g k u2 k" `(ax_mp (ax_mp (iani mEqId mEqId) orr) orl))
		(define F
			(fold (over-classes '(C G K A)) F
				(list (list 'lrgArgsPut '(p x) #"lrgArg C G K p x /\ lrgArgs C G K A -> lrgArgs C G K (yb_set A p x)"))))
		(theorem F lrgThree () "T. -> Tb1 u1 = ms (ms (ms mz))" (proof (by lia)))
		(theorem F lrgSavedNone ((C class) (g k set)) "lrgSaved C g k (yb_set (yb_set mz u1 g) u2 k) (Tb1 u1) mz mz"
			`(iani (iani (iani pZeroNat (ax_mp tru lrgThree)) (iani lrgRowTwo
				(ax_mp (iani lrgArgCont (ax_mp (iani lrgArgEnv lrgArgsNone) (lrgArgsPutAt ,(num-set 1) xSetS))) (lrgArgsPutAt ,(num-set 2) xSetS)))) lrgValsNil))

		# and with 1 value more
		(def F local lrgAbove ((Q class)) wff #"(pNat Q /\ ~ paLT Q u1) /\ (~ Q = u1 /\ ~ Q = u2)")
		(theorem F lrgAboveC ((Q P class)) "Q = P -> (lrgAbove Q <-> lrgAbove P)" (proof (by congr)))
		(theorem F lrgAboveLow ((J class)) (str "pNat J -> ~ paLT " q " u1") (proof (by lia)))
		(theorem F lrgAboveNot1 ((J class)) (str "pNat J -> ~ " q " = u1") (proof (by lia)))
		(theorem F lrgAboveNot2 ((J class)) (str "pNat J -> ~ " q " = u2") (proof (by lia)))
		(theorem F lrgAboveIs ((J Q class)) (str #"pNat J /\ Q = " q " -> lrgAbove Q")
			`(mpbird (Lsyl lrgAboveC anr) ,(down `(iand (iand (Lsyl pSuccNat (Lsyl pSuccNat pSuccNat)) lrgAboveLow) (iand lrgAboveNot1 lrgAboveNot2)))))
		(theorem F lrgFrameLast ((Q class) (h "xSet Q")) "lrgAbove Q -> pr Q ll_value e. blv_frameTypes (ms Q)"
			`(Lsyl (bi2i (lrgFrameAtAt h ,(tset value))) (iand (Lsyl anr (Lsyl lrgHere ,(fst 'anl))) (orrd (iand anr ,refl)))))
		(theorem F lrgMsSame ((A B class)) "A = B -> ms A = ms B" (proof (by congr)))
		(theorem F lrgSavedMore ((C class) (g k a q r j x set))
			#"lrgSaved C g k a q r j /\ pr x ll_value e. C -> lrgSaved C g k (yb_set a q x) (ms q) (pr r q) (ms j)"
			(let* ((num (fst (fst 'anl))) (above `(Lsyl lrgAboveIs ,num)) (whole (fst (fst above))) (held (snd (fst 'anl))))
				`(iand
					(iand (iand (Lsyl pSuccNat ,(fst num)) (Lsyl lrgMsSame ,(snd num)))
						(iand (Lsyl (lrgRowEndAt ,(num-set 1) xSetS xSetS) (iand (iand (iand (La1i ,(nat 1)) ,whole) ,(snd (fst above))) ,(fst held)))
							(Lsyl (lrgArgsPutAt xSetS xSetS) (iand (orrd (iand ,(snd above) anr)) ,(snd held)))))
					(Lsyl lrgValsPut (iand (iand ,(fst num) (Lsyl (lrgFrameLast xSetS) ,above))
						(Lsyl lrgValsMove (iand (Lsyl lrgFrameMore ,whole) ,(snd 'anl))))))))

		# by induction on what is saved
		(def F local lrgSavesIf ((C G K Y L A Q R J class)) wff #"Y = pr L (pr A (pr Q R)) /\ lrgVals C L J -> lrgSaved C G K A Q R J")
		(def F local lrgSavesAll ((C G K Y class) (dummy l a q r j set)) wff "A. l A. a A. q A. r A. j lrgSavesIf C G K Y l a q r j")
		(theorem F lrgSavesIfC ((C G K Y L A Q R J M B P S I class))
			#"L = M /\ (A = B /\ (Q = P /\ (R = S /\ J = I))) -> (lrgSavesIf C G K Y L A Q R J <-> lrgSavesIf C G K Y M B P S I)" (proof (by congr)))
		(theorem F lrgSavesAllC ((C G K Y X class)) "Y = X -> (lrgSavesAll C G K Y <-> lrgSavesAll C G K X)" (proof (by congr)))
		(theorem F lrgSavesSet ((C G K Y class) (l a q r j set)) "lrgSavesAll C G K Y -> lrgSavesIf C G K Y l a q r j" (use-all '(l1 a1 q1 r1 j1) '(l a q r j) 'lrgSavesIfC))
		(theorem F lrgSavesUse ((C G K class) (l a q r j set)) #"lrgSavesAll C G K (pr l (pr a (pr q r))) /\ lrgVals C l j -> lrgSaved C G K a q r j"
			`(Lmpd (iand ,refl anr) (Lsyl lrgSavesSet anl)))
		(define two-set `(smSetSet (smSetSet ,(num-set 0) ,(tset '(1 . g))) ,(tset '(2 . k))))
		(theorem F lrgSavesBack ((C class) (g k i y set) (bound x z set))
			#"A. z (z es. i -> z ec. {x | lrgSavesAll C g k x}) /\ iterEdge i y (lpg_savesRule g k) -> lrgSavesAll C g k y"
			(let ((all (λ (p) (each '(l2 a2 q2 r2 j2) p))) (parts '(l2 a2 q2 . r2)))
				(open '(Lsyl (bi1i lpfStepAt) anr)
					(list '()
						(all
							(let ((is (at-of (meet parts `(0 ,(the 'two two-set) 3 . 0) (tr (sym (fst 'anr)) '(Lsyl anr anl))))))
								`(mpbird (Lsyl lrgSavedC (iand ,(is 'a2) (iand ,(is 'q2) (iand ,(is 'r2)
									(Lsyl lrgValsNone (mpbid (Lsyl lrgValsC (iand ,(is 'l2) ,refl)) ,(snd 'anr))))))) (La1i lrgSavedNone)))))
					(list '(l1 x1 a1 n1 r1)
						(all
							(let ((is (at-of (meet parts `((l1 . x1) ,(the 'put `(smSetSet xSetS ,(tset '(n1 . x1)))) ,(the 'next 'smMsSet) r1 . n1) (tr (sym (fst 'anr)) (down (snd 'anr)))))))
								(open `(Lsyl lrgValsCons (mpbid (Lsyl lrgValsC (iand ,(is 'l2) ,refl)) ,(snd 'anr)))
									(list '(m1)
										`(mpbird (Lsyl lrgSavedC (iand ,(down (is 'a2)) (iand ,(down (is 'q2)) (iand ,(down (is 'r2)) ,(snd 'anr)))))
											(Lsyl lrgSavedMore (iand
												(Lsyl lrgSavesUse (iand
													(Lsyl (Lsyl (!! sx_abE x o lrgSavesAllC) (!! lraMemberHas z)) ,(downs 2 `(iand ,(down 'anl) ,(fst 'anr))))
													,(fst (fst (fst 'anr)))))
												,(snd (fst 'anr)))))))))))))
		(theorem F lrgSavesOf ((C Y class) (g k set) (bound x o i y z set)) "sx_ind (lpg_savesRule g k) Y -> lrgSavesAll C g k Y" (ind-by 'lrgSavesAllC '(!! lrgSavesBack x z)))
		(theorem F lrgSaves ((C class) (g k l a q r j set)) #"lpg_saves g k l a q r /\ lrgVals C l j -> lrgSaved C g k a q r j"
			'(Lsyl lrgSavesUse (anim1 (!! lrgSavesOf x1 o1 i1 y1 z1))))
	))
