# Numbers and lists of them as values: 1 value for each, and 1 of them for each value
(define-library (frontend sx source numbers)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(frontend sx source tac)
		(only (frontend sx source match) ind-by hyp-in)
		(prefix (only (frontend sx source match) F) frontend/sx/source/match:))
	(export F)
	(begin
		(define F (unit "frontend/sx/source/numbers"))
		(import-unit F frontend/sx/source/match:F)

		(theorem F srdInj ((G wff) (A B C D class) (ha #"G -> xSet A") (hb #"G -> xSet B") (hc #"G -> xSet C") (hd #"G -> xSet D")
				(e #"G -> pr A B = pr C D"))
			#"G -> A = C /\ B = D"
			(gets 0 '((a ha) (b hb) (c hc) (d hd))
				(let ((i `(xInjD xSetS xSetS xSetS xSetS
							,(tr `(sylc xPairEq ,(at 4 1) ,(at 4 2)) (to `(Lsyl e ,(up 4)) `(sylc xPairEq ,(at 4 3) ,(at 4 4)))))))
					`(iand ,(tr (sym (at 4 1)) (tr (fst i) (at 4 3))) ,(tr (sym (at 4 2)) (tr (snd i) (at 4 4)))))))
		(define (natp p) `(Lsyl ws_natSet ,p))
		# the elements of E, from a set of derived ones, are derived
		(define in '(Lsyl (!! smAllIn z) (iand (Lsyl anl (Lsyl anl anl)) (Lsyl anl anr))))

		# -- Numbers. The 3 kinds: a value V and the name of its number
		(define (value k v) (case k ((z) '(0 . 0)) ((b0) `(1 ,v . 0)) (else `(2 ,v . 0))))
		(define (tb-eq k) (if (eq? k 'b0) 'Tb0eq 'Tb1eq))
		(define (tb-inj k) (if (eq? k 'b0) 'sxn_b0inj 'sxn_b1inj))
		(define (tb-nat k) (if (eq? k 'b0) 'Tb0Nat 'sxn_b1NatI))
		(theorem F srdNatAt ((bound n v set) (i y set))
			#"iterEdge i y sxm_natRule <-> y = pr mz sxm_Z \/ E. n E. v (pr n v e. i /\ (y = pr (Tb1 n) (sxm_B1 v) \/ ~ n = mz /\ y = pr (Tb0 n) (sxm_B0 v)))"
			(let ((y `(Lsyl Teqeq1 ,(eqs 'anr))))
				`(!! relationAt i1 y1 @ exp @ oreqd ,y ,(all '(n v) `(aneqd (Lsyl smElC ,(eqs 'anl)) (oreqd ,y (aneq2d ,y)))))))
		(theorem F srdNatMono () #"sx_mono sxm_natRule"
			'(!! ax_gen i @ !! ax_gen j @ !! iald y @ exp @ Lsyl (bi2i (!! srdNatAt n1 v1)) @ Lmpd (Lsyl (bi1i (!! srdNatAt n1 v1)) anr)
				(orimd (La1i Lid) (!! eximd n1 @ !! eximd v1 @ anim1d (Lsyl (!! smIn z) anl)))))
		# the cases of an edge to y, which E says is <n, v>, from EDGE and the proof NAT of the pair in the set that its number is
		# one: BODY of the kind, how many facts are behind G, and that n and v are those of the kind
		(define (nat-cases edge e nat body)
			(define (one k d n1 y=)
				(body k d `(srdInj (La1i xSetS) (La1i xSetS) ,(if (eq? k 'z) `(La1i ,(num-set 0)) (natp `(Lsyl ,(tb-nat k) ,n1)))
						(La1i ,(tset (value k 'v2))) ,(tr2 (downs d e) y=))))
			(open `(Lsyl (bi1i (!! srdNatAt n2 v2)) ,edge)
				(list '() (one 'z 1 #false 'anr))
				(list '(n2 v2) (let ((n1 (down (nat (fst 'anr))))) (cases* (snd 'anr) (one 'b1 2 n1 'anr) (one 'b0 2 n1 (snd 'anr)))))))
		(def F local srdNumOk ((Y class) (dummy n v set)) wff #"A. n A. v (Y = pr n v -> pNat n)")
		(theorem F srdNumOkC ((X Y class)) #"X = Y -> (srdNumOk X <-> srdNumOk Y)" (all* '(n v) '(imeq1d Teqeq1)))
		(define (num-inst ok)
			(inst '(n1 v1) '(n v) ok
				(λ (p) `(mpbid (Lsyl bNatCong ,(at 2 1)) (Lmpd (sylc xPairEq ,(sym (at 2 1)) ,(sym 'anr)) ,p)))))
		(theorem F srdNumIH ((bound x z set) (i n v set)) #"A. z (z es. i -> z ec. {x | srdNumOk x}) /\ pr n v e. i -> pNat n"
			(num-inst (hyp-in 'srdNumOkC)))
		(theorem F srdNumStep ((bound x z set) (i y set)) #"A. z (z es. i -> z ec. {x | srdNumOk x}) /\ iterEdge i y sxm_natRule -> srdNumOk y"
			`(!! iald n @ !! iald v @ exp
				,(nat-cases '(Lsyl anr anl) 'anr (λ (p) `(Lsyl (!! srdNumIH x z) (iand ,(down '(Lsyl anl anl)) ,p)))
						(λ (k d is) `(mpbird (Lsyl bNatCong ,(fst is))
							,(if (eq? k 'z) '(La1i pZeroNat)
									`(Lsyl ,(tb-nat k) ,(down `(Lsyl (!! srdNumIH x z) (iand ,(down '(Lsyl anl anl)) ,(fst 'anr)))))))))))
		(theorem F srdNum ((Y class)) #"sx_ind sxm_natRule Y -> srdNumOk Y" (ind-by 'srdNumOkC '(!! srdNumStep x z)))
		(theorem F srdNatNat ((n v set)) #"sxm_nat n v -> pNat n" (num-inst 'srdNum))
		(theorem F srdNatBy ((G Q wff) (n v set) (bound n2 v2 set) (z #"G /\ (n = mz /\ v = sxm_Z) -> Q")
				(b1 #"G /\ ((sxm_nat n2 v2 /\ pNat n2) /\ (n = Tb1 n2 /\ v = sxm_B1 v2)) -> Q")
				(b0 #"G /\ (((sxm_nat n2 v2 /\ pNat n2) /\ ~ n2 = mz) /\ (n = Tb0 n2 /\ v = sxm_B0 v2)) -> Q")
				(h #"G -> sxm_nat n v"))
			#"G -> Q"
			(let ((all '(Lsyl anl (Lsyl anl anl))))
				(el 'h `(!! srdInv y j z1 srdNatMono
					(exp ,(nat-cases '(Lsyl anr (Lsyl anl anl)) '(Lsyl anr anl) (λ (p) `(Lsyl srdNatNat (Lsyl (!! smAllIn z1) (iand ,(down all) ,p))))
							(λ (k d is)
								(let ((got `(Lsyl (!! smAllIn z1) (iand ,(downs d all) ,(if (= d 1) #false (fst (at 2 1)))))))
									`(Lsyl ,k (iand ,(downs d 'anr)
										,(case k ((z) is) ((b1) `(iand (iand ,got (Lsyl srdNatNat ,got)) ,is))
											(else `(iand (iand (iand ,got (Lsyl srdNatNat ,got)) ,(fst 'anr)) ,is)))))))))))))

		(def F local srdNatOk ((Y class) (dummy n v m w set)) wff
			#"A. n A. v A. m A. w (Y = pr n v -> pNat n /\ ((sxm_nat n w -> v = w) /\ (sxm_nat m v -> n = m)))")
		(theorem F srdNatOkC ((X Y class)) #"X = Y -> (srdNatOk X <-> srdNatOk Y)" (all* '(n v m w) '(imeq1d Teqeq1)))
		(define (nat-inst ok)
			(inst '(n1 v1 m1 w1) '(n v m w) ok
				(λ (p)
					(let ((e (λ (i) (at 4 i))))
						`(mpbid (aneqd (Lsyl bNatCong ,(e 1)) (aneqd (imeqd (Lsyl sx_indCong (sylc xPairEq ,(e 1) ,(e 4))) (sylc sxrEqC ,(e 2) ,(e 4)))
								(imeqd (Lsyl sx_indCong (sylc xPairEq ,(e 3) ,(e 2))) (sylc sxrEqC ,(e 1) ,(e 3)))))
							(Lmpd (sylc xPairEq ,(sym (e 1)) ,(sym (e 2))) ,p))))))
		(theorem F srdNatIH ((bound x z set) (i n v m w set))
			#"A. z (z es. i -> z ec. {x | srdNatOk x}) /\ pr n v e. i -> pNat n /\ ((sxm_nat n w -> v = w) /\ (sxm_nat m v -> n = m))" (nat-inst (hyp-in 'srdNatOkC)))
		(theorem F srdNatIHf ((bound x z set) (i n v w set)) #"A. z (z es. i -> z ec. {x | srdNatOk x}) /\ pr n v e. i -> sxm_nat n w -> v = w"
			'(Lsyl anrl (! srdNatIH x z i n v n w)))
		(theorem F srdNatIHi ((bound x z set) (i n v m set)) #"A. z (z es. i -> z ec. {x | srdNatOk x}) /\ pr n v e. i -> sxm_nat m v -> n = m"
			'(Lsyl anrr (! srdNatIH x z i n v m v)))
		(theorem F srdNatIHn ((bound x z set) (i n v set)) #"A. z (z es. i -> z ec. {x | srdNatOk x}) /\ pr n v e. i -> pNat n"
			'(Lsyl anl (! srdNatIH x z i n v n v)))
		# the numbers of 2 kinds, P and Q their facts `(NAT NE)`, from E that they are equal: the equality below, or `clash`
		(define (kinds-meet k p l q e)
			(define (absurd ne e) (cons 'clash `(sylc absurd ,ne ,e)))
			(define (zero k p e)
				(if (eq? k 'b1) (absurd `(Lsyl pPeano1 (Lsyl Tb0Nat ,(car p))) e)
					(absurd (cadr p) `(Lmpd ,e (Lsyl sxn_b0z ,(car p))))))
			(cond
				((and (eq? k 'z) (eq? l 'z)) (cons 'same #false))
				((eq? k 'z) (zero l q (sym e)))
				((eq? l 'z) (zero k p e))
				((eq? k l) (cons 'same `(Lmpd ,e (sylc ,(tb-inj k) ,(car p) ,(car q)))))
				((eq? k 'b1) (absurd `(sylc sxn_par ,(car p) ,(car q)) e))
				(else (absurd `(sylc sxn_par ,(car q) ,(car p)) (sym e)))))
		(theorem F srdNatStep ((bound x z set) (i y set)) #"A. z (z es. i -> z ec. {x | srdNatOk x}) /\ iterEdge i y sxm_natRule -> srdNatOk y"
			(let ((all '(Lsyl anl anl)))
				(ialds '(n v m w)
					`(exp ,(nat-cases '(Lsyl anr anl) 'anr (λ (p) `(Lsyl (!! srdNatIHn x z) (iand ,(down all) ,p)))
						(λ (k d is)
							(lets
								((ih (λ (e) `(iand ,(downs (+ e d) all) ,(downs e (fst (at 2 1))))))
									(p (if (eq? k 'z) '() (list (downs 2 `(Lsyl (!! srdNatIHn x z) ,(ih 0))) (downs 2 (fst 'anr)))))
									# the kinds of the other: K and L, the facts of the 2nd, the equations of both
									(by (λ (make)
										(define (one l q eq) (make l q (fst eq) (snd eq)))
										`(exp (!! srdNatBy n3 v3
											,(one 'z '() 'anr)
											,(one 'b1 (list (snd (fst 'anr))) (snd 'anr))
											,(one 'b0 (list (snd (fst (fst 'anr))) (snd (fst 'anr))) (snd 'anr))
											anr))))
									(nat3 (λ (l) (if (eq? l 'b1) (fst (fst 'anr)) (fst (fst (fst 'anr))))))
									(is1 (downs 2 (fst is))) (is2 (downs 2 (snd is))))
								`(iand (mpbird (Lsyl bNatCong ,(fst is))
										,(if (eq? k 'z) '(La1i pZeroNat) `(Lsyl ,(tb-nat k) (Lsyl (!! srdNatIHn x z) ,(ih 0)))))
									(iand
										,(by (λ (l q n= w=)
											(let ((r (kinds-meet k p l q (tr2 is1 n=))))
												(cond ((eq? (car r) 'clash) (cdr r))
													((eq? k 'z) (to is2 w=))
													(else
														(to (tr is2 (tcong (value k 'v2)
																	(λ (_) `(Lmpd (mpbird (Lsyl sx_indCong (sylc xPairEq ,(cdr r) ,refl)) ,(nat3 l)) (Lsyl (!! srdNatIHf x z) ,(ih 2))))))
															w=))))))
										,(by (λ (l q m= v=)
											(let ((r (meet (value k 'v2) (value l 'v3) (tr2 is2 v=))))
												(cond ((clashed r) (clashed r))
													((eq? k 'z) (to is1 m=))
													(else
														(to (tr is1 `(Lsyl ,(tb-eq k)
																	(Lmpd (mpbird (Lsyl sx_indCong (sylc xPairEq ,refl ,((at-of r) 'v2))) ,(nat3 l)) (Lsyl (!! srdNatIHi x z) ,(ih 2)))))
															m=)))))))))))))))
		(theorem F srdNatOf ((Y class)) #"sx_ind sxm_natRule Y -> srdNatOk Y" (ind-by 'srdNatOkC '(!! srdNatStep x z)))
		(theorem F srdNats2 ((n v m w set)) #"sxm_nat n v -> pNat n /\ ((sxm_nat n w -> v = w) /\ (sxm_nat m v -> n = m))" (nat-inst 'srdNatOf))
		(theorem F srdNatFun ((n v w set)) #"sxm_nat n v -> sxm_nat n w -> v = w" '(Lsyl anrl (! srdNats2 n v n w)))
		(theorem F srdNatInj ((n m v set)) #"sxm_nat n v -> sxm_nat m v -> n = m" '(Lsyl anrr (! srdNats2 n v m v)))

		# -- Lists of numbers, in the same steps
		(define nil '(3 . 0))
		(define (kons w v) `(4 ,w ,v . 0))
		(define (list-set seq) `(sylc sxrSetCons (La1i xSetS) ,seq))
		(theorem F srdListAt ((bound n s v w set) (i y set))
			#"iterEdge i y sxm_natsRule <-> y = pr bytes_empty sxm_Nil \/ E. s E. v E. n E. w ((pr s v e. i /\ sxm_nat n w) /\ y = pr (seq_cons n s) (sxm_Cons w v))"
			(let ((y `(Lsyl Teqeq1 ,(eqs 'anr))))
				`(!! relationAt i1 y1 @ exp @ oreqd ,y ,(all '(s v n w) `(aneqd (aneq1d (Lsyl smElC ,(eqs 'anl))) ,y)))))
		(theorem F srdListMono () #"sx_mono sxm_natsRule"
			'(!! ax_gen i @ !! ax_gen j @ !! iald y @ exp @ Lsyl (bi2i (!! srdListAt n1 s1 v1 w1)) @ Lmpd (Lsyl (bi1i (!! srdListAt n1 s1 v1 w1)) anr)
				(orimd (La1i Lid) (!! eximd s1 @ !! eximd v1 @ !! eximd n1 @ !! eximd w1 @ anim1d @ anim1d (Lsyl (!! smIn z) anl)))))
		# as nat-cases, with 1 fact behind G
		(define (list-cases edge e seq body)
			(define (one k set v) (body k `(srdInj (La1i xSetS) (La1i xSetS) ,set (La1i ,(tset v)) ,(tr2 (down e) (if (eq? k 'nil) 'anr (snd 'anr))))))
			(open `(Lsyl (bi1i (!! srdListAt n2 s2 v2 w2)) ,edge)
				(list '() (one 'nil '(La1i (ax_mp sxrSeq0 sxrSeqSet)) nil))
				(list '(s2 v2 n2 w2) (one 'cons (list-set (seq (fst (fst 'anr)))) (kons 'w2 'v2)))))
		(def F local srdSeqOk ((Y class) (dummy s v set)) wff #"A. s A. v (Y = pr s v -> sxrSeq s)")
		(theorem F srdSeqOkC ((X Y class)) #"X = Y -> (srdSeqOk X <-> srdSeqOk Y)" (all* '(s v) '(imeq1d Teqeq1)))
		(define (seq-inst ok)
			(inst '(s1 v1) '(s v) ok
				(λ (p) `(mpbid (Lsyl sxrSeqC ,(at 2 1)) (Lmpd (sylc xPairEq ,(sym (at 2 1)) ,(sym 'anr)) ,p)))))
		(theorem F srdSeqIH ((bound x z set) (i s v set)) #"A. z (z es. i -> z ec. {x | srdSeqOk x}) /\ pr s v e. i -> sxrSeq s"
			(seq-inst (hyp-in 'srdSeqOkC)))
		(theorem F srdSeqStep ((bound x z set) (i y set)) #"A. z (z es. i -> z ec. {x | srdSeqOk x}) /\ iterEdge i y sxm_natsRule -> srdSeqOk y"
			(let ((seq (λ (p) `(Lsyl (!! srdSeqIH x z) (iand ,(down '(Lsyl anl anl)) ,p)))))
				`(!! iald s @ !! iald v @ exp
					,(list-cases '(Lsyl anr anl) 'anr seq
						(λ (k is) `(mpbird (Lsyl sxrSeqC ,(fst is))
							,(if (eq? k 'nil) '(La1i sxrSeq0) `(sylc sxrSeqCons (La1i xSetS) ,(seq (fst (fst 'anr)))))))))))
		(theorem F srdSeq ((Y class)) #"sx_ind sxm_natsRule Y -> srdSeqOk Y" (ind-by 'srdSeqOkC '(!! srdSeqStep x z)))
		(theorem F srdListSeq ((s v set)) #"sxm_nats s v -> sxrSeq s" (seq-inst 'srdSeq))
		(theorem F srdListBy ((G Q wff) (s v set) (bound n2 s2 v2 w2 set) (z #"G /\ (s = bytes_empty /\ v = sxm_Nil) -> Q")
				(c #"G /\ (((sxm_nats s2 v2 /\ sxrSeq s2) /\ sxm_nat n2 w2) /\ (s = seq_cons n2 s2 /\ v = sxm_Cons w2 v2)) -> Q")
				(h #"G -> sxm_nats s v"))
			#"G -> Q"
			(lets ((all '(Lsyl anl (Lsyl anl anl))) (got (λ (p) `(Lsyl (!! smAllIn z1) (iand ,(down all) ,p)))))
				(el 'h `(!! srdInv y j z1 srdListMono
					(exp ,(list-cases '(Lsyl anr (Lsyl anl anl)) '(Lsyl anr anl) (λ (p) `(Lsyl srdListSeq ,(got p)))
						(λ (k is)
							(if (eq? k 'nil) `(Lsyl z (iand ,(down 'anr) ,is))
								(let ((l (got (fst (fst 'anr))))) `(Lsyl c (iand ,(down 'anr) (iand (iand (iand ,l (Lsyl srdListSeq ,l)) ,(snd (fst 'anr))) ,is))))))))))))
		(theorem F srdConsInj ((S T class) (x y set)) #"(sxrSeq S /\ sxrSeq T) /\ seq_cons x S = seq_cons y T -> x = y /\ S = T"
			(open (fst 'anl)
				(list '(n) (open (down (snd 'anl))
					(list '(m) (let ((by (λ (f) `(Lmpd ,(downs 2 'anr) (sylc ,f ,(down 'anr) anr))))) `(iand ,(by 'seq_consInjX) ,(by 'seq_consInjS))))))))

		(def F local srdListOk ((Y class) (dummy s v t w set)) wff
			#"A. s A. v A. t A. w (Y = pr s v -> sxrSeq s /\ ((sxm_nats s w -> v = w) /\ (sxm_nats t v -> s = t)))")
		(theorem F srdListOkC ((X Y class)) #"X = Y -> (srdListOk X <-> srdListOk Y)" (all* '(s v t w) '(imeq1d Teqeq1)))
		(define (list-inst ok)
			(inst '(s1 v1 t1 w1) '(s v t w) ok
				(λ (p)
					(let ((e (λ (i) (at 4 i))))
						`(mpbid (aneqd (Lsyl sxrSeqC ,(e 1)) (aneqd (imeqd (Lsyl sx_indCong (sylc xPairEq ,(e 1) ,(e 4))) (sylc sxrEqC ,(e 2) ,(e 4)))
								(imeqd (Lsyl sx_indCong (sylc xPairEq ,(e 3) ,(e 2))) (sylc sxrEqC ,(e 1) ,(e 3)))))
							(Lmpd (sylc xPairEq ,(sym (e 1)) ,(sym (e 2))) ,p))))))
		(theorem F srdListIH ((bound x z set) (i s v t w set))
			#"A. z (z es. i -> z ec. {x | srdListOk x}) /\ pr s v e. i -> sxrSeq s /\ ((sxm_nats s w -> v = w) /\ (sxm_nats t v -> s = t))" (list-inst (hyp-in 'srdListOkC)))
		(theorem F srdListIHs ((bound x z set) (i s v set)) #"A. z (z es. i -> z ec. {x | srdListOk x}) /\ pr s v e. i -> sxrSeq s"
			'(Lsyl anl (! srdListIH x z i s v s v)))
		(theorem F srdListIHf ((bound x z set) (i s v w set)) #"A. z (z es. i -> z ec. {x | srdListOk x}) /\ pr s v e. i -> sxm_nats s w -> v = w"
			'(Lsyl anrl (! srdListIH x z i s v s w)))
		(theorem F srdListIHi ((bound x z set) (i s v t set)) #"A. z (z es. i -> z ec. {x | srdListOk x}) /\ pr s v e. i -> sxm_nats t v -> s = t"
			'(Lsyl anrr (! srdListIH x z i s v t v)))
		(theorem F srdListStep ((bound x z set) (i y set)) #"A. z (z es. i -> z ec. {x | srdListOk x}) /\ iterEdge i y sxm_natsRule -> srdListOk y"
			(lets ((all '(Lsyl anl anl)) (pr2 '(Lsyl anl (Lsyl anl anr))) (nat2 '(Lsyl anr (Lsyl anl anr)))
					(ih (λ (e) `(iand ,(downs (+ e 1) all) ,(downs e pr2)))) (seq2 `(Lsyl (!! srdListIHs x z) ,(ih 0)))
					(l3 '(Lsyl anl (Lsyl anl (Lsyl anl anr)))) (seq3 '(Lsyl anr (Lsyl anl (Lsyl anl anr)))) (nat3 '(Lsyl anr (Lsyl anl anr))))
				(ialds '(s v t w)
					`(exp ,(list-cases '(Lsyl anr anl) 'anr (λ (p) `(Lsyl (!! srdListIHs x z) (iand ,(down all) ,p)))
						(λ (k is)
							(lets ((s= (downs 2 (fst is))) (v= (downs 2 (snd is))) (nil? (eq? k 'nil))
									(by (λ (z c) `(exp (!! srdListBy n3 s3 v3 w3 ,(z (fst 'anr) (snd 'anr)) ,(c (fst (snd 'anr)) (snd (snd 'anr))) anr))))
									(cons-ne '(La1i (sxrConsNe xSetS))))
								`(iand (mpbird (Lsyl sxrSeqC ,(fst is)) ,(if nil? '(La1i sxrSeq0) `(sylc sxrSeqCons (La1i xSetS) ,seq2)))
									(iand
										,(by
											(λ (s w) (if nil? (to v= w) `(sylc absurd ,cons-ne ,(tr2 s= s))))
											(λ (s w)
												(if nil? `(sylc absurd ,cons-ne ,(sym (tr2 s= s)))
													(let ((i `(Lsyl srdConsInj (iand (iand ,(downs 2 seq2) ,seq3) ,(tr2 s= s)))))
														(to (tr v= (tcong (kons 'w2 'v2)
																(λ (x)
																	(if (eq? x 'w2)
																		`(sylc srdNatFun ,(downs 2 nat2) (mpbird (Lsyl sx_indCong (sylc xPairEq ,(fst i) ,refl)) ,nat3))
																		`(Lmpd (mpbird (Lsyl sx_indCong (sylc xPairEq ,(snd i) ,refl)) ,l3) (Lsyl (!! srdListIHf x z) ,(ih 2)))))))
															w)))))
										,(by
											(λ (t v) (if nil? (to s= t) (clashed (meet (kons 'w2 'v2) nil (tr2 v= v)))))
											(λ (t v)
												(let ((r (meet (if nil? nil (kons 'w2 'v2)) (kons 'w3 'v3) (tr2 v= v))))
													(or (clashed r)
														(to (tr s= (tr
																`(Lsyl seq_consCongX (sylc srdNatInj ,(downs 2 nat2)
																	(mpbird (Lsyl sx_indCong (sylc xPairEq ,refl ,((at-of r) 'w2))) ,nat3)))
																`(Lsyl seq_consCong (Lmpd (mpbird (Lsyl sx_indCong (sylc xPairEq ,refl ,((at-of r) 'v2))) ,l3)
																	(Lsyl (!! srdListIHi x z) ,(ih 2))))))
															t))))))))))))))
		(theorem F srdListOf ((Y class)) #"sx_ind sxm_natsRule Y -> srdListOk Y" (ind-by 'srdListOkC '(!! srdListStep x z)))
		(theorem F srdLists ((s v t w set)) #"sxm_nats s v -> sxrSeq s /\ ((sxm_nats s w -> v = w) /\ (sxm_nats t v -> s = t))" (list-inst 'srdListOf))
		(theorem F srdListFun ((s v w set)) #"sxm_nats s v -> sxm_nats s w -> v = w" '(Lsyl anrl (! srdLists s v s w)))
		(theorem F srdListInj ((s t v set)) #"sxm_nats s v -> sxm_nats t v -> s = t" '(Lsyl anrr (! srdLists s v t v)))))
