# Which values of the source the objects of a store are
(define-library (frontend sx baseline proof trees)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(frontend sx baseline proof tac)
		(prefix (only (bootstrap sx enc ind) F) bootstrap/sx/enc/ind:)
		(prefix (only (frontend sx baseline proof objects) F) frontend/sx/baseline/proof/objects:))
	(export F)
	(begin
		(define F (unit "frontend/sx/baseline/proof/trees"))
		(import-unit F frontend/sx/baseline/proof/objects:F)
		(import-unit F bootstrap/sx/enc/ind:F)
		(define V 'xSetS)
		(def F skt_node ((H O T R S class) (dummy d set)) wff
			#"(pNat T /\ (pNat R /\ paLT R u100)) /\ E. d (skv_obj H O R u8 S d /\ mem_raw_loadRel d mz u8 (pAdd (pMul u100 T) R))")
		(def F skt_item ((K S P R L class)) class #"pr K (pr S (pr P (pr R L)))")
		(def F skt_rule ((H class) (dummy i y k s p r n m o t q u a b set)) class
			#"relationClass i y (E. k E. s E. r (pNat k /\ y = skt_item k s r r mz) \/ E. k E. s E. p E. r E. n E. m E. o E. t E. q E. u E. a E. b ((((pNat k /\ paLT p r) /\ (paLT n k /\ paLT m k)) /\ (skv_is s p (yo_ofObj o) /\ skt_node H o t q u)) /\ ((skt_item n u mz q a e. i /\ skt_item m s (ms p) r b e. i) /\ y = skt_item k s p r (pr (pr t a) b))))")
		(def F skt_slots ((H K S P R L class)) wff #"sx_ind (skt_rule H) (skt_item K S P R L)")
		(def F skt_val ((H K O V class) (dummy t r s l set)) wff
			#"E. t E. r E. s E. l (V = pr t l /\ (skt_node H O t r s /\ skt_slots H K s mz r l))")
		(define F (congr-lemmas F '((skt_node 5 #t) (skt_item 5 #f) (skt_slots 6 #t) (skt_val 4 #t) (ms 1 #f))))

		(define (all names p) (foldr (λ (x p) `(!! exeqd ,x ,p)) p names))
		(define (el-c p) `(Lsyl sktElC ,p))
		(theorem F sktElC ((A B C class)) #"B = C -> (A e. B <-> A e. C)" '(ibid xElR (Lsyl xElR (opsSym Lid))))
		(define base-names '(k1 s1 r1))
		(define step-names '(k1 s1 p1 r1 n1 m1 o1 t1 q1 u1 a1 b1))
		(define step-body
			#"((((pNat k1 /\ paLT p1 r1) /\ (paLT n1 k1 /\ paLT m1 k1)) /\ (skv_is s1 p1 (yo_ofObj o1) /\ skt_node H o1 t1 q1 u1)) /\ ((skt_item n1 u1 mz q1 a1 e. i /\ skt_item m1 s1 (ms p1) r1 b1 e. i) /\ y = skt_item k1 s1 p1 r1 (pr (pr t1 a1) b1)))")
		(define exists (λ (names s) (foldr (λ (x s) (string-append "E. " (symbol->string x) " " s)) s names)))
		(theorem F sktRuleAt ((H class) (bound k1 s1 p1 r1 n1 m1 o1 t1 q1 u1 a1 b1 set) (i y set))
			(string-append #"iterEdge i y (skt_rule H) <-> " (exists base-names #"(pNat k1 /\ y = skt_item k1 s1 r1 r1 mz)") #" \/ " (exists step-names step-body))
			(let ((y '(Lsyl Teqeq1 (Lsyl (bi2i mSetEq) anr))) (in '(Lsyl sktElC (Lsyl (bi2i mSetEq) anl))))
				`(!! relationAt i2 y2 @ exp @ oreqd ,(all base-names `(aneq2d ,y)) ,(all step-names `(aneq2d (aneqd (aneqd ,in ,in) ,y))))))
		(define rule-at '(!! sktRuleAt k1 s1 p1 r1 n1 m1 o1 t1 q1 u1 a1 b1))
		(theorem F sktIn ((i j set) (T class) (bound z u set)) #"A. z (z es. i -> z es. j) -> T e. i -> T e. j"
			`(exp ,(uses '(u) '(Lsyl (bi1i (!! df_clel u)) anr)
				`(Lsyl (bi2i (!! df_clel u)) (Lsyl (!! iex u) (iand ,(fst 'anr) (Lsyl (bi2i mMember) (sylc inclAt ,(fst (up 1)) (Lsyl (bi1i mMember) ,(snd 'anr))))))))))
		(define (deep names p) (foldr (λ (x p) `(!! eximd ,x ,p)) p names))
		(theorem F sktMono ((H class) (bound i j y z u k1 s1 p1 r1 n1 m1 o1 t1 q1 u1 a1 b1 set)) #"sx_mono (skt_rule H)"
			(let ((in '(Lsyl (!! sktIn z u) anl)))
				`(!! ax_gen i @ !! ax_gen j @ !! iald y @ exp @ Lsyl (bi2i ,rule-at) @ Lmpd (Lsyl (bi1i ,rule-at) anr) @
					orimd (La1i Lid) ,(deep step-names `(anim2d (anim1d (animd ,in ,in)))))))
		# the parts of 2 equal items of sets
		(theorem F sktItemE ((k s p r c d e f g set) (L class) (h #"xSet L"))
			#"skt_item k s p r L = skt_item c d e f g -> (k = c /\ s = d) /\ ((p = e /\ r = f) /\ L = g)"
			(let* ((q (λ (e a b) `(xInjD ,V ,a ,V ,b ,e))) (a (q 'Lid (pS V V V 'h) (pS V V V V))) (b (q (snd a) (pS V V 'h) (pS V V V)))
					(c (q (snd b) (pS V 'h) (pS V V))) (d (q (snd c) 'h V)))
				`(iand (iand ,(fst a) ,(fst b)) (iand (iand ,(fst c) ,(fst d)) ,(snd d)))))
		(define (parts set e)
			(let ((p `(Lsyl (sktItemE ,set) ,e)))
				(list (pth p 'anl 'anl) (pth p 'anl 'anr) (pth p 'anr 'anl 'anl) (pth p 'anr 'anl 'anr) (pth p 'anr 'anr))))
		(theorem F sktAll ((bound z u set) (R T class) (j set)) #"A. z (z es. j -> sx_ind R z) /\ T e. j -> sx_ind R T"
			(uses '(u) '(Lsyl (bi1i (!! df_clel u)) anr)
				`(mpbid (Lsyl sx_indCong ,(fst 'anr)) (sylc (!! sx_allAt z) ,(fst (up 1)) (Lsyl (bi1i mMember) ,(snd 'anr))))))
		(define outer '(n m o t q u a b))
		# the inversion with all names bound; the item says what k1, s1, p1 and r1 are
		(theorem F sktSlotsE ((H class) (k s p r l set) (bound n m o t q u a b i y j z u2 k1 s1 p1 r1 n1 m1 o1 t1 q1 u1 a1 b1 set))
			#"skt_slots H k s p r l -> pNat k /\ (p = r /\ l = mz \/ E. n E. m E. o E. t E. q E. u E. a E. b (((paLT p r /\ (paLT n k /\ paLT m k)) /\ (skv_is s p (yo_ofObj o) /\ skt_node H o t q u)) /\ ((skt_slots H n u mz q a /\ skt_slots H m s (ms p) r b) /\ l = pr (pr t a) b)))"
			(uses2 '(y) '(ax_mp (!! sktMono i j y z u2 k1 s1 p1 r1 n1 m1 o1 t1 q1 u1 a1 b1) (!! sx_indInv y j z)) '(j)
						(el2 `(Lsyl (bi1i ,rule-at) ,(snd 'anr))
							(case-ex base-names
								(let ((e (parts (num 0) `(mEqTrd (opsSym ,(snd 'anr)) ,(at 3 1)))))
									`(iand (mpbid (Lsyl bNatCong ,(car e)) ,(fst 'anr))
										(orld (iand (mEqTrd (opsSym ,(caddr e)) ,(cadddr e)) (opsSym ,(list-ref e 4)))))))
							(case-ex step-names
								(let* ((e (parts `(xSetP ,(pS V V) ,V) `(mEqTrd (opsSym ,(pth 'anr 'anr 'anr)) ,(at 3 1))))
										(names (zip cons '(k1 s1 p1 r1) (take e 4)))
										# the parts of the case, with the outer names in the context
										(c (λ path (apply pth (cons (at 11 3) path))))
										(all (append (map (λ (n) (cons (car n) `(Lsyl ,(cdr n) ,(up 8)))) names)
												(zip (λ (n i) (cons n `(opsSym ,(at 11 (+ 3 i))))) (drop step-names 4) (iota 1 1 9))))
										(in (λ (p) `(Lsyl (!! sktAll z u2) (iand ,(pth (at 11 2) 'anl) ,p)))))
									(renamed names (λ (lf0 rl0 eq0)
										`(iand ,(lf0 '(pNat k1) (pth 'anr 'anl 'anl 'anl 'anl))
											(orrd ,(foldr (λ (n p) (put-as n V p))
												(renamed all (λ (lf rl eq)
													`(iand
														(iand ,(lf '(and (paLT p1 r1) (and (paLT n1 k1) (paLT m1 k1))) `(iand ,(c 'anl 'anl 'anl 'anr) ,(c 'anl 'anl 'anr)))
															,(lf '(and (skv_is s1 p1 (yo_ofObj o1)) (skt_node H o1 t1 q1 u1)) (c 'anl 'anr)))
														(iand ,(lf '(and (skt_slots H n1 u1 mz q1 a1) (skt_slots H m1 s1 (ms p1) r1 b1)) `(iand ,(in (c 'anr 'anl 'anl)) ,(in (c 'anr 'anl 'anr))))
															(opsSym ,(lf '(= (pr (pr t1 a1) b1) l) `(Lsyl ,(list-ref e 4) ,(up 8))))))))
												outer))))))))))
		(theorem F pub skt_slotsE ((H class) (k s p r l set) (bound n m o t q u a b set))
			#"skt_slots H k s p r l -> pNat k /\ (p = r /\ l = mz \/ E. n E. m E. o E. t E. q E. u E. a E. b (((paLT p r /\ (paLT n k /\ paLT m k)) /\ (skv_is s p (yo_ofObj o) /\ skt_node H o t q u)) /\ ((skt_slots H n u mz q a /\ skt_slots H m s (ms p) r b) /\ l = pr (pr t a) b)))"
			(named 'sktSlotsE))

		# The 2 rules
		(define (puts names p) (foldr (λ (n p) (put-as n V p)) p names))
		(define (chosen names terms d) (zip (λ (n i) (cons n (at (+ d (length names)) (+ d i)))) names (iota 1 1 (+ 1 (length names)))))
		(theorem F sktMem1 ((x i set) (T class) (bound u set)) #"x = T /\ x es. i -> T e. i"
			`(Lsyl (bi2i (!! df_clel u)) ,(put-as 'u V `(iand (mEqTrd anr ,(fst (up 1))) (mpbird (Lsyl xClel (Lsyl (bi1i mSetEq) anr)) (Lsyl (bi2i mMember) ,(snd (up 1))))))))
		(theorem F sktMem ((x i set) (T class)) #"x = T /\ x es. i -> T e. i" (named 'sktMem1))
		(theorem F sktInC ((A B C class)) #"A = B -> (A e. C <-> B e. C)" '(ibid xElL (Lsyl xElL (opsSym Lid))))
		(theorem F pub skt_slotsI0 ((H class) (k s r set)) #"pNat k -> skt_slots H k s r r mz"
			(named `(Lmpd (La1i (xSetP ,V ,(pS V V V (num 0)))) (!! sx_indI0c y @ exp @ !! iald i @ Lsyl (bi2i ,rule-at) @ orld
				,(puts base-names (renamed (chosen base-names '(k s r) 1) (λ (lf rl eq)
					`(iand ,(rl '(pNat k1) (up 4)) (mEqTrd ,(at 4 1) ,(eq '(skt_item k1 s1 r1 r1 mz)))))))))))
		(theorem F pub skt_slotsI ((H class) (k s p r n m o t q u a b set))
			#"(((paLT p r /\ (paLT n k /\ paLT m k)) /\ (skv_is s p (yo_ofObj o) /\ skt_node H o t q u)) /\ (skt_slots H n u mz q a /\ skt_slots H m s (ms p) r b)) /\ pNat k -> skt_slots H k s p r (pr (pr t a) b)"
			(named `(Lmpd (La1i (xSetP ,V ,(pS V V V `(xSetP ,(pS V V) ,V)))) (Lmpd ,(pth 'anl 'anr 'anr) (Lmpd ,(pth 'anl 'anr 'anl)
				(!! sx_indI2c x z y @ exp @ exp @ exp @ !! iald i @ exp @ exp @ Lsyl (bi2i ,rule-at) @ orrd
					,(puts step-names (renamed (chosen step-names #f 5) (λ (lf rl eq)
						(let ((c (λ path (apply pth (cons (up 17) path)))) (in (λ (e p) `(Lsyl sktMem (iand ,(at 17 e) ,(at 17 p))))))
							`(iand
								(iand ,(rl '(and (and (pNat k1) (paLT p1 r1)) (and (paLT n1 k1) (paLT m1 k1)))
										`(iand (iand ,(c 'anr) ,(c 'anl 'anl 'anl 'anl)) ,(c 'anl 'anl 'anl 'anr)))
									,(rl '(and (skv_is s1 p1 (yo_ofObj o1)) (skt_node H o1 t1 q1 u1)) (c 'anl 'anl 'anr)))
								(iand (iand (mpbid (Lsyl sktInC ,(eq '(skt_item n1 u1 mz q1 a1))) ,(in 1 4)) (mpbid (Lsyl sktInC ,(eq '(skt_item m1 s1 (ms p1) r1 b1))) ,(in 2 5)))
									(mEqTrd ,(at 17 3) ,(eq '(skt_item k1 s1 p1 r1 (pr (pr t1 a1) b1))))))))))))))))

		# Values are kept when the objects of all nodes are, and by a larger size
		(def F skt_keeps ((H G class) (dummy o t q u set)) wff #"A. o A. t A. q A. u (skt_node H o t q u -> skt_node G o t q u)")
		(def F local skt_below ((H G N class) (dummy k s p r l set)) wff
			#"A. k A. s A. p A. r A. l (paLT k N /\ skt_slots H k s p r l -> skt_slots G k s p r l)")
		(define F (congr-lemmas F '((skt_below 3 #t))))
		(theorem F sktLt ((N K M class)) #"(pNat N /\ pNat K) /\ (pNat M /\ (paLT N K /\ paLT K (ms M))) -> paLT N M" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F sktBelowAt ((H G N class) (bound k s p r l set)) #"skt_below H G N <-> A. k A. s A. p A. r A. l (paLT k N /\ skt_slots H k s p r l -> skt_slots G k s p r l)"
			(named '(ibii Lid Lid)))
		(theorem F sktKeepsAt ((H G class) (bound o t q u set)) #"skt_keeps H G <-> A. o A. t A. q A. u (skt_node H o t q u -> skt_node G o t q u)" (named '(ibii Lid Lid)))
		(theorem F pub skt_keep ((H G class) (bound o t q u set)) #"skt_keeps H G -> skt_node H o t q u -> skt_node G o t q u"
			(all-of '(o t q u) '(bi1i (!! sktKeepsAt o t q u))))
		(define (sym s i) (string->symbol (string-append s (number->string i))))
		(theorem F sktBelow1 ((H G N class) (bound k s p r l set)) #"skt_below H G N -> paLT k N /\ skt_slots H k s p r l -> skt_slots G k s p r l"
			(all-of '(k s p r l) '(bi1i (!! sktBelowAt k s p r l))))
		# q1 .. are the names of `named`: a theorem on bound names, at sets
		(define (at-sets sets concl hyp thm)
			(with-sets (zip (λ (s i) (list (sym "q" i) `(La1i ,s))) sets (iota 1 1 (+ 1 (length sets))))
				(λ (d lf rl eq) (lf concl `(sylc ,thm ,(fst (up d)) ,(rl hyp (snd (up d))))))))
		(theorem F sktBelow ((H G N P class) (k s r l set) (hP #"xSet P")) #"skt_below H G N /\ (paLT k N /\ skt_slots H k s P r l) -> skt_slots G k s P r l"
			(named (at-sets `(,V ,V hP ,V ,V) '(skt_slots G q1 q2 q3 q4 q5) '(and (paLT q1 N) (skt_slots H q1 q2 q3 q4 q5)) '(!! sktBelow1 q1 q2 q3 q4 q5))))
		(theorem F sktSize ((H class) (k s p r l set)) #"skt_slots H k s p r l -> pNat k" (named '(Lsyl anl skt_slotsE)))
		(theorem F sktSizeE ((H P class) (k s r l set) (hP #"xSet P")) #"skt_slots H k s P r l -> pNat k"
			(named `(!! opsUse p (La1i hP) (Lsyl sktSize ,(renamed '((p . anr)) (λ (lf rl eq) (rl '(skt_slots H k s p r l) (up 1))))))))
		(theorem F sktLe ((K J N class)) #"(pNat K /\ pNat J) /\ (pNat N /\ (~ paLT J K /\ paLT N K)) -> paLT N J" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F sktStep ((H G N class) (j k s p r l set) (bound n m o t q u a b set))
			#"((skt_slots H k s p r l /\ skt_keeps H G) /\ (skt_below H G N /\ (pNat N /\ paLT k (ms N)))) /\ (pNat j /\ ~ paLT j k) -> skt_slots G j s p r l"
			(let* ((inv `(Lsyl (!! skt_slotsE n m o t q u a b) ,(pth 'anl 'anl 'anl))))
				(el2 (snd inv)
					`(exp ,(renamed `((p . ,(fst 'anr)) (l . ,(snd 'anr))) (λ (lf rl eq)
						(rl '(skt_slots G j s p r l) `(Lsyl skt_slotsI0 ,(pth (up 1) 'anr 'anl))))))
					(case-ex outer
						(renamed `((l . ,(pth 'anr 'anr 'anr))) (λ (lf rl eq)
							(let* ((w (up 1)) (kids (pth 'anr 'anr 'anl)) (lt (pth 'anr 'anl 'anl 'anr))
									(size (λ (set at) `(Lsyl (sktSizeE ,set) ,(at kids)))) (next '(ax_mp xSetS skvSucSet))
									(kid (λ (set at) `(Lsyl (sktBelow ,set) (iand ,(pth w 'anl 'anr 'anl)
										(iand (Lsyl sktLt (iand (iand ,(size set at) (Lsyl anl (Lsyl ,inv ,w))) (iand ,(pth w 'anl 'anr 'anr 'anl) (iand ,(at lt) ,(pth w 'anl 'anr 'anr 'anr))))) ,(at kids))))))
									(less (λ (set at) `(Lsyl sktLe (iand (iand (Lsyl anl (Lsyl ,inv ,w)) ,(pth w 'anr 'anl))
										(iand ,(size set at) (iand ,(pth w 'anr 'anr) ,(at lt))))))))
								(rl '(skt_slots G j s p r l) `(Lsyl skt_slotsI (iand
									(iand (iand (iand ,(pth 'anr 'anl 'anl 'anl) (iand ,(less (num 0) fst) ,(less next snd)))
											(iand ,(pth 'anr 'anl 'anr 'anl) (sylc skt_keep ,(pth w 'anl 'anl 'anr) ,(pth 'anr 'anl 'anr 'anr))))
										(iand ,(kid (num 0) fst) ,(kid next snd)))
									,(pth w 'anr 'anl)))))))))))
		(theorem F sktBelowC ((H G N M class)) #"N = M -> (skt_below H G N <-> skt_below H G M)" (proof (by congr)))
		(define (below-by p) `(Lsyl (bi2i (!! sktBelowAt k s p r l)) ,(foldr (λ (x p) `(!! iald ,x ,p)) `(exp ,p) '(k s p r l))))
		(theorem F sktBelowAll1 ((H G N class) (bound x y k s p r l set)) #"skt_keeps H G -> pNat N -> skt_below H G N"
			(named `(!! interpIndD x y sktBelowC sktBelowC sktBelowC sktBelowC
				,(below-by '(sylc absurd (Lsyl ordZeroLeast (Lsyl sktSize (Lsyl anr anr))) (Lsyl anl anr)))
				(exp ,(below-by `(Lsyl sktStep (iand (iand (iand ,(snd 'anr) (Lsyl anl (Lsyl anl anl))) (iand (Lsyl anr anl) (iand (Lsyl anr (Lsyl anl anl)) ,(fst 'anr))))
					(iand (Lsyl sktSize ,(snd 'anr)) (Lsyl ordIrrefl (Lsyl sktSize ,(snd 'anr)))))))))))
		(theorem F sktBelowAll ((H G N class)) #"skt_keeps H G -> pNat N -> skt_below H G N" (named 'sktBelowAll1))
		(theorem F sktSuc ((K class)) #"pNat K -> paLT K (ms K)" (proof (by lia)))
		(theorem F pub skt_slotsKeep ((H G P class) (k s r l set) (hP #"xSet P")) #"skt_keeps H G /\ skt_slots H k s P r l -> skt_slots G k s P r l"
			(named (let ((size `(Lsyl (sktSizeE hP) ,(snd (up 1)))))
				`(!! opsUse q1 (La1i (ax_mp xSetS skvSucSet)) ,(renamed '((q1 . anr)) (λ (lf rl eq)
					`(Lsyl (sktBelow hP) (iand (sylc sktBelowAll ,(fst (up 1)) ,(rl '(pNat q1) `(Lsyl pSuccNat ,size)))
						(iand ,(rl '(paLT k q1) `(Lsyl sktSuc ,size)) ,(snd (up 1)))))))))))
		(theorem F sktKeepsRef1 ((H class) (bound o t q u set)) #"skt_keeps H H"
			`(ax_mp ,(foldr (λ (x p) `(!! ax_gen ,x ,p)) 'Lid '(o t q u)) (bi2i (!! sktKeepsAt o t q u))))
		(theorem F sktKeepsRef ((H class)) #"skt_keeps H H" (named 'sktKeepsRef1))
		(theorem F sktLtLe ((K J class)) #"(pNat K /\ pNat J) /\ paLT K J -> ~ paLT J K" (proof (by lia :cert ((0 1)))))
		(theorem F pub skt_slotsMore ((H class) (j k s p r l set)) #"skt_slots H k s p r l /\ (pNat j /\ paLT k j) -> skt_slots H j s p r l"
			(named (let ((n '(Lsyl sktSize anl)))
				`(Lsyl sktStep (iand (iand (iand anl (La1i sktKeepsRef)) (iand (sylc sktBelowAll (La1i sktKeepsRef) ,n) (iand ,n (Lsyl sktSuc ,n))))
					(iand ,(fst 'anr) (Lsyl sktLtLe (iand (iand ,n ,(fst 'anr)) ,(snd 'anr)))))))))
))
