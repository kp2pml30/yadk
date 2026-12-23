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
))
