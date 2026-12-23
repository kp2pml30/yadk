# How values get into a store, and which changes of it keep them
(define-library (frontend sx baseline proof nodes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(frontend sx baseline proof tac)
		(prefix (only (frontend sx baseline proof trees) F) frontend/sx/baseline/proof/trees:))
	(export F)
	(begin
		(define F (unit "frontend/sx/baseline/proof/nodes"))
		(import-unit F frontend/sx/baseline/proof/trees:F)
		(define V 'xSetS)
		(def F skt_free ((H O class) (dummy t q u set)) wff #"~ E. t E. q E. u skt_node H O t q u")
		(theorem F sktFreeAt ((H O class) (bound t q u set)) #"skt_free H O <-> ~ E. t E. q E. u skt_node H O t q u" (named '(ibii Lid Lid)))
		(theorem F sktNodeAt ((H O T R S class) (bound d set))
			#"skt_node H O T R S <-> (pNat T /\ (pNat R /\ paLT R u100)) /\ E. d (skv_obj H O R u8 S d /\ mem_raw_loadRel d mz u8 (pAdd (pMul u100 T) R))" (named '(ibii Lid Lid)))
		# the goal E. D P from P with D = E, and E = a term that SET proves to be a set in the context
		(define (put-in d e set body) `(!! opsUse ,e ,set ,(put-as d V body)))
		(define put-eq `(mEqTrd anr ,(snd (up 1))))
		(theorem F sktNodeIs ((H O T R S class) (bound d set)) #"skt_node H O T R S -> E. d skv_is H O (yo_object yo_refKind R u8 S d)"
			(map-ex '(d) 'anr (pth 'anr 'anl 'anr)))
		(theorem F sktSome ((H O V class) (bound e f set)) #"skv_is H O V -> E. e pr O e e. H"
			(put-in 'e 'f 'skv_set `(mpbird (Lsyl sktInC (Lsyl xEq2 ,put-eq)) (Lsyl skv_val ,(up 2)))))
		(theorem F sktFreeNew ((H R B O G class) (bound t q u d e f set)) #"yo_makes H R B O G /\ ~ (R = mz /\ B = mz) -> skt_free H O"
			`(Lsyl (bi2i (!! sktFreeAt t q u)) (mtd
				,(el2 'anl `(exp (sylc absurd ,(snd (up 1)) ,(fst 'anr))) `(exp ,(pth 'anr 'anr 'anl 'anr)))
				,(case-ex '(t q u) (uses '(d) '(Lsyl (!! sktNodeIs d) anr) '(Lsyl (!! sktSome e f) anr))))))
		(theorem F pub skt_freeNew ((H R B O G class)) #"yo_makes H R B O G /\ ~ (R = mz /\ B = mz) -> skt_free H O" (named 'sktFreeNew))
		(theorem F sktNodeThere1 ((G O T R S X W class) (bound d set)) #"~ O = X /\ skt_node G O T R S -> skt_node (yb_set G X W) O T R S"
			`(Lsyl (bi2i (!! sktNodeAt d)) (iand (Lsyl anl (Lsyl (bi1i (!! sktNodeAt d)) anr)) ,(map-ex '(d) '(Lsyl anr (Lsyl (bi1i (!! sktNodeAt d)) anr))
				`(iand (iand ,(pth 'anr 'anl 'anl) (Lsyl skv_there (iand ,(fst (up 1)) ,(pth 'anr 'anl 'anr)))) ,(snd 'anr))))))
		(theorem F sktNodeThere ((G O T R S X W class)) #"~ O = X /\ skt_node G O T R S -> skt_node (yb_set G X W) O T R S" (named 'sktNodeThere1))
		(theorem F sktNotIt ((H O class) (bound o t q u set)) #"skt_free H O /\ skt_node H o t q u -> ~ o = O"
			`(mtd (Lsyl (bi1i (!! sktFreeAt t q u)) anl)
				(exp (Lsyl (!! iex t) (Lsyl (!! iex q) (Lsyl (!! iex u) ,(renamed '((o . anr)) (λ (lf rl eq) (lf '(skt_node H o t q u) (snd (up 1)))))))))))
		(theorem F sktKeepsSet ((H G O X class) (bound o t q u set)) #"skt_keeps H G /\ skt_free H O -> skt_keeps H (yb_set G O X)"
			`(Lsyl (bi2i (!! sktKeepsAt o t q u)) (!! iald o (!! iald t (!! iald q (!! iald u (exp
				(Lsyl sktNodeThere (iand (Lsyl (!! sktNotIt o t q u) (iand ,(snd (up 1)) anr)) (sylc (!! skt_keep o t q u) ,(fst (up 1)) anr))))))))))
		(theorem F pub skt_keepsSet ((H G O X class)) #"skt_keeps H G /\ skt_free H O -> skt_keeps H (yb_set G O X)" (named 'sktKeepsSet))
		(theorem F pub skt_keepsRef ((H class)) #"skt_keeps H H" 'sktKeepsRef)
		(theorem F sktLoadC ((D W X class)) #"W = X -> (mem_raw_loadRel D mz u8 W <-> mem_raw_loadRel D mz u8 X)" (proof (by congr)))
		(theorem F pub skt_nodeSet ((G O T R S D W class))
			#"((xSet O /\ (xSet S /\ xSet D)) /\ (pNat T /\ (pNat R /\ paLT R u100))) /\ (mem_raw_loadRel D mz u8 W /\ W = pAdd (pMul u100 T) R) -> skt_node (yb_set G O (yo_object yo_refKind R u8 S D)) O T R S"
			(let* ((w (up 2)) (o (pth w 'anl 'anl 'anl)) (s (pth w 'anl 'anl 'anr 'anl)) (d (pth w 'anl 'anl 'anr 'anr)))
				(named `(Lsyl (bi2i (!! sktNodeAt q1)) (iand ,(pth 'anl 'anr) ,(put-in 'q1 'q2 (pth 'anl 'anl 'anr 'anr) (renamed `((q1 . ,put-eq)) (λ (lf rl eq)
					(rl '(and (skv_obj (yb_set G O (yo_object yo_refKind R u8 S D)) O R u8 S q1) (mem_raw_loadRel q1 mz u8 (pAdd (pMul u100 T) R)))
						`(iand (iand (iand ,o (iand (iand (Lsyl abpD_natSet ,(pth w 'anl 'anr 'anr 'anl)) (La1i ,(num 8))) (iand ,s ,d)))
								(Lsyl skv_here (iand ,o (Lsyl abpD_prSet (Lsyl abpD_prSet (Lsyl abpD_prSet (Lsyl abpD_prSet ,d)))))))
							(mpbid (Lsyl sktLoadC ,(pth w 'anr 'anr)) ,(pth w 'anr 'anl))))))))))))

		(def F skt_is ((H O V class) (dummy k set)) wff #"E. k skt_val H k O V")
		(def F skt_rest ((H S P R L class) (dummy k set)) wff #"E. k skt_slots H k S P R L")
		(define F (congr-lemmas F '((skt_is 3 #t) (skt_rest 5 #t))))
		(theorem F sktIsAt ((H O V class) (bound k t r s l set))
			#"skt_is H O V <-> E. k E. t E. r E. s E. l (V = pr t l /\ (skt_node H O t r s /\ skt_slots H k s mz r l))" (named '(ibii Lid Lid)))
		(theorem F sktRestAt ((H S P R L class) (bound k set)) #"skt_rest H S P R L <-> E. k skt_slots H k S P R L" (named '(ibii Lid Lid)))
		(theorem F sktNodeSets1 ((H O T R S class) (bound d set)) #"skt_node H O T R S -> (xSet O /\ xSet T) /\ (xSet R /\ xSet S)"
			(let ((at '(Lsyl anl (bi1i (!! sktNodeAt d)))))
				(uses '(d) '(Lsyl anr (bi1i (!! sktNodeAt d)))
					`(iand (iand ,(pth 'anr 'anl 'anl 'anl) (Lsyl abpD_natSet (Lsyl anl (Lsyl ,at ,(up 1)))))
						(iand (Lsyl abpD_natSet (Lsyl anl (Lsyl anr (Lsyl ,at ,(up 1))))) ,(pth 'anr 'anl 'anl 'anr 'anr 'anl))))))
		(theorem F skt_nodeSets ((H O T R S class)) #"skt_node H O T R S -> (xSet O /\ xSet T) /\ (xSet R /\ xSet S)" (named 'sktNodeSets1))
		(theorem F skt_keepC ((H G O T R S class)) #"skt_keeps H G /\ skt_node H O T R S -> skt_node G O T R S"
			(let ((s (λ path (apply pth (cons '(Lsyl skt_nodeSets anr) path)))))
				(named (with-sets `((q1 ,(s 'anl 'anl)) (q2 ,(s 'anl 'anr)) (q3 ,(s 'anr 'anl)) (q4 ,(s 'anr 'anr)))
					(λ (d lf rl eq) (lf '(skt_node G q1 q2 q3 q4) `(sylc (!! skt_keep q1 q2 q3 q4) ,(fst (up d)) ,(rl '(skt_node H q1 q2 q3 q4) (snd (up d))))))))))
		(define is-names '(k t r s l))
		(theorem F sktIsKeep ((H G O V class) (bound k t r s l set)) #"skt_keeps H G /\ skt_is H O V -> skt_is G O V"
			`(Lsyl (bi2i (!! sktIsAt k t r s l)) ,(map-ex is-names '(Lsyl (bi1i (!! sktIsAt k t r s l)) anr)
				(let ((h (fst (up 1))))
					`(iand ,(fst 'anr) (iand (Lsyl skt_keepC (iand ,h ,(pth 'anr 'anr 'anl))) (Lsyl (skt_slotsKeep ,(num 0)) (iand ,h ,(pth 'anr 'anr 'anr)))))))))
		(theorem F pub skt_isKeep ((H G O V class)) #"skt_keeps H G /\ skt_is H O V -> skt_is G O V" (named 'sktIsKeep))
		(theorem F pub skt_restNil ((H class) (s r set)) #"skt_rest H s r r mz"
			(named `(ax_mp tru (Lsyl (bi2i (!! sktRestAt q1)) ,(put-as 'q1 (num 0) '(Lsyl skt_slotsI0 (mpbird (Lsyl bNatCong anr) (La1i pZeroNat))))))))
		(theorem F sktLtL ((K M class)) #"pNat K /\ pNat M -> paLT K (ms (pAdd K M))" (proof (by lia)))
		(theorem F sktLtR ((K M class)) #"pNat K /\ pNat M -> paLT M (ms (pAdd K M))" (proof (by lia)))
		(theorem F sktRestCons ((H class) (s p r o v b set) (bound j f m k t r1 s1 l set))
			#"(paLT p r /\ skv_is s p (yo_ofObj o)) /\ (skt_is H o v /\ skt_rest H s (ms p) r b) -> skt_rest H s p r (pr v b)"
			(uses '(k t r1 s1 l) '(Lsyl (bi1i (!! sktIsAt k t r1 s1 l)) (Lsyl anl anr))
				(uses '(m) `(Lsyl (bi1i (!! sktRestAt m)) ,(pth (up 1) 'anr 'anr))
					(let* ((w (up 2)) (it (at 2 1)) (more 'anr) (nk `(Lsyl (sktSizeE ,(num 0)) ,(pth it 'anr 'anr))) (nm `(Lsyl (sktSizeE (ax_mp xSetS skvSucSet)) ,more)) (n2 `(iand ,nk ,nm))
							(d (λ (p) `(Lsyl ,p ,(up 2)))))
						`(Lsyl (bi2i (!! sktRestAt j)) ,(put-in 'j 'f `(Lsyl abpD_natSet (Lsyl pSuccNat (sylc pAddNat ,nk ,nm)))
							(renamed `((j . ,put-eq)) (λ (lfj rlj eqj) (renamed `((v . ,(d (fst it)))) (λ (lf rl eq)
								(rl '(skt_slots H j s p r (pr v b)) `(Lsyl skt_slotsI (iand
									(iand
										(iand (iand ,(pth (up 4) 'anl 'anl) (iand ,(rlj '(paLT k j) (d `(Lsyl sktLtL ,n2))) ,(rlj '(paLT m j) (d `(Lsyl sktLtR ,n2)))))
											(iand ,(pth (up 4) 'anl 'anr) ,(d (pth it 'anr 'anl))))
										(iand ,(d (pth it 'anr 'anr)) ,(d more)))
									,(rlj '(pNat j) (d `(Lsyl pSuccNat (sylc pAddNat ,nk ,nm)))))))))))))))))
		(theorem F pub skt_restCons ((H class) (s p r o v b set))
			#"(paLT p r /\ skv_is s p (yo_ofObj o)) /\ (skt_is H o v /\ skt_rest H s (ms p) r b) -> skt_rest H s p r (pr v b)" (named 'sktRestCons))
		(theorem F sktIsNode ((H class) (o t r s l set) (bound k k1 t1 r1 s1 l1 set)) #"skt_node H o t r s /\ skt_rest H s mz r l -> skt_is H o (pr t l)"
			(uses '(k) '(Lsyl (bi1i (!! sktRestAt k)) anr)
				`(Lsyl (bi2i (!! sktIsAt k1 t1 r1 s1 l1)) ,(let ((names '(k1 t1 r1 s1 l1)))
					(foldr (λ (n p) (put-as n V p)) (renamed (zip (λ (n i) (cons n (at 6 (+ i 1)))) names (iota 1 1 6)) (λ (lf rl eq)
						`(iand ,(eq '(pr t1 l1)) ,(rl '(and (skt_node H o t1 r1 s1) (skt_slots H k1 s1 mz r1 l1)) `(iand ,(fst (up 6)) ,(at 6 1)))))) names)))))
		(theorem F pub skt_isNode ((H class) (o t r s l set)) #"skt_node H o t r s /\ skt_rest H s mz r l -> skt_is H o (pr t l)" (named 'sktIsNode))
))
