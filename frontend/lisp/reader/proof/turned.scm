# Lists of octets turned round: there is such a list, and that of a run of the text is UTF-8 of itself
(define-library (frontend lisp reader proof turned)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp push ops) use-all)
		(only (frontend lisp reader proof rounds) with-class in-class)
		(prefix (only (frontend lisp push ascii) F) frontend/lisp/push/ascii:)
		(prefix (only (frontend lisp reader proof lines) F) frontend/lisp/reader/proof/lines:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/turned"))
		(import-unit F frontend/lisp/reader/proof/lines:F)
		(import-unit F frontend/lisp/push/ascii:F)
		(define nil-set (tset '(0 . 0)))
		(define (iands p q) `(iand ,p ,q))
		(define octet-set (tset '(2 (8 . b) . d)))

		(define nat-set (tset '(8 . b)))
		(define (pair-at x y) `(Lsyl lhoPairC (iand ,x ,y)))
		(theorem F lhoPairC ((X L Y M class)) #"X = Y /\ L = M -> lm_pair X L = lm_pair Y M" (proof (by congr)))
		(theorem F lrnNatMore ((b a d t set)) #"lrn_onto a (lm_pair (lp_nat b) d) t -> lrn_onto (lm_pair (lp_nat b) a) d t"
			`(!! opsUse x (La1i ,nat-set) (mpbid (Lsyl lrnOntoC (iand ,(pair-at 'anr refl) ,(iands refl refl)))
				(Lsyl lrn_ontoMore (mpbird (Lsyl lrnOntoC (iand ,refl (iand ,(pair-at 'anr refl) ,refl))) anl)))))
		(theorem F lrnNatMoreIs ((b a d t set)) #"lrn_onto (lm_pair (lp_nat b) a) d t -> lrn_onto a (lm_pair (lp_nat b) d) t"
			`(!! opsUse x (La1i ,nat-set) (mpbid (Lsyl lrnOntoC (iand ,refl (iand ,(pair-at 'anr refl) ,refl)))
				(Lsyl lrnOntoMoreIs (mpbird (Lsyl lrnOntoC (iand ,(pair-at 'anr refl) ,(iands refl refl))) anl)))))

		# -- There is one
		(def F local lrnTurnedTo ((A D class) (dummy t set)) wff #"E. t lrn_onto A D t")
		(def F local lrnTurnedAll ((A class) (dummy d set)) wff #"A. d lrnTurnedTo A d")
		(theorem F lrnTurnedToC ((A D E class)) #"D = E -> (lrnTurnedTo A D <-> lrnTurnedTo A E)" (proof (by congr)))
		(theorem F lrnTurnedAllC ((A B class)) #"A = B -> (lrnTurnedAll A <-> lrnTurnedAll B)" (proof (by congr)))
		(theorem F lrnTurnedAt ((A class) (d set)) #"lrnTurnedAll A -> lrnTurnedTo A d" (use-all '(d1) '(d) 'lrnTurnedToC))
		(theorem F lrnTurnedPut ((A D class) (t set)) #"lrn_onto A D t -> lrnTurnedTo A D"
			`(!! xPut t1 xSetS (mpbird (Lsyl lrnOntoC (iand ,refl (iand ,refl anr))) anl)))
		(theorem F lrnTurnedNil () #"lrnTurnedAll lm_nil" '(!! ax_gen d (ax_mp lrn_ontoNil lrnTurnedPut)))
		(theorem F lrnTurnedPair ((b a d set)) #"lrnTurnedAll a -> lrnTurnedTo a (lm_pair (lp_nat b) d)"
			`(!! opsUse e (La1i ,octet-set) (mpbid (Lsyl lrnTurnedToC anr) (Lsyl lrnTurnedAt anl))))
		(theorem F lrnTurnedMoreAt ((b a d set)) #"lrnTurnedTo a (lm_pair (lp_nat b) d) -> lrnTurnedTo (lm_pair (lp_nat b) a) d"
			(open 'Lid (list '(t) '(Lsyl lrnTurnedPut (Lsyl lrnNatMore anr)))))
		(theorem F lrnTurnedMore ((b a set)) #"pNat b /\ lrnTurnedAll a -> lrnTurnedAll (lm_pair (lp_nat b) a)" '(!! iald d (Lsyl lrnTurnedMoreAt (Lsyl lrnTurnedPair anr))))
		(define one (λ (vs) (car vs)))
		(define turned (λ (vs) (str "lrnTurnedAll " (car vs))))
		(define F (with-class F "lrnTurnedBy" '() '(a) one 'a turned))
		(theorem F lrnTurnedByStep ((i y a set) (bound z set)) #"(A. z (z es. i -> z ec. lrnTurnedByAll) /\ lrnEach i y) /\ y = a -> lrnTurnedAll a"
			'(:steps (by decide lrnTurnedAll lrnTurnedByAll (through lrnTurnedByUse) (back lrnTurnedNil lrnTurnedMore) (same lrnTurnedAllC))))
		(define F (in-class F "lrnTurnedBy" '() '(a) one turned "lrn_eachRule" 'lrnEachAt))
		(theorem F pub lrn_turned ((bound t set) (a d set)) #"lrn_each a -> E. t lrn_onto a d t" '(Lsyl lrnTurnedAt lrnTurnedByEach))

		# -- A run of the text
		(theorem F lrnTextOctet ((T Q class) (n c l set)) #"lrn_textAt T Q n c /\ lrn_each l -> lrn_each (lm_pair (lp_nat c) l)"
			`(Lsyl lrn_eachMore (iand (iand ,(fst (snd 'anl)) (Lsyl lhbBelow ,(snd 'anl))) anr)))
		(define tuple (λ (vs) (str "pr " (car vs) " " (cadr vs))))
		(define octets (λ (vs) (str "lrn_each " (cadr vs))))
		(define F (with-class F "lrnRead" '((T class) (q set)) '(n l) tuple '(n . l) octets))
		(theorem F lrnReadStep ((T class) (q i y n l set) (bound z set)) #"(A. z (z es. i -> z ec. lrnReadAll T q) /\ lrn_runEdge T q i y) /\ y = pr n l -> lrn_each l"
			'(:steps (by decide lrn_textAt lrn_each lrnReadAll (through lrnReadUse lrnTextOctet) (back lrn_eachNil) (same lrnEachListC lrnTextAtC))))
		(define F (in-class F "lrnRead" '((T class) (q set)) '(n l) tuple octets "lrn_runRule T q" 'lrnRunAt))
		(theorem F pub lrn_stretchEach ((T class) (q n l set)) #"lrn_stretch T q n l -> lrn_each l" 'lrnReadEach)
		(def F local lrnEchoAt ((L D T class)) wff #"lrn_onto L D T /\ lp_decodes D D -> lp_decodes T T")
		(def F local lrnEchoes ((L class) (dummy d t set)) wff #"A. d A. t lrnEchoAt L d t")
		(theorem F lrnEchoAtC ((L D T E S class)) #"D = E /\ T = S -> (lrnEchoAt L D T <-> lrnEchoAt L E S)" (proof (by congr)))
		(theorem F lrnEchoesC ((L K class)) #"L = K -> (lrnEchoes L <-> lrnEchoes K)" (proof (by congr)))
		(theorem F lrnEchoUse ((L class) (d t set)) #"lrnEchoes L -> lrnEchoAt L d t" (use-all '(d1 t1) '(d t) 'lrnEchoAtC))
		(theorem F lrnEchoNil () #"lrnEchoes lm_nil"
			`(!! ax_gen d (!! ax_gen t (mpbird (Lsyl lhbDecodesC (Lsyl lrnOntoNilIs anl)) anr))))
		(theorem F lrnEchoPair ((b l d t set)) #"lrnEchoes l -> lrnEchoAt l (lm_pair (lp_nat b) d) t"
			`(!! opsUse e (La1i ,octet-set) (mpbid (Lsyl lrnEchoAtC (iand anr ,refl)) (Lsyl lrnEchoUse anl))))
		(theorem F lrnEchoMore ((T Q class) (n c l set)) #"lrn_textAt T Q n c /\ lrnEchoes l -> lrnEchoes (lm_pair (lp_nat c) l)"
			`(!! iald d (!! iald t (exp (Lmpd (iand (Lsyl lrnNatMoreIs (Lsyl anl anr)) (Lsyl lhbEchoSet (iand ,(snd (snd (fst 'anl))) (Lsyl anr anr))))
				(Lsyl lrnEchoPair (Lsyl anr anl)))))))
		(define echoes (λ (vs) (str "lrnEchoes " (cadr vs))))
		(define F (with-class F "lrnRetold" '((T class) (q set)) '(n l) tuple '(n . l) echoes))
		(theorem F lrnRetoldStep ((T class) (q i y n l set) (bound z set)) #"(A. z (z es. i -> z ec. lrnRetoldAll T q) /\ lrn_runEdge T q i y) /\ y = pr n l -> lrnEchoes l"
			'(:steps (by decide lrn_textAt lrnEchoes lrnRetoldAll (through lrnRetoldUse lrnEchoMore) (back lrnEchoNil) (same lrnEchoesC lrnTextAtC))))
		(define F (in-class F "lrnRetold" '((T class) (q set)) '(n l) tuple echoes "lrn_runRule T q" 'lrnRunAt))
		(theorem F pub lrn_stretchDecodes ((T class) (q n l t set)) #"lrn_stretch T q n l /\ lrn_onto l lm_nil t -> lp_decodes t t"
			`(!! opsUse d (La1i ,nil-set) (Lmpd (iand (mpbird (Lsyl lrnOntoC (iand ,refl (iand anr ,refl))) ,(snd 'anl))
					(mpbird (Lsyl lhbDecodesC anr) (La1i lhbNilEchoes)))
				(Lsyl lrnEchoUse (Lsyl lrnRetoldEach ,(fst 'anl))))))
))
