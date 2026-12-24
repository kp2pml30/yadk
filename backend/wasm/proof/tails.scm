# Tail calls of the functions of the module: the only steps
(define-library (backend wasm proof tails)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (backend object proof tac) up at pth pS dis named)
		(backend wasm proof tac)
		(prefix (only (backend wasm proof arms) F) backend/wasm/proof/arms:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/tails"))
		(import-unit F backend/wasm/proof/arms:F)
		(define F (congr-lemmas F '((w32_funcAt 4 #t) (w32_enterFunc 6 #t) (w32_invoke 7 #t) (w32_callApply 10 #t) (w32_indirect 5 #t))))
		(define N1 (set-of 'u1))

		(def F bwd_def ((M I P J Z C class) (dummy f y set)) wff
			(string-append #"((ws_isSet I /\ ws_isSet C) /\ w32_funcAt M I (w32_defined J Z C) (w32_sig P mz)) /\ "
				#"A. f A. y (w32_funcAt M I f y -> f = w32_defined J Z C /\ y = w32_sig P mz)"))
		(def F bwd_enters ((M I V C D class) (dummy p j z a set)) wff
			#"E. p E. j E. z E. a ((bwd_def M I p j z C /\ w32_takeTyped V p a) /\ (D = w32_cat a (w32_zeros z) /\ ws_isSet D))")
		(define runs #"(w32_run G C mz (w32_cat a (w32_zeros z)) (bytes_one (w32_funcLabel mz)) R)")

		# -- Into a function

		(theorem F bwd_defIs ((M I C class) (p j z set)) #"bwd_def M I p j z C -> (ws_isSet I /\ ws_isSet C) /\ w32_funcAt M I (w32_defined j z C) (w32_sig p mz)" (named 'anl))
		(theorem F bwd_defOne ((M I C class) (p j z q w set) (bound f y set))
			#"bwd_def M I p j z C -> w32_funcAt M I f (w32_sig q w) -> f = w32_defined j z C /\ (q = p /\ w = mz)"
			(let ((is `(Lmpd (mpbird (Lsyl congr_w32_funcAt ,(eqs same same same 'anr)) (Lsyl anr anl)) (Lsyl (Lsyl (!! eal y) (!! eal f)) ,(pth 'anl 'anl 'anr)))))
				`(exp (!! opsUse y (La1i ,(pS V V)) (iand (Lsyl anl ,is) (xInjD ,V ,V ,V ,Z (mEqTrd (opsSym anr) (Lsyl anr ,is))))))))
		(theorem F bwd_frameEq ((G C a z R class) (c l w set)) #"c = C /\ (l = z /\ w = mz) -> w32_run G c mz (w32_cat a (w32_zeros l)) (bytes_one (w32_funcLabel w)) R = w32_run G C mz (w32_cat a (w32_zeros z)) (bytes_one (w32_funcLabel mz)) R"
			(proof (by congr)))
		(theorem F bwd_enterFuncIs ((M I C G R T class) (p j z a set)) (string-append #"bwd_def M I p j z C -> w32_enterFunc M I a G R T -> T = " runs)
			(let ((parts (parts-eq `(mEqTrd (opsSym ,first) (mEqTrd ,(pth 'anl 'anr 'anl) (Lsyl (Lsyl ,(tuple-eq same same same '(opsSym anr)) anl) anl))) (list N1 V V V) (list N1 V V V))))
				(named `(!! opsUse c (Lsyl ,(pth 'anl 'anr) bwd_defIs) (exp ,(ex '(f1 p1 w1 j1) `(Lsyl
					,(alts
						(ex '(l1 c1) `(mEqTrd ,rest (Lsyl bwd_frameEq ,(eqs `(mEqTrd ,(nth parts 3) ,(pth 'anl 'anl 'anr)) (nth parts 2) (pth 'anl 'anr 'anr 'anr)))))
						(ex '(m1 n1) `(xTag ,N1 ,Z ,(tag-ne 'u1 'mz) ,(pth 'anl 'anr 'anl) ,first)))
					(iand (iand anl (sylc bwd_defOne ,(pth 'anl 'anl) ,(item 'anr 0 3))) ,rest))))))))
		(theorem F bwd_enterFuncI ((M I C G R class) (p j z a set)) (string-append #"bwd_def M I p j z C /\ w32_typed a p -> w32_enterFunc M I a G R " runs)
			(let ((eq (λ (i) (at 8 i))))
				(named `(!! opsUse c (Lsyl ,(pth 'anl 'anr) (Lsyl bwd_defIs anl)) (!! xPut f1 ,(pS N1 V V V) (!! xPut p1 ,V (!! xPut w1 ,Z (!! xPut j1 ,V (iand
					(iand (mpbird (Lsyl congr_w32_funcAt ,(eqs same same `(mEqTrd ,(at 5 2) ,(tuple-eq same same same (at 5 1))) `(sylc xPairEq ,(at 5 3) ,(at 5 4)))) (Lsyl (Lsyl anr (Lsyl bwd_defIs anl)) ,(up 5)))
						(mpbird (Lsyl congr_w32_typed (iand ,same ,(at 5 3))) (Lsyl anr ,(up 5))))
					(orld (!! xPut l1 ,V (!! xPut c1 ,V (iand
						(mEqTrd ,(at 7 2) ,(tuple-eq same `(opsSym ,(at 7 5)) `(opsSym ,(at 7 6)) `(opsSym ,(at 7 7))))
						(opsSym (Lsyl bwd_frameEq ,(eqs `(mEqTrd ,(at 7 7) ,(at 7 1)) (at 7 6) (at 7 4)))))))))))))))))
		(theorem F pub bwd_invokeIs ((M I C G R H T class) (p j z a set))
			(string-append #"bwd_def M I p j z C -> w32_invoke M I a G R H T -> T = " runs #" \/ (H = u1 /\ T = mz)")
			(named `(exp ,(into rest (ex '(s1) `(Lsyl
				,(alts
					`(orld (mEqTrd anr ,(pth 'anl 'anr)))
					`(Lsyl
						,(alts
							`(orrd (iand anr ,(pth 'anl 'anr)))
							(ex '(i2 y2) `(xTag ,Z ,N1 ,(tag-ne 'mz 'u1) ,(pth 'anl 'anl 'anr) anr)))
						(iand (iand anl ,first) ,rest)))
				(iand (iand anl (sylc bwd_enterFuncIs anl ,first)) ,rest)))))))
		(theorem F pub bwd_invokeI ((M I C G R H class) (p j z a set))
			(string-append #"((bwd_def M I p j z C /\ w32_typed a p) /\ (H = mz \/ H = u1)) /\ ws_isSet " runs #" -> w32_invoke M I a G R H " runs)
			(named `(iand ,(pth 'anl 'anr) (!! bwd_putD s1 anr (iand
				(mpbird (Lsyl congr_w32_enterFunc ,(eqs same same same same same 'anr)) (Lsyl (Lsyl bwd_enterFuncI ,(pth 'anl 'anl)) anl)) (orld (opsSym anr)))))))

		# -- The call with its operands

		(theorem F bwd_takenBy ((V P Q class)) #"P = Q -> w32_rev (seq_take V (w32_len P)) = w32_rev (seq_take V (w32_len Q))" (proof (by congr)))
		(theorem F bwd_takenEq ((V P Q A B class)) #"Q = P -> w32_takeTyped V P A -> w32_takeTyped V Q B -> B = A"
			`(exp (exp (mEqTrd ,(pth 'anr 'anl 'anr) (mEqTrd (Lsyl bwd_takenBy ,(pth 'anl 'anl)) (opsSym ,(pth 'anl 'anr 'anl 'anr)))))))
		(define pre #"(bwd_def M I p j z C /\ w32_takeTyped V p a) -> ")
		(theorem F bwd_applyIs ((M I C G K V L B R T class) (p j z a set)) (string-append pre #"w32_callApply M I G K V L B R mz T -> T = " runs)
			(let ((is `(sylc bwd_defOne ,(pth 'anl 'anl) ,(item 'anr 0 3))))
				(named `(exp ,(ex '(f1 p1 w1 a1) `(Lsyl
					,(alts
						`(sylc absurd (La1i ,(tag-ne 'mz 'u1)) ,first)
						(into rest (ex '(j1) `(Lsyl (eori Lid (Lsyl (absurd ,(tag-ne 'mz 'u1)) anl)) (sylc bwd_invokeIs ,(pth 'anl 'anl 'anl)
							(mpbid (Lsyl congr_w32_invoke ,(eqs same same (pth 'anl 'anr) same same same same)) ,(item 'anr 3 4)))))))
					(iand (iand anl (Lmpd ,(item 'anr 1 3) (Lmpd ,(pth 'anl 'anr) (Lsyl bwd_takenEq ,(pth is 'anr 'anl))))) ,rest)))))))
		(theorem F bwd_applyI ((M I C G K V L B R class) (p j z a set))
			(string-append #"((bwd_def M I p j z C /\ w32_takeTyped V p a) /\ ws_isSet " runs #") /\ bwd_labels B -> w32_callApply M I G K V L B R mz " runs)
			(lets ((eq (λ (i) (at 5 i))) (old (λ (p) `(Lsyl ,p ,(up 5)))) (def (pth 'anl 'anl 'anl)))
				(named `(!! opsUse c (Lsyl ,(pth 'anl 'anr) (Lsyl bwd_defIs ,def)) (!! xPut f1 ,(pS N1 V V V) (!! xPut p1 ,V (!! xPut w1 ,Z (!! xPut a1 ,V (iand
					(iand (mpbird (Lsyl congr_w32_funcAt ,(eqs same same `(mEqTrd ,(eq 2) ,(tuple-eq same same same (eq 1))) `(sylc xPairEq ,(eq 3) ,(eq 4)))) ,(old `(Lsyl anr (Lsyl bwd_defIs ,def))))
						(mpbird (Lsyl congr_w32_takeTyped ,(eqs same (eq 3) (eq 5))) ,(old (pth 'anl 'anl 'anr))))
					(orrd (iand ,same (Lmpd ,(old 'anr) (!! eximd j1 (exp (iand
						(iand ,first (mpbird (Lsyl congr_w32_hasAt ,(eqs same same (tuple-eq same (at 6 4)))) ,rest))
						(mpbird (Lsyl congr_w32_invoke ,(eqs same same (at 6 5) same same same same))
							(Lsyl (Lsyl bwd_invokeI (iand (iand (iand ,def ,(pth 'anl 'anl 'anr 'anr)) (La1i (orl mEqId))) ,(pth 'anl 'anr))) ,(up 6))))))))))))))))))

		# -- The steps

		(define N2 (set-of 'u2))
		(define N4 (set-of 'u4))
		(define N3 (set-of '(ms u2)))
		(define state #"w32_run G C mz (w32_cat a (w32_zeros z)) (bytes_one (w32_funcLabel mz)) R")
		(define on (pth 'anl 'anl))
		# the step with the function M I, where HOW is the disjunct with the instruction, in the context of the 8 names and those behind them
		(define (stepping on how) (fetched on (λ (fetch) `(!! xPut h ,Z (iand (Lsyl ,fetch anl) ,how)))))
		(define (applied d i v drop)
			`(mpbird (Lsyl congr_w32_callApply ,(eqs same i (at d 2) (at d 3) v (at d 5) (at d 6) (at d 7) (at d 8) same)) (Lsyl (Lsyl bwd_applyI ,drop) ,(up d))))
		(theorem F bwd_directGoes ((M S I C K G V L B R class) (p j z a set))
			(string-append #"(bwd_on S (w32_returnCall I) K G V L B R /\ ((bwd_def M I p j z C /\ w32_takeTyped V p a) /\ ws_isSet (" state #"))) /\ bwd_labels B -> w32_callStep M S mz (" state ")")
			(named (stepping on `(orld (!! bwd_putD i1 (Lsyl (Lsyl ,(pth 'anl 'anl) bwd_defIs) (Lsyl ,(pth 'anl 'anr 'anl 'anl) ,(up 8))) (iand
				(iand (orrd (iand (mEqTrd ,(at 9 1) ,(tuple-eq same same '(opsSym anr))) ,(at 9 8))) ,same)
				,(applied 9 'anr (at 9 4) `(iand ,(pth 'anl 'anr) anr))))))))
		(theorem F bwd_directBack ((M S I C K G V L B R class) (p j z a e t set))
			(string-append #"bwd_on S (w32_returnCall I) K G V L B R /\ (bwd_def M I p j z C /\ w32_takeTyped V p a) -> w32_callStep M S e t -> e = mz /\ t = " state)
			(lets ((own `(mEqTrd ,(pth 'anr 'anl 'anl) (Lsyl ,(tuple-eq same same '(opsSym anr)) anl)))
					(was (λ (steps) (apply pth (cons (pth (up 2) 'anr) steps))))
					(same-func `(mEqTrd (opsSym ,(tag-payload 'u4 `(Lsyl ,own ,(up 2)) 'u2 V first V)) (Lsyl ,(pth 'anl 'anr) ,(up 2)))))
				(named `(!! opsUse i (Lsyl (Lsyl ,(pth 'anl 'anl) bwd_defIs) ,(pth 'anr 'anl)) (exp ,(ex '(o1 g1 k1 v1 l1 b1 r1 h1) `(Lsyl
					,(alts
						(ex '(i1) `(iand ,(item 'anr 1 3) (Lsyl
							,(alts
								(tag-clash 'u4 `(Lsyl ,own ,(up 2)) 'u2 V first 'mz V)
								`(Lmpd (mpbid (Lsyl congr_w32_callApply ,(eqs same same-func (was '(anr anl anl anl)) (was '(anl anr)) (was '(anr anl anl anr))
										(was '(anr anl anr anl)) (was '(anr anl anr anr)) (was '(anr anr)) rest same)) ,(pth 'anl 'anr))
									(Lsyl (Lsyl bwd_applyIs ,(pth 'anl 'anr)) ,(up 3))))
							(iand (iand anl ,rest) ,(item 'anr 0 3)))))
						(ex '(j1 x1 z1) (into (item 'anr 0 4) (alts
							(tag-clash 'u4 `(Lsyl ,own anl) 'u2 V first 'u1 V) (tag-clash 'u4 `(Lsyl ,own anl) 'u2 V first '(ms u2) V)))))
					(iand (iand anl (sylc bwd_onFetch ,(pth 'anl 'anl 'anl) ,first)) ,rest))))))))

		# -- An indirect one

		(def F bwd_entry ((M G N X I class) (dummy z set)) wff #"ws_isSet N /\ A. z (w32_indirect M G N X z <-> z = w32_some I)")
		(define ind-pre (string-append #"(bwd_on S (w32_returnCallIndirect N) K G (seq_cons (w32_val u20 X) V) L B R /\ ((bwd_def M I p j z C /\ w32_takeTyped V p a) /\ ws_isSet ("
			state #"))) /\ ((w32_vec V /\ yb_bits u20 X) /\ bwd_entry M G N X I) -> "))
		(theorem F bwd_entryOne ((M G N X I class) (bound z set)) #"bwd_entry M G N X I -> (w32_indirect M G N X z <-> z = w32_some I)" `(Lsyl (!! eal z) anr))
		(theorem F bwd_someSet ((I class)) #"ws_isSet I -> ws_isSet (w32_some I)"
			`(!! opsUse i Lid (!! opsUse s (La1i (xSetP ,Z ,V)) (Lsyl (!! iex s) (mEqTrd anr ,(tuple-eq same (at 2 1)))))))
		(define top-is (pth 'anr 'anl))
		(define entry rest)
		(define bits (pth top-is 'anr))
		(define func (pth 'anl 'anr 'anl 'anl))
		(theorem F bwd_indirectGoes ((M S N X I C K G V L B R class) (p j z a set)) (string-append ind-pre #"bwd_labels B -> w32_callStep M S mz (" state ")")
			(lets ((index `(Lsyl ,(pth 'anl 'anl) (Lsyl bwd_defIs ,func))) (old (λ (p d) `(Lsyl (Lsyl ,p anl) ,(up d)))))
				(named `(exp ,(stepping (pth 'anl on) `(orrd (!! bwd_putD j1 ,(old `(Lsyl anl ,entry) 8) (!! bwd_putD x1 ,(old `(Lsyl ws_natSet ,(pth bits 'anr 'anl)) 9)
					(!! bwd_putD z1 (Lsyl bwd_someSet ,(old index 10)) (iand (iand (iand
						(orrd (iand (mEqTrd ,(at 11 1) ,(tuple-eq same same `(opsSym ,(at 11 9)))) ,(at 11 8)))
						(mpbird (Lsyl congr_w32_i32At ,(eqs (at 11 4) same (at 11 10))) ,(old `(Lsyl bwd_i32Top ,top-is) 11)))
						(mpbird (Lsyl congr_w32_indirect ,(eqs same (at 11 2) (at 11 9) (at 11 10) same)) (mpbird ,(old `(Lsyl bwd_entryOne ,entry) 11) anr)))
						(orrd (!! bwd_putD i1 ,(old index 11) (iand (iand (mEqTrd ,(at 12 11) ,(tuple-eq same '(opsSym anr))) ,same)
							,(applied 12 'anr `(mEqTrd (Lsyl congr_seq_drop (iand ,(at 12 4) ,same)) ,(old `(Lsyl w32ex_dropCons ,(pth top-is 'anl)) 12))
								`(iand ,(pth 'anl 'anl 'anr) anr)))))))))))))))
		(theorem F bwd_indirectBack ((M S N X I C K G V L B R class) (p j z a e t set)) (string-append ind-pre #"w32_callStep M S e t -> e = mz /\ t = " state)
			(lets ((prem (up 2)) (own `(mEqTrd ,(pth 'anr 'anl 'anl) (Lsyl ,(tuple-eq same same '(opsSym anlr)) anl))) (clash (λ (d t) (tag-clash 'u4 `(Lsyl ,own ,(up d)) '(ms u2) V first t V)))
					(was (λ (steps) (apply pth (cons (pth (up 2) 'anr) steps))))
					# in the context of the entry and what it is
					(same-entry `(mEqTrd (opsSym ,(tag-payload 'u4 `(Lsyl ,own ,(up 2)) '(ms u2) V first V)) (Lsyl (Lsyl anlr anl) ,(up 2))))
					(same-top `(sylc bwd_i32One (Lsyl (Lsyl ,top-is ,prem) ,(up 3)) (mpbid (Lsyl congr_w32_i32At ,(eqs (was '(anr anl anl anr)) same same)) ,(pth 'anl 'anr 'anl))))
					(is-some `(mpbid (Lsyl (Lsyl bwd_entryOne ,entry) (Lsyl ,prem ,(up 3)))
						(mpbid (Lsyl congr_w32_indirect ,(eqs same (was '(anr anl anl anl)) same-entry same-top same)) ,(pth 'anl 'anr 'anr 'anl))))
					(same-func `(mEqTrd (Lsyl anr (xInjD ,Z ,V ,Z ,V (mEqTrd (opsSym ,(item 'anr 0 3)) (mEqTrd ,(pth 'anl 'anr 'anl) (Lsyl ,(tuple-eq same '(opsSym anr)) ,(up 3))))))
						,(at 4 1))))
				(named `(!! opsUse n (Lsyl anl ,entry) (!! opsUse i (Lsyl (Lsyl ,(pth 'anl 'anl) (Lsyl bwd_defIs ,func)) anl) (exp ,(ex '(o1 g1 k1 v1 l1 b1 r1 h1) `(Lsyl
					,(alts
						(ex '(i1) (into (item 'anr 0 3) (alts (clash 1 'mz) (clash 1 'u2))))
						(ex '(j1 x1 z1) `(Lsyl
							,(alts
								(clash 2 'u1)
								`(Lsyl
									,(alts
										`(sylc absurd (La1i (xPairNe ,Z)) (mEqTrd (opsSym ,(pth 'anl 'anr 'anl)) ,first))
										(ex '(i1) `(iand ,(item 'anr 1 3) (Lmpd (mpbid (Lsyl congr_w32_callApply ,(eqs same same-func (was '(anr anl anl anl)) (was '(anl anr))
												`(mEqTrd (Lsyl congr_seq_drop (iand ,(was '(anr anl anl anr)) ,same)) (Lsyl (Lsyl w32ex_dropCons (Lsyl ,(pth top-is 'anl) ,prem)) ,(up 3)))
												(was '(anr anl anr anl)) (was '(anr anl anr anr)) (was '(anr anr)) (pth 'anl 'anr 'anr) same)) ,(item 'anr 2 3))
											(Lsyl (Lsyl bwd_applyIs (Lsyl ,(pth 'anl 'anr 'anl) ,prem)) ,(up 3))))))
									(iand (iand ,(up 2) (iand ,is-some ,rest)) ,(pth 'anl 'anr 'anr 'anr))))
							(iand (iand anl (iand ,(item 'anr 1 4) (iand ,(item 'anr 2 4) ,(item 'anr 3 4)))) ,(item 'anr 0 4)))))
					(iand (iand anl (sylc bwd_onFetch (Lsyl ,on (Lsyl ,prem anl)) ,first)) ,rest)))))))))

		# -- The only steps

		(theorem F bwd_isSetEq ((D E class)) #"D = E -> (ws_isSet D <-> ws_isSet E)" (proof (by congr)))
		(theorem F bwd_goSet ((M I C D G R class) (p j z a set))
			(string-append #"((ws_isSet G /\ ws_isSet R) /\ bwd_def M I p j z C) /\ (D = w32_cat a (w32_zeros z) /\ ws_isSet D) -> ws_isSet (" state ")")
			`(Lsyl bwd_runSet (iand (iand (iand ,(pth 'anl 'anl 'anl) (Lsyl ,(pth 'anl 'anr) (Lsyl bwd_defIs ,(pth 'anl 'anr))))
				(iand (La1i ,Z) (mpbid (Lsyl bwd_isSetEq ,(pth 'anr 'anl)) ,rest))) (iand (La1i (xOneSet (xSetP ,N1 ,Z))) ,(pth 'anl 'anl 'anr)))))
		(theorem F bwd_onlySame ((M S G C D E R class))
			#"D = E -> (bwd_only M S (w32_run G C mz E (bytes_one (w32_funcLabel mz)) R) <-> bwd_only M S (w32_run G C mz D (bytes_one (w32_funcLabel mz)) R))" (proof (by congr)))
		(theorem F bwd_callFam ((T I class) (t #"xSet T")) #"ws_isSet I -> bwd_fam u4 (pr u4 (pr T I))"
			`(!! opsUse i Lid (Lsyl (bwd_famI (xSetP t ,V)) (iand ,same ,(tuple-eq same same '(opsSym anr))))))
		# ON is the path to the state, FAM the family of the instruction
		(define (only on set fam goes back)
			`(iand (iand ,set (iand (mpbird (Lsyl (noteqd bwd_eqNe) ,(pth on 'anl)) (La1i bwd_runNe)) ,(dis 4 9 goes)))
				(!! iald e (!! iald t (exp (sylc ,back anl (Lmpd anr (Lsyl bwd_onCall (iand ,(pth 'anl on) (Lsyl ,fam anl))))))))))
		(theorem F bwd_directOnly ((M S I C K G V L B R class) (p j z a set))
			(string-append #"(bwd_on S (w32_returnCall I) K G V L B R /\ ((bwd_def M I p j z C /\ w32_takeTyped V p a) /\ ws_isSet (" state #"))) /\ bwd_labels B -> bwd_only M S (" state ")")
			(named (only on (pth 'anl 'anr 'anr) `(Lsyl (bwd_callFam ,N2) (Lsyl ,(pth 'anl 'anl) (Lsyl bwd_defIs ,(pth 'anl 'anr 'anl 'anl)))) 'bwd_directGoes
				`(Lsyl bwd_directBack (iand ,on ,(pth 'anl 'anr 'anl))))))
		(theorem F bwd_indirectOnly ((M S N X I C K G V L B R class) (p j z a set)) (string-append ind-pre #"bwd_labels B -> bwd_only M S (" state ")")
			(named `(exp ,(only (pth 'anl on) (pth 'anl 'anl 'anr 'anr) `(Lsyl (bwd_callFam ,N3) (Lsyl anl (Lsyl ,entry anl))) '(imp bwd_indirectGoes) '(Lsyl bwd_indirectBack anl)))))
		# the function's parts out of `bwd_enters`, with the state at the path ON; K takes them with the fact that the next state is a set
		(define (entered on k) (ex '(p j z a) `(mpbid (Lsyl bwd_onlySame ,(pth 'anr 'anr 'anl))
			,(k `(iand ,first (Lsyl bwd_goSet (iand (iand (iand ,(on-store on) ,(on-calls on)) ,(pth 'anr 'anl 'anl)) ,rest)))))))
		(theorem F pub bwd_onlyTail ((M S I K G V L B R C D class))
			#"bwd_on S (w32_returnCall I) K G V L B R /\ (bwd_enters M I V C D /\ bwd_labels B) -> bwd_only M S (w32_run G C mz D (bytes_one (w32_funcLabel mz)) R)"
			`(Lsyl ,(entered on (λ (parts) `(Lsyl bwd_directOnly (iand (iand ,on ,parts) ,(pth 'anl 'anr))))) (iand (iand anl ,rest) ,first)))
		(theorem F pub bwd_onlyTailInd ((M S N X I K G V L B R C D class))
			(string-append #"(bwd_on S (w32_returnCallIndirect N) K G (seq_cons (w32_val u20 X) V) L B R /\ (bwd_enters M I V C D /\ bwd_labels B)) /\ "
				#"((w32_vec V /\ yb_bits u20 X) /\ bwd_entry M G N X I) -> bwd_only M S (w32_run G C mz D (bytes_one (w32_funcLabel mz)) R)")
			`(Lsyl ,(entered (up 3) (λ (parts) `(sylc bwd_indirectOnly (iand (iand ,(up 3) ,parts) ,(pth 'anl 'anr)) ,(pth 'anl 'anl 'anr))))
				(iand (iand (iand ,(pth 'anl 'anl) ,(pth 'anl 'anr 'anr)) anr) ,(pth 'anl 'anr 'anl))))
	))
