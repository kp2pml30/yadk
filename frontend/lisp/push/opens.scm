# What the statement of the induction says of 1 scope, 1 code, 1 program: its quantifiers for given classes
(define-library (frontend lisp push opens)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp source primitives) flat)
		(only (frontend lisp push ops) use-all)
		(prefix (only (frontend lisp push atoms) F) frontend/lisp/push/atoms:))
	(export F field mp* typed)
	(begin
		(define F (unit "frontend/lisp/push/opens"))
		(import-unit F frontend/lisp/push/atoms:F)
		(define (mp* lemma . ps) (fold (λ (acc p) `(Lmpd ,p ,acc)) `(La1i ,lemma) ps))
		# of P, a proof of `lpcTyped D S G K F N`, that 1 of them has its type; and P of these proofs
		(define (field x p)
			(case x
				((datum) (fst (fst p))) ((scope) (snd (fst p))) ((g) (fst (fst (snd p)))) ((k) (snd (fst (snd p)))) ((f) (fst (snd (snd p)))) (else (snd (snd (snd p))))))
		(define (typed d s g k f n) `(iand (iand ,d ,s) (iand (iand ,g ,k) (iand ,f ,n))))
		(define fields '(scope g k f n))

		# -- A code has its types
		(define (types-by lemma)
			(let* ((code (apply mp* (ilist 'lps_codeTy (snd 'anl) (map (λ (x) (field x (fst 'anl))) (cons 'datum fields)))))
					(parts `(Lsyl ,lemma (iand ,code ,(tr '(Lsyl sx_headEq anr) '(La1i sx_headNode)))))
					(as (λ (eq node p) `(mpbid (Lsyl sx_indCong ,(tr `(Lsyl ,eq anr) `(La1i ,node))) ,p))))
				`(iand ,(as 'sxx_arg1Eq 'sx_arg1Node (fst (snd parts))) ,(as 'sxx_arg2Eq 'sx_arg2Node (snd (snd parts))))))
		(theorem F lcoTypes ((M D S G K F N T B class))
			#"(lpcTyped D S G K F N /\ sx_isLMode M) /\ lps_code M D S G K F N = sx_lCode T B -> sx_isLTerm T /\ sx_isList sxt_LBlock B" (types-by 'lpvCode))
		(theorem F lcoLamTypes ((M D S G K F N T B class))
			#"(lpcTyped D S G K F N /\ sx_isLMode M) /\ lps_code M D S G K F N = sx_lLams T B -> sx_isList sxt_LLam T /\ sx_isList sxt_LBlock B" (types-by 'lpvLams))
		(theorem F lcoNames ((D L class)) #"sx_isLDatum D /\ lps_names D sx_Nil = sx_Some L -> sx_isList (sxt_Option (sxt_List sxt_Nat)) L"
			(let ((some `(Lsyl lpvSome (iand ,(mp* 'lps_namesTy 'anl '(La1i sx_isList_Nil)) ,(tr '(Lsyl sx_headEq anr) '(La1i sx_headNode))))))
				`(mpbid (Lsyl sx_indCong ,(tr '(Lsyl sxx_arg1Eq anr) '(La1i sx_arg1Node))) (Lsyl sx_isList_elE ,(snd some)))))
		(define way #"lpcTyped D S G K F N /\ (lpc_good D /\ ")
		(def F local lcoAt ((D S G K F N T B class) (dummy l h set)) wff
			(flat #"lpn_isScope S /\ ((sx_isNat G /\ sx_isNat K) /\ (sx_isNat F /\ sx_isNat N)) ->
				((lps_code sx_lmExpr D S G K F N = sx_lCode T B -> lpc_expr D S G K F N T B) /\
					A. l (sx_isList sxt_Nat l /\ lps_code (sx_lmRest l) D S G K F N = sx_lCode T B -> lpc_rest l D S G K F N T B)) /\
				((lps_code sx_lmForms D S G K F N = sx_lCode T B -> lpc_forms D S G K F N T B) /\
					A. h (lps_names (lps_firsts D) sx_Nil = sx_Some h /\ lps_code sx_lmGroup D S G K F N = sx_lLams T B -> lpc_group h D S N T B))"))
		(theorem F lcoAtC ((D S G K F N T B Q H J I O V C class))
			#"S = Q /\ (G = H /\ (K = J /\ (F = I /\ (N = O /\ (T = V /\ B = C))))) -> (lcoAt D S G K F N T B <-> lcoAt D Q H J I O V C)" (proof (by congr)))
		(theorem F lcoGoodSet ((D class) (s g k f n t b set)) #"lpc_good D -> lcoAt D s g k f n t b"
			(use-all '(s1 g1 k1 f1 n1 t1 b1) '(s g k f n t b) 'lcoAtC))
		(theorem F lcoGood ((D S G K F N T B class))
			#"lpc_good D /\ (xSet S /\ (xSet G /\ (xSet K /\ (xSet F /\ (xSet N /\ (xSet T /\ xSet B)))))) -> lcoAt D S G K F N T B"
			(let ((is (λ (k) (let loop ((k k) (p 'anr)) (if (= k 1) p (loop (- k 1) (snd p)))))))
				(gets 0
					`((s1 ,(fst (is 1))) (g1 ,(fst (is 2))) (k1 ,(fst (is 3))) (f1 ,(fst (is 4))) (n1 ,(fst (is 5))) (t1 ,(fst (is 6))) (b1 ,(is 7)))
					`(mpbid (Lsyl lcoAtC ,(let loop ((i 1)) (if (= i 7) (at 7 i) `(iand ,(at 7 i) ,(loop (+ i 1)))))) (Lsyl lcoGoodSet ,(fst (up 7)))))))
		# by the types of T and B that P proves, what `lpc_good` says of the rest
		(define (good p)
			`(Lmpd (iand ,(field 'scope 'anl) ,(snd 'anl))
				(Lsyl lcoGood (iand ,(fst 'anr)
					,(foldr (λ (x r) `(iand (Lsyl sx_indSet ,(field x 'anl)) ,r)) `(iand (Lsyl sx_indSet ,(fst p)) (Lsyl sx_indSet ,(snd p))) fields)))))
		(define (typed-by lemma mode code) `(Lsyl ,lemma (iand (iand anl ,mode) ,code)))
		(theorem F lcoExpr ((D S G K F N T B class)) (str way #"lps_code sx_lmExpr D S G K F N = sx_lCode T B) -> lpc_expr D S G K F N T B")
			(with-dummies (l1 h1) `(Lmpd ,(snd 'anr) ,(fst (fst (good (typed-by 'lcoTypes '(La1i sx_isLMode_lmExpr) (snd 'anr))))))))
		(def F local lcoRestWay ((D S G K F N T B L class)) wff
			#"sx_isList sxt_Nat L /\ lps_code (sx_lmRest L) D S G K F N = sx_lCode T B -> lpc_rest L D S G K F N T B")
		(def F local lcoRestWays ((D S G K F N T B class) (dummy l set)) wff #"A. l lcoRestWay D S G K F N T B l")
		(theorem F lcoRestWayC ((D S G K F N T B L H class)) #"L = H -> (lcoRestWay D S G K F N T B L <-> lcoRestWay D S G K F N T B H)" (proof (by congr)))
		(theorem F lcoRestWaysAt ((D S G K F N T B class) (l set)) #"lcoRestWays D S G K F N T B -> lcoRestWay D S G K F N T B l" (use-all '(l1) '(l) 'lcoRestWayC))
		(theorem F lcoRest ((D S G K F N T B L class))
			(str way #"(sx_isList sxt_Nat L /\ lps_code (sx_lmRest L) D S G K F N = sx_lCode T B)) -> lpc_rest L D S G K F N T B")
			(with-dummies (h1)
				(let ((l (fst (snd 'anr))))
					`(Lmpd ,(snd 'anr) (!! opsUse l2 (Lsyl sx_indSet ,l)
						(mpbid (Lsyl lcoRestWayC anr)
							(Lsyl lcoRestWaysAt (Lsyl ,(snd (fst (good (typed-by 'lcoTypes (mp* 'sx_isLMode_lmRest l) (snd (snd 'anr)))))) anl))))))))
		(theorem F lcoForms ((D S G K F N T B class)) (str way #"lps_code sx_lmForms D S G K F N = sx_lCode T B) -> lpc_forms D S G K F N T B")
			(with-dummies (l1 h1) `(Lmpd ,(snd 'anr) ,(fst (snd (good (typed-by 'lcoTypes '(La1i sx_isLMode_lmForms) (snd 'anr))))))))
		(def F local lcoGroupWay ((D S G K F N T B H class)) wff
			#"lps_names (lps_firsts D) sx_Nil = sx_Some H /\ lps_code sx_lmGroup D S G K F N = sx_lLams T B -> lpc_group H D S N T B")
		(def F local lcoGroupWays ((D S G K F N T B class) (dummy h set)) wff #"A. h lcoGroupWay D S G K F N T B h")
		(theorem F lcoGroupWayC ((D S G K F N T B L H class)) #"L = H -> (lcoGroupWay D S G K F N T B L <-> lcoGroupWay D S G K F N T B H)" (proof (by congr)))
		(theorem F lcoGroupWaysAt ((D S G K F N T B class) (h set)) #"lcoGroupWays D S G K F N T B -> lcoGroupWay D S G K F N T B h" (use-all '(h1) '(h) 'lcoGroupWayC))
		(theorem F lcoGroup ((D S G K F N T B H class))
			(str way #"(lps_names (lps_firsts D) sx_Nil = sx_Some H /\ lps_code sx_lmGroup D S G K F N = sx_lLams T B)) -> lpc_group H D S N T B")
			(with-dummies (l1)
				`(Lmpd ,(snd 'anr) (!! opsUse h2 (Lsyl sx_indSet (Lsyl lcoNames (iand (Lsyl lps_firstsTy ,(field 'datum 'anl)) ,(fst (snd 'anr)))))
					(mpbid (Lsyl lcoGroupWayC anr)
						(Lsyl lcoGroupWaysAt (Lsyl ,(snd (snd (good (typed-by 'lcoLamTypes '(La1i sx_isLMode_lmGroup) (snd (snd 'anr)))))) anl)))))))

		# -- An expression
		(def F local lcoMeans ((D S E class) (dummy c set)) wff #"A. c (lpn_binds S c -> lt_expr c (lpd_datum D) E)")
		(def F local lcoMeansOne ((D S E C class)) wff #"lpn_binds S C -> lt_expr C (lpd_datum D) E")
		(theorem F lcoMeansC ((D S E A B class)) #"A = B -> (lcoMeansOne D S E A <-> lcoMeansOne D S E B)" (proof (by congr)))
		(theorem F lcoMeansSet ((D S E class) (c set)) #"lcoMeans D S E -> lcoMeansOne D S E c" (use-all '(c1) '(c) 'lcoMeansC))
		(theorem F lcoMeansAt ((D S E C class) (hc #"xSet C")) #"lcoMeans D S E /\ lpn_binds S C -> lt_expr C (lpd_datum D) E"
			`(Lmpd anr (!! opsUse c1 (La1i hc) (mpbid (Lsyl lcoMeansC anr) (Lsyl lcoMeansSet ,(fst 'anl))))))
		(def F local lcoRun ((M P U D S G K F N T B E Z class)) wff
			#"lpc_here P M U D N B S Z -> lpc_lambdas P M U /\ lpg_expr P M E Z (natv G) (natv K) (natv F) (lpd_term T)")
		(def F local lcoRuns ((U D S G K F N T B E Z class) (dummy m p set)) wff #"A. m A. p lcoRun m p U D S G K F N T B E Z")
		(def F local lcoDoes ((D S G K F N T B E Z class) (dummy u set)) wff #"E. u (lpc_within u D N /\ lcoRuns u D S G K F N T B E Z)")
		(def F local lcoAll ((D S G K F N T B E class) (dummy z set)) wff #"A. z lcoDoes D S G K F N T B E z")
		(theorem F lcoRunsAt ((U D S G K F N T B E Z class) (bound m p set)) #"lcoRuns U D S G K F N T B E Z -> lcoRun m p U D S G K F N T B E Z" '(Lsyl (!! eal p) (!! eal m)))
		(theorem F lcoDoesC ((D S G K F N T B E Z Y class)) #"Z = Y -> (lcoDoes D S G K F N T B E Z <-> lcoDoes D S G K F N T B E Y)" (proof (by congr)))
		(theorem F lcoAllSet ((D S G K F N T B E class) (z set)) #"lcoAll D S G K F N T B E -> lcoDoes D S G K F N T B E z" (use-all '(z1) '(z) 'lcoDoesC))
		(theorem F lcoAllAt ((D S G K F N T B E Z class) (hz #"xSet Z")) #"lcoAll D S G K F N T B E -> lcoDoes D S G K F N T B E Z"
			'(!! opsUse z1 (La1i hz) (mpbid (Lsyl lcoDoesC anr) (Lsyl lcoAllSet anl))))
		(def F local lcoWith ((U D S G K F N T B E Z class)) wff #"lpc_within U D N /\ lcoRuns U D S G K F N T B E Z")
		(theorem F lcoWithC ((U V D S G K F N T B E Z class)) #"U = V -> (lcoWith U D S G K F N T B E Z <-> lcoWith V D S G K F N T B E Z)" (proof (by congr)))
		(theorem F lcoDoesIn ((U D S G K F N T B E Z class) (hu #"xSet U")) #"lcoWith U D S G K F N T B E Z -> lcoDoes D S G K F N T B E Z"
			`(!! opsUse v1 (La1i hu) ,(ex '(v1) '(mpbird (Lsyl lcoWithC anr) anl))))
		(def F local lcoExprOf ((D S G K F N T B E class)) wff #"(lcoMeans D S E /\ (lt_isLam E -> lpc_isLambda D)) /\ lcoAll D S G K F N T B E")
		(theorem F lcoExprOut ((D S G K F N T B class) (bound e set)) #"lpc_expr D S G K F N T B -> E. e lcoExprOf D S G K F N T B e" 'Lid)
		(theorem F lcoExprOfC ((D S G K F N T B E A class)) #"E = A -> (lcoExprOf D S G K F N T B E <-> lcoExprOf D S G K F N T B A)" (proof (by congr)))
		(theorem F lcoExprBack ((D S G K F N T B class) (bound e set)) #"E. e lcoExprOf D S G K F N T B e -> lpc_expr D S G K F N T B" 'Lid)
		(theorem F lcoExprIn ((D S G K F N T B E class) (he #"xSet E")) #"lcoExprOf D S G K F N T B E -> lpc_expr D S G K F N T B"
			`(!! opsUse e1 (La1i he) (Lsyl (!! lcoExprBack e1) ,(ex '(e1) '(mpbird (Lsyl lcoExprOfC anr) anl)))))

		# -- Operands behind values that wait
		(def F local lcoArgs ((D S E class) (dummy c set)) wff #"A. c (lpn_binds S c -> sx_ind lt_exprRule (lt_isA c (lpd_datum D) E))")
		(def F local lcoArgsOne ((D S E C class)) wff #"lpn_binds S C -> sx_ind lt_exprRule (lt_isA C (lpd_datum D) E)")
		(theorem F lcoArgsC ((D S E A B class)) #"A = B -> (lcoArgsOne D S E A <-> lcoArgsOne D S E B)" (proof (by congr)))
		(theorem F lcoArgsSet ((D S E class) (c set)) #"lcoArgs D S E -> lcoArgsOne D S E c" (use-all '(c1) '(c) 'lcoArgsC))
		(def F local lcoSpineOne ((M P L G K F T E Z H class)) wff #"lpc_names H L -> lpg_spine P M E Z (natv G) (natv K) (natv F) H (lpd_term T)")
		(def F local lcoSpine ((M P L G K F T E Z class) (dummy l set)) wff #"A. l lcoSpineOne M P L G K F T E Z l")
		(theorem F lcoSpineC ((M P L G K F T E Z H I class)) #"H = I -> (lcoSpineOne M P L G K F T E Z H <-> lcoSpineOne M P L G K F T E Z I)" (proof (by congr)))
		(theorem F lcoSpineSet ((M P L G K F T E Z class) (l set)) #"lcoSpine M P L G K F T E Z -> lcoSpineOne M P L G K F T E Z l" (use-all '(l1) '(l) 'lcoSpineC))
		(theorem F lcoSpineAt ((M P L G K F T E Z H class) (hh #"xSet H"))
			#"lcoSpine M P L G K F T E Z /\ lpc_names H L -> lpg_spine P M E Z (natv G) (natv K) (natv F) H (lpd_term T)"
			`(Lmpd anr (!! opsUse l1 (La1i hh) (mpbid (Lsyl lcoSpineC anr) (Lsyl lcoSpineSet ,(fst 'anl))))))
		(def F local lcoStep ((M P U L D S G K F N T B E Z class)) wff
			#"lpc_here P M U D N B S Z -> lpc_lambdas P M U /\ lcoSpine M P L G K F T E Z")
		(def F local lcoSteps ((U L D S G K F N T B E Z class) (dummy m p set)) wff #"A. m A. p lcoStep m p U L D S G K F N T B E Z")
		(theorem F lcoStepsAt ((U L D S G K F N T B E Z class) (bound m p set)) #"lcoSteps U L D S G K F N T B E Z -> lcoStep m p U L D S G K F N T B E Z"
			'(Lsyl (!! eal p) (!! eal m)))
		(def F local lcoRestWith ((U L D S G K F N T B E Z class)) wff #"lpc_within U D N /\ lcoSteps U L D S G K F N T B E Z")
		(def F local lcoRestDoes ((L D S G K F N T B E Z class) (dummy u set)) wff #"E. u lcoRestWith u L D S G K F N T B E Z")
		(def F local lcoRestAll ((L D S G K F N T B E class) (dummy z set)) wff #"A. z lcoRestDoes L D S G K F N T B E z")
		(theorem F lcoRestWithC ((U V L D S G K F N T B E Z class)) #"U = V -> (lcoRestWith U L D S G K F N T B E Z <-> lcoRestWith V L D S G K F N T B E Z)" (proof (by congr)))
		(theorem F lcoRestDoesC ((L D S G K F N T B E Z Y class)) #"Z = Y -> (lcoRestDoes L D S G K F N T B E Z <-> lcoRestDoes L D S G K F N T B E Y)" (proof (by congr)))
		(theorem F lcoRestAllSet ((L D S G K F N T B E class) (z set)) #"lcoRestAll L D S G K F N T B E -> lcoRestDoes L D S G K F N T B E z" (use-all '(z1) '(z) 'lcoRestDoesC))
		(theorem F lcoRestDoesIn ((U L D S G K F N T B E Z class) (hu #"xSet U")) #"lcoRestWith U L D S G K F N T B E Z -> lcoRestDoes L D S G K F N T B E Z"
			`(!! opsUse v1 (La1i hu) ,(ex '(v1) '(mpbird (Lsyl lcoRestWithC anr) anl))))
		(def F local lcoRestOf ((L D S G K F N T B E class)) wff #"lcoArgs D S E /\ lcoRestAll L D S G K F N T B E")
		(theorem F lcoRestOut ((L D S G K F N T B class) (bound e set)) #"lpc_rest L D S G K F N T B -> E. e lcoRestOf L D S G K F N T B e" 'Lid)
		(theorem F lcoRestOfC ((L D S G K F N T B E A class)) #"E = A -> (lcoRestOf L D S G K F N T B E <-> lcoRestOf L D S G K F N T B A)" (proof (by congr)))
		(theorem F lcoRestBack ((L D S G K F N T B class) (bound e set)) #"E. e lcoRestOf L D S G K F N T B e -> lpc_rest L D S G K F N T B" 'Lid)
		(theorem F lcoRestIn ((L D S G K F N T B E class) (he #"xSet E")) #"lcoRestOf L D S G K F N T B E -> lpc_rest L D S G K F N T B"
			`(!! opsUse e1 (La1i he) (Lsyl (!! lcoRestBack e1) ,(ex '(e1) '(mpbird (Lsyl lcoRestOfC anr) anl)))))

		# -- A group
		(def F local lcoNamed ((D S R class) (dummy c set)) wff #"A. c (lpn_binds S c -> sx_ind lt_exprRule (lt_isR c (lpd_datum D) R))")
		(def F local lcoNamedOne ((D S R C class)) wff #"lpn_binds S C -> sx_ind lt_exprRule (lt_isR C (lpd_datum D) R)")
		(theorem F lcoNamedC ((D S R A B class)) #"A = B -> (lcoNamedOne D S R A <-> lcoNamedOne D S R B)" (proof (by congr)))
		(theorem F lcoNamedSet ((D S R class) (c set)) #"lcoNamed D S R -> lcoNamedOne D S R c" (use-all '(c1) '(c) 'lcoNamedC))
		(theorem F lcoNamedAt ((D S R C class) (hc #"xSet C")) #"lcoNamed D S R /\ lpn_binds S C -> sx_ind lt_exprRule (lt_isR C (lpd_datum D) R)"
			`(Lmpd anr (!! opsUse c1 (La1i hc) (mpbid (Lsyl lcoNamedC anr) (Lsyl lcoNamedSet ,(fst 'anl))))))
		(def F local lcoHas ((U H D N L R Z class) (dummy m set)) wff #"A. m (lpc_agrees m U D N -> lpn_group m H (lpd_lams L) R Z)")
		(def F local lcoLams ((U D S N B Z class) (dummy m p set)) wff #"A. m A. p (lpc_here p m U D N B S Z -> lpc_lambdas p m U)")
		(def F local lcoGroupWith ((U H D S N L B R Z class)) wff #"(lpc_within U D N /\ lcoHas U H D N L R Z) /\ lcoLams U D S N B Z")
		(def F local lcoGroupDoes ((H D S N L B R Z class) (dummy u set)) wff #"E. u lcoGroupWith u H D S N L B R Z")
		(def F local lcoGroupAll ((H D S N L B R class) (dummy z set)) wff #"A. z lcoGroupDoes H D S N L B R z")
		(theorem F lcoHasAt ((U H D N L R Z class) (bound m set)) #"lcoHas U H D N L R Z -> lpc_agrees m U D N -> lpn_group m H (lpd_lams L) R Z" '(!! eal m))
		(theorem F lcoLamsAt ((U D S N B Z class) (bound m p set)) #"lcoLams U D S N B Z -> lpc_here p m U D N B S Z -> lpc_lambdas p m U" '(Lsyl (!! eal p) (!! eal m)))
		(theorem F lcoGroupDoesC ((H D S N L B R Z Y class)) #"Z = Y -> (lcoGroupDoes H D S N L B R Z <-> lcoGroupDoes H D S N L B R Y)" (proof (by congr)))
		(theorem F lcoGroupAllSet ((H D S N L B R class) (z set)) #"lcoGroupAll H D S N L B R -> lcoGroupDoes H D S N L B R z" (use-all '(z1) '(z) 'lcoGroupDoesC))
		(theorem F lcoGroupAllAt ((H D S N L B R Z class) (hz #"xSet Z")) #"lcoGroupAll H D S N L B R -> lcoGroupDoes H D S N L B R Z"
			'(!! opsUse z1 (La1i hz) (mpbid (Lsyl lcoGroupDoesC anr) (Lsyl lcoGroupAllSet anl))))
		(theorem F lcoGroupOut ((H D S N L B class) (bound t set)) #"lpc_group H D S N L B -> E. t ((lcoNamed D S t /\ lpn_keys H t) /\ lcoGroupAll H D S N L B t)" 'Lid)
		(theorem F lcoGroupWithC ((U V H D S N L B R Z class)) #"U = V -> (lcoGroupWith U H D S N L B R Z <-> lcoGroupWith V H D S N L B R Z)" (proof (by congr)))
		(theorem F lcoGroupDoesIn ((U H D S N L B R Z class) (hu #"xSet U")) #"lcoGroupWith U H D S N L B R Z -> lcoGroupDoes H D S N L B R Z"
			`(!! opsUse v1 (La1i hu) ,(ex '(v1) '(mpbird (Lsyl lcoGroupWithC anr) anl))))
		(def F local lcoGroupOf ((H D S N L B R class)) wff #"(lcoNamed D S R /\ lpn_keys H R) /\ lcoGroupAll H D S N L B R")
		(theorem F lcoGroupOfC ((H D S N L B R T class)) #"R = T -> (lcoGroupOf H D S N L B R <-> lcoGroupOf H D S N L B T)" (proof (by congr)))
		(theorem F lcoGroupBack ((H D S N L B class) (bound t set)) #"E. t lcoGroupOf H D S N L B t -> lpc_group H D S N L B" 'Lid)
		(theorem F lcoGroupIn ((H D S N L B R class) (hr #"xSet R")) #"lcoGroupOf H D S N L B R -> lpc_group H D S N L B"
			`(!! opsUse t1 (La1i hr) (Lsyl (!! lcoGroupBack t1) ,(ex '(t1) '(mpbird (Lsyl lcoGroupOfC anr) anl)))))

		# -- The forms of a program
		(def F local lcoTops ((D S E class) (dummy c set)) wff #"A. c (lpn_binds S c -> sx_ind lt_formsRule (pr c (pr (lpd_datum D) E)))")
		(def F local lcoTopsOne ((D S E C class)) wff #"lpn_binds S C -> sx_ind lt_formsRule (pr C (pr (lpd_datum D) E))")
		(theorem F lcoTopsC ((D S E A B class)) #"A = B -> (lcoTopsOne D S E A <-> lcoTopsOne D S E B)" (proof (by congr)))
		(theorem F lcoTopsSet ((D S E class) (c set)) #"lcoTops D S E -> lcoTopsOne D S E c" (use-all '(c1) '(c) 'lcoTopsC))
		(theorem F lcoTopsAt ((D S E C class) (hc #"xSet C")) #"lcoTops D S E /\ lpn_binds S C -> sx_ind lt_formsRule (pr C (pr (lpd_datum D) E))"
			`(Lmpd anr (!! opsUse c1 (La1i hc) (mpbid (Lsyl lcoTopsC anr) (Lsyl lcoTopsSet ,(fst 'anl))))))
		(def F local lcoTopRun ((M P U D S G K F N T B E Z class)) wff
			#"lpc_here P M U D N B S Z /\ lpn_sys M S Z -> lpc_lambdas P M U /\ lpg_expr P M E Z (natv G) (natv K) (natv F) (lpd_term T)")
		(def F local lcoTopRuns ((U D S G K F N T B E Z class) (dummy m p set)) wff #"A. m A. p lcoTopRun m p U D S G K F N T B E Z")
		(theorem F lcoTopRunsAt ((U D S G K F N T B E Z class) (bound m p set)) #"lcoTopRuns U D S G K F N T B E Z -> lcoTopRun m p U D S G K F N T B E Z" '(Lsyl (!! eal p) (!! eal m)))
		(def F local lcoTopWith ((U D S G K F N T B E Z class)) wff #"lpc_within U D N /\ lcoTopRuns U D S G K F N T B E Z")
		(def F local lcoTopDoes ((D S G K F N T B E Z class) (dummy u set)) wff #"E. u lcoTopWith u D S G K F N T B E Z")
		(def F local lcoTopAll ((D S G K F N T B E class) (dummy z set)) wff #"A. z lcoTopDoes D S G K F N T B E z")
		(theorem F lcoTopDoesC ((D S G K F N T B E Z Y class)) #"Z = Y -> (lcoTopDoes D S G K F N T B E Z <-> lcoTopDoes D S G K F N T B E Y)" (proof (by congr)))
		(theorem F lcoTopAllSet ((D S G K F N T B E class) (z set)) #"lcoTopAll D S G K F N T B E -> lcoTopDoes D S G K F N T B E z" (use-all '(z1) '(z) 'lcoTopDoesC))
		(theorem F lcoTopAllAt ((D S G K F N T B E Z class) (hz #"xSet Z")) #"lcoTopAll D S G K F N T B E -> lcoTopDoes D S G K F N T B E Z"
			'(!! opsUse z1 (La1i hz) (mpbid (Lsyl lcoTopDoesC anr) (Lsyl lcoTopAllSet anl))))
		(theorem F lcoTopWithC ((U V D S G K F N T B E Z class)) #"U = V -> (lcoTopWith U D S G K F N T B E Z <-> lcoTopWith V D S G K F N T B E Z)" (proof (by congr)))
		(theorem F lcoTopDoesIn ((U D S G K F N T B E Z class) (hu #"xSet U")) #"lcoTopWith U D S G K F N T B E Z -> lcoTopDoes D S G K F N T B E Z"
			`(!! opsUse v1 (La1i hu) ,(ex '(v1) '(mpbird (Lsyl lcoTopWithC anr) anl))))
		(def F local lcoFormsOf ((D S G K F N T B E class)) wff #"lcoTops D S E /\ lcoTopAll D S G K F N T B E")
		(theorem F lcoFormsOut ((D S G K F N T B class) (bound e set)) #"lpc_forms D S G K F N T B -> E. e lcoFormsOf D S G K F N T B e" 'Lid)
		(theorem F lcoFormsOfC ((D S G K F N T B E A class)) #"E = A -> (lcoFormsOf D S G K F N T B E <-> lcoFormsOf D S G K F N T B A)" (proof (by congr)))
		(theorem F lcoFormsBack ((D S G K F N T B class) (bound e set)) #"E. e lcoFormsOf D S G K F N T B e -> lpc_forms D S G K F N T B" 'Lid)
		(theorem F lcoFormsIn ((D S G K F N T B E class) (he #"xSet E")) #"lcoFormsOf D S G K F N T B E -> lpc_forms D S G K F N T B"
			`(!! opsUse e1 (La1i he) (Lsyl (!! lcoFormsBack e1) ,(ex '(e1) '(mpbird (Lsyl lcoFormsOfC anr) anl)))))

		# -- The parameters of a lambda
		(def F local lcoBind ((L T S C class)) wff #"lpn_binds S C -> lpn_binds (sx_Cons L S) (lt_both C T)")
		(def F local lcoBinds ((L T S class) (dummy c set)) wff #"A. c lcoBind L T S c")
		(def F local lcoScope ((L Q S M Z class)) wff
			#"(lpn_scope M S Z -> lpn_scope M (sx_Cons L S) (lpr_args Q Z)) /\ (lpn_sys M S Z -> lpn_sys M (sx_Cons L S) (lpr_args Q Z))")
		(def F local lcoScopes ((L Q S class) (dummy m z set)) wff #"A. m A. z lcoScope L Q S m z")
		(def F local lcoFrame ((L Q T S class)) wff #"lpn_isScope S -> lcoBinds L T S /\ lcoScopes L Q S")
		(def F local lcoFrames ((L Q T class) (dummy s set)) wff #"A. s lcoFrame L Q T s")
		(theorem F lcoBindC ((L T S C E class)) #"C = E -> (lcoBind L T S C <-> lcoBind L T S E)" (proof (by congr)))
		(theorem F lcoScopeC ((L Q S M Z N Y class)) #"M = N /\ Z = Y -> (lcoScope L Q S M Z <-> lcoScope L Q S N Y)" (proof (by congr)))
		(theorem F lcoFrameC ((L Q T S E class)) #"S = E -> (lcoFrame L Q T S <-> lcoFrame L Q T E)" (proof (by congr)))
		(theorem F lcoBindsAt ((L T S class) (c set)) #"lcoBinds L T S -> lcoBind L T S c" (use-all '(c1) '(c) 'lcoBindC))
		(theorem F lcoScopesAt ((L Q S class) (m z set)) #"lcoScopes L Q S -> lcoScope L Q S m z" (use-all '(m1 z1) '(m z) 'lcoScopeC))
		(theorem F lcoFramesSet ((L Q T class) (s set)) #"lcoFrames L Q T -> lcoFrame L Q T s" (use-all '(s1) '(s) 'lcoFrameC))
		(theorem F lcoFramesAt ((L Q T S class)) #"lcoFrames L Q T /\ lpn_isScope S -> lcoBinds L T S /\ lcoScopes L Q S"
			'(Lmpd anr (!! opsUse s1 (Lsyl sx_indSet anr) (mpbid (Lsyl lcoFrameC anr) (Lsyl lcoFramesSet (Lsyl anl anl))))))
		(theorem F lcoParams ((D L class) (bound q t set))
			#"sx_isLDatum D /\ lps_names D sx_Nil = sx_Some L -> E. q E. t ((lt_params (lpd_datum D) q t /\ lpg_arity q (natv (list_len L))) /\ lcoFrames L q t)"
			(with-dummies (s1 c1 m1 z1) 'lpn_params))))
