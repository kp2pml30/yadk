# The code of a call whose operands are 1 op each: a name for each value, then `ll_apply` with these names
(define-library (frontend lisp push operands)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp push opens) field mp* typed)
		(prefix (only (frontend lisp push opens) F) frontend/lisp/push/opens:)
		(prefix (only (frontend lisp push orders) F) frontend/lisp/push/orders:)
		(prefix (only (frontend lisp push means) F) frontend/lisp/push/means:))
	(export F know)
	(begin
		(define F (unit "frontend/lisp/push/operands"))
		(import-unit F frontend/lisp/push/opens:F)
		(import-unit F frontend/lisp/push/orders:F)
		(import-unit F frontend/lisp/push/means:F)
		(define (is-set p) `(Lsyl sx_indSet ,p))
		(theorem F lcvSpineC ((P M E S G K F L I J class)) #"I = J -> (lpg_spine P M E S G K F L I <-> lpg_spine P M E S G K F L J)" (proof (by congr)))

		# -- No operand is left: the call
		(def F local lcvEnd ((L S G K F N T B class)) wff
			#"(lpcTyped sx_ldNil S G K F N /\ sx_isList sxt_Nat L) /\ lps_code (sx_lmRest L) sx_ldNil S G K F N = sx_lCode T B")
		(define end-l '(Lsyl anr anl))
		(define (end-is x) (field x '(Lsyl anl anl)))
		(theorem F lcvEndCode ((L S G K F N T B class))
			#"lcvEnd L S G K F N T B -> (L = sx_Cons (sx_arg1 L) (sx_arg2 L) /\ (sx_isNat (sx_arg1 L) /\ sx_isList sxt_Nat (sx_arg2 L))) /\ (T = sx_ltApply (sx_arg1 L) (sx_arg2 L) K /\ B = sx_Nil)"
			(let* ((eq (apply mp* (ilist 'lpq_restEnd (is-set end-l) (append (map (λ (x) (is-set (end-is x))) '(scope g k f n)) '((La1i (ax_mp sx_isLDatum_ldNil sx_isLDatumSized)))))))
					(call `(Lsyl lpvCall ,(tr (sym eq) 'anr))) (whole `(Lmpd ,(fst call) (Lsyl lcgWholeAll ,end-l))))
				`(iand
					(iand ,whole
						,(cases* `(Lsyl sx_isListInv ,end-l)
							`(sylc absurd (La1i ,(sx-sym-ne 'Nil 'Cons)) ,(tr (sym (tr '(Lsyl sx_headEq anr) '(La1i sx_headNode))) (down (fst call))))
							`(iand (Lsyl sx_isNat_elE ,(fst (snd 'anr))) ,(snd (snd 'anr)))))
					,(snd call))))
		(theorem F lcvEndRun ((L S G K F N T B M P class) (l z set))
			#"lcvEnd L S G K F N T B /\ lpc_names l L -> lpg_spine P M lm_end z (natv G) (natv K) (natv F) l (lpd_term T)"
			(let* ((code '(Lsyl lcvEndCode anl)) (l (fst code)) (first (fst (snd l))) (others (snd (snd l)))
					(term (tr `(Lsyl lpaTermC ,(fst (snd code))) (mp* 'lpd_termApply first others (down (end-is 'k))))))
				`(mpbird (Lsyl lcvSpineC ,term)
					(Lsyl (lpbEndAt xSetS sxd_natvSet sxd_natvSet sxd_natvSet xSetS sxd_natvSet lcgListSet)
						(mpbid (Lsyl lpqOrderC (iand ,refl (iand ,refl ,(tr `(Lsyl lcgListC ,(fst l)) (mp* 'lpd_listCons first others)))))
							(Lsyl lcgOrder (iand anr (Lsyl anr (Lsyl anl anl)))))))))
		(theorem F lcvRestEnd ((L S G K F N T B class)) #"lcvEnd L S G K F N T B -> lpc_rest L sx_ldNil S G K F N T B"
			`(Lsyl (lcoRestIn ,(tset '(6 . 0)))
				(iand
					(!! iald c1 (La1i (La1i (ax_mp lpd_datumNil (lpmEndAt xSetS sxd_trSet)))))
					(!! iald z1 (Lsyl (lcoRestDoesIn (xSetN pZeroNat))
						(iand (La1i (ax_mp mEqId (!! lpaNoneWithin b1 w1)))
							(!! iald m1 (!! iald p1 (exp (iand (La1i (ax_mp mEqId (!! lpaNoLambdas b1 u1)))
								(!! iald l1 (exp (Lsyl lcvEndRun (iand (Lsyl anl anl) anr))))))))))))))

		# -- 1 operand more, for each way to read a list as operands
		(def F local lcvMore ((L F class)) class #"list_append L (sx_Cons F sx_Nil)")
		(def F local lcvInner ((R L S G K F N class)) class #"lps_code (sx_lmRest (lcvMore L F)) R S G K (nat_inc F) N")
		(def F local lcvKnow ((M A R L S G K F N T B class)) wff
			(str #"((lpcTyped (sx_ldPair A R) S G K F N /\ (sx_isLDatum A /\ sx_isLDatum R)) /\ sx_isList sxt_Nat L) /\ "
				#"(((sx_isLMode M /\ lps_way M A = sx_lyOperands L) /\ lps_simple__p A = sx_True) /\ lps_code M (sx_ldPair A R) S G K F N = sx_lCode T B)"))
		# the facts of `lcvKnow`, from a proof P of it
		(define (know x p)
			(case x
				((a) (fst (snd (fst (fst p))))) ((r) (snd (snd (fst (fst p))))) ((l) (snd (fst p))) ((mode) (fst (fst (fst (snd p)))))
				((way) (snd (fst (fst (snd p))))) ((simple) (snd (fst (snd p)))) ((code) (snd (snd p)))
				(else (field x (fst (fst (fst p)))))))
		(theorem F lcvMoreTy ((L F class)) #"sx_isList sxt_Nat L /\ sx_isNat F -> sx_isList sxt_Nat (lcvMore L F)"
			(mp* 'list_appendTy 'anl (mp* 'sx_isList_Cons '(Lsyl sx_isNat_el anr) '(La1i sx_isList_Nil)) '(La1i sxt_NatSized)))
		(theorem F lcvTyped ((M A R L S G K F N T B class)) #"lcvKnow M A R L S G K F N T B -> lpcTyped R S G K (nat_inc F) N /\ sx_isList sxt_Nat (lcvMore L F)"
			`(iand ,(typed (know 'r 'Lid) (know 'scope 'Lid) (know 'g 'Lid) (know 'k 'Lid) `(Lsyl nat_incTy ,(know 'f 'Lid)) (know 'n 'Lid))
				(Lsyl lcvMoreTy (iand ,(know 'l 'Lid) ,(know 'f 'Lid)))))
		(def F local lcvCode ((F T B O Y class)) wff
			(str #"(O = sx_Some (sx_arg1 O) /\ sx_isLOp (sx_arg1 O)) /\ "
				#"((Y = sx_lCode (sx_arg1 Y) (sx_arg2 Y) /\ (sx_isLTerm (sx_arg1 Y) /\ sx_isList sxt_LBlock (sx_arg2 Y))) /\ (T = sx_ltLet F (sx_arg1 O) (sx_arg1 Y) /\ B = sx_arg2 Y))"))
		(theorem F lcvCodeOf ((M A R L S G K F N T B class)) #"lcvKnow M A R L S G K F N T B -> lcvCode F T B (lps_simple A S G) (lcvInner R L S G K F N)"
			(let* ((set (λ (x) (is-set (know x 'Lid)))) (ty '(Lsyl lcvTyped Lid))
					(eq (apply mp* (cons 'lpq_operandOp (append (map set '(mode a r l scope g k f n)) (list `(Lsyl sx_isLDatumSized ,(know 'datum 'Lid)) (know 'way 'Lid) (know 'simple 'Lid))))))
					(split `(Lsyl lpvLet ,(tr (sym eq) (know 'code 'Lid))))
					(some `(Lsyl lpvSome (iand ,(mp* 'lps_simpleTy (know 'a 'Lid) (know 'scope 'Lid) (know 'g 'Lid)) ,(fst (fst split)))))
					(inner (apply mp* (ilist 'lps_codeTy (mp* 'sx_isLMode_lmRest (snd ty)) (map (λ (x) (field x (fst ty))) '(datum scope g k f n))))))
				`(iand (iand ,(fst some) (Lsyl sx_isLOp_elE ,(snd some))) (iand (Lsyl lpvCode (iand ,inner ,(snd (fst split)))) ,(snd split)))))
		(theorem F lcvNums ((N A R X class))
			#"((pNat N /\ (pNat A /\ pNat R)) /\ X = pAdd u2 (pAdd A R)) -> ~ paLT N N /\ ~ paLT (pAdd N X) (pAdd N R)"
			(proof (by lia :cert (#false ((0 -1))))))
		(theorem F lcvSub ((M A R L S G K F N T B class)) #"lcvKnow M A R L S G K F N T B -> ljSub R N (sx_ldPair A R) N"
			(let* ((n (know 'n 'Lid)) (size (λ (x) `(Lsyl natvNat (Lsyl lps_sizeTy ,(know x 'Lid))))))
				`(Lsyl (!! ljSubOf b1)
					(iand (iand (iand ,(know 'r 'Lid) ,n) (iand ,(know 'datum 'Lid) ,n))
						(Lsyl lcvNums (iand (iand (Lsyl natvNat ,n) (iand ,(size 'a) ,(size 'r))) (Lsyl ljPair (iand ,(know 'a 'Lid) ,(know 'r 'Lid)))))))))
		(theorem F lcvTerm ((M A R L S G K F N T B class))
			#"lcvKnow M A R L S G K F N T B -> lpd_term T = yb_let (natv F) (lpd_op (sx_arg1 (lps_simple A S G))) (lpd_term (sx_arg1 (lcvInner R L S G K F N)))"
			(let ((code '(Lsyl lcvCodeOf Lid)))
				(tr `(Lsyl lpaTermC ,(fst (snd (snd code)))) (mp* 'lpd_termLet (know 'f 'Lid) (snd (fst code)) (fst (snd (fst (snd code))))))))
		(theorem F lcvNames ((L F class) (l set)) #"(sx_isList sxt_Nat L /\ sx_isNat F) /\ lpc_names l L -> lpc_names (pr l (natv F)) (lcvMore L F)"
			`(Lmpd (iand ,(snd 'anl) anr)
				,(gets 0 `((a1 ,(is-set (fst 'anl))) (x1 ,(is-set (snd 'anl))))
					`(mpbid (Lsyl lcgMoreC (iand ,refl (iand ,(at 2 1) ,(at 2 2)))) (La1i lcgMore)))))
		(def F local lcvRests ((W R L S G K F N E Z class)) wff
			#"lcoRestWith W (lcvMore L F) R S G K (nat_inc F) N (sx_arg1 (lcvInner R L S G K F N)) (sx_arg2 (lcvInner R L S G K F N)) E Z")
		(theorem F lcvRun ((M A R L S G K F N T B class) (bound m p set) (a e z w set))
			#"(lcvKnow M A R L S G K F N T B /\ lpaAll S G (sx_arg1 (lps_simple A S G)) a) /\ lcvRests w R L S G K F N e z -> lcoStep m p w L (sx_ldPair A R) S G K F N T B (lm_arg a e) z"
			(let* ((h '(Lsyl anl (Lsyl anl anl))) (here '(Lsyl ljHere anr)) (scope (snd here))
					(agrees `(Lsyl (!! ljAgreesSub b1 w1) (iand ,(fst (fst here)) (Lsyl lcvSub ,h))))
					(blocks `(mpbid (Lsyl ljBlocksC (Lsyl anr (Lsyl anr (Lsyl anr (Lsyl lcvCodeOf ,h))))) ,(snd (fst here))))
					(run `(Lmpd (Lsyl ljHereIn (iand (iand ,agrees ,blocks) ,scope)) (Lsyl (!! lcoStepsAt m p) (Lsyl anr (Lsyl anr anl)))))
					(op `(Lmpd ,scope (Lsyl lpaAllAt (Lsyl anr (Lsyl anl anl)))))
					(names `(Lsyl lcvNames (iand (iand ,(know 'l (down h)) ,(know 'f (down h))) anr))))
				`(exp (iand ,(fst run)
					(!! iald l1 (exp (mpbird (Lsyl lcvSpineC (Lsyl lcvTerm ,(down h)))
						(Lsyl (lpbArgAt xSetS xSetS xSetS sxd_natvSet sxd_natvSet sxd_natvSet xSetS lpnOpSet sxd_natvSet sxd_trSet)
							(iand (iand ,(down op) (Lsyl sxa_incV ,(know 'f (down h)))) (Lsyl (lcoSpineAt (xSetP xSetS sxd_natvSet)) (iand ,(down (snd run)) ,names)))))))))))
		(theorem F lcvMeans ((A R S class) (a e set))
			#"(sx_isLDatum A /\ sx_isLDatum R) /\ (lcoMeans A S a /\ lcoArgs R S e) -> lcoArgs (sx_ldPair A R) S (lm_arg a e)"
			`(!! iald c1 (exp (Lsyl (lpmArgAt xSetS sxd_trSet sxd_trSet xSetS xSetS sxd_trSet)
				(iand ,(mp* 'lpd_datumPair (fst (fst 'anl)) (snd (fst 'anl)))
					(iand (Lmpd anr (Lsyl lcoMeansSet ,(fst (snd 'anl)))) (Lmpd anr (Lsyl lcoArgsSet ,(snd (snd 'anl))))))))))
		(def F local lcvAlls ((R L S G K F N E class)) wff
			#"lcoRestAll (lcvMore L F) R S G K (nat_inc F) N (sx_arg1 (lcvInner R L S G K F N)) (sx_arg2 (lcvInner R L S G K F N)) E")
		(theorem F lcvAllOf ((M A R L S G K F N T B class) (a e set) (bound z set))
			#"(lcvKnow M A R L S G K F N T B /\ lpaAll S G (sx_arg1 (lps_simple A S G)) a) /\ lcvAlls R L S G K F N e -> lcoRestAll L (sx_ldPair A R) S G K F N T B (lm_arg a e)"
			`(!! iald z
				,(open `(Lsyl lcoRestAllSet anr)
					(list '(w1)
						(let ((given `(iand ,(fst 'anl) anr)))
							`(Lsyl (lcoRestDoesIn xSetS)
								(iand (Lsyl (!! ljWithinSub b1 x1) (iand ,(fst 'anr) (Lsyl lcvSub ,(fst (fst 'anl)))))
									(!! iald m1 (!! iald p1 (Lsyl (!! lcvRun m1 p1) ,given))))))))))
		(theorem F lcvMeansOf ((S D E class)) #"lpaMeans S D E -> lcoMeans D S E" (with-dummies (c1) 'anr))
		(theorem F lcvArg ((M A R L S G K F N T B class))
			#"lcvKnow M A R L S G K F N T B /\ lpc_good R -> lpc_rest L (sx_ldPair A R) S G K F N T B"
			(let* ((code '(Lsyl lcvCodeOf anl))
					(simple `(Lsyl (!! lpaSimple a1) (iand (iand (iand ,(know 'a 'anl) ,(know 'scope 'anl)) ,(know 'g 'anl)) (iand ,(know 'simple 'anl) ,(fst (fst code))))))
					(rest `(Lsyl lcoRest (iand ,(fst '(Lsyl lcvTyped anl)) (iand anr (iand ,(snd '(Lsyl lcvTyped anl)) ,(fst (fst (snd code)))))))) (h (fst (up 2))))
				(open simple
					(list '(a1)
						(open `(Lsyl (!! lcoRestOut e1) ,(down rest))
							(list '(e1)
								`(Lsyl (lcoRestIn ,(tset '(7 a1 . e1)))
									(iand (Lsyl lcvMeans (iand (iand ,(know 'a h) ,(know 'r h)) (iand (Lsyl lcvMeansOf ,(fst (at 2 1))) ,(fst 'anr))))
										(Lsyl (!! lcvAllOf z1) (iand (iand ,h ,(snd (at 2 1))) ,(snd 'anr)))))))))))

		# -- The call itself: operands behind no value
		(theorem F lcvNotLam ((Q wff) (e set)) #"lt_isLam (lm_call e) -> Q" (proof (by decide)))
		(theorem F lcvCallMeans ((A R S class) (e set))
			#"((sx_isLDatum A /\ sx_isLDatum R) /\ lps_word A = sx_lwNone) /\ lcoArgs (sx_ldPair A R) S e -> lcoMeans (sx_ldPair A R) S (lm_call e)"
			`(!! iald c1 (exp (Lsyl (lpmCallAt xSetS sxd_trSet sxd_trSet xSetS sxd_trSet)
				(iand (iand (mpbid ,(fst `(Lsyl lpn_word ,(fst (fst (fst 'anl))))) ,(snd (fst 'anl)))
						,(mp* 'lpd_datumPair (fst (fst (fst 'anl))) (snd (fst (fst 'anl)))))
					(Lmpd anr (Lsyl lcoArgsSet ,(snd 'anl))))))))
		(theorem F lcvCallRun ((D S G K F N T B class) (bound m p set) (e z w set))
			#"lcoRestWith w sx_Nil D S G K F N T B e z -> lcoRun m p w D S G K F N T B (lm_call e) z"
			(let ((run '(Lmpd anr (Lsyl (!! lcoStepsAt m p) (Lsyl anr anl)))))
				`(exp (iand ,(fst run)
					(Lsyl (lpbCallAt xSetS xSetS sxd_natvSet sxd_natvSet sxd_natvSet sxd_trSet) (Lsyl (lcoSpineAt (xSetN pZeroNat)) (iand ,(snd run) (La1i lcgNone))))))))
		(theorem F lcvCallAll ((D S G K F N T B class) (e set) (bound z set)) #"lcoRestAll sx_Nil D S G K F N T B e -> lcoAll D S G K F N T B (lm_call e)"
			`(!! iald z
				,(open '(Lsyl lcoRestAllSet Lid)
					(list '(w1) `(Lsyl (lcoDoesIn xSetS) (iand ,(fst 'anr) (!! iald m1 (!! iald p1 (Lsyl (!! lcvCallRun m1 p1) anr)))))))))
		(theorem F lcvCall ((A R S G K F N T B class))
			#"((sx_isLDatum A /\ sx_isLDatum R) /\ lps_word A = sx_lwNone) /\ lpc_rest sx_Nil (sx_ldPair A R) S G K F N T B -> lpc_expr (sx_ldPair A R) S G K F N T B"
			(open '(Lsyl (!! lcoRestOut e1) anr)
				(list '(e1)
					`(Lsyl (lcoExprIn ,(tset '(5 . e1)))
						(iand (iand (Lsyl lcvCallMeans (iand ,(fst 'anl) ,(fst 'anr))) (La1i lcvNotLam)) (Lsyl (!! lcvCallAll z1) ,(snd 'anr)))))))
		(theorem F lcvSimpleCall ((A R S G K F N T B class))
			#"(lcvKnow sx_lmExpr A R sx_Nil S G K F N T B /\ lps_word A = sx_lwNone) /\ lpc_good R -> lpc_expr (sx_ldPair A R) S G K F N T B"
			`(Lsyl lcvCall (iand (iand (iand ,(know 'a (fst 'anl)) ,(know 'r (fst 'anl))) ,(snd 'anl)) (Lsyl lcvArg (iand ,(fst 'anl) anr)))))))
