# The codes of the expressions that are 1 op: constants, variables and primitives
(define-library (frontend lisp push atoms)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp push ops) use-all)
		(prefix (only (frontend lisp push splits) F) frontend/lisp/push/splits:)
		(prefix (only (frontend lisp push builds) F) frontend/lisp/push/builds:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/atoms"))
		(import-unit F frontend/lisp/push/splits:F)
		(import-unit F frontend/lisp/push/builds:F)
		(define (mp* lemma . ps) (fold (λ (acc p) `(Lmpd ,p ,acc)) `(La1i ,lemma) ps))
		# without lambdas nothing is asked
		(theorem F lpaNoneWithin ((U D N class) (bound b w set)) #"U = mz -> lpc_within U D N"
			'(!! iald b (!! iald w (exp (Lsyl xNone Lid)))))
		(theorem F lpaNoLambdas ((P M U class) (bound b u set)) #"U = mz -> lpc_lambdas P M U"
			(with-dummies (n1 q1 e1 s1 j1) '(!! iald b (!! iald u (exp (Lsyl xNone Lid))))))

		(def F local lpcTyped ((D S G K F N class)) wff
			#"(sx_isLDatum D /\ lpn_isScope S) /\ ((sx_isNat G /\ sx_isNat K) /\ (sx_isNat F /\ sx_isNat N))")
		(define (field x p)
			(case x
				((datum) (fst (fst p))) ((scope) (snd (fst p))) ((g) (fst (fst (snd p)))) ((k) (snd (fst (snd p)))) ((f) (fst (snd (snd p)))) (else (snd (snd (snd p))))))
		(define (is-set p) `(Lsyl sx_indSet ,p))

		# -- The code of the op `O`
		(def F local lpaOpCode ((O K F T B class)) wff
			#"(O = sx_Some (sx_arg1 O) /\ sx_isLOp (sx_arg1 O)) /\ (T = sx_ltLet F (sx_arg1 O) (sx_ltReturn K F) /\ B = sx_Nil)")
		(theorem F lpaOpCodeOf ((D S G K F N T B class))
			#"lpcTyped D S G K F N /\ lps_let F (lps_simple D S G) (sx_lCode (sx_ltReturn K F) sx_Nil) = sx_lCode T B -> lpaOpCode (lps_simple D S G) K F T B"
			(let* ((let-of '(Lsyl lpvLet anr)) (is (snd let-of))
					(some `(Lsyl lpvSome (iand ,(mp* 'lps_simpleTy (field 'datum 'anl) (field 'scope 'anl) (field 'g 'anl)) ,(fst (fst let-of))))))
				`(iand (iand ,(fst some) (Lsyl sx_isLOp_elE ,(snd some)))
					(iand ,(tr (fst is) (mp* 'sx_ltLet_eq refl refl '(La1i sx_arg1Node))) ,(tr (snd is) '(La1i sx_arg2Node))))))
		(theorem F lpaTermC ((T R class)) #"T = R -> lpd_term T = lpd_term R" (proof (by congr)))
		(theorem F lpaLetC ((X F J K class)) #"J = K -> yb_let X F J = yb_let X F K" (proof (by congr)))
		(theorem F lpaOpTerm ((O K F T B class))
			#"(sx_isNat K /\ sx_isNat F) /\ lpaOpCode O K F T B -> lpd_term T = yb_let (natv F) (lpd_op (sx_arg1 O)) (ll_return (natv K) (natv F))"
			(let ((k (fst 'anl)) (f (snd 'anl)))
				(tr `(Lsyl lpaTermC ,(fst (snd 'anr)))
					(tr (mp* 'lpd_termLet f (snd (fst 'anr)) (mp* 'sx_isLTerm_ltReturn k f))
						`(Lsyl lpaLetC ,(mp* 'lpd_termReturn k f))))))
		# a good body, for all scopes and lambdas
		(def F local lpaAt ((M Z S G O E class)) wff #"lpn_scope M S Z -> lpg_op M Z E (natv G) (lpd_op O)")
		(theorem F lpaAtC ((M Z L Y S G O E class)) #"M = L /\ Z = Y -> (lpaAt M Z S G O E <-> lpaAt L Y S G O E)" (proof (by congr)))
		(def F local lpaAll ((S G O E class) (dummy m z set)) wff #"A. m A. z lpaAt m z S G O E")
		(theorem F lpaAllAt ((S G O E class) (m z set)) #"lpaAll S G O E -> lpaAt m z S G O E" (use-all '(m1 z1) '(m z) 'lpaAtC))
		(def F local lpaMeans ((S D E class) (dummy c set)) wff #"~ lt_isLam E /\ A. c (lpn_binds S c -> lt_expr c (lpd_datum D) E)")
		(theorem F lpaSimple ((D S G O class) (bound e set))
			#"((sx_isLDatum D /\ lpn_isScope S) /\ sx_isNat G) /\ (lps_simple__p D = sx_True /\ lps_simple D S G = sx_Some O) -> E. e (lpaMeans S D e /\ lpaAll S G O e)"
			(with-dummies (m1 z1 c1) 'lpn_simple))
		(theorem F lpaExprC ((P M E S G K F I J class)) #"I = J -> (lpg_expr P M E S G K F I <-> lpg_expr P M E S G K F J)" (proof (by congr)))
		(theorem F lpaExprOf ((D S G K F N T B class))
			#"lpcTyped D S G K F N /\ (lps_simple__p D = sx_True /\ lps_let F (lps_simple D S G) (sx_lCode (sx_ltReturn K F) sx_Nil) = sx_lCode T B) -> lpc_expr D S G K F N T B"
			(let* ((code `(Lsyl lpaOpCodeOf (iand anl ,(snd 'anr))))
					(simple `(Lsyl lpaSimple (iand (iand ,(fst 'anl) ,(field 'g 'anl)) (iand ,(fst 'anr) ,(fst (fst code))))))
					(term `(Lsyl lpaOpTerm (iand (iand ,(field 'k 'anl) ,(field 'f 'anl)) ,code)))
					(op `(Lmpd ,(snd (at 3 3)) (Lsyl lpaAllAt ,(snd (at 3 1)))))
					(body `(mpbird (Lsyl lpaExprC ,(downs 3 term)) (Lsyl (lpbOpAt xSetS xSetS sxd_natvSet sxd_natvSet sxd_natvSet lpnOpSet) ,op))))
				(with-dummies (d1 d2 d3 d4 d5 d6 d7)
					(open simple
						`((e1)
							(Lsyl (!! iex e1)
								(iand (iand ,(snd (fst 'anr)) (exp (sylc absurd ,(down (fst (fst 'anr))) anr)))
									(!! iald z1
										(!! xPut v1 ,(tset 0)
											(iand (Lsyl lpaNoneWithin anr)
												(!! iald m1 (!! iald p1 (exp (iand (Lsyl lpaNoLambdas ,(at 2 1)) ,body))))))))))))))
		# a datum that is no pair
		(theorem F lpaNoPair ((D class)) #"~ sx_head D = sym_ldPair -> lps_simple__p D = sx_True" 'ws_ifF)
		(theorem F lpaAtom ((D S G K F N T B class))
			#"lpcTyped D S G K F N /\ (~ sx_head D = sym_ldPair /\ lps_code sx_lmExpr D S G K F N = sx_lCode T B) -> lpc_expr D S G K F N T B"
			(let ((sets (map (λ (x) (is-set (field x 'anl))) '(datum scope g k f n))))
				`(Lsyl lpaExprOf
					(iand anl
						(iand (Lsyl lpaNoPair ,(fst 'anr))
							,(tr (sym (apply mp* (cons 'lpq_atom (append sets (list `(Lsyl sx_isLDatumSized ,(field 'datum 'anl)) (fst 'anr)))))) (snd 'anr)))))))
		# a list whose first word is no form of an expression: a quoted datum
		(theorem F lpaQuote ((A R S G K F N T B class))
			#"lpcTyped (sx_ldPair A R) S G K F N /\ ((lps_way sx_lmExpr A = sx_lyBad /\ lps_simple__p (sx_ldPair A R) = sx_True) /\ ((xSet A /\ xSet R) /\ lps_code sx_lmExpr (sx_ldPair A R) S G K F N = sx_lCode T B)) -> lpc_expr (sx_ldPair A R) S G K F N T B"
			(let ((sets (map (λ (x) (is-set (field x 'anl))) '(scope g k f n))) (simple (snd (fst 'anr))) (d (fst (snd 'anr))))
				`(Lsyl lpaExprOf
					(iand anl
						(iand ,simple
							,(tr (sym (apply mp* (append (list 'lpq_quote '(La1i sx_lmExpr_set) (fst d) (snd d)) sets
												(list `(Lsyl sx_isLDatumSized ,(field 'datum 'anl)) (fst (fst 'anr)) simple))))
									(snd (snd 'anr))))))))))
