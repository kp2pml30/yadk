# The value of a form as the 1 operand of a call, whose procedure F already has its name
(define-library (frontend lisp push lets)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof eval) equation)
		(only (bootstrap sx-compiler decode bridge) sxb-lit sxb-isnat)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp push opens) field mp* typed)
		(prefix (only (frontend lisp push frames) F) frontend/lisp/push/frames:)
		(prefix (only (frontend lisp push tops) F) frontend/lisp/push/tops:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/lets"))
		(import-unit F frontend/lisp/push/frames:F)
		(import-unit F frontend/lisp/push/tops:F)
		(define (is-set p) `(Lsyl sx_indSet ,p))
		(define (nat-ty n) `(La1i ,(sxb-isnat n)))
		(define nil '(La1i sx_isList_Nil))
		(define (nats-ty h l) (mp* 'sx_isList_Cons `(Lsyl sx_isNat_el ,h) l))
		(define (nats-sized l) `(Lsyl (ax_mp sxt_NatSized sx_isListSized) ,l))
		(define no-datum '(La1i sx_isLDatum_ldNil))

		# -- The names of the values
		(def F local lcxOne ((F class)) class #"sx_Cons F sx_Nil")
		(def F local lcxTwo ((F class)) class #"sx_Cons F (sx_Cons (nat_inc F) sx_Nil)")
		(theorem F lcxOneTy ((F class)) #"sx_isNat F -> sx_isList sxt_Nat (lcxOne F)" (nats-ty 'Lid nil))
		(theorem F lcxTwoIs ((F class)) #"sx_isNat F -> lcvMore (lcxOne F) (nat_inc F) = lcxTwo F"
			(let ((next '(Lsyl nat_incTy Lid)))
				(tr `(Lsyl abs_appCons (iand ,(nats-sized 'lcxOneTy) (iand sx_indSet (iand (La1i sx_Nil_set) ,(is-set (nats-ty next nil))))))
					(mp* 'sx_Cons_eq refl `(Lsyl abs_appNilT ,(is-set (nats-ty next nil)))))))
		(theorem F lcxNamesC ((L A B class)) #"A = B -> (lpc_names L A <-> lpc_names L B)" (proof (by congr)))
		(theorem F lcxName ((F class)) #"sx_isNat F -> lpc_names (pr mz (natv F)) (lcxOne F)"
			`(mpbid (Lsyl lcxNamesC lcsMoreNil)
				(Lmpd (iand Lid (La1i lcgNone))
					,(gets 0 `((l1 (La1i ,(tset 0))) (a1 (La1i sx_Nil_set)) (x1 sx_indSet))
						`(mpbid (Lsyl lcgMoreC (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))) (La1i lcgMore))))))
		(generate F (λ (env mutation)
			(list (equation env '(lcxCallE (H L K) ((sx_sized (sx_Cons H L)) (sx_isNat H) (sx_isList (sxt_Nat) L) (sx_isNat K)) (lps_call (sx_Cons H L) K))))))
		(define three (sxb-lit 3))
		(theorem F lcxSavedIs ((F class)) (str "sx_isNat F -> lcfNames (lcxOne F) = sx_Cons (" three ") (lcxOne sx_Z)")
			(let ((one (nats-ty 'Lid nil)))
				(tr (mp* 'lcsSavedCons (nats-sized one) 'Lid nil (nat-ty 3))
					(mp* 'sx_Cons_eq refl (mp* 'lcsSavedNil (nats-sized nil) `(Lsyl nat_incTy ,(nat-ty 3)))))))

		# -- No operand is left behind the names H and L
		(theorem F lcxEnd ((H L S G K F N class)) #"lpcTyped sx_ldNil S G K F N /\ (sx_isNat H /\ sx_isList sxt_Nat L) -> lcvEnd (sx_Cons H L) S G K F N (sx_ltApply H L K) sx_Nil"
			(let ((l (nats-ty (fst 'anr) (snd 'anr))))
				`(iand (iand anl ,l)
					,(tr
						(apply mp* (ilist 'lpq_restEnd (is-set l) (append (map (λ (x) (is-set (field x 'anl))) '(scope g k f n)) '((La1i (ax_mp sx_isLDatum_ldNil sx_isLDatumSized))))))
						(mp* 'lcxCallE (nats-sized l) (fst 'anr) (snd 'anr) (field 'k 'anl))))))
		(theorem F lcxEndC ((L A S G K F N T R B class)) #"L = A /\ T = R -> (lcvEnd L S G K F N T B <-> lcvEnd A S G K F N R B)" (proof (by congr)))
		(theorem F lcxEndSpine ((L S G K F N T B class) (m p z set)) #"lcvEnd L S G K F N T B -> lcoSpine m p L G K F T lm_end z"
			'(!! iald l1 (exp lcvEndRun)))

		# -- The value A, at the name behind F and from the block N on, has the code U with the blocks C
		(def F local lcxTyped ((A S G K F N class)) wff #"lpcTyped A S G K F N")
		(def F local lcxValueOf ((A S G K F N U C E class)) wff
			#"(lcoMeans A S E /\ (lt_isLam E -> lpc_isLambda A)) /\ lcoRestAll (lcxOne F) A S G K (nat_inc F) N U C (lm_arg E lm_end)")
		(def F local lcxValue ((A S G K F N U C class) (dummy e set)) wff #"E. e lcxValueOf A S G K F N U C e")
		(theorem F lcxValueOut ((A S G K F N U C class) (bound e set)) #"lcxValue A S G K F N U C -> E. e lcxValueOf A S G K F N U C e" 'Lid)
		(theorem F lcxValueBack ((A S G K F N U C class) (bound e set)) #"E. e lcxValueOf A S G K F N U C e -> lcxValue A S G K F N U C" 'Lid)

		# -- The value is 1 op
		(def F local lcxOpKnow ((A S G K F N U C class)) wff
			#"lpcTyped A S G K F N /\ (lps_simple__p A = sx_True /\ lps_let (nat_inc F) (lps_simple A S G) (lps_call (lcxTwo F) K) = sx_lCode U C)")
		(def F local lcxOpCode ((F K U C O class)) wff
			#"(O = sx_Some (sx_arg1 O) /\ sx_isLOp (sx_arg1 O)) /\ (U = sx_ltLet (nat_inc F) (sx_arg1 O) (sx_ltApply F (lcxOne (nat_inc F)) K) /\ C = sx_Nil)")
		(define (f-of x) (field x 'anl))
		(define next `(Lsyl nat_incTy ,(f-of 'f)))
		(theorem F lcxOpCodeOf ((A S G K F N U C class)) #"lcxOpKnow A S G K F N U C -> lcxOpCode F K U C (lps_simple A S G)"
			(let* ((split `(Lsyl lpvLet ,(snd 'anr)))
					(call (mp* 'lcxCallE (nats-sized (nats-ty (f-of 'f) (nats-ty next nil))) (f-of 'f) (nats-ty next nil) (f-of 'k)))
					(some `(Lsyl lpvSome (iand ,(mp* 'lps_simpleTy (f-of 'datum) (f-of 'scope) (f-of 'g)) ,(fst (fst split))))))
				`(iand (iand ,(fst some) (Lsyl sx_isLOp_elE ,(snd some)))
					(iand ,(tr (fst (snd split)) (mp* 'sx_ltLet_eq refl refl (tr `(Lsyl sxx_arg1Eq ,call) '(La1i sx_arg1Node))))
						,(tr (snd (snd split)) (tr `(Lsyl sxx_arg2Eq ,call) '(La1i sx_arg2Node)))))))
		(theorem F lcxOpTerm ((A S G K F N U C class))
			#"lcxOpKnow A S G K F N U C -> lpd_term U = yb_let (natv (nat_inc F)) (lpd_op (sx_arg1 (lps_simple A S G))) (lpd_term (sx_ltApply F (lcxOne (nat_inc F)) K))"
			(tr `(Lsyl lpaTermC ,(fst (snd 'lcxOpCodeOf)))
				(mp* 'lpd_termLet next (snd (fst 'lcxOpCodeOf)) (mp* 'sx_isLTerm_ltApply (f-of 'f) (nats-ty next nil) (f-of 'k)))))
		(theorem F lcxOpStep ((A S G K F N U C class) (bound m p set) (e z w set))
			#"(lcxOpKnow A S G K F N U C /\ lpaAll S G (sx_arg1 (lps_simple A S G)) e) /\ w = mz -> lcoStep m p w (lcxOne F) A S G K (nat_inc F) N U C (lm_arg e lm_end) z"
			(let* ((h (fst (fst (up 2)))) (of (λ (x) (field x (fst h)))) (x `(Lsyl nat_incTy ,(of 'f)))
					(op `(Lmpd ,(snd '(Lsyl ljHere (Lsyl anr anl))) (Lsyl lpaAllAt ,(snd (fst (up 2))))))
					(end `(Lsyl lcxEnd (iand ,(typed no-datum (of 'scope) (of 'g) (of 'k) `(Lsyl nat_incTy ,x) (of 'n)) (iand ,(of 'f) ,(nats-ty x nil)))))
					(names `(mpbid (Lsyl lcxNamesC (Lsyl lcxTwoIs ,(of 'f))) (Lsyl lcvNames (iand (iand (Lsyl lcxOneTy ,(of 'f)) ,x) anr)))))
				`(exp (iand (Lsyl (!! lpaNoLambdas b1 u1) ,(snd 'anl))
					(!! iald l1 (exp (mpbird (Lsyl lcvSpineC (Lsyl lcxOpTerm ,h))
						(Lsyl (lpbArgAt xSetS ,(tset '(6 . 0)) xSetS sxd_natvSet sxd_natvSet sxd_natvSet xSetS lpnOpSet sxd_natvSet sxd_trSet)
							(iand (iand ,op (Lsyl sxa_incV ,x))
								(Lsyl (lcoSpineAt (xSetP xSetS sxd_natvSet)) (iand (Lsyl lcxEndSpine ,end) ,names)))))))))))
		(theorem F lcxNotLam ((Q wff) (S D E class)) #"lpaMeans S D E -> lt_isLam E -> Q" (with-dummies (c1) '(Lsyl absurd anl)))
		(theorem F lcxOp ((A S G K F N U C class)) #"lcxOpKnow A S G K F N U C -> lcxValue A S G K F N U C"
			(open `(Lsyl (!! lpaSimple e1) (iand (iand (iand ,(f-of 'datum) ,(f-of 'scope)) ,(f-of 'g)) (iand ,(fst 'anr) ,(fst (fst 'lcxOpCodeOf)))))
				(list '(e1)
					`(Lsyl (!! lcxValueBack e1) ,(ex '(e1)
						`(iand (iand (Lsyl lcvMeansOf ,(fst 'anr)) (Lsyl lcxNotLam ,(fst 'anr)))
							(!! iald z1 (!! xPut w1 ,(tset 0)
								(iand (Lsyl (!! lpaNoneWithin b1 x1) anr)
									(!! iald m1 (!! iald p1 (Lsyl (!! lcxOpStep m1 p1) (iand (iand ,(fst 'anl) ,(snd (snd 'anl))) anr)))))))))))))

		# -- The value needs code of its own: a frame saves the name F, and the block M goes on
		(define two (sxb-lit 2))
		(def F local lcxThree () class (str "sx_Cons (" three ") (sx_Cons sx_Z sx_Nil)"))
		(def F local lcxLast () class (str "sx_lCode (sx_ltApply (" three ") (sx_Cons sx_Z sx_Nil) (" two ")) sx_Nil"))
		(def F local lcxInner ((A S G F N class)) class #"lps_code sx_lmExpr A S G (nat_inc F) (nat_inc (nat_inc F)) N")
		(def F local lcxThenKnow ((A S G K F N M U C class)) wff
			#"(lpcTyped A S G K F N /\ sx_isNat M) /\ lps_then G K (nat_inc F) M (lcxOne F) (lcxInner A S G F N) lcxLast = sx_lCode U C")
		(define (t-of x) (field x (fst 'anl)))
		(define t-next `(Lsyl nat_incTy ,(t-of 'f)))
		(define last-term (mp* 'sx_isLTerm_ltApply (nat-ty 3) (nats-ty '(La1i sx_isNat_Z) nil) (nat-ty 2)))
		(theorem F lcxLastIs () #"lcxLast = sx_lCode (sx_arg1 lcxLast) (sx_arg2 lcxLast) /\ (sx_isLTerm (sx_arg1 lcxLast) /\ sx_isList sxt_LBlock (sx_arg2 lcxLast))"
			`(ax_mp tru (iand ,(sym (mp* 'sx_lCode_eq '(La1i sx_arg1Node) '(La1i sx_arg2Node)))
					(iand (mpbird (Lsyl sx_indCong (La1i sx_arg1Node)) ,last-term) (mpbird (Lsyl sx_indCong (La1i sx_arg2Node)) (La1i sx_isList_Nil))))))
		(theorem F lcxInnerTyped ((A S G K F N M U C class)) #"lcxThenKnow A S G K F N M U C -> lpcTyped A S G (nat_inc F) (nat_inc (nat_inc F)) N"
			(typed (t-of 'datum) (t-of 'scope) (t-of 'g) t-next `(Lsyl nat_incTy ,t-next) (t-of 'n)))
		(theorem F lcxThenCode ((A S G K F N M U C class)) #"lcxThenKnow A S G K F N M U C -> lcfCode G K (nat_inc F) M (lcxOne F) U C (lcxInner A S G F N) lcxLast"
			(let ((split '(Lsyl lpvThen anr)) (tys (map (λ (x) (field x 'lcxInnerTyped)) '(datum scope g k f n))))
				`(iand (Lsyl lpvCode (iand ,(apply mp* (ilist 'lps_codeTy '(La1i sx_isLMode_lmExpr) tys)) ,(fst (fst split))))
					(iand (La1i lcxLastIs) ,(snd split)))))
		(theorem F lcxLastEnd ((A S G K F N M U C class))
			(str "lcxThenKnow A S G K F N M U C -> lcvEnd (lcfNames (lcxOne F)) S (" (sxb-lit 1) ") (" two ") (lcsFree (lcxOne F)) sx_Z (sx_arg1 lcxLast) sx_Nil")
			`(mpbird (Lsyl lcxEndC (iand (Lsyl lcxSavedIs ,(t-of 'f)) (La1i sx_arg1Node)))
				(Lsyl lcxEnd (iand ,(typed no-datum (t-of 'scope) (nat-ty 1) (nat-ty 2) `(Lsyl lcsFreeTy (Lsyl lcxOneTy ,(t-of 'f))) '(La1i sx_isNat_Z))
						(iand ,(nat-ty 3) ,(nats-ty '(La1i sx_isNat_Z) nil))))))
		(theorem F lcxThenStep ((A S G K F N M U C class) (bound m p set) (e z w set))
			#"lcxThenKnow A S G K F N M U C /\ lcoWith w A S G (nat_inc F) (nat_inc (nat_inc F)) N (sx_arg1 (lcxInner A S G F N)) (sx_arg2 (lcxInner A S G F N)) e z -> lcoStep m p w (lcxOne F) A S G K (nat_inc F) N U C (lm_arg e lm_end) z"
			(let* ((h (fst 'anl)) (of (λ (x) (field x (fst (fst h))))) (m (snd (fst h))) (code `(Lsyl lcxThenCode ,h)) (here '(Lsyl ljHere anr)) (one `(Lsyl lcxOneTy ,(of 'f)))
					(y (snd (snd (fst code)))) (z (snd (snd (fst (snd code)))))
					(block (mp* 'sx_isLBlock_lbRest m one (fst (snd (fst (snd code))))))
					(blocks `(mpbid (Lsyl (!! ljInCons x4 b4) (iand ,block ,(mp* 'list_appendTy y z '(La1i sxt_LBlockSized)))) (mpbid (Lsyl ljBlocksC ,(snd (snd (snd code)))) ,(snd (fst here)))))
					(parts `(Lsyl (!! ljInAppend u3 v3 x3 l3) (iand (iand ,y ,z) ,(fst blocks))))
					(run `(Lmpd (Lsyl ljHereIn (iand (iand ,(fst (fst here)) ,(fst parts)) ,(snd here))) (Lsyl (!! lcoRunsAt m p) ,(snd (snd 'anl)))))
					(types `(iand (iand (iand ,(of 'g) ,(of 'k)) (iand (Lsyl nat_incTy ,(of 'f)) ,m)) ,one)))
				`(exp (iand ,(fst run)
					(!! iald l1 (Lsyl (lcfSpineBy ,(tset '(6 . 0)))
						(iand (iand (iand ,types ,code) (sylc xElL (La1i lpd_blockRest) ,(snd blocks)))
							(iand ,(snd run) (Lsyl lcxEndSpine (Lsyl lcxLastEnd ,h))))))))))
		(theorem F lcxThen ((A S G K F N M U C class)) #"lcxThenKnow A S G K F N M U C /\ lpc_good A -> lcxValue A S G K F N U C"
			(open `(Lsyl (!! lcoExprOut e1) (Lsyl lcoExpr (iand (Lsyl lcxInnerTyped anl) (iand anr ,(fst (fst '(Lsyl lcxThenCode anl)))))))
				(list '(e1)
					`(Lsyl (!! lcxValueBack e1) ,(ex '(e1)
						`(iand ,(fst 'anr)
							(!! iald z1
								,(open `(Lsyl lcoAllSet ,(snd 'anr))
									(list '(w1)
										`(Lsyl (lcoRestDoesIn xSetS)
											(iand ,(fst 'anr) (!! iald m1 (!! iald p1 (Lsyl (!! lcxThenStep m1 p1) (iand ,(fst (fst 'anl)) anr)))))))))))))))))
