# The code of a definition whose value is no lambda: the forms behind it are the block N, a lambda of 1 name that is called with the value
(define-library (frontend lisp push defines)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx-compiler decode bridge) sxb-lit sxb-isnat)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp push opens) field mp* typed)
		(prefix (only (frontend lisp push lets) F) frontend/lisp/push/lets:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/defines"))
		(import-unit F frontend/lisp/push/lets:F)
		(define (is-set p) `(Lsyl sx_indSet ,p))
		(define one-lit (sxb-lit 1))
		(define two-lit (sxb-lit 2))

		# -- The code: Y is that of the forms behind, V that of the value
		(def F local lcyOne () class (str "sx_lCount sx_False (" one-lit ")"))
		(theorem F lcyOneTy () #"sx_isLCount lcyOne" `(ax_mp tru ,(mp* 'sx_isLCount_lCount '(La1i sx_isBool_False) `(La1i ,(sxb-isnat 1)))))
		(def F local lcyIsCode ((Y class)) wff #"Y = sx_lCode (sx_arg1 Y) (sx_arg2 Y) /\ (sx_isLTerm (sx_arg1 Y) /\ sx_isList sxt_LBlock (sx_arg2 Y))")
		(def F local lcyCode ((G F N T B Y V class)) wff
			#"(lcyIsCode Y /\ lcyIsCode V) /\ (T = sx_ltLet F (sx_loClosure lcyOne N G) (sx_arg1 V) /\ B = sx_Cons (sx_lbBody N (sx_arg1 Y)) (list_append (sx_arg2 Y) (sx_arg2 V)))")
		(def F local lcyKnow ((D S G K F N T B Y V class)) wff #"lpcTyped D S G K F N /\ lcyCode G F N T B Y V")
		(def F local lcyQ ((X class)) class #"lm_qArg X lm_qEnd")
		(def F local lcyLam ((X E Z class)) class #"lpr_lambda (ll_count mz u1) (lcyQ X) E Z")
		(def F local lcyCall ((X E A class)) class #"lm_call (lm_arg (lm_lam (lcyQ X) E) A)")
		(define count-set (tset '(0 . 1)))
		(theorem F lcyLamSet ((x e z set)) #"xSet (lcyLam x e z)" `(xSetP ,count-set (xSetP ,(tset '(2 x 0 . 0)) (xSetP xSetS xSetS))))
		(theorem F lcyTerm ((D S G K F N T B Y V class))
			#"lcyKnow D S G K F N T B Y V -> lpd_term T = yb_let (natv F) (lpd_op (sx_loClosure lcyOne N G)) (lpd_term (sx_arg1 V))"
			(let ((f (field 'f 'anl)))
				(tr `(Lsyl lpaTermC ,(fst (snd 'anr)))
					(mp* 'lpd_termLet f (mp* 'sx_isLOp_loClosure '(La1i lcyOneTy) (field 'n 'anl) (field 'g 'anl)) (fst (snd (snd (fst 'anr))))))))
		(theorem F lcyCountC ((A B class)) #"A = B -> ll_count mz A = ll_count mz B" (proof (by congr)))
		(theorem F lcyCount () #"lpd_count lcyOne = ll_count mz u1" '(mEqTr lpd_countFalse (ax_mp ljOne lcyCountC)))
		(theorem F lcyClosureC ((A B N G class)) #"A = B -> ll_closure A N G = ll_closure B N G" (proof (by congr)))
		(define let-set `(xSetP ,(tset 5) (xSetP sxd_natvSet (xSetP lpnOpSet sxd_trSet))))
		(theorem F lcyCallRun ((D S G K F N T B Y V A class) (m p x e z set) (ha #"xSet A"))
			#"(lcyKnow D S G K F N T B Y V /\ lpr_only m (natv N) (lcyLam x e z)) /\ lcoSpine m p (lcxOne F) G K (nat_inc F) (sx_arg1 V) A z -> lpg_expr p m (lcyCall x e A) z (natv G) (natv K) (natv F) (lpd_term T)"
			(let* ((h (fst 'anl)) (f (field 'f (fst h))))
				`(mpbird (Lsyl lpaExprC (Lsyl lcyTerm ,h))
					(Lsyl (lpbCallAt (xSetP ,(tset 7) (xSetP ,(tset '(2 (2 x 0 . 0) . e)) ha)) xSetS sxd_natvSet sxd_natvSet sxd_natvSet ,let-set)
						(Lsyl (lpbArgAt ,(tset '(2 (2 x 0 . 0) . e)) ha xSetS sxd_natvSet sxd_natvSet sxd_natvSet ,(tset 0) lpnOpSet sxd_natvSet sxd_trSet)
							(iand
								(iand
									(Lsyl (lclOpStepAt xSetS ,(tset '(2 x 0 . 0)) xSetS sxd_natvSet ,count-set sxd_natvSet lpnOpSet)
										(iand ,(snd 'anl) (La1i (mEqTr lpd_opClosure (ax_mp lcyCount lcyClosureC)))))
									(Lsyl sxa_incV ,f))
								(Lsyl (lcoSpineAt (xSetP ,(tset 0) sxd_natvSet)) (iand anr (Lsyl lcxName ,f)))))))))

		# -- The block of the forms behind
		(def F local lcyFrame ((L X S class)) wff #"lpg_takes (lcyQ X) (ll_count mz u1) (lcyQ X) /\ lcoScopes L (lcyQ X) S")
		(def F local lcyBehind ((W R L S O Y X E Z class)) wff
			(str #"lcyFrame L X S /\ lcoWith W R (sx_Cons L S) sx_Z (" one-lit ") (" two-lit ") O (sx_arg1 Y) (sx_arg2 Y) E (lpr_args (lcyQ X) Z)"))
		(theorem F lcyBlock ((R L S N O Y class) (bound m p set) (w x e z set))
			(str #"lcyBehind w R L S O Y x e z /\ (((lpc_agrees m w R O /\ ljIn (sx_arg2 Y) p) /\ lpg_block p (natv N) lpd_body (lpd_term (sx_arg1 Y))) /\ lpn_scope m S z) -> "
				#"lpc_lambdas p m w /\ ljBody p m (natv N) (lcyLam x e z)")
			(let* ((frame (fst 'anl)) (blocks (fst 'anr))
					(run `(Lmpd (Lsyl ljHereIn (iand ,(fst blocks) (Lmpd ,(snd 'anr) (Lsyl lcoScopesAt ,(snd frame)))))
							(Lsyl (!! lcoRunsAt m p) ,(snd (snd 'anl))))))
				`(iand ,(fst run)
					(Lsyl (ljBodyIn ,count-set ,(tset '(2 x 0 . 0)) xSetS xSetS ,(tset '(2 x 0 . 0)) sxd_trSet)
						(iand (iand ,refl ,(fst frame)) (iand ,(snd blocks) (mpbid (La1i (ax_mp (iani natv_Z (iani ljOne ljTwo)) lclExprC)) ,(snd run))))))))

		# -- The numbers of the blocks: N is that of the forms behind, whose own are R from O on, and the value has A from M on
		(def F local lcyRange ((D N A M R O class)) wff
			#"ljSplit D N A M R O /\ (lpc_in D N (natv N) /\ (~ lpc_in A M (natv N) /\ ~ lpc_in R O (natv N)))")
		(def F local lcyU ((V W N X E Z class)) class #"lt_add (lt_both V W) (pr (natv N) (lcyLam X E Z))")
		(def F local lcyParts ((V W A M R O D N class)) wff #"lcyRange D N A M R O /\ (lpc_within V A M /\ lpc_within W R O)")
		(theorem F lcyWithin ((D N A M R O class) (v w x e z set)) #"lcyParts v w A M R O D N -> lpc_within (lcyU v w N x e z) D N"
			`(Lsyl (!! ljWithinAdd b1 w1 sxd_natvSet lcyLamSet) (iand (Lsyl (!! ljTwoWithin b1 w1) (iand ,(fst 'anl) anr)) ,(fst (snd 'anl)))))
		(theorem F lcyAgrees ((P D N A M R O class) (v w x e z set))
			#"lcyParts v w A M R O D N /\ lpc_agrees P (lcyU v w N x e z) D N -> (lpc_agrees P v A M /\ lpc_agrees P w R O) /\ lpr_only P (natv N) (lcyLam x e z)"
			(let* ((range (fst 'anl)) (split (fst range)) (out (snd range)) (within (snd 'anl))
					(past (λ (sub no) `(Lsyl (!! ljAgreesPast b1 w1 sxd_natvSet lcyLamSet) (iand anr (iand ,sub ,no)))))
					(misses (λ (p no) `(Lsyl (!! ljMissesIn w1 sxd_natvSet) (iand ,p ,no)))))
				`(iand
					(iand
						(Lsyl (!! ljAgreesTrans b1 w1) (iand ,(past (fst (fst split)) (fst (snd out)))
								(Lsyl (!! ljAgreesLeft b1 w1) (iand ,(snd within) ,(snd split)))))
						(Lsyl (!! ljAgreesTrans b1 w1) (iand ,(past (snd (fst split)) (snd (snd out)))
								(Lsyl (!! ljAgreesRight b1 w1) (iand ,(fst within) (Lsyl (!! ljApartSwap b1) ,(snd split)))))))
					(Lsyl (!! ljOnlyFrom w1 sxd_natvSet) (iand anr (iand ,(fst out)
						(Lsyl (!! ljOnlyHere w1 sxd_natvSet lcyLamSet)
							(Lsyl (!! ljMissesBoth w1 sxd_natvSet) (iand ,(misses (fst within) (fst (snd out))) ,(misses (snd within) (snd (snd out))))))))))))

		# -- 1 scope, 1 program
		(theorem F lcyBlocks ((D S G K F N T B Y V class) (p set))
			#"lcyKnow D S G K F N T B Y V /\ ljIn B p -> (ljIn (sx_arg2 Y) p /\ ljIn (sx_arg2 V) p) /\ lpg_block p (natv N) lpd_body (lpd_term (sx_arg1 Y))"
			(let* ((code (snd 'anl)) (y (snd (fst (fst code)))) (v (snd (snd (fst code)))) (n (field 'n (fst 'anl)))
					(all `(mpbid (Lsyl (!! ljInCons x4 b4) (iand ,(mp* 'sx_isLBlock_lbBody n (fst y)) ,(mp* 'list_appendTy (snd y) (snd v) '(La1i sxt_LBlockSized))))
							(mpbid (Lsyl ljBlocksC ,(snd (snd code))) anr))))
				`(iand (Lsyl (!! ljInAppend u3 v3 x3 l3) (iand (iand ,(snd y) ,(snd v)) ,(fst all))) (iand (Lsyl natvNat ,n) (sylc xElL (La1i lpd_blockBody) ,(snd all))))))
		# X is the name, E the value and H the forms behind, I and W are the lambdas in them
		(def F local lcyGiven ((D S G K F N T B Y V A M R O L X E H I W Z class)) wff
			(str #"(lcyKnow D S G K F N T B Y V /\ lcyRange D N A M R O) /\ (lcyBehind W R L S O Y X H Z /\ "
				#"lcoRestWith I (lcxOne F) A S G K (nat_inc F) M (sx_arg1 V) (sx_arg2 V) (lm_arg E lm_end) Z)"))
		(define given #"lcyGiven D S G K F N T B Y V A M R O L x e h i w z")
		(define given-parts `(iand ,(snd (fst 'Lid)) (iand ,(fst (snd (snd 'Lid))) ,(fst (snd (fst (snd 'Lid)))))))
		(theorem F lcyPartsOf ((D S G K F N T B Y V A M R O L class) (x e h i w z set)) (str given " -> lcyParts i w A M R O D N") given-parts)
		(theorem F lcyRun ((D S G K F N T B Y V A M R O L class) (bound m p set) (x e h i w z set))
			(str given " -> lcoRun m p (lcyU i w N x h z) D S G K F N T B (lcyCall x h (lm_arg e lm_end)) z")
			(let* ((know (fst (fst 'anl))) (here '(Lsyl ljHere anr))
					(agrees `(Lsyl lcyAgrees (iand (Lsyl lcyPartsOf anl) ,(fst (fst here))))) (blocks `(Lsyl lcyBlocks (iand ,know ,(snd (fst here)))))
					(behind `(Lsyl (!! lcyBlock m p) (iand ,(fst (snd 'anl)) (iand (iand (iand ,(snd (fst agrees)) ,(fst (fst blocks))) ,(snd blocks)) ,(snd here)))))
					(value `(Lmpd (Lsyl ljHereIn (iand (iand ,(fst (fst agrees)) ,(snd (fst blocks))) ,(snd here))) (Lsyl (!! lcoStepsAt m p) ,(snd (snd (snd 'anl)))))))
				`(exp (iand
					(Lsyl (!! ljLambdasAdd b1 v1 sxd_natvSet lcyLamSet)
						(iand (Lsyl (!! ljLambdasBoth b1 v1) (iand ,(fst value) ,(fst behind))) (iand ,(snd agrees) ,(snd behind))))
					(Lsyl (lcyCallRun ,(tset '(7 e 6 . 0))) (iand (iand ,know ,(snd agrees)) ,(snd value)))))))
		(def F local lcyAlls ((S G K F Y V A M R O L X E H class)) wff
			(str #"(lcyFrame L X S /\ lcoAll R (sx_Cons L S) sx_Z (" one-lit ") (" two-lit #") O (sx_arg1 Y) (sx_arg2 Y) H) /\ "
				#"lcoRestAll (lcxOne F) A S G K (nat_inc F) M (sx_arg1 V) (sx_arg2 V) (lm_arg E lm_end)"))
		(theorem F lcyAllOf ((D S G K F N T B Y V A M R O L class) (x e h set) (bound z set))
			#"(lcyKnow D S G K F N T B Y V /\ lcyRange D N A M R O) /\ lcyAlls S G K F Y V A M R O L x e h -> lcoAll D S G K F N T B (lcyCall x h (lm_arg e lm_end))"
			`(!! iald z
				,(open `(Lsyl (lcoAllAt (xSetP ,(tset '(0 2 x 0 . 0)) xSetS)) ,(snd (fst 'anr)))
					(list '(w1)
						(open `(Lsyl lcoRestAllSet ,(snd (snd 'anl)))
							(list '(i1)
								(let ((all `(iand ,(fst (fst 'anl)) (iand (iand ,(fst (fst (snd (fst 'anl)))) ,(snd 'anl)) anr))))
									`(Lsyl (lcoDoesIn (lnAddSet (lnBothSet xSetS xSetS) (xSetP sxd_natvSet lcyLamSet)))
										(iand (Lsyl lcyWithin (Lsyl lcyPartsOf ,all)) (!! iald m1 (!! iald p1 (Lsyl (!! lcyRun m1 p1) ,all))))))))))))
		(theorem F lcyForms ((D S G K F N T B Y V A M R O L class) (x e h set))
			#"((lcyKnow D S G K F N T B Y V /\ lcyRange D N A M R O) /\ lcyAlls S G K F Y V A M R O L x e h) /\ lcoTops D S (lt_let x e h) -> lpc_forms D S G K F N T B"
			`(Lsyl (lcoFormsIn ,(tset '(5 7 (2 (2 x 0 . 0) . h) 7 e 6 . 0))) (iand anr (Lsyl (!! lcyAllOf z1) anl))))))
