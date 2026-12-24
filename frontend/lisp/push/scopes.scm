# The environment of a scope is a relation, so that no definitions more leave it as it is
(define-library (frontend lisp push scopes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset the)
		(only (frontend lisp push ops) use-all)
		(prefix (only (frontend lisp source rec-env) F) frontend/lisp/source/rec-env:)
		(prefix (only (frontend lisp push between) F) frontend/lisp/push/between:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/scopes"))
		(import-unit F frontend/lisp/push/between:F)
		(import-unit F frontend/lisp/source/rec-env:F)
		(def F local lqrRel ((G class)) wff #"lm_recEnv mz G = G")
		(theorem F lqrRelC ((G H class)) #"G = H -> (lqrRel G <-> lqrRel H)" (proof (by congr)))
		(theorem F lqrPart ((G class) (A wff) (x v set) (bound p q b set))
			#"E. q E. b (pr x (pr q b) e. mz /\ v = lm_clo q b mz G) \/ ~ E. p pr x p e. mz /\ A <-> A"
			`(ibii (eori (!! eex q (!! eex b (sylc absurd (La1i ,(ne 0 1)) (Lsyl xNone (iand ,refl anl))))) anr)
				(orrd (iand (La1i (!! nexi p (mt (Lsyl xNone (iand ,refl Lid)) ,(ne 0 1)))) Lid))))
		(theorem F lqrSet ((G X V class)) #"lqrRel (yb_set G X V)"
			(with-dummies (d1 d2 d3) '(ax_mp tru @ !! mAbsCond p1 @ !! exeqd x @ !! exeqd v @ aneq2d @ La1i @ bitr lqrPart (smSetAt xSetS xSetS))))
		(theorem F lqrRec ((R G class)) #"lqrRel (lm_recEnv R G)"
			(with-dummies (d1 d2 d3 d4 d5 d6) '(ax_mp tru @ !! mAbsCond p1 @ !! exeqd x @ !! exeqd v @ aneq2d @ La1i @ bitr lqrPart lmrPartAt)))
		(theorem F lqrNone () #"lqrRel mz" 'lmRecNil)

		# -- Parameters bound in a relation give one
		(def F local lqrRows ((i y set) (dummy x q v a g h set)) wff
			(str #"E. g (y = lm_bind lm_qEnd lm_nil g g) \/ E. x E. a E. g (y = lm_bind (lm_qRest x) a g (yb_set g x a)) \/ "
				#"E. x E. q E. v E. a E. g E. h (lm_bind q a (yb_set g x v) h e. i /\ y = lm_bind (lm_qArg x q) (lm_pair v a) g h)"))
		(theorem F lqrRowsC ((i y j x set)) #"i = j /\ y = x -> (lqrRows i y <-> lqrRows j x)" (proof (by congr)))
		(theorem F lqrRowsAt ((i y set)) #"iterEdge i y lm_bindRule <-> lqrRows i y"
			(with-dummies (d1 d2 d3 d4 d5 d6) `(!! relationAt i1 y1 @ exp @ Lsyl lqrRowsC (iand ,(eqs 'anl) ,(eqs 'anr)))))
		(def F local lqrTake ((T Q A G H class)) wff #"T = lm_bind Q A G H -> lqrRel G -> lqrRel H")
		(theorem F lqrTakeC ((T Q A G H R B K L class)) #"Q = R /\ (A = B /\ (G = K /\ H = L)) -> (lqrTake T Q A G H <-> lqrTake T R B K L)" (proof (by congr)))
		(def F local lqrBind ((T class) (dummy q a g h set)) wff #"A. q A. a A. g A. h lqrTake T q a g h")
		(def F local lqrBinds ((dummy t set)) class #"{t | lqrBind t}")
		(theorem F lqrBindC ((T S class)) #"T = S -> (lqrBind T <-> lqrBind S)" (proof (by congr)))
		(theorem F lqrBindAt ((T class)) #"T e. lqrBinds -> lqrBind T" '(!! sx_abE t v lqrBindC))
		(theorem F lqrBindIn ((y set)) #"lqrBind y -> y ec. lqrBinds" '(bi2i (ax_mp mEqId (!! indBeta t lqrBindC))))
		(theorem F lqrTakeAt ((T class) (q a g h set)) #"lqrBind T -> lqrTake T q a g h" (use-all '(q1 a1 g1 h1) '(q a g h) 'lqrTakeC))
		(theorem F lqrTakeSet ((T class) (q a g x v h set)) #"lqrBind T -> lqrTake T q a (yb_set g x v) h"
			(use-all '(q1 a1 g1 h1) `(q a ,(list 'the '(yb_set g x v) '(smSetSet xSetS (xSetP xSetS xSetS))) h) 'lqrTakeC))
		(theorem F lqrOnward ((q a g x v h set)) #"lm_bind q a (yb_set g x v) h e. lqrBinds -> lqrRel h"
			`(Lmpd (La1i lqrSet) (Lmpd ,refl (Lsyl lqrTakeSet lqrBindAt))))
		(theorem F lqrStep ((i y q a g h set) (bound z set))
			#"((A. z (z es. i -> z ec. lqrBinds) /\ lqrRows i y) /\ y = lm_bind q a g h) /\ lqrRel g -> lqrRel h"
			(proof (by decide lqrRel (through lqrOnward) (back lqrSet) (same lqrRelC))))
		(theorem F lqrAll ((X class)) #"sx_ind lm_bindRule X -> X e. lqrBinds"
			`(!! sx_indInd2 i y z (exp (Lsyl lqrBindIn (!! iald q (!! iald a (!! iald g (!! iald h (exp (exp
				(Lsyl (!! lqrStep z) (iand (iand (iand ,(fst (fst 'anl)) (Lsyl (bi1i lqrRowsAt) ,(snd (fst 'anl)))) ,(snd 'anl)) anr))))))))))))
		(theorem F lqrBound ((q a g h set)) #"lm_binds q a g h /\ lqrRel g -> lqrRel h"
			`(Lmpd anr (Lmpd ,refl (Lsyl lqrTakeAt (Lsyl lqrBindAt (Lsyl lqrAll anl))))))

		# -- So the environment of a scope is one
		(def F local lqrTo ((T S G H class)) wff #"T = lpr_isG S G H -> lqrRel H")
		(theorem F lqrToC ((T S G H K L N class)) #"S = K /\ (G = L /\ H = N) -> (lqrTo T S G H <-> lqrTo T K L N)" (proof (by congr)))
		(def F local lqrScope ((T class) (dummy s g h set)) wff #"A. s A. g A. h lqrTo T s g h")
		(def F local lqrScopes ((dummy t set)) class #"{t | lqrScope t}")
		(theorem F lqrScopeC ((T S class)) #"T = S -> (lqrScope T <-> lqrScope S)" (proof (by congr)))
		(theorem F lqrScopeAt ((T class)) #"T e. lqrScopes -> lqrScope T" '(!! sx_abE t v lqrScopeC))
		(theorem F lqrScopeIn ((y set)) #"lqrScope y -> y ec. lqrScopes" '(bi2i (ax_mp mEqId (!! indBeta t lqrScopeC))))
		(theorem F lqrToAt ((T class) (s g h set)) #"lqrScope T -> lqrTo T s g h" (use-all '(s1 g1 h1) '(s g h) 'lqrToC))
		(theorem F lqrInner ((s g h set)) #"lpr_isG s g h e. lqrScopes -> lqrRel h" `(Lmpd ,refl (Lsyl lqrToAt lqrScopeAt)))
		(theorem F lqrEnvStep ((M class) (i y s g h set) (bound z set))
			#"((A. z (z es. i -> z ec. lqrScopes) /\ lprStep M i y) /\ y = lpr_isG s g h) -> lqrRel h"
			(proof (by decide lqrRel lpr_only lpr_plain lm_binds (through lqrInner lqrBound) (back lqrRec lqrNone) (same lqrRelC))))
		(theorem F lqrEnvAll ((M X class)) #"sx_ind (lpr_rule M) X -> X e. lqrScopes"
			`(!! sx_indInd2 i y z (exp (Lsyl lqrScopeIn (!! iald s (!! iald g (!! iald h (exp
				(Lsyl (!! lqrEnvStep z) (iand (iand ,(fst 'anl) (Lsyl (bi1i lprAt) ,(snd 'anl))) anr))))))))))
		(theorem F lqrEnv ((M class) (s g h set)) #"lpr_env M s g h -> lm_recEnv mz h = h" '(Lsyl lqrInner lqrEnvAll))))
