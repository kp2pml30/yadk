# A list that was read, the last first, turned round onto another one: for the machine it is a run
(define-library (frontend lisp reader proof onto)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp source once) grows)
		(only (frontend lisp push ops) use-all)
		(only (frontend lisp push intro) close-0 close-1)
		(prefix (only (frontend lisp source one-octets) F) frontend/lisp/source/one-octets:)
		(prefix (only (frontend lisp push octets) F) frontend/lisp/push/octets:)
		(prefix (only (frontend lisp reader proof nodes) F) frontend/lisp/reader/proof/nodes:)
		(prefix (only (frontend lisp reader proof classes) F) frontend/lisp/reader/proof/classes:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/onto"))
		(import-unit F frontend/lisp/reader/proof/nodes:F)
		(import-unit F frontend/lisp/reader/proof/classes:F)
		(import-unit F frontend/lisp/source/one-octets:F)
		(import-unit F frontend/lisp/push/octets:F)

		(def F local lrnOnto ((i y set) (dummy x a d t set)) wff
			#"E. d y = pr lm_nil (pr d d) \/ E. x E. a E. d E. t (pr a (pr (lm_pair x d) t) e. i /\ y = pr (lm_pair x a) (pr d t))")
		(def F lrn_ontoRule ((dummy i y x a d t set)) class
			(flat #"relationClass i y (E. d y = pr lm_nil (pr d d) \/
				E. x E. a E. d E. t (pr a (pr (lm_pair x d) t) e. i /\ y = pr (lm_pair x a) (pr d t)))"))
		(def F lrn_onto ((A D T class)) wff #"sx_ind lrn_ontoRule (pr A (pr D T))")
		(def F local lrnEach ((i y set) (dummy b a set)) wff #"y = lm_nil \/ E. b E. a (((pNat b /\ paLT b word_mod8) /\ a e. i) /\ y = lm_pair (lp_nat b) a)")
		(def F lrn_eachRule ((dummy i y b a set)) class
			(flat #"relationClass i y (y = lm_nil \/
				E. b E. a (((pNat b /\ paLT b word_mod8) /\ a e. i) /\ y = lm_pair (lp_nat b) a))"))
		(def F lrn_each ((A class)) wff #"sx_ind lrn_eachRule A")
		(theorem F lrnOntoEdgeC ((i y j x set)) #"i = j /\ y = x -> (lrnOnto i y <-> lrnOnto j x)" (proof (by congr)))
		(theorem F lrnEachEdgeC ((i y j x set)) #"i = j /\ y = x -> (lrnEach i y <-> lrnEach j x)" (proof (by congr)))
		(theorem F lrnOntoAt ((i y set)) #"iterEdge i y lrn_ontoRule <-> lrnOnto i y"
			(with-dummies (d1 d2 d3 d4) `(!! relationAt i1 y1 @ exp @ Lsyl lrnOntoEdgeC (iand ,(eqs 'anl) ,(eqs 'anr)))))
		(theorem F lrnEachAt ((i y set)) #"iterEdge i y lrn_eachRule <-> lrnEach i y"
			(with-dummies (d1 d2) `(!! relationAt i1 y1 @ exp @ Lsyl lrnEachEdgeC (iand ,(eqs 'anl) ,(eqs 'anr)))))
		(define step '(:steps (by decide)))
		(theorem F lrnOntoGrows ((r s y set) (bound z set)) #"A. z (z es. r -> z ec. s) /\ lrnOnto r y -> lrnOnto s y" step)
		(theorem F lrnEachGrows ((r s y set) (bound z set)) #"A. z (z es. r -> z ec. s) /\ lrnEach r y -> lrnEach s y" step)
		(theorem F lrnOntoMono () #"sx_mono lrn_ontoRule" (grows 'lrnOntoAt 'lrnOntoGrows))
		(theorem F lrnEachMono () #"sx_mono lrn_eachRule" (grows 'lrnEachAt 'lrnEachGrows))
		(define (step-1 facts u y edge) (str "((((" facts ") /\\ u = " u ") /\\ z = " u ") /\\ y = " y #") /\ u es. i) /\ z es. i -> " edge " i y"))
		(theorem F lrnOntoNilStep ((d y i set)) #"mz = mz /\ y = pr lm_nil (pr d d) -> lrnOnto i y" step)
		(theorem F pub lrn_ontoNil ((d set)) #"lrn_onto lm_nil d d" `(ax_mp mEqId ,(close-0 'lrnOntoAt 'lrnOntoNilStep '((0 . 0) d . d))))
		(theorem F lrnOntoMoreStep ((x a d t u z y i set)) (string-append "(" (step-1 "mz = mz" "pr a (pr (lm_pair x d) t)" "pr (lm_pair x a) (pr d t)" "lrnOnto")) step)
		(theorem F pub lrn_ontoMore ((x a d t set)) #"lrn_onto a (lm_pair x d) t -> lrn_onto (lm_pair x a) d t"
			(close-1 'lrnOntoAt 'lrnOntoMoreStep '((2 x . a) d . t) refl 'Lid))
		(theorem F lrnEachNilStep ((y i set)) #"mz = mz /\ y = lm_nil -> lrnEach i y" step)
		(theorem F pub lrn_eachNil () #"lrn_each lm_nil" `(ax_mp mEqId ,(close-0 'lrnEachAt 'lrnEachNilStep '(0 . 0))))
		(theorem F lrnEachMoreStep ((b a u z y i set)) (string-append "(" (step-1 "pNat b /\\ paLT b word_mod8" "a" "lm_pair (lp_nat b) a" "lrnEach")) step)
		(theorem F pub lrn_eachMore ((b a set)) #"(pNat b /\ paLT b word_mod8) /\ lrn_each a -> lrn_each (lm_pair (lp_nat b) a)"
			(close-1 'lrnEachAt 'lrnEachMoreStep '(2 (8 . b) . a) 'anl 'anr))

		# -- By induction on A: a run of the machine to the state O, for all that is open and all marks W
		(theorem F lrnRunId ((bound r set) (M K class) (o set)) #"lhtRun M K M K o" '(ax_mp tru (!! iald r (exp anr))))
		(def F local lrnTurns ((A D T class) (o set) (dummy k w set)) wff #"A. k A. w lhtRun (lr_turn A D w) k (lr_turn lm_nil T w) k o")
		(def F local lrnOctetsTo ((T class) (dummy r set)) wff #"E. r lp_octets T r")
		(def F local lrnOctetsOne ((D T S class)) wff #"lp_octets D S -> lrnOctetsTo T")
		(def F local lrnOctetsAll ((D T class) (dummy s set)) wff #"A. s lrnOctetsOne D T s")
		(def F local lrnFine ((A D T class) (o set)) wff #"lrnTurns A D T o /\ (lrn_each A -> lrnOctetsAll D T)")
		(define (each p) `(!! iald k (!! iald w ,p)))
		(theorem F lrnTurnsNil ((d o set) (bound k w r set)) #"mz = mz -> lrnTurns lm_nil d d o" (each '(La1i (!! lrnRunId r))))
		(def F local lrnTurnOne ((A D T K W class) (o set)) wff #"lhtRun (lr_turn A D W) K (lr_turn lm_nil T W) K o")
		(theorem F lrnTurnSetC((A D T K W J X class) (o set)) #"K = J /\ W = X -> (lrnTurnOne A D T K W o <-> lrnTurnOne A D T J X o)" (proof (by congr)))
		(theorem F lrnTurnsAt ((A D T class) (o k w set)) #"lrnTurns A D T o -> lrnTurnOne A D T k w o"
			(use-all '(k1 w1) '(k w) 'lrnTurnSetC))
		(theorem F lrnTurnsMore ((x a d t o set) (bound k w r set)) #"lrnTurns a (lm_pair x d) t o -> lrnTurns (lm_pair x a) d t o"
			(let ((turn (λ (a b) `(xSetP ,(num-set 22) (xSetP (xSetP ,a ,b) xSetS)))))
				(each `(Lsyl (!! lhtRunRun r) (iand
					(La1i (ax_mp (lhtTurn xSetS xSetS xSetS xSetS) (!! lhtAlone r ,(turn (tset '(2 x . a)) 'xSetS) xSetS ,(turn 'xSetS (tset '(2 x . d))) xSetS)))
					lrnTurnsAt)))))
		(def F local lrnOctet ((X class) (dummy b set)) wff #"E. b (X = lp_nat b /\ (pNat b /\ paLT b word_mod8))")
		(theorem F lrnEachInvStep ((x a i z set) (bound u set)) #"(A. u (u es. i -> u ec. sxuOf lrn_eachRule) /\ lrnEach i z) /\ z = lm_pair x a -> lrnOctet x /\ lrn_each a"
			'(:steps (by decide word_mod8)))
		(theorem F lrnEachInv ((x a set)) #"lrn_each (lm_pair x a) -> lrnOctet x /\ lrn_each a"
			'(!! sxuInv z i u lrnEachMono (Lsyl (!! lrnEachInvStep u) (anim1 (anim2 (bi1i lrnEachAt))))))
		(define (code c l) `(xSetP ,(num-set 2) (xSetP (xSetP ,(num-set 8) ,c) ,l)))
		(theorem F lrnOctetsSeq ((l s set)) #"lp_octets l s -> sxrSeq s"
			`(!! opsUse l1 (La1i xSetS) (!! opsUse s1 (La1i xSetS)
				(mpbid (Lsyl sxrSeqC ,(at 2 2)) (Lsyl (!! loOctSeq l1 s1) (mpbird (Lsyl lhoOctetsC (iand ,(at 2 1) ,(at 2 2))) ,(up 2)))))))
		(theorem F lrnOctetsMore ((x d s set) (bound r set)) #"lrnOctet x /\ lp_octets d s -> lrnOctetsTo (lm_pair x d)"
			(open 'anl (list '(b1)
				(let ((seq '(sylc sxrSeqCons (La1i xSetS) (Lsyl lrnOctetsSeq anlr))))
					`(!! opsUse r (Lsyl sxrSeqSet ,seq) (Lsyl (!! iex r)
						(mpbid(Lsyl lhoOctetsC (iand (sylc xPairEq ,refl (sylc xPairEq ,(sym (fst (at 2 1))) ,refl)) ,(sym 'anr)))
							(Lsyl (lhoAdd xSetS xSetS) (iand (iand ,(snd (up 2)) ,(snd (at 2 1))) (iand ,refl (iand (La1i xSetS) ,(down `(Lsyl sxrSeqSet ,seq)))))))))))))
		(theorem F lrnFineC ((A D T B E U class) (o set)) #"A = B /\ (D = E /\ T = U) -> (lrnFine A D T o <-> lrnFine B E U o)" (proof (by congr)))
		(theorem F lrnOctetsOneC ((D T S R class)) #"S = R -> (lrnOctetsOne D T S <-> lrnOctetsOne D T R)" (proof (by congr)))
		(theorem F lrnOctetsFrom ((D T class) (s set)) #"lrnOctetsAll D T -> lrnOctetsOne D T s" (use-all '(s1) '(s) 'lrnOctetsOneC))
		(theorem F lrnOctetsAt ((D T class) (s set)) #"lrnOctetsAll D T /\ lp_octets D s -> lrnOctetsTo T" '(Lmpd anr (Lsyl lrnOctetsFrom anl)))
		(theorem F lrnOctetsPut ((T class) (s set) (bound r set)) #"lp_octets T s -> lrnOctetsTo T" `(!! xPut r xSetS (mpbird (Lsyl lhoOctetsC (iand ,refl anr)) anl)))
		(theorem F lrnFineNil ((d o set) (bound k w r s set)) #"mz = mz -> lrnFine lm_nil d d o" '(iand (!! lrnTurnsNil k w r) (La1i (La1i (!! ax_gen s (!! lrnOctetsPut r))))))
		(theorem F lrnFineMore ((x a d t o set) (bound k w r s set)) #"lrnFine a (lm_pair x d) t o -> lrnFine (lm_pair x a) d t o"
			`(iand (Lsyl (!! lrnTurnsMore k w r) anl) (exp (!! iald s (exp ,(open '(Lsyl (!! lrnOctetsMore r) (iand (Lsyl anl (Lsyl lrnEachInv anlr)) anr))
				(list '(r) `(Lsyl lrnOctetsAt (iand (Lmpd (Lsyl anr (Lsyl lrnEachInv ,(snd (up 2)))) ,(snd (fst (up 2)))) anr)))))))))

		(def F local lrnFineAt ((Y A D T class) (o set)) wff #"Y = pr A (pr D T) -> lrnFine A D T o")
		(def F local lrnFines ((Y class) (o set) (dummy a d t set)) wff #"A. a A. d A. t lrnFineAt Y a d t o")
		(def F local lrnFineAll ((o set) (dummy y set)) class #"{y | lrnFines y o}")
		(theorem F lrnFineAtC ((Y A D T B E U class) (o set)) #"A = B /\ (D = E /\ T = U) -> (lrnFineAt Y A D T o <-> lrnFineAt Y B E U o)" (proof (by congr)))
		(theorem F lrnFinesC ((Y Z class) (o set)) #"Y = Z -> (lrnFines Y o <-> lrnFines Z o)" (proof (by congr)))
		(theorem F lrnFineAllAt ((o y set)) #"y ec. lrnFineAll o <-> lrnFines y o" '(!! mBeta y1 (Lsyl lrnFinesC (bi2i mSetEq))))
		(theorem F lrnFinesAt ((y a d t o set)) #"lrnFines y o -> lrnFineAt y a d t o" (use-all '(a1 d1 t1) '(a d t) 'lrnFineAtC))
		(theorem F lrnFineOf ((a d t o set)) #"pr a (pr d t) e. lrnFineAll o -> lrnFine a d t o"
			`(!! opsUse y1 (La1i (xSetP xSetS (xSetP xSetS xSetS))) (Lmpd anr (Lsyl lrnFinesAt (Lsyl (bi1i lrnFineAllAt) (Lsyl sx_elAt (mpbird (Lsyl lnInC (iand anr ,refl)) anl)))))))
		(theorem F lrnFineMemberC ((A D T E class) (o set)) #"D = E -> (pr A (pr D T) e. lrnFineAll o <-> pr A (pr E T) e. lrnFineAll o)" (proof (by congr)))
		(theorem F lrnFineIn ((D class) (a t o set)) #"pr a (pr D t) e. lrnFineAll o /\ xSet D -> lrnFine a D t o"
			`(!! opsUse d1 anr (mpbid (Lsyl lrnFineC (iand ,refl (iand anr ,refl))) (Lsyl lrnFineOf (mpbird (Lsyl lrnFineMemberC anr) ,(fst (up 1)))))))
		(theorem F lrnFineNone ((d o set)) #"lrnFine lm_nil d d o" '(ax_mp mEqId (!! lrnFineNil k w r s)))
		(theorem F lrnFineOne ((x a d t o set)) #"lrnFine a (lm_pair x d) t o -> lrnFine (lm_pair x a) d t o" '(!! lrnFineMore k w r s))
		(theorem F lrnFineStep ((i y a d t o set) (bound z set)) #"(A. z (z es. i -> z ec. lrnFineAll o) /\ lrnOnto i y) /\ y = pr a (pr d t) -> lrnFine a d t o"
			(proof (by decide lrnFine (through lrnFineIn lrnFineOne) (back lrnFineNone) (same lrnFineC))))
		(theorem F lrnOntoFine ((o a d t set)) #"lrn_onto a d t -> lrnFine a d t o"
			`(Lsyl lrnFineOf (!! sx_indInd2 i y z (exp (Lsyl (bi2i lrnFineAllAt) (Lsyl
				(!! iald a1 (!! iald d1 (!! iald t1 (exp (!! lrnFineStep z))))) (anim2 (bi1i lrnOntoAt))))))))
		(theorem F lrn_ontoRun ((a d t k w o set)) #"lrn_onto a d t -> lhtRun (lr_turn a d w) k (lr_turn lm_nil t w) k o" '(Lsyl lrnTurnsAt (Lsyl anl lrnOntoFine)))
		(theorem F lrnOntoOctets ((a d t s set)) #"lrn_onto a d t /\ (lrn_each a /\ lp_octets d s) -> lrnOctetsTo t"
			`(Lsyl lrnOctetsAt (iand (Lmpd ,(fst 'anr) (Lsyl anr (Lsyl (! lrnOntoFine a _ _ _) anl))) ,(snd 'anr))))
		(theorem F pub lrn_ontoOctets ((bound r set) (a d t s set)) #"lrn_onto a d t /\ (lrn_each a /\ lp_octets d s) -> E. r lp_octets t r" 'lrnOntoOctets)
))
