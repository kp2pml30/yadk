# The words of the tree as characters: 4 steps for each octet
(define-library (frontend lisp reader proof spells)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp source once) grows)
		(only (frontend lisp push intro) close-0 close-1)
		(only (frontend lisp reader proof rounds) with-class in-class)
		(prefix (only (frontend lisp reader proof points) F) frontend/lisp/reader/proof/points:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/spells"))
		(import-unit F frontend/lisp/reader/proof/points:F)

		# -- The rule
		(def F lrn_four ((W B V class) (dummy i j k l set)) wff
			(flat #"E. i E. j E. k E. l (((lrt_digit i /\ lrt_digit j) /\ (lrt_digit k /\ lrt_digit l)) /\
				(B = pAdd i (pMul u4 (pAdd j (pMul u4 (pAdd k (pMul u4 l))))) /\ V = pr (pr (pr (pr W i) j) k) l))"))
		(def F lrn_spellEdge ((A class) (i y set) (dummy w b v l set)) wff
			#"y = pr A lm_nil \/ E. w E. b E. v E. l ((lrn_four w b v /\ pr w l e. i) /\ y = pr v (lm_pair (lp_nat b) l))")
		(def F lrn_spellRule ((A class) (dummy i y set)) class #"relationClass i y (lrn_spellEdge A i y)")
		(def F lrn_spells ((A W L class)) wff #"sx_ind (lrn_spellRule A) (pr W L)")
		(theorem F lrnSpellEdgeC ((A class) (i y j x set)) #"i = j /\ y = x -> (lrn_spellEdge A i y <-> lrn_spellEdge A j x)" (proof (by congr)))
		(theorem F lrnSpellAt ((A class) (i y set)) #"iterEdge i y (lrn_spellRule A) <-> lrn_spellEdge A i y"
			`(!! relationAt i1 y1 @ exp @ Lsyl lrnSpellEdgeC (iand ,(eqs 'anl) ,(eqs 'anr))))
		(theorem F lrnEachListC ((A B class)) #"A = B -> (lrn_each A <-> lrn_each B)" (proof (by congr)))
		(theorem F lrnFourC ((W B V X D Y class)) #"W = X /\ (B = D /\ V = Y) -> (lrn_four W B V <-> lrn_four X D Y)" (proof (by congr)))
		(theorem F lrnSpellsC ((A W L X K class)) #"W = X /\ L = K -> (lrn_spells A W L <-> lrn_spells A X K)" (proof (by congr)))
		(define step '(:steps (by decide lrn_four (same lrnFourC))))
		(theorem F lrnSpellGrows ((A class) (r s y set) (bound z set)) #"A. z (z es. r -> z ec. s) /\ lrn_spellEdge A r y -> lrn_spellEdge A s y" step)
		(theorem F lrnSpellMono ((A class)) #"sx_mono (lrn_spellRule A)" (grows 'lrnSpellAt 'lrnSpellGrows))
		(theorem F lrnSpellNoneStep ((a y i set)) #"mz = mz /\ y = pr a lm_nil -> lrn_spellEdge a i y" step)
		(theorem F pub lrn_spellsNone ((a set)) #"lrn_spells a a lm_nil" `(ax_mp mEqId ,(close-0 'lrnSpellAt 'lrnSpellNoneStep '(a 0 . 0))))
		(theorem F lrnSpellMoreStep ((A class) (w b v l u z y i set))
			#"((((lrn_four w b v /\ u = pr w l) /\ z = pr w l) /\ y = pr v (lm_pair (lp_nat b) l)) /\ u es. i) /\ z es. i -> lrn_spellEdge A i y" step)
		(theorem F pub lrn_spellsMore ((A class) (w b v l set)) #"lrn_four w b v /\ lrn_spells A w l -> lrn_spells A v (lm_pair (lp_nat b) l)"
			(close-1 'lrnSpellAt 'lrnSpellMoreStep '(v 2 (8 . b) . l) 'anl 'anr))

		# -- An octet and its 4 digits
		(theorem F lrnDigitsUnder ((I J K L B class))
			#"((lrt_digit I /\ lrt_digit J) /\ (lrt_digit K /\ lrt_digit L)) /\ B = pAdd I (pMul u4 (pAdd J (pMul u4 (pAdd K (pMul u4 L))))) -> pNat B /\ paLT B word_mod8"
			(proof (by lia :cert (#false ((0 1) (4 64) (3 16) (2 4) (1 1))))))
		(theorem F lrnFourOctet ((W B V class)) #"lrn_four W B V -> pNat B /\ paLT B word_mod8"
			(open 'Lid (list '(i j k l) `(Lsyl lrnDigitsUnder (iand ,(fst 'anr) ,(fst (snd 'anr)))))))
		(theorem F lrnEachOf ((w b v l set)) #"lrn_four w b v /\ lrn_each l -> lrn_each (lm_pair (lp_nat b) l)" '(Lsyl lrn_eachMore (anim1 lrnFourOctet)))

		# -- By induction: these are octets
		(define spell-tuple (λ (vs) (str "pr " (car vs) " " (cadr vs))))
		(define octets (λ (vs) (str "lrn_each " (cadr vs))))
		(define F (with-class F "lrnSpelt" '((a set)) '(w l) spell-tuple '(w . l) octets))
		(theorem F lrnSpeltStep ((a i y w l set) (bound z set))
			#"(A. z (z es. i -> z ec. lrnSpeltAll a) /\ lrn_spellEdge a i y) /\ y = pr w l -> lrn_each l"
			'(:steps (by decide lrn_four lrn_each lrnSpeltAll (through lrnSpeltUse lrnEachOf) (back lrn_eachNil) (same lrnEachListC lrnFourC))))
		(define F (in-class F "lrnSpelt" '((a set)) '(w l) spell-tuple octets "lrn_spellRule a" 'lrnSpellAt))
		(theorem F pub lrn_spellsOctets ((a w l set)) #"lrn_spells a w l -> lrn_each l" 'lrnSpeltEach)
))
