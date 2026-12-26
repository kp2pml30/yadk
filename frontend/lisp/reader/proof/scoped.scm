# Items come on and off the stack of the scopes
(define-library (frontend lisp reader proof scoped)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(prefix (only (frontend lisp reader proof undoes) F) frontend/lisp/reader/proof/undoes:)
		(only (frontend sx source tac) the meet at-of clashed)
		(only (frontend lisp push over) over-classes)
		(only (frontend lisp push ops) use-all)
		(only (frontend lisp source machine) flat)
		(only (frontend sx source tac) tset))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/scoped"))
		(import-unit F frontend/lisp/reader/proof/undoes:F)


		(define eleven "(Tb1 (Tb1 u2))")
		(define fourteen "(Tb0 (Tb1 (Tb1 u1)))")
		(define pushed-datum (str "(pr (lrl_todo " eleven " p mz mz mz mz mz) (pr (lrl_todo " fourteen " mz mz mz mz x mz) s)) i u j e n z"))
		(define pushed-leave #"(pr (lrl_todo (Tb1 u4) mz mz mz mz u mz) s) (pr (lra_leave n z) i) v b (ms e) m t")
		(theorem F pub lrl_scopesPush ((M Y A class) (c p g k f x y v s i u j e n z set))
			(str "(paLT c " eleven #" /\ ~ c = Tb1 u4) /\ lrl_scopes M Y A s i u j e n z -> lrl_scopes M Y A (pr (lrl_todo c p g k f x y) s) (pr v i) u j e n z") 'lrlScopesItem)
		(theorem F pub lrl_scopesPushDatum ((M Y A class) (p x s i u j e n z set)) (str "lrl_scopes M Y A s i u j e n z -> lrl_scopes M Y A " pushed-datum) 'lrlScopesRest)
		(theorem F pub lrl_scopesPushLeave ((M Y A class) (s i u j e n z v b m t set))
			(str #"(lrl_hidden M Y u j v b /\ lrl_names b (ms e) m t) /\ lrl_scopes M Y A s i u j e n z -> lrl_scopes M Y A " pushed-leave) 'lrlScopesLeave)

		# -- What the scopes Q came from
		(define rest-text (str "(pr (lrl_todo " eleven " f mz mz mz mz mz) (pr (lrl_todo " fourteen " mz mz mz mz x mz) s)) j u b e n z"))
		(def F local lrlScopeTop ((M Y Q S J U B E N Z class) (dummy r x v w c m t f g k l set)) wff
			(str "E. w E. r E. x E. f E. g E. k E. l E. t ((paLT w " eleven #" /\ ~ w = Tb1 u4) /\ Q = lrl_scoped (pr (lrl_todo w x f g k l t) S) (pr r J) U B E N Z) \/ "
				"E. f E. x (Q = lrl_scoped (pr (lrl_todo " eleven " f mz mz mz mz mz) (pr (lrl_todo " fourteen #" mz mz mz mz x mz) S)) J U B E N Z) \/ "
				#"E. v E. c E. m E. t ((lrl_hidden M Y U B v c /\ lrl_names c (ms E) m t) /\ Q = lrl_scoped (pr (lrl_todo (Tb1 u4) mz mz mz mz U mz) S) (pr (lra_leave N Z) J) v c (ms E) m t)"))
		(def F local lrlScopeCase ((M Y A Q class) (dummy s j u b e n z set)) wff
			(flat #"E. b ((pNat A /\ lrl_names b mz mz mz) /\ Q = lrl_scoped mz mz A b mz mz mz) \/
				E. s E. j E. u E. b E. e E. n E. z (lrl_scopes M Y A s j u b e n z /\ lrlScopeTop M Y Q s j u b e n z)"))
		(theorem F lrlScopeHad ((R class) (s j u b e n c i set) (bound z set)) #"A. z (z es. i -> sx_ind R z) /\ lrl_scoped s j u b e n c e. i -> sx_ind R (lrl_scoped s j u b e n c)"
			`(!! opsUse w (La1i ,(tset '(s j u b e n . c))) (mpbid (Lsyl lrlRuleAtC anr) (Lmpd
				(Lsyl (bi1i mMember) (Lsyl sx_elAt (mpbird (Lsyl lrlMemberC anr) ,(down 'anr)))) (Lsyl lrlDerivedOne ,(down 'anl))))))
		(theorem F lrlScopeInside ((M Y A class) (x j set) (bound z set)) #"A. z (z es. j -> sx_ind (lrl_scopesRule M Y A) z) /\ lrlScopesEdge M Y A j x -> lrlScopeCase M Y A x"
			(with-dummies (q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17) (open 'anr
				(list '(b1) `(orld ,(ex '(b1) 'anr)))
				(list '(s1 j1 u1 b1 e1 n1 z1) `(orrd ,(ex '(s1 j1 u1 b1 e1 n1 z1) `(iand (Lsyl (!! lrlScopeHad z) (iand ,(down 'anl) ,(fst 'anr))) ,(snd 'anr))))))))
		(theorem F lrlScopeCaseC ((M Y A class) (x y set)) "x = y -> (lrlScopeCase M Y A x <-> lrlScopeCase M Y A y)" (proof (by congr)))
		(theorem F lrlScopesOut ((M Y A class) (y set)) "sx_ind (lrl_scopesRule M Y A) y -> lrlScopeCase M Y A y"
			`(!! srdInv x j z lrlScopesMono (mpbid (Lsyl lrlScopeCaseC anr) (Lsyl (!! lrlScopeInside z) (iand ,(fst 'anl) (Lsyl (bi1i lrlScopesAt) ,(snd 'anl)))))))
		(theorem F lrlScopesAsC ((M Y A S I U J E N Z S1 I1 U1 J1 E1 N1 Z1 class))
			(flat #"S = S1 /\ (I = I1 /\ (U = U1 /\ (J = J1 /\ (E = E1 /\ (N = N1 /\ Z = Z1))))) -> (lrl_scopes M Y A S I U J E N Z <-> lrl_scopes M Y A S1 I1 U1 J1 E1 N1 Z1)")
			(proof (by congr)))
		(define a-class (the 'A 'hA))
		# the cases for the tuple TREE of the scopes that FROM proves; each gets the equations of its parts, and has the parts of the scopes behind it in front of `anr`
		(define (back tree from none item datum leave)
			(define (got y-is is row) (meet tree row (tr (sym y-is) is)))
			(define (row is row) (got (downs 2 (quote anr)) is row))
			`(!! opsUse y1 (La1i ,(tset tree)) ,(open `(Lsyl lrlScopesOut (mpbird (Lsyl lrlRuleAtC anr) ,(down from)))
				(list '(b1) (none (got (down (quote anr)) (snd (quote anr)) `(0 0 ,a-class b1 0 0 . 0))))
				(list '(s1 j1 u1 b1 e1 n1 z1) (open (snd (quote anr))
					(list '(w2 r2 x2 f2 g2 k2 l2 t2) (item (row (snd (quote anr)) '(((w2 x2 f2 g2 k2 l2 . t2) . s1) (r2 . j1) u1 b1 e1 n1 . z1))))
					(list '(f2 x2) (datum (row (quote anr) '(((11 f2 0 0 0 0 . 0) (14 0 0 0 0 x2 . 0) . s1) j1 u1 b1 e1 n1 . z1))))
					(list '(v2 c2 m2 t2) (leave (row (snd (quote anr)) `(((9 0 0 0 0 u1 . 0) . s1) ((6 n1 . z1) . j1) v2 c2 ,(the 'level 'smMsSet) m2 . t2)))))))))
		(define had (downs 1 (fst 'anr)))
		(define (as is names) `(mpbird (Lsyl lrlScopesAsC ,(foldr (λ (v p) (let ((e (if v (is v) refl))) (if p `(iand ,e ,p) e))) #false names)) ,had))

		(theorem F lrlUnderAs ((C D K class)) "C = D -> (paLT C K <-> paLT D K)" (proof (by congr)))
		(theorem F lrlNotEleven () (str "T. -> ~ paLT " eleven " " eleven) (proof (by lia)))
		(define (eleven-clash is under) `(sylc absurd (La1i (ax_mp tru lrlNotEleven)) (mpbid (Lsyl lrlUnderAs ,is) ,under)))
		(define top-is (λ (c) (str "(pr (lrl_todo " c " p g k f x y) s) i u j e n z")))
		(def F local lrlItemBack ((M Y A class) (s i u j e n z set) (dummy v r set)) wff #"E. v E. r (i = pr v r /\ lrl_scopes M Y A s r u j e n z)")
		(def F local lrlDatumBack ((M Y A class) (s i u j e n z set) (dummy l r set)) wff (str "E. l E. r (s = pr (lrl_todo " fourteen #" mz mz mz mz l mz) r /\ lrl_scopes M Y A r i u j e n z)"))
		(def F local lrlLeaveBack ((M Y A class) (x s i u j e m t set) (dummy b l n z r set)) wff
			(flat #"E. b E. l E. n E. z E. r ((i = pr (lra_leave n z) r /\ e = ms l) /\ ((lrl_hidden M Y x b u j /\ lrl_names j e m t) /\ lrl_scopes M Y A s r x b l n z))"))
		(theorem F lrlScopesPop ((M Y A class) (c p g k f x y s i u j e n z set) (hA "xSet A"))
			(str "(paLT c " eleven #" /\ ~ c = Tb1 u4) /\ lrl_scopes M Y A " (top-is "c") #" -> lrlItemBack M Y A s i u j e n z")
			(back '(((c p g k f x . y) . s) i u j e n . z) 'anr clashed
				(λ (m) (let ((is (at-of m))) (ex '(r2 j1) `(iand ,(is 'i) ,(as is '(s #false u j e n z))))))
				(λ (m) (eleven-clash ((at-of m) 'c) (downs 3 (fst 'anl))))
				(λ (m) `(sylc absurd ,(downs 3 (snd 'anl)) ,((at-of m) 'c)))))
		(theorem F pub lrl_scopesPop ((M Y A class) (c p g k f x y s i u j e n z set) (bound v r set) (hA "xSet A"))
			(str "(paLT c " eleven #" /\ ~ c = Tb1 u4) /\ lrl_scopes M Y A " (top-is "c") #" -> E. v E. r (i = pr v r /\ lrl_scopes M Y A s r u j e n z)") '(lrlScopesPop hA))
		(theorem F lrlScopesPopDatum ((M Y A class) (p g k f x y s i u j e n z set) (hA "xSet A"))
			(str "lrl_scopes M Y A " (top-is eleven) " -> lrlDatumBack M Y A s i u j e n z")
			(back '(((11 p g k f x . y) . s) i u j e n . z) 'Lid clashed
				(λ (m) (eleven-clash ((at-of m) 'w2) (fst (fst 'anr))))
				(λ (m) (let ((is (at-of m))) (ex '(x2 s1) `(iand ,(is 's) ,(as is '(#false i u j e n z))))))
				clashed))
		(theorem F pub lrl_scopesPopDatum ((M Y A class) (p g k f x y s i u j e n z set) (bound l r set) (hA "xSet A"))
			(str "lrl_scopes M Y A " (top-is eleven) " -> E. l E. r (s = pr (lrl_todo " fourteen #" mz mz mz mz l mz) r /\ lrl_scopes M Y A r i u j e n z)") '(lrlScopesPopDatum hA))
		(theorem F lrlScopesPopLeave ((M Y A class) (p g k f x y s i u j e m t set) (hA "xSet A"))
			(flat #"lrl_scopes M Y A (pr (lrl_todo (Tb1 u4) p g k f x y) s) i u j e m t -> lrlLeaveBack M Y A x s i u j e m t")
			(back '(((9 p g k f x . y) . s) i u j e m . t) 'Lid clashed
				(λ (l) `(sylc absurd ,(snd (fst 'anr)) ,((at-of l) 'w2)))
				clashed
				(λ (l) (let ((is (at-of l))) (ex '(b1 e1 n1 z1 j1) `(iand (iand ,(is 'i) ,(is 'e)) (iand
					(iand (mpbird (Lsyl lrlHiddenAsC (iand ,(is 'x) (iand ,refl (iand ,(is 'u) ,(is 'j))))) ,(fst (fst 'anr)))
						(mpbird (Lsyl lrlNamesAsC (iand ,(is 'j) (iand ,(is 'e) (iand ,(is 'm) ,(is 't))))) ,(snd (fst 'anr))))
					,(as is '(s #false x #false #false #false #false)))))))))
		(theorem F pub lrl_scopesPopLeave ((M Y A class) (p g k f x y s i u j e m t set) (bound b l n z r set) (hA "xSet A"))
			(flat #"lrl_scopes M Y A (pr (lrl_todo (Tb1 u4) p g k f x y) s) i u j e m t -> E. b E. l E. n E. z E. r ((i = pr (lra_leave n z) r /\ e = ms l) /\
				((lrl_hidden M Y x b u j /\ lrl_names j e m t) /\ lrl_scopes M Y A s r x b l n z))") '(lrlScopesPopLeave hA))
		(theorem F pub lrl_scopesEmpty ((M Y A class) (i u j e n z set) (hA "xSet A"))
			(flat #"lrl_scopes M Y A mz i u j e n z -> (i = mz /\ u = A) /\ (lrl_names j mz mz mz /\ (e = mz /\ (n = mz /\ z = mz)))")
			(back '(0 i u j e n . z) 'Lid
				(λ (l) (let ((is (at-of l))) `(iand (iand ,(is 'i) ,(is 'u)) (iand
					(mpbird (Lsyl lrlNamesAsC (iand ,(is 'j) (iand ,refl (iand ,refl ,refl)))) ,(snd (fst 'anr))) (iand ,(is 'e) (iand ,(is 'n) ,(is 'z)))))))
				clashed clashed clashed))
))
