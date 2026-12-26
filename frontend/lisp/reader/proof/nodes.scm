# Which datum a complete node is, and the nodes of a list: from the words of the arena, by a rule
(define-library (frontend lisp reader proof nodes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp source once) grows)
		(only (frontend lisp push ops) use-all)
		(only (frontend lisp push intro) close-0 close-1 close-2)
		(prefix (only (frontend lisp reader proof tree) F) frontend/lisp/reader/proof/tree:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/nodes"))
		(import-unit F frontend/lisp/reader/proof/tree:F)

		# -- The memory of the nodes
		(def F lrn_at ((B I class)) class #"pAdd B (pMul u20 I)")
		(def F lrn_slot ((M B I J X class)) wff #"mem_raw_loadRel M (pAdd (lrn_at B I) (pMul u8 J)) u8 X")
		(theorem F lrnSlotC ((M N B C I J K L X Y class))
			#"M = N /\ (B = C /\ (I = J /\ (K = L /\ X = Y))) -> (lrn_slot M B I K X <-> lrn_slot N C J L Y)" (proof (by congr)))
		(theorem F lrnAtC ((B C I J class)) #"B = C /\ I = J -> lrn_at B I = lrn_at C J" (proof (by congr)))
		(theorem F lrnSlotNat ((M B I J X class)) #"lrn_slot M B I J X -> pNat X" 'lrtLoadNat)
		(theorem F lrnSlotOne ((M B I J X Y class)) #"lrn_slot M B I J X /\ lrn_slot M B I J Y -> X = Y" '(imp abp_loadUniq))

		# -- The rule. A node: `<0, <X, <E, D>>>`; a list of the kind W from P: `<1, <W, <P, <S, <E, D>>>>>`
		(def F lrn_node ((X E D class)) class #"pr mz (pr X (pr E D))")
		(def F lrn_row ((W P S E D class)) class #"pr u1 (pr W (pr P (pr S (pr E D))))")
		(def F lrn_listed ((W class)) wff #"W = Tb1 u1 \/ W = u4")
		(theorem F lrnListedC ((W V class)) #"W = V -> (lrn_listed W <-> lrn_listed V)" (proof (by congr)))
		(def F lrn_some ((A class) (dummy x a set)) wff #"E. x E. a A = lm_pair x a")
		(def F lrn_listing ((W D class)) wff #"lrn_listed W /\ (W = u4 -> lrn_some D)")
		(theorem F lrnListingC ((W D V C class)) #"W = V /\ D = C -> (lrn_listing W D <-> lrn_listing V C)" (proof (by congr)))
		(theorem F lrnSomeOf ((d c set)) #"lrn_some (lm_pair d c)"
			`(ax_mp tru (!! xPut x1 xSetS (!! xPut a1 xSetS (sylc xPairEq ,refl (sylc xPairEq ,(sym (at 2 1)) ,(sym (at 2 2))))))))
		(def F lrn_nodeEdge((M B Q class) (i y set) (dummy x e d k v q w p s c set)) wff
			(flat #"E. x E. e E. d E. k E. v E. q (((pr k (pr v (pr q d)) e. Q /\ ((pNat x /\ pNat e) /\ paLT x e)) /\
					(lrn_slot M B x mz k /\ (lrn_slot M B x u1 v /\ lrn_slot M B x (Tb1 u1) q))) /\ y = lrn_node x e d) \/
				(E. x E. e E. d E. w E. p E. s (((lrn_listing w d /\ (pNat x /\ paLT x s)) /\
					((lrn_slot M B x mz w /\ lrn_slot M B x u1 p) /\ lrn_row w p s e d e. i)) /\ y = lrn_node x e d) \/
				E. x E. e E. d E. p E. s E. c (((lp_octets d c /\ (pNat x /\ paLT x s)) /\
					((lrn_slot M B x mz (Tb1 u2) /\ lrn_slot M B x u1 p) /\ lrn_row (Tb1 u1) p s e d e. i)) /\ y = lrn_node x e (lp_bytes c)))"))
		(def F lrn_rowEdge ((M B class) (i y set) (dummy w s e p r a b c d set)) wff
			(flat #"E. s E. e (((pNat s /\ pNat e) /\ ~ paLT e s) /\ y = lrn_row (Tb1 u1) mz s e lm_nil) \/
				(E. w E. s E. e E. p E. r E. a E. b E. c E. d (((p = lrn_at B a /\ (pNat s /\ ~ paLT a s)) /\
					(lrn_slot M B a u2 r /\ (lrn_node a b c e. i /\ lrn_row w r b e d e. i))) /\ y = lrn_row w p s e (lm_pair c d)) \/
				E. s E. e E. p E. a E. b E. d (((p = lrn_at B a /\ (pNat s /\ ~ paLT a s)) /\ ((pNat e /\ ~ paLT e b) /\
					(lrn_slot M B a u2 mz /\ lrn_node a b d e. i))) /\ y = lrn_row u4 p s e d))"))
		(def F local lrnStep ((M B Q class) (i y set)) wff #"lrn_nodeEdge M B Q i y \/ lrn_rowEdge M B i y")
		(def F lrn_rule ((M B Q class) (dummy i y set)) class #"relationClass i y (lrn_nodeEdge M B Q i y \/ lrn_rowEdge M B i y)")
		(def F lrn_is ((M B Q X E D class)) wff #"sx_ind (lrn_rule M B Q) (lrn_node X E D)")
		(def F lrn_list ((M B Q W P S E D class)) wff #"sx_ind (lrn_rule M B Q) (lrn_row W P S E D)")
		(theorem F lrnStepC ((M B Q class) (i y j x set)) #"i = j /\ y = x -> (lrnStep M B Q i y <-> lrnStep M B Q j x)" (proof (by congr)))
		(theorem F lrnAt ((M B Q class) (i y set)) #"iterEdge i y (lrn_rule M B Q) <-> lrnStep M B Q i y"
			`(!! relationAt i1 y1 @ exp @ Lsyl lrnStepC (iand ,(eqs 'anl) ,(eqs 'anr))))
		(define (decided . more) `(:steps (by decide lrn_slot lrn_listing lp_octets ,@more (same lrnSlotC lrnAtC lrnListingC lrnOctetsC))))
		(theorem F lrnOctetsC ((A B C D class)) #"A = C /\ B = D -> (lp_octets A B <-> lp_octets C D)" (proof (by congr)))
		(theorem F lrnMore ((M B Q class) (r s y set) (bound z set)) #"A. z (z es. r -> z ec. s) /\ lrnStep M B Q r y -> lrnStep M B Q s y" (decided))
		(theorem F lrnMono ((M B Q class)) #"sx_mono (lrn_rule M B Q)" (grows 'lrnAt 'lrnMore))

		# -- A node and a list from their parts
		(define (step-0 facts y) (str "(" facts ") /\\ y = " y " -> lrnStep M B Q i y"))
		(define (step-2 facts u z y) (str "(((((" facts ") /\\ u = " u ") /\\ z = " z ") /\\ y = " y #") /\ u es. i) /\ z es. i -> lrnStep M B Q i y"))
		(define leaf-facts
			(flat #"(pr k (pr v (pr q d)) e. Q /\ ((pNat x /\ pNat e) /\ paLT x e)) /\ (lrn_slot M B x mz k /\ (lrn_slot M B x u1 v /\ lrn_slot M B x (Tb1 u1) q))"))
		(theorem F lrnLeafStep ((M B Q class) (x e d k v q y i set)) (step-0 leaf-facts "lrn_node x e d") (decided))
		(theorem F pub lrn_leaf ((M B Q class) (x e d k v q set)) (str leaf-facts " -> lrn_is M B Q x e d") (close-0 'lrnAt 'lrnLeafStep '(0 x e . d)))
		(define list-facts #"(lrn_listing w d /\ (pNat x /\ paLT x s)) /\ (lrn_slot M B x mz w /\ lrn_slot M B x u1 p)")
		(theorem F lrnListStep ((M B Q class) (x e d w p s u z y i set)) (step-2 list-facts "lrn_row w p s e d" "lrn_row w p s e d" "lrn_node x e d") (decided))
		(theorem F pub lrn_listNode ((M B Q class) (x e d w p s set)) (str "(" list-facts #") /\ lrn_list M B Q w p s e d -> lrn_is M B Q x e d")
			(close-1 'lrnAt 'lrnListStep '(0 x e . d) 'anl 'anr))
		(define octets-facts #"(lp_octets d c /\ (pNat x /\ paLT x s)) /\ (lrn_slot M B x mz (Tb1 u2) /\ lrn_slot M B x u1 p)")
		(theorem F lrnOctetsStep ((M B Q class) (x e d c p s u z y i set))
			(step-2 octets-facts "lrn_row (Tb1 u1) p s e d" "lrn_row (Tb1 u1) p s e d" "lrn_node x e (lp_bytes c)") (decided))
		(theorem F pub lrn_octetsNode ((M B Q class) (x e d c p s set)) (str "(" octets-facts #") /\ lrn_list M B Q (Tb1 u1) p s e d -> lrn_is M B Q x e (lp_bytes c)")
			(close-1 'lrnAt 'lrnOctetsStep '(0 x e 4 . c) 'anl 'anr))
		(define none-facts #"(pNat s /\ pNat e) /\ ~ paLT e s")
		(theorem F lrnNoneStep ((M B Q class) (s e y i set)) (step-0 none-facts "lrn_row (Tb1 u1) mz s e lm_nil") (decided))
		(theorem F pub lrn_none ((M B Q class) (s e set)) (str none-facts " -> lrn_list M B Q (Tb1 u1) mz s e lm_nil") (close-0 'lrnAt 'lrnNoneStep '(1 3 0 s e 0 . 0)))
		(define more-facts #"(p = lrn_at B a /\ (pNat s /\ ~ paLT a s)) /\ lrn_slot M B a u2 r")
		(theorem F lrnMoreStep ((M B Q class) (w s e p r a b c d u z y i set))
			(step-2 more-facts "lrn_node a b c" "lrn_row w r b e d" "lrn_row w p s e (lm_pair c d)") (decided))
		(theorem F pub lrn_more ((M B Q class) (w s e p r a b c d set))
			(str "(" more-facts #") /\ (lrn_is M B Q a b c /\ lrn_list M B Q w r b e d) -> lrn_list M B Q w p s e (lm_pair c d)")
			(close-2 'lrnAt 'lrnMoreStep '(1 w p s e 2 c . d) 'anl (fst 'anr) (snd 'anr)))
		(define last-facts #"(p = lrn_at B a /\ (pNat s /\ ~ paLT a s)) /\ ((pNat e /\ ~ paLT e b) /\ lrn_slot M B a u2 mz)")
		(theorem F lrnLastStep ((M B Q class) (s e p a b d u z y i set)) (step-2 last-facts "lrn_node a b d" "lrn_node a b d" "lrn_row u4 p s e d") (decided))
		(theorem F pub lrn_last ((M B Q class) (s e p a b d set)) (str "(" last-facts #") /\ lrn_is M B Q a b d -> lrn_list M B Q u4 p s e d")
			(close-1 'lrnAt 'lrnLastStep '(1 4 p s e . d) 'anl 'anr))

		# -- What a change of the memory keeps
		(def F lrn_field ((J class)) wff #"pNat J /\ paLT J u4")
		(def F lrn_kept ((M N B L H Z class) (dummy i j x set)) wff
			(flat #"A. i A. j A. x ((((pNat i /\ ~ paLT i L) /\ paLT i H) /\ lrn_field j) /\ lrn_slot M B i j x -> (i = Z /\ j = u2) \/ lrn_slot N B i j x)"))
		(def F lrn_less ((Q R class) (dummy z set)) wff #"A. z (z ec. Q -> z ec. R)")
		(def F local lrnKeptOne ((M N B L H Z I J X class)) wff
			(flat #"(((pNat I /\ ~ paLT I L) /\ paLT I H) /\ lrn_field J) /\ lrn_slot M B I J X -> (I = Z /\ J = u2) \/ lrn_slot N B I J X"))
		(theorem F lrnKeptOneC ((M N B L H Z I J X K D Y class))
			#"I = K /\ (J = D /\ X = Y) -> (lrnKeptOne M N B L H Z I J X <-> lrnKeptOne M N B L H Z K D Y)" (proof (by congr)))
		(theorem F lrnKeptSet ((M N B L H Z class) (i j x set)) #"lrn_kept M N B L H Z -> lrnKeptOne M N B L H Z i j x"
			(use-all '(i1 j1 x1) '(i j x) 'lrnKeptOneC))
		(theorem F lrnKept ((M N B L H Z I J X class))
			(flat #"lrn_kept M N B L H Z /\ ((((pNat I /\ ~ paLT I L) /\ paLT I H) /\ lrn_field J) /\ lrn_slot M B I J X) ->
				(I = Z /\ J = u2) \/ lrn_slot N B I J X")
			`(!! opsUse i (Lsyl lrtNatSet ,(fst (fst (fst (fst 'anr))))) (!! opsUse j (Lsyl lrtNatSet ,(fst (snd (fst (down 'anr)))))
				(!! opsUse x (Lsyl lrtNatSet (Lsyl lrnSlotNat ,(snd (downs 2 'anr))))
					(Lmpd ,(downs 3 'anr) (mpbid (Lsyl lrnKeptOneC (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))) (Lsyl lrnKeptSet ,(up 4))))))))
))
