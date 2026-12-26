# A complete node is the same datum in a memory that has the same nodes, but for what is next to it
(define-library (frontend lisp reader proof stays)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp push ops) use-all)
		(prefix (only (frontend lisp reader proof nodes) F) frontend/lisp/reader/proof/nodes:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/stays"))
		(import-unit F frontend/lisp/reader/proof/nodes:F)

		# -- A smaller range of nodes
		(theorem F lrnFrom ((I A L class)) #"((pNat I /\ pNat A) /\ pNat L) /\ (~ paLT I A /\ ~ paLT A L) -> ~ paLT I L" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F lrnBelow2 ((I C H class)) #"((pNat I /\ pNat C) /\ pNat H) /\ (paLT I C /\ ~ paLT H C) -> paLT I H" (proof (by lia :cert ((0 1) (1 1)))))
		(def F local lrnOut ((Z A C class)) wff #"paLT Z A \/ ~ paLT Z C")
		(theorem F lrnOutNo ((I Z A C class)) #"lrnOut Z A C /\ (~ paLT I A /\ paLT I C) -> ~ I = Z"
			(cases* 'anl
				`(mtand ,(fst (snd 'anl)) (mpbird (Lsyl word_ltCongL anr) (Lsyl anr anl)))
				`(mtand anr (mpbid (Lsyl word_ltCongL anr) ,(snd (snd (up 2)))))))
		(def F local lrnWithin ((L H Z A C class)) wff #"((pNat L /\ pNat H) /\ (pNat A /\ pNat C)) /\ ((~ paLT A L /\ ~ paLT H C) /\ lrnOut Z A C)")
		(theorem F lrnNarrow ((M N B L H Z A C Y class)) #"lrn_kept M N B L H Z /\ lrnWithin L H Z A C -> lrn_kept M N B A C Y"
			`(!! iald i1 (!! iald j1 (!! iald x1 (exp (orrd (Lmpd
				(Lsyl lrnKept (iand ,(fst (up 1)) (iand (iand (iand (iand
					,(fst (fst (fst (fst 'anr))))
					(Lsyl lrnFrom (iand (iand (iand ,(fst (fst (fst (fst 'anr)))) ,(fst (snd (fst (snd 'anl))))) ,(fst (fst (fst (snd 'anl)))))
						(iand ,(snd (fst (fst (fst 'anr)))) ,(fst (fst (snd (snd 'anl))))))))
					(Lsyl lrnBelow2 (iand (iand (iand ,(fst (fst (fst (fst 'anr)))) ,(snd (snd (fst (snd 'anl))))) ,(snd (fst (fst (snd 'anl)))))
						(iand ,(snd (fst (fst 'anr))) ,(snd (fst (snd (snd 'anl))))))))
					,(snd (fst 'anr))) ,(snd 'anr))))
				(eord
					(Lsyl absurd (Lsyl (bi2i notan) (orld (Lsyl lrnOutNo (iand ,(snd (snd (snd 'anl))) (iand ,(snd (fst (fst (fst 'anr)))) ,(snd (fst (fst 'anr)))))))))
					(La1i Lid)))))))))

		# -- What the memories have in common for a node, and for a list
		(define (field j) `(ax_mp tru (iand (La1i ,(nat j)) (La1i ,(lt j 4)))))
		(theorem F lrnOwn ((M N B X E J V class) (hf #"lrn_field J") (hn #"~ J = u2"))
			#"(lrn_kept M N B X E X /\ (pNat X /\ paLT X E)) /\ lrn_slot M B X J V -> lrn_slot N B X J V"
			`(Lmpd (Lsyl lrnKept (iand ,(fst 'anl) (iand (iand (iand (iand ,(fst (snd 'anl)) (Lsyl ordIrrefl ,(fst (snd 'anl)))) ,(snd (snd 'anl))) (La1i hf)) anr)))
				(eord (La1i (Lsyl (ax_mp hn absurd) anr)) (La1i Lid))))
		(define (own-text j) (str #"(lrn_kept M N B x e x /\ (pNat x /\ paLT x e)) /\ lrn_slot M B x " j " V -> lrn_slot N B x " j " V"))
		(theorem F lrnOwnKind ((M N B V class) (x e set)) (own-text "mz") `(lrnOwn ,(field 0) ,(ne 0 2)))
		(theorem F lrnOwnValue ((M N B V class) (x e set)) (own-text "u1") `(lrnOwn ,(field 1) ,(ne 1 2)))
		(theorem F lrnOwnPlace ((M N B V class) (x e set)) (own-text "(Tb1 u1)") `(lrnOwn ,(field 3) ,(ne 3 2)))
		(def F local lrnKeepNode ((M N B Q R X E D class)) wff
			#"((pNat X /\ pNat E) /\ paLT X E) /\ (lrn_kept M N B X E X /\ lrn_less Q R -> lrn_is N B R X E D)")
		(def F local lrnKeepRow ((M N B Q R W P S E D class)) wff
			#"((pNat S /\ pNat E) /\ ~ paLT E S) /\ (lrn_kept M N B S E E /\ lrn_less Q R -> lrn_list N B R W P S E D)")
		(theorem F lrnKeepNodeC ((M N B Q R X E D Y F C class)) #"X = Y /\ (E = F /\ D = C) -> (lrnKeepNode M N B Q R X E D <-> lrnKeepNode M N B Q R Y F C)" (proof (by congr)))
		(theorem F lrnKeepRowC ((M N B Q R W P S E D V O T F C class))
			#"W = V /\ (P = O /\ (S = T /\ (E = F /\ D = C))) -> (lrnKeepRow M N B Q R W P S E D <-> lrnKeepRow M N B Q R V O T F C)" (proof (by congr)))
		(theorem F lrnNodeEnds ((M N B Q R X E D class)) #"lrnKeepNode M N B Q R X E D -> (pNat X /\ pNat E) /\ paLT X E" 'anl)
		(theorem F lrnRowEnds ((M N B Q R W P S E D class)) #"lrnKeepRow M N B Q R W P S E D -> (pNat S /\ pNat E) /\ ~ paLT E S" 'anl)
		(theorem F lrnLtLe ((X S E class)) #"((pNat X /\ pNat S) /\ pNat E) /\ (paLT X S /\ ~ paLT E S) -> paLT X E" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F lrnLeTrans ((X Y Z class)) #"((pNat X /\ pNat Y) /\ pNat Z) /\ (~ paLT Y X /\ ~ paLT Z Y) -> ~ paLT Z X" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F lrnLtNot ((X Y class)) #"(pNat X /\ pNat Y) /\ paLT X Y -> ~ paLT Y X" (proof (by lia :cert ((0 1)))))
		# the list in the node X, the node A of a list, and the list behind it
		(theorem F lrnInnerRow ((M N B Q R W class) (x e p s d set))
			#"((lrn_kept M N B x e x /\ lrn_less Q R) /\ lrnKeepRow M N B Q R W p s e d) /\ (pNat x /\ paLT x s) -> lrn_list N B R W p s e d"
			(let ((ends '(Lsyl lrnRowEnds anlr)))
				`(Lmpd (iand (Lsyl lrnNarrow (iand ,(fst (fst 'anl)) (iand
						(iand (iand anrl ,(snd (fst ends))) ,(fst ends))
						(iand (iand (Lsyl lrnLtNot (iand (iand anrl ,(fst (fst ends))) anrr)) (Lsyl ordIrrefl ,(snd (fst ends)))) (orld anrr))))) ,(snd (fst 'anl)))
					,(snd 'anlr))))
		(theorem F lrnInnerNode ((M N B Q R class) (s e a b c set))
			#"((lrn_kept M N B s e e /\ lrn_less Q R) /\ lrnKeepNode M N B Q R a b c) /\ ((pNat s /\ pNat e) /\ (~ paLT a s /\ ~ paLT e b)) -> lrn_is N B R a b c"
			(let ((ends '(Lsyl lrnNodeEnds anlr)))
				`(Lmpd (iand (Lsyl lrnNarrow (iand ,(fst (fst 'anl)) (iand
						(iand anrl ,(fst ends)) (iand anrr (orrd ,(snd 'anrr)))))) ,(snd (fst 'anl)))
					,(snd 'anlr))))
		(theorem F lrnNextRow ((M N B Q R class) (s e w r b d set))
			#"((lrn_kept M N B s e e /\ lrn_less Q R) /\ lrnKeepRow M N B Q R w r b e d) /\ (pNat s /\ ~ paLT b s) -> lrn_list N B R w r b e d"
			(let ((ends '(Lsyl lrnRowEnds anlr)))
				`(Lmpd (iand (Lsyl lrnNarrow (iand ,(fst (fst 'anl)) (iand
						(iand (iand anrl ,(snd (fst ends))) ,(fst ends))
						(iand (iand anrr (Lsyl ordIrrefl ,(snd (fst ends)))) (orrd (Lsyl ordIrrefl ,(snd (fst ends)))))))) ,(snd (fst 'anl)))
					,(snd 'anlr))))
		(theorem F lrnNextSlot ((M N B R class) (s e a set))
			#"(lrn_kept M N B s e e /\ ((pNat a /\ pNat e) /\ (~ paLT a s /\ paLT a e))) /\ lrn_slot M B a u2 R -> lrn_slot N B a u2 R"
			`(Lmpd (Lsyl lrnKept (iand ,(fst 'anl) (iand (iand (iand (iand ,(fst (fst (snd 'anl))) ,(fst (snd (snd 'anl)))) ,(snd (snd (snd 'anl)))) (La1i ,(field 2))) anr)))
				(eord (Lsyl absurd (Lsyl (bi2i notan) (orld (mtand (Lsyl ordIrrefl ,(snd (fst (snd 'anl)))) (mpbid (Lsyl word_ltCongL anr) ,(down (snd (snd (snd 'anl)))))))))
					(La1i Lid))))

		# -- Each way in which a node or a list comes about
		(define parts '(lrn_slot lrn_listing lp_octets lrn_kept lrn_less lrn_is lrn_list lrnKeepNode lrnKeepRow))
		(theorem F lrnListC ((M B Q W P S E D V O T F C class))
			#"W = V /\ (P = O /\ (S = T /\ (E = F /\ D = C))) -> (lrn_list M B Q W P S E D <-> lrn_list M B Q V O T F C)" (proof (by congr)))
		(define same '(same lrnListC lrnSlotC lrnAtC lrnListingC lrnOctetsC lrnKeepNodeC lrnKeepRowC))
		(define (decided . more) `(:steps (by decide ,@parts ,@more ,same)))
		(theorem F lrnLessIn ((X Q R class) (bound z y set)) #"A. z (z ec. Q -> z ec. R) /\ X e. Q -> X e. R"
			(open '(Lsyl (bi1i (!! df_clel y)) anr)
				(list '(y) `(Lsyl (bi2i (!! df_clel y)) ,(ex '(y) `(iand ,(fst 'anr) (Lmpd ,(snd 'anr) (Lsyl (!! seq_sp z) ,(down 'anl)))))))))
		(theorem F lrnLessAt ((Q R class) (k v q d set)) #"lrn_less Q R /\ pr k (pr v (pr q d)) e. Q -> pr k (pr v (pr q d)) e. R" '(!! lrnLessIn z1 y1))
		(define both #"lrn_kept M N B x e x /\ lrn_less Q R")
		(define both-row #"lrn_kept M N B s e e /\ lrn_less Q R")
		# the ends, then the node in the other memory
		(define leaf-facts
			(flat #"(pr k (pr v (pr q d)) e. Q /\ ((pNat x /\ pNat e) /\ paLT x e)) /\ (lrn_slot M B x mz k /\ (lrn_slot M B x u1 v /\ lrn_slot M B x (Tb1 u1) q))"))
		(theorem F lrnStaysLeaf ((M N B Q R class) (x e d k v q set)) (str "(" leaf-facts #") /\ (" both ") -> lrn_is N B R x e d")
			(decided '(through lrnOwnKind lrnOwnValue lrnOwnPlace lrnLessAt lrn_leaf)))
		(theorem F lrnKeepLeaf ((M N B Q R class) (x e d k v q set)) (str leaf-facts " -> lrnKeepNode M N B Q R x e d")
			`(iand ,(snd 'anl) (exp lrnStaysLeaf)))
		(define list-facts #"((lrn_listing w d /\ (pNat x /\ paLT x s)) /\ (lrn_slot M B x mz w /\ lrn_slot M B x u1 p)) /\ lrnKeepRow M N B Q R w p s e d")
		(define octets-facts
			#"((lp_octets d c /\ (pNat x /\ paLT x s)) /\ (lrn_slot M B x mz (Tb1 u2) /\ lrn_slot M B x u1 p)) /\ lrnKeepRow M N B Q R (Tb1 u1) p s e d")
		(define list-ends
			(let ((ends '(Lsyl lrnRowEnds anr)) (own (snd (fst 'anl))))
				`(iand (iand ,(fst own) ,(snd (fst ends))) (Lsyl lrnLtLe (iand (iand (iand ,(fst own) ,(fst (fst ends))) ,(snd (fst ends))) (iand ,(snd own) ,(snd ends)))))))
		(theorem F lrnListEnds ((M N B Q R class) (x e d w p s set)) (str list-facts #" -> (pNat x /\ pNat e) /\ paLT x e") list-ends)
		(theorem F lrnOctetsEnds ((M N B Q R class) (x e d c p s set)) (str octets-facts #" -> (pNat x /\ pNat e) /\ paLT x e") list-ends)
		(theorem F lrnStaysList ((M N B Q R class) (x e d w p s set))
			(str "((" list-facts #") /\ ((pNat x /\ pNat e) /\ paLT x e)) /\ (" both ") -> lrn_is N B R x e d")
			(decided '(through lrnOwnKind lrnOwnValue lrnInnerRow lrn_listNode)))
		(theorem F lrnStaysOctets ((M N B Q R class) (x e d c p s set))
			(str "((" octets-facts #") /\ ((pNat x /\ pNat e) /\ paLT x e)) /\ (" both ") -> lrn_is N B R x e (lp_bytes c)")
			(decided '(through lrnOwnKind lrnOwnValue lrnInnerRow lrn_octetsNode)))
		(theorem F lrnKeepList ((M N B Q R class) (x e d w p s set)) (str list-facts " -> lrnKeepNode M N B Q R x e d")
			'(iand lrnListEnds (exp (Lsyl lrnStaysList (iand (iand anl (Lsyl lrnListEnds anl)) anr)))))
		(theorem F lrnKeepOctets ((M N B Q R class) (x e d c p s set)) (str octets-facts " -> lrnKeepNode M N B Q R x e (lp_bytes c)")
			'(iand lrnOctetsEnds (exp (Lsyl lrnStaysOctets (iand (iand anl (Lsyl lrnOctetsEnds anl)) anr)))))
		(theorem F lrnKeepNone ((M N B Q R class) (s e set)) #"(pNat s /\ pNat e) /\ ~ paLT e s -> lrnKeepRow M N B Q R (Tb1 u1) mz s e lm_nil"
			'(iand Lid (exp (Lsyl lrn_none anl))))
		(define more-facts
			#"((p = lrn_at B a /\ (pNat s /\ ~ paLT a s)) /\ lrn_slot M B a u2 r) /\ (lrnKeepNode M N B Q R a b c /\ lrnKeepRow M N B Q R w r b e d)")
		(define last-facts #"((p = lrn_at B a /\ (pNat s /\ ~ paLT a s)) /\ ((pNat e /\ ~ paLT e b) /\ lrn_slot M B a u2 mz)) /\ lrnKeepNode M N B Q R a b d")
		(theorem F lrnAcross ((S A B E class))
			#"((pNat S /\ ~ paLT A S) /\ ((pNat A /\ pNat B) /\ paLT A B)) /\ (pNat E /\ ~ paLT E B) -> ((pNat S /\ pNat E) /\ ~ paLT E S) /\ (paLT A E /\ ~ paLT B S)"
			(proof (by lia :cert ((#false ((0 1) (1 1) (2 1))) (((1 1) (2 1)) ((0 1) (1 1)))))))
		(theorem F lrnMoreEnds ((M N B Q R class) (w s e p r a b c d set)) (str more-facts #" -> ((pNat s /\ pNat e) /\ ~ paLT e s) /\ (paLT a e /\ ~ paLT b s)")
			(let ((row `(Lsyl lrnRowEnds ,(snd 'anr))))
				`(Lsyl lrnAcross (iand (iand ,(snd (fst 'anl)) (Lsyl lrnNodeEnds ,(fst 'anr))) (iand ,(snd (fst row)) ,(snd row))))))
		(theorem F lrnLastEnds ((M N B Q R class) (s e p a b d set)) (str last-facts #" -> ((pNat s /\ pNat e) /\ ~ paLT e s) /\ (paLT a e /\ ~ paLT b s)")
			`(Lsyl lrnAcross (iand (iand ,(snd (fst 'anl)) (Lsyl lrnNodeEnds anr)) ,(fst (snd 'anl)))))
		(define ends #"((pNat s /\ pNat e) /\ ~ paLT e s) /\ (paLT a e /\ ~ paLT b s)")
		(theorem F lrnStaysMore ((M N B Q R class) (w s e p r a b c d set))
			(str "((" more-facts #") /\ (" ends #")) /\ (" both-row ") -> lrn_list N B R w p s e (lm_pair c d)")
			(decided '(through lrnNodeEnds lrnRowEnds lrnNextSlot lrnInnerNode lrnNextRow lrn_more)))
		(theorem F lrnStaysLast ((M N B Q R class) (s e p a b d set))
			(str "((" last-facts #") /\ (" ends #")) /\ (" both-row ") -> lrn_list N B R u4 p s e d")
			(decided '(through lrnNodeEnds lrnNextSlot lrnInnerNode lrn_last)))
		(theorem F lrnKeepMore ((M N B Q R class) (w s e p r a b c d set)) (str more-facts " -> lrnKeepRow M N B Q R w p s e (lm_pair c d)")
			'(iand (Lsyl anl lrnMoreEnds) (exp (Lsyl lrnStaysMore (iand (iand anl (Lsyl lrnMoreEnds anl)) anr)))))
		(theorem F lrnKeepLast ((M N B Q R class) (s e p a b d set)) (str last-facts " -> lrnKeepRow M N B Q R u4 p s e d")
			'(iand (Lsyl anl lrnLastEnds) (exp (Lsyl lrnStaysLast (iand (iand anl (Lsyl lrnLastEnds anl)) anr)))))

		# -- By induction all of them
		(def F local lrnNodeOf ((M N B Q R Y X E D class)) wff #"Y = lrn_node X E D -> lrnKeepNode M N B Q R X E D")
		(def F local lrnRowOf ((M N B Q R Y W P S E D class)) wff #"Y = lrn_row W P S E D -> lrnKeepRow M N B Q R W P S E D")
		(def F local lrnNodesOf ((M N B Q R Y class) (dummy x e d set)) wff #"A. x A. e A. d lrnNodeOf M N B Q R Y x e d")
		(def F local lrnRowsOf ((M N B Q R Y class) (dummy w p s e d set)) wff #"A. w A. p A. s A. e A. d lrnRowOf M N B Q R Y w p s e d")
		(def F local lrnKeepsOf ((M N B Q R Y class)) wff #"lrnNodesOf M N B Q R Y /\ lrnRowsOf M N B Q R Y")
		(def F local lrnKeeps ((M N B Q R class) (dummy y set)) class #"{y | lrnKeepsOf M N B Q R y}")
		(theorem F lrnNodeOfC ((M N B Q R Y X E D A F C class))
			#"X = A /\ (E = F /\ D = C) -> (lrnNodeOf M N B Q R Y X E D <-> lrnNodeOf M N B Q R Y A F C)" (proof (by congr)))
		(theorem F lrnRowOfC ((M N B Q R Y W P S E D V O T F C class))
			#"W = V /\ (P = O /\ (S = T /\ (E = F /\ D = C))) -> (lrnRowOf M N B Q R Y W P S E D <-> lrnRowOf M N B Q R Y V O T F C)" (proof (by congr)))
		(theorem F lrnKeepsOfC ((M N B Q R X Y class)) #"X = Y -> (lrnKeepsOf M N B Q R X <-> lrnKeepsOf M N B Q R Y)" (proof (by congr)))
		(theorem F lrnKeepsAt ((M N B Q R class) (y set)) #"y ec. lrnKeeps M N B Q R <-> lrnKeepsOf M N B Q R y"
			'(!! mBeta y1 (Lsyl lrnKeepsOfC (bi2i mSetEq))))
		(theorem F lrnNodesAll ((M N B Q R class) (y x e d set)) #"lrnNodesOf M N B Q R y -> lrnNodeOf M N B Q R y x e d" (use-all '(x1 e1 d1) '(x e d) 'lrnNodeOfC))
		(theorem F lrnRowsAll ((M N B Q R class) (y w p s e d set)) #"lrnRowsOf M N B Q R y -> lrnRowOf M N B Q R y w p s e d"
			(use-all '(w1 p1 s1 e1 d1) '(w p s e d) 'lrnRowOfC))
		(define (kept-in tree all part)
			`(!! opsUse y1 (La1i ,(tset tree)) (Lmpd anr (Lsyl ,all (Lsyl ,part (Lsyl (bi1i lrnKeepsAt) (Lsyl sx_elAt (mpbird (Lsyl lnInC (iand anr ,refl)) anl))))))))
		(theorem F lrnKeepsNode ((M N B Q R class) (x e d set)) #"lrn_node x e d e. lrnKeeps M N B Q R -> lrnKeepNode M N B Q R x e d" (kept-in '(0 x e . d) 'lrnNodesAll 'anl))
		(theorem F lrnKeepsRow ((M N B Q R W P class) (s e d set) (hw #"xSet W") (hp #"xSet P")) #"lrn_row W P s e d e. lrnKeeps M N B Q R -> lrnKeepRow M N B Q R W P s e d"
			`(!! opsUse w1 (La1i hw) (!! opsUse p1 (La1i hp)
				(!! opsUse y1 (La1i ,(tset '(1 w1 p1 s e . d)))
					(mpbid (Lsyl lrnKeepRowC (iand ,(at 3 1) (iand ,(at 3 2) (iand ,refl (iand ,refl ,refl)))))
						(Lmpd anr (Lsyl lrnRowsAll (Lsyl anr (Lsyl (bi1i lrnKeepsAt) (Lsyl sx_elAt
							(mpbird (Lsyl lnInC (iand ,(tr 'anr `(sylc xPairEq ,refl (sylc xPairEq ,(at 3 1) (sylc xPairEq ,(at 3 2) ,refl)))) ,refl)) ,(up 3))))))))))))
		(theorem F lrnKeepsRowSet ((M N B Q R class) (w p s e d set)) #"lrn_row w p s e d e. lrnKeeps M N B Q R -> lrnKeepRow M N B Q R w p s e d" '(lrnKeepsRow xSetS xSetS))
		(theorem F lrnKeepsRow3 ((M N B Q R class) (p s e d set))
			#"lrn_row (Tb1 u1) p s e d e. lrnKeeps M N B Q R -> lrnKeepRow M N B Q R (Tb1 u1) p s e d" `(lrnKeepsRow ,(num-set 3) xSetS))
		(define hyp #"(A. z (z es. i -> z ec. lrnKeeps M N B Q R) /\ lrnStep M B Q i y) /\ y = ")
		(theorem F lrnKeepNodeStep ((M N B Q R class) (i y x e d set) (bound z set)) (str hyp "lrn_node x e d -> lrnKeepNode M N B Q R x e d")
			(decided '(through lrnKeepsRow3 lrnKeepsRowSet lrnKeepLeaf lrnKeepList lrnKeepOctets)))
		(theorem F lrnKeepRowStep ((M N B Q R class) (i y w p s e d set) (bound z set)) (str hyp "lrn_row w p s e d -> lrnKeepRow M N B Q R w p s e d")
			(decided '(through lrnKeepsNode lrnKeepsRowSet lrnKeepMore lrnKeepLast) '(back lrnKeepNone)))
		(theorem F lrnKeepsAll ((M N B Q R X class)) #"sx_ind (lrn_rule M B Q) X -> X e. lrnKeeps M N B Q R"
			`(!! sx_indInd2 i y z (exp (Lsyl (bi2i lrnKeepsAt) (Lsyl (iand
				(!! iald x1 (!! iald e1 (!! iald d1 (exp (!! lrnKeepNodeStep z)))))
				(!! iald w1 (!! iald p1 (!! iald s1 (!! iald e1 (!! iald d1 (exp (!! lrnKeepRowStep z)))))))) (anim2 (bi1i lrnAt)))))))
		(theorem F pub lrn_isStays ((M N B Q R class) (x e d set)) #"lrn_is M B Q x e d /\ (lrn_kept M N B x e x /\ lrn_less Q R) -> lrn_is N B R x e d"
			`(Lmpd anr (Lsyl anr (Lsyl lrnKeepsNode (Lsyl lrnKeepsAll anl)))))
		(theorem F pub lrn_listStays ((M N B Q R class) (w p s e d set)) #"lrn_list M B Q w p s e d /\ (lrn_kept M N B s e e /\ lrn_less Q R) -> lrn_list N B R w p s e d"
			`(Lmpd anr (Lsyl anr (Lsyl lrnKeepsRowSet (Lsyl lrnKeepsAll anl)))))
		(theorem F pub lrn_isEnds ((M B Q class) (x e d set)) #"lrn_is M B Q x e d -> (pNat x /\ pNat e) /\ paLT x e" '(Lsyl anl (Lsyl lrnKeepsNode (! lrnKeepsAll _ M _ _ Q _))))
		(theorem F pub lrn_listEnds ((M B Q class) (w p s e d set)) #"lrn_list M B Q w p s e d -> (pNat s /\ pNat e) /\ ~ paLT e s" '(Lsyl anl (Lsyl lrnKeepsRowSet (! lrnKeepsAll _ M _ _ Q _))))
))
