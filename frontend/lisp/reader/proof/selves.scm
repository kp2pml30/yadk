# The datum of a node is the same value in the dialect and in the machine of the meaning, for any program
(define-library (frontend lisp reader proof selves)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp push ops) use-all)
		(prefix (only (frontend lisp push leaves) F) frontend/lisp/push/leaves:)
		(prefix (only (frontend lisp reader proof leaves) F) frontend/lisp/reader/proof/leaves:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/selves"))
		(import-unit F frontend/lisp/reader/proof/leaves:F)
		(import-unit F frontend/lisp/push/leaves:F)

		# -- The leaves
		(define (plain p) `(Lsyl (lwlPlainAt xSetS) ,p))
		(theorem F lrnSelfSym ((M class) (d b set)) #"d = lp_sym b -> lwlSelf M d" `(mpbird (Lsyl lwlSelfC Lid) (La1i (ax_mp (lwlSym xSetS) (lwlPlainAt (xSetP ,(num-set 10) xSetS))))))
		(theorem F lrnSelfNamed ((M class) (l d set) (bound b set)) #"lrn_named l d -> lwlSelf M d"
			(cases* 'Lid
				(cases* 'anr (plain '(Lsyl lqkTrue (Lsyl anr anr))) (plain '(Lsyl lqkFalse (Lsyl anr anr))))
				`(Lsyl (!! eex b (Lsyl lrnSelfSym anr)) ,(snd 'anr))))
		(theorem F lrnSelfInteger ((M V class) (d set)) #"lrn_integer V d -> lwlSelf M d"
			(open 'Lid (list '(s n) (cases* (snd 'anr) (plain '(Lsyl lqkDiff (Lsyl anr anr))) (plain '(Lsyl lqkDiff (Lsyl anr anr)))))))
		(theorem F lrnSelfText ((M class) (d s set)) #"d = lp_utf8 s -> lwlSelf M d"
			`(mpbird (Lsyl lwlSelfC Lid) (La1i (ax_mp (ax_mp (lwlBytes xSetS) (lwlPlainAt (xSetP ,(num-set 4) xSetS)))
				(lwlTypeAt ,(tset '(2 (8 . 117) 2 (8 . 116) 2 (8 . 102) 2 (8 . 56) 0 . 0)) (xSetP ,(num-set 4) xSetS))))))
		(theorem F lrnSelfString ((M T V Q class) (d set)) #"lrn_string T V Q d -> lwlSelf M d"
			(open 'Lid (list '(l b s) '(Lsyl lrnSelfText (Lsyl anr anr)))))
		(theorem F lrnSelfSymbol ((M Y V class) (d set)) #"lrn_symbol Y V d -> lwlSelf M d" (open 'Lid (list '(w l) '(Lsyl (!! lrnSelfNamed b1) (Lsyl anr anr)))))
		(theorem F lrnSelfLeaf ((M Y T class) (k v q d set)) #"pr k (pr v (pr q d)) e. lrn_leafs Y T -> lwlSelf M d"
			(cases* 'lrn_leafsOf '(Lsyl lrnSelfSymbol (Lsyl anr anr))
				(cases* 'anr '(Lsyl lrnSelfInteger (Lsyl anr anr)) '(Lsyl lrnSelfString (Lsyl anr anr)))))
		(theorem F lrnSelfBytes ((M class) (c set)) #"lwlSelf M (lp_bytes c)" `(ax_mp (lwlBytes xSetS) (lwlPlainAt (xSetP ,(num-set 4) xSetS))))
		(theorem F lrnSelfNil ((M class)) #"lwlSelf M lm_nil" `(ax_mp tru (Lsyl (lwlPlainAt ,(tset '(0 . 0))) (!! opsUse a1 (La1i ,(tset '(0 . 0))) (mpbid (Lsyl lpiPlainC anr) (Lsyl lwlNil anr))))))

		# -- By induction all nodes, and all lists of nodes
		(def F local lrnSelfNodeAt ((M X E D V class)) wff #"V = lrn_node X E D -> lwlSelf M D")
		(def F local lrnSelfRowAt ((M W P S E D V class)) wff #"V = lrn_row W P S E D -> lwlSelf M D")
		(def F local lrnSelfNodes ((M V class) (dummy x e d set)) wff #"A. x A. e A. d lrnSelfNodeAt M x e d V")
		(def F local lrnSelfRows ((M V class) (dummy w p s e d set)) wff #"A. w A. p A. s A. e A. d lrnSelfRowAt M w p s e d V")
		(def F local lrnSelfOf ((M V class)) wff #"lrnSelfNodes M V /\ lrnSelfRows M V")
		(def F local lrnSelves ((M class) (dummy y set)) class #"{y | lrnSelfOf M y}")
		(theorem F lrnSelfNodeAtC ((M X E D Y F C V class)) #"X = Y /\ (E = F /\ D = C) -> (lrnSelfNodeAt M X E D V <-> lrnSelfNodeAt M Y F C V)" (proof (by congr)))
		(theorem F lrnSelfRowAtC ((M W P S E D U O T F C V class))
			#"W = U /\ (P = O /\ (S = T /\ (E = F /\ D = C))) -> (lrnSelfRowAt M W P S E D V <-> lrnSelfRowAt M U O T F C V)" (proof (by congr)))
		(theorem F lrnSelfOfC ((M X Y class)) #"X = Y -> (lrnSelfOf M X <-> lrnSelfOf M Y)" (proof (by congr)))
		(theorem F lrnSelvesAt ((M class) (y set)) #"y ec. lrnSelves M <-> lrnSelfOf M y" '(!! mBeta y1 (Lsyl lrnSelfOfC (bi2i mSetEq))))
		(theorem F lrnSelfNodesAll ((M class) (y x e d set)) #"lrnSelfNodes M y -> lrnSelfNodeAt M x e d y" (use-all '(x1 e1 d1) '(x e d) 'lrnSelfNodeAtC))
		(theorem F lrnSelfRowsAll ((M class) (y w p s e d set)) #"lrnSelfRows M y -> lrnSelfRowAt M w p s e d y" (use-all '(w1 p1 s1 e1 d1) '(w p s e d) 'lrnSelfRowAtC))
		(define (self-in tree all part)
			`(!! opsUse y1 (La1i ,(tset tree)) (Lmpd anr (Lsyl ,all (Lsyl ,part (Lsyl (bi1i lrnSelvesAt) (Lsyl sx_elAt (mpbird (Lsyl lnInC (iand anr ,refl)) anl))))))))
		(theorem F lrnSelvesNode ((M class) (x e d set)) #"lrn_node x e d e. lrnSelves M -> lwlSelf M d" (self-in '(0 x e . d) 'lrnSelfNodesAll 'anl))
		(theorem F lrnSelvesRow ((M class) (w p s e d set)) #"lrn_row w p s e d e. lrnSelves M -> lwlSelf M d" (self-in '(1 w p s e . d) 'lrnSelfRowsAll 'anr))
		(theorem F lrnSelfPair ((M class) (c d set)) #"lwlSelf M c /\ lwlSelf M d -> lwlSelf M (lm_pair c d)" 'lpiPair)
		(define hyp #"(A. z (z es. i -> z ec. lrnSelves M) /\ lrnStep N B (lrn_leafs Y T) i y) /\ y = ")
		(define opaque '(lrn_slot lrn_listing lp_octets lrn_leafs lwlSelf lrnSelves))
		(theorem F lrnSelfNodeStep ((M N B Y T class) (i y x e d set) (bound z set)) (str hyp "lrn_node x e d -> lwlSelf M d")
			`(:steps (by decide ,@opaque (through lrnSelfLeaf lrnSelvesRow) (back lrnSelfBytes) (same lwlSelfC lrnSlotC lrnAtC lrnListingC lrnOctetsC))))
		(theorem F lrnSelfRowStep ((M N B Y T class) (i y w p s e d set) (bound z set)) (str hyp "lrn_row w p s e d -> lwlSelf M d")
			`(:steps (by decide ,@opaque (through lrnSelvesNode lrnSelvesRow lrnSelfPair) (back lrnSelfNil) (same lwlSelfC lrnSlotC lrnAtC lrnListingC lrnOctetsC))))
		(theorem F lrnSelvesAll ((M N B Y T X class)) #"sx_ind (lrn_rule N B (lrn_leafs Y T)) X -> X e. lrnSelves M"
			`(!! sx_indInd2 i y z (exp (Lsyl (bi2i lrnSelvesAt) (Lsyl (iand
				(!! iald x1 (!! iald e1 (!! iald d1 (exp (!! lrnSelfNodeStep z)))))
				(!! iald w1 (!! iald p1 (!! iald s1 (!! iald e1 (!! iald d1 (exp (!! lrnSelfRowStep z)))))))) (anim2 (bi1i lrnAt)))))))
		(theorem F pub lrn_isItself ((N B Y T class) (x e d set) (bound m set)) #"lrn_is N B (lrn_leafs Y T) x e d -> A. m lpr_value m d d"
			'(!! iald m (Lsyl lrnSelvesNode lrnSelvesAll)))
))
