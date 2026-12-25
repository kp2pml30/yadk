# A list with a dot. When a list stands behind the dot, its nodes become those of the list around it: the last node before the dot is found
# by a loop from the first one on
(define-library (frontend lisp reader proof dots)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp push ops) use-all)
		(prefix (only (frontend lisp reader proof marks) F) frontend/lisp/reader/proof/marks:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/dots"))
		(import-unit F frontend/lisp/reader/proof/marks:F)
		(define (field j) `(ax_mp tru (iand (La1i ,(nat j)) (La1i ,(lt j 4)))))
		(define (pair a b) `(sylc xPairEq ,a ,b))
		(define nil-set (tset '(0 . 0)))
		(define refl4 `(iand ,refl (iand ,refl ,refl)))

		(def F lrn_aheadBy ((M B Q A Z X N class)) wff #"lrn_slot M B A u2 X /\ lrn_seg M B Q X (lrn_at B Z) (ms A) Z N")
		(def F lrn_ahead ((M B Q A Z class) (dummy x n set)) wff #"(pNat A /\ pNat Z) /\ (A = Z \/ paLT A Z /\ E. x E. n lrn_aheadBy M B Q A Z x n)")

		# -- The first one of the nodes from V to R, by induction
		(def F local lrnFirstAt ((M B Q V R S C A X L class)) wff
			#"(V = lrn_at B A /\ ((pNat A /\ ~ paLT A S) /\ paLT A C)) /\ (lrn_slot M B A u2 X /\ lrn_seg M B Q X R (ms A) C L)")
		(def F local lrnFirst ((M B Q V R S C class) (dummy a x l set)) wff
			#"((pNat S /\ pNat C) /\ ~ paLT C S) /\ (V = R \/ E. a E. x E. l lrnFirstAt M B Q V R S C a x l)")
		(theorem F lrnFirstAtC ((M B Q V R S C A X L D Y K class)) #"A = D /\ (X = Y /\ L = K) -> (lrnFirstAt M B Q V R S C A X L <-> lrnFirstAt M B Q V R S C D Y K)" (proof (by congr)))
		(theorem F lrnFirstC ((M B Q V R S C W T U D class)) #"V = W /\ (R = T /\ (S = U /\ C = D)) -> (lrnFirst M B Q V R S C <-> lrnFirst M B Q W T U D)" (proof (by congr)))
		(theorem F lrnFirstPut ((M B Q V R S C L class) (a x set) (hl #"xSet L"))
			#"((pNat S /\ pNat C) /\ ~ paLT C S) /\ lrnFirstAt M B Q V R S C a x L -> lrnFirst M B Q V R S C"
			`(iand anl (orrd (!! xPut a1 xSetS (!! xPut x1 xSetS (!! xPut l1 hl (mpbird (Lsyl lrnFirstAtC (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))) ,(snd (up 3)))))))))
		(theorem F lrnFirstNone ((M B Q class) (v s c set)) #"(pNat s /\ pNat c) /\ ~ paLT c s -> lrnFirst M B Q v v s c"
			(with-dummies (a1 x1 l1) `(iand Lid (orld ,refl))))
		(theorem F lrnFirstOver ((S A B C class)) #"((pNat S /\ pNat A) /\ ~ paLT A S) /\ (((pNat A /\ pNat B) /\ paLT A B) /\ (pNat C /\ ~ paLT C B)) -> ((pNat S /\ pNat C) /\ ~ paLT C S) /\ (paLT A C /\ ((pNat (ms A) /\ pNat C) /\ ~ paLT C (ms A)))"
			(proof (by lia :cert ((#false ((0 1) (1 1) (2 1))) (((1 1) (2 1)) (#false ((1 1) (2 1))))))))
		(theorem F lrnLtTrans ((A B C class)) #"((pNat A /\ pNat B) /\ pNat C) /\ (paLT A B /\ paLT B C) -> paLT A C" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F lrnSegNoneUp ((M B Q class) (r o c set)) #"(pNat (ms o) /\ pNat c) /\ ~ paLT c (ms o) -> lrn_seg M B Q r r (ms o) c lm_nil"
			`(!! opsUse s1 (La1i lrnSuccSet) (mpbid (Lsyl lrnSegC (iand ,refl (iand ,refl (iand anr (iand ,refl ,refl)))))
				(Lsyl lrn_segNone (mpbird (Lsyl lrnBoundsC anr) ,(up 1))))))
		(theorem F lrnSegMoreUp ((M B Q class) (v r o c l a b d set))
			#"((lrn_is M B Q a b d /\ (pNat c /\ ~ paLT c b)) /\ lrn_slot M B a u2 r) /\ lrn_seg M B Q v (lrn_at B a) (ms o) a l -> lrn_seg M B Q v r (ms o) c (lm_pair d l)"
			`(!! opsUse s1 (La1i lrnSuccSet) (mpbid (Lsyl lrnSegC (iand ,refl (iand ,refl (iand anr (iand ,refl ,refl)))))
				(Lsyl lrn_segMore (iand ,(fst (up 1)) (mpbird (Lsyl lrnSegC (iand ,refl (iand ,refl (iand anr (iand ,refl ,refl))))) ,(snd (up 1))))))))
		(define more-facts #"(lrn_is M B Q a b d /\ (pNat c /\ ~ paLT c b)) /\ lrn_slot M B a u2 r")
		(theorem F lrnFirstEnds ((M B Q V R S C class)) #"lrnFirst M B Q V R S C -> (pNat S /\ pNat C) /\ ~ paLT C S" (with-dummies (a1 x1 l1) 'anl))
		(theorem F lrnFirstMore ((M B Q class) (v r s c a b d set)) (str "(" more-facts #") /\ lrnFirst M B Q v (lrn_at B a) s a -> lrnFirst M B Q v r s c")
			(let* ((ends '(Lsyl lrn_isEnds (Lsyl anl (Lsyl anl anl)))) (over `(Lsyl lrnFirstOver (iand (Lsyl lrnFirstEnds anr) (iand ,ends ,(snd (fst 'anl))))))
					(bounds (down (fst over))) (a-c (down (fst (snd over)))) (after (down (snd (snd over)))) (a (fst (fst (down ends)))) (c (snd (fst bounds))))
				(open (snd 'anr)
					(list '() `(Lsyl (lrnFirstPut ,nil-set) (iand ,bounds (iand
						(iand anr (iand (iand ,a ,(down '(Lsyl anr (Lsyl lrnFirstEnds anr)))) ,a-c)) (iand ,(down (snd 'anl)) (Lsyl lrnSegNoneUp ,after))))))
					(list '(e x l) `(Lsyl (lrnFirstPut ,(tset '(2 d . l))) (iand ,bounds (iand
						(iand ,(fst (fst 'anr)) (iand ,(fst (snd (fst 'anr))) (Lsyl lrnLtTrans (iand (iand (iand ,(fst (fst (snd (fst 'anr)))) ,a) ,c) (iand ,(snd (snd (fst 'anr))) ,a-c)))))
						(iand ,(fst (snd 'anr)) (Lsyl lrnSegMoreUp (iand ,(down 'anl) ,(snd (snd 'anr))))))))))))
		(def F local lrnFirstIf ((M B Q Y V R S C L class)) wff #"Y = lrn_run V R S C L -> lrnFirst M B Q V R S C")
		(def F local lrnFirstsOf ((M B Q Y class) (dummy v r s c l set)) wff #"A. v A. r A. s A. c A. l lrnFirstIf M B Q Y v r s c l")
		(def F local lrnFirsts ((M B Q class) (dummy y set)) class #"{y | lrnFirstsOf M B Q y}")
		(theorem F lrnFirstIfC ((M B Q Y V R S C L W T U D K class))
			#"V = W /\ (R = T /\ (S = U /\ (C = D /\ L = K))) -> (lrnFirstIf M B Q Y V R S C L <-> lrnFirstIf M B Q Y W T U D K)" (proof (by congr)))
		(theorem F lrnFirstsOfC ((M B Q X Y class)) #"X = Y -> (lrnFirstsOf M B Q X <-> lrnFirstsOf M B Q Y)" (proof (by congr)))
		(theorem F lrnFirstsAt ((M B Q class) (y set)) #"y ec. lrnFirsts M B Q <-> lrnFirstsOf M B Q y" '(!! mBeta y1 (Lsyl lrnFirstsOfC (bi2i mSetEq))))
		(theorem F lrnFirstsAll ((M B Q class) (y v r s c l set)) #"lrnFirstsOf M B Q y -> lrnFirstIf M B Q y v r s c l" (use-all '(v1 r1 s1 c1 l1) '(v r s c l) 'lrnFirstIfC))
		(theorem F lrnFirstsUse ((M B Q class) (v r s c l set)) #"lrn_run v r s c l e. lrnFirsts M B Q -> lrnFirst M B Q v r s c"
			`(!! opsUse y1 (La1i ,(tset '(v r s c . l))) (Lmpd anr (Lsyl lrnFirstsAll (Lsyl (bi1i lrnFirstsAt) (Lsyl sx_elAt (mpbird (Lsyl lnInC (iand anr ,refl)) anl)))))))
		(theorem F lrnFirstMemberC ((M B Q V R S C L T class)) #"R = T -> (lrn_run V R S C L e. lrnFirsts M B Q <-> lrn_run V T S C L e. lrnFirsts M B Q)" (proof (by congr)))
		(theorem F lrnFirstsIn ((M B Q class) (v a s c l set)) #"lrn_run v (lrn_at B a) s c l e. lrnFirsts M B Q -> lrnFirst M B Q v (lrn_at B a) s c"
			`(!! opsUse r1 (La1i lqaAddSet) (mpbid (Lsyl lrnFirstC (iand ,refl (iand anr (iand ,refl ,refl)))) (Lsyl lrnFirstsUse (mpbird (Lsyl lrnFirstMemberC anr) anl)))))
		(theorem F lrnFirstStep ((M B Q class) (i y v r s c l set) (bound z set))
			#"(A. z (z es. i -> z ec. lrnFirsts M B Q) /\ lrn_segEdge M B Q i y) /\ y = lrn_run v r s c l -> lrnFirst M B Q v r s c"
			'(:steps (by decide lrn_slot lrn_is lrnFirst (through lrnFirstsIn lrnFirstMore) (back lrnFirstNone) (same lrnFirstC lrnSlotC lrnAtC lrnIsC))))
		(theorem F lrnFirstsAny ((M B Q X class)) #"sx_ind (lrn_segRule M B Q) X -> X e. lrnFirsts M B Q"
			`(!! sx_indInd2 i y z (exp (Lsyl (bi2i lrnFirstsAt) (Lsyl
				(!! iald v1 (!! iald r1 (!! iald s1 (!! iald c1 (!! iald l1 (exp (!! lrnFirstStep z))))))) (anim2 (bi1i lrnSegAt)))))))
		(theorem F lrnFirstTo ((M B Q class) (v z s c l set)) #"lrn_seg M B Q v (lrn_at B z) s c l -> lrnFirst M B Q v (lrn_at B z) s c"
			`(!! opsUse r1 (La1i lqaAddSet) (mpbid (Lsyl lrnFirstC (iand ,refl (iand anr (iand ,refl ,refl))))
				(Lsyl lrnFirstsUse (Lsyl lrnFirstsAny (mpbird (Lsyl lrnSegC (iand ,refl (iand anr ,refl4))) anl))))))

		# -- The loop: from a node to the one before the dot
		(theorem F lrnAheadByC ((M B Q A Z X N Y L class)) #"X = Y /\ N = L -> (lrn_aheadBy M B Q A Z X N <-> lrn_aheadBy M B Q A Z Y L)" (proof (by congr)))
		(theorem F lrnAheadSelf ((M B Q A class)) #"pNat A -> lrn_ahead M B Q A A" (with-dummies (x1 n1) `(iand (iand Lid Lid) (orld ,refl))))
		(theorem F lrnAheadPut ((M B Q A Z class) (x n set)) #"(pNat A /\ pNat Z) /\ (paLT A Z /\ lrn_aheadBy M B Q A Z x n) -> lrn_ahead M B Q A Z"
			`(iand anl (orrd (iand ,(fst 'anr) (!! xPut x1 xSetS (!! xPut n1 xSetS (mpbird (Lsyl lrnAheadByC (iand ,(at 2 1) ,(at 2 2))) ,(snd (snd (up 2))))))))))
		(def F local lrnEntry ((M B Q V S Z A class)) wff #"V = lrn_at B A /\ (~ paLT A S /\ lrn_ahead M B Q A Z)")
		(theorem F lrnEntryC ((M B Q V S Z A D class)) #"A = D -> (lrnEntry M B Q V S Z A <-> lrnEntry M B Q V S Z D)" (proof (by congr)))
		(theorem F lrnEntryPut ((M B Q V S Z class) (a set) (bound e set)) #"lrnEntry M B Q V S Z a -> E. e lrnEntry M B Q V S Z e" '(!! xPut e xSetS (mpbird (Lsyl lrnEntryC anr) anl)))
		(theorem F lrnFirstCases ((bound a x l set) (M B Q V R S C class)) #"lrnFirst M B Q V R S C -> V = R \/ E. a E. x E. l lrnFirstAt M B Q V R S C a x l" 'anr)
		(theorem F lrnEntrySC ((bound e set) (M B Q V S T Z class)) #"S = T -> (E. e lrnEntry M B Q V S Z e <-> E. e lrnEntry M B Q V T Z e)" (proof (by congr)))
		(theorem F lrnEntryOf ((M B Q class) (v z s set) (bound e set)) #"lrnFirst M B Q v (lrn_at B z) s z -> E. e lrnEntry M B Q v s z e"
			(let ((bounds '(Lsyl lrnFirstEnds Lid)))
				(open '(Lsyl lrnFirstCases Lid)
					(list '() `(Lsyl (!! lrnEntryPut e) (iand anr (iand ,(down (snd bounds)) (Lsyl lrnAheadSelf ,(down (snd (fst bounds))))))))
					(list '(a x l) `(Lsyl (!! lrnEntryPut e) (iand ,(fst (fst 'anr)) (iand ,(snd (fst (snd (fst 'anr))))
						(Lsyl lrnAheadPut (iand (iand ,(fst (fst (snd (fst 'anr)))) ,(down (snd (fst bounds)))) (iand ,(snd (snd (fst 'anr))) ,(snd 'anr)))))))))))
		(theorem F lrnEntryFrom ((M B Q class) (v z o l set) (bound e set)) #"lrn_seg M B Q v (lrn_at B z) (ms o) z l -> E. e lrnEntry M B Q v (ms o) z e"
			`(!! opsUse s1 (La1i lrnSuccSet) (mpbid (Lsyl (!! lrnEntrySC e) anr) (Lsyl (!! lrnEntryOf e)
				(Lsyl lrnFirstTo (mpbird (Lsyl lrnSegC (iand ,refl (iand ,refl (iand anr (iand ,refl ,refl))))) anl))))))
		(theorem F lrnAtLt ((B I J class)) #"(pNat B /\ (pNat I /\ pNat J)) /\ paLT I J -> paLT (lrn_at B I) (lrn_at B J)" (proof (by lia :cert ((0 32)))))
		(theorem F lrnLeLt ((A Z T class)) #"((pNat A /\ pNat Z) /\ pNat T) /\ (~ paLT Z A /\ paLT Z T) -> paLT A T" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F lrnLeSelf ((A Z class)) #"pNat A /\ A = Z -> ~ paLT Z A" (proof (by lia :cert ((0 1)))))
		(def F local lrnAheadTo ((M B Q A Z class) (dummy x n set)) wff #"E. x E. n lrn_aheadBy M B Q A Z x n")
		(theorem F lrnAheadCases ((M B Q A Z class)) #"lrn_ahead M B Q A Z -> (pNat A /\ pNat Z) /\ (A = Z \/ paLT A Z /\ lrnAheadTo M B Q A Z)" 'Lid)
		(theorem F lrnAheadLe ((M B Q A Z class)) #"lrn_ahead M B Q A Z -> (pNat A /\ pNat Z) /\ ~ paLT Z A"
			(let ((facts 'lrnAheadCases))
				`(iand ,(list 'Lsyl 'anl facts) ,(cases* (list 'Lsyl 'anr facts)
					`(Lsyl lrnLeSelf (iand ,(down (list 'Lsyl '(Lsyl anl anl) facts)) anr)) `(Lsyl lrnLtNot (iand ,(down (list 'Lsyl 'anl facts)) ,(fst 'anr)))))))
		(def F lrn_onward ((M B Q Y T A Z class) (dummy b set)) wff
			#"(Y = lrn_at B T /\ A = Z) \/ (~ Y = lrn_at B T /\ E. b (Y = lrn_at B b /\ lrn_ahead M B Q b Z))")
		(define next-facts #"((lrn_ahead M B Q a z /\ lrn_slot M B a u2 y) /\ (lrn_slot M B z u2 (lrn_at B t) /\ (pNat t /\ paLT z t))) /\ pNat B")
		(theorem F lrnOnwardHere ((M B Q class) (a z y t set)) (str "(" next-facts #") /\ a = z -> lrn_onward M B Q y t a z")
			(with-dummies (b1) `(orld (iand (Lsyl lrnSlotOne (iand ,(snd (fst (fst 'anl)))
				(mpbird (Lsyl lrnSlotC (iand ,refl (iand ,refl (iand anr (iand ,refl ,refl))))) ,(fst (snd (fst 'anl)))))) anr))))
		(theorem F lrnOnToC ((M B Q Y E D Z class)) #"E = D -> (Y = lrn_at B E /\ lrn_ahead M B Q E Z <-> Y = lrn_at B D /\ lrn_ahead M B Q D Z)" (proof (by congr)))
		(theorem F lrnOnwardMore ((M B Q class) (a z y t e set)) (str "(" next-facts #") /\ (y = lrn_at B e /\ lrn_ahead M B Q e z) -> lrn_onward M B Q y t a z")
			(let* ((le `(Lsyl lrnAheadLe ,(snd 'anr))) (t (snd (snd (fst 'anl)))) (is (fst 'anr)))
				`(orrd (iand
					(Lsyl lrnLtNe (iand (Lsyl lrnSlotNat ,(snd (fst (fst 'anl)))) (mpbird (Lsyl word_ltCongL ,is)
						(Lsyl lrnAtLt (iand (iand ,(snd 'anl) (iand ,(fst (fst le)) ,(fst t))) (Lsyl lrnLeLt (iand (iand ,(fst le) ,(fst t)) (iand ,(snd le) ,(snd t)))))))))
					(!! xPut b1 xSetS (mpbird (Lsyl lrnOnToC anr) ,(snd (up 1))))))))
		(theorem F pub lrn_aheadNext ((M B Q class) (a z y t set)) (str next-facts " -> lrn_onward M B Q y t a z")
			(cases* `(Lsyl anr (Lsyl lrnAheadCases ,(fst (fst 'anl))))
				'lrnOnwardHere
				(open (snd 'anr) (list '(x n)
					(open `(Lsyl (!! lrnEntryFrom e) ,(snd 'anr)) (list '(e)
						`(Lsyl lrnOnwardMore (iand ,(up 3) (iand
							,(tr (down `(Lsyl lrnSlotOne (iand ,(snd (fst (fst (fst 'anl)))) ,(fst 'anr)))) (fst 'anr))
							,(snd (snd 'anr)))))))))))
))
