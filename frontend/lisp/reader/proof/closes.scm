# The innermost list is complete: it is a datum, and the last node of the list around it
(define-library (frontend lisp reader proof closes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp push ops) use-all)
		(only (frontend lisp reader proof rounds) with-class in-class)
		(prefix (only (frontend lisp reader proof moves) F) frontend/lisp/reader/proof/moves:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/closes"))
		(import-unit F frontend/lisp/reader/proof/moves:F)
		(define (field j) `(ax_mp tru (iand (La1i ,(nat j)) (La1i ,(lt j 4)))))

		(def F lrn_shuts ((M N B O E W class)) wff
			(flat #"(lrn_kept M N B mz O O /\ lrn_kept M N B (ms O) E E) /\
				((lrn_slot N B O mz W /\ lrn_stays M N B O u1) /\ lrn_slot N B O u2 mz)"))

		(define (pair a b) `(sylc xPairEq ,a ,b))
		(define same '(same lrnSlotC lrnAtC lrnAroundC lrnHoldsC lrnSegC lrnOuterC))
		(define root-facts #"(pNat x /\ lrn_slot M B x mz (Tb0 (Tb1 u1))) /\ lrn_slot M B x u2 mz")
		(define more-facts #"(pNat x /\ lrn_slot M B x u2 (lrn_at B o)) /\ lrn_around M B Q o x f")

		# -- A list turned round is what it says
		(theorem F lrnOntoOut ((a d t set)) #"pr a (pr d t) e. sxuOf lrn_ontoRule -> lrn_onto a d t" 'sxuOfAt)
		(define hyp #"(A. u (u es. i -> u ec. sxuOf lrn_ontoRule) /\ lrnOnto i z) /\ z = ")
		(theorem F lrnOntoNilStep2 ((d t i z set) (bound u set)) (str hyp "pr lm_nil (pr d t) -> t = d") '(:steps (by decide)))
		(theorem F lrnOntoMoreStep2 ((x a d t i z set) (bound u set)) (str hyp "pr (lm_pair x a) (pr d t) -> lrn_onto a (lm_pair x d) t")
			'(:steps (by decide lrn_onto (through lrnOntoOut) (same lrnOntoC))))
		(theorem F lrnOntoNilIs ((d t set)) #"lrn_onto lm_nil d t -> t = d"
			'(!! sxuInv z i u lrnOntoMono (Lsyl (!! lrnOntoNilStep2 u) (anim1 (anim2 (bi1i lrnOntoAt))))))
		(theorem F lrnOntoMoreIs ((x a d t set)) #"lrn_onto (lm_pair x a) d t -> lrn_onto a (lm_pair x d) t"
			'(!! sxuInv z i u lrnOntoMono (Lsyl (!! lrnOntoMoreStep2 u) (anim1 (anim2 (bi1i lrnOntoAt))))))
		(def F local lrnSomeOn ((D T class)) wff #"lrn_some D -> lrn_some T")
		(theorem F lrnSomeOnC ((D T E U class)) #"D = E /\ T = U -> (lrnSomeOn D T <-> lrnSomeOn E U)" (proof (by congr)))
		(define onto-tuple (λ (vs) (str "pr " (car vs) " (pr " (cadr vs) " " (caddr vs) ")")))
		(define some-on (λ (vs) (str "lrnSomeOn " (cadr vs) " " (caddr vs))))
		(define F (with-class F "lrnSomes" '() '(a d t) onto-tuple '(a d . t) some-on))
		(theorem F lrnSomeLess ((x d t set)) "lrnSomeOn (lm_pair x d) t -> lrnSomeOn d t" '(exp (Lmpd (La1i lrnSomeOf) anl)))
		(theorem F lrnSomesNext ((a x d t set)) "pr a (pr (lm_pair x d) t) e. lrnSomesAll -> lrnSomeOn d t"
			`(Lsyl lrnSomeLess (!! opsUse k (La1i ,(tset '(2 x . d))) (mpbid (Lsyl lrnSomeOnC (iand anr ,refl))
				(Lsyl lrnSomesUse (mpbird (Lsyl lnInC (iand (sylc xPairEq ,refl (sylc xPairEq anr ,refl)) ,refl)) anl))))))
		(theorem F lrnSomesNil ((d set)) "lrnSomeOn d d" 'id)
		(theorem F lrnSomesStep ((i y a d t set) (bound z set)) #"(A. z (z es. i -> z ec. lrnSomesAll) /\ lrnOnto i y) /\ y = pr a (pr d t) -> lrnSomeOn d t"
			'(:steps (by decide lrnSomeOn lrnSomesAll (through lrnSomesNext) (back lrnSomesNil) (same lrnSomeOnC))))
		(define F (in-class F "lrnSomes" '() '(a d t) onto-tuple some-on "lrn_ontoRule" 'lrnOntoAt))
		(theorem F lrnOntoPair ((x a d t set)) #"lrn_onto (lm_pair x a) d t -> lrn_some t"
			`(!! opsUse k (La1i ,(tset '(2 x . d))) (Lmpd (mpbird (Lsyl lrnSomeC anr) (La1i lrnSomeOf))
				(Lsyl lrnSomesEach (mpbird (Lsyl lrnOntoC (iand ,refl (iand anr ,refl))) (Lsyl lrnOntoMoreIs anl))))))

		# -- What is around a list that is not the text
		(def F local lrnBetween ((M B Q O X K class)) wff #"lrn_joined M B Q O X K /\ ~ lrn_slot M B O mz (Tb1 u2)")
		(def F local lrnInside ((M B Q X K class) (dummy o set)) wff
			#"lrn_slot M B X mz (Tb0 (Tb1 u1)) \/ E. o (lrn_slot M B X u2 (lrn_at B o) /\ lrnBetween M B Q o X K)")
		(theorem F lrnInsideC ((M B Q X K Y J class)) #"X = Y /\ K = J -> (lrnInside M B Q X K <-> lrnInside M B Q Y J)" (proof (by congr)))
		(theorem F lrnInsideRoot ((M B Q class) (x set)) (str root-facts " -> lrnInside M B Q x mz") (with-dummies (o1) '(orld (Lsyl anr anl))))
		(theorem F lrnJoinedPut ((M B Q class) (o x f k set)) #"lrn_held M B Q o x f /\ lrn_outer M B Q o k -> lrn_joined M B Q o x (pr f k)"
			`(!! xPut f1 xSetS (!! xPut j1 xSetS (iand (iand
				(mpbird (Lsyl lrnHeldC (iand ,refl (iand ,refl ,(at 2 1)))) ,(fst (up 2)))
				(mpbird (Lsyl lrnOuterC (iand ,refl ,(at 2 2))) ,(snd (up 2))))
				,(pair (sym (at 2 1)) (sym (at 2 2)))))))
		(theorem F lrnBetweenC ((M B Q O X K P class)) #"O = P -> (lrnBetween M B Q O X K <-> lrnBetween M B Q P X K)" (proof (by congr)))
		(theorem F lrnInsideMore ((M B Q class) (x o f k set)) (str "(" more-facts #") /\ lrn_outer M B Q o k -> lrnInside M B Q x (pr f k)")
			`(orrd (!! xPut o1 xSetS
				(iand (mpbird (Lsyl lrnSlotC (iand ,refl (iand ,refl (iand ,refl (iand ,refl (Lsyl lrnAtC (iand ,refl anr))))))) ,(snd (fst (fst (up 1)))))
					(mpbird (Lsyl lrnBetweenC anr) (iand (Lsyl lrnJoinedPut (iand ,(fst (snd (fst (up 1)))) ,(snd (up 1)))) (Lsyl lrnAroundKind ,(snd (fst (up 1))))))))))
		(theorem F lrnOuterOut ((M B Q class) (x k set)) #"pr x k e. sxuOf (lrn_outerRule M B Q) -> lrn_outer M B Q x k" 'sxuOfAt)
		(theorem F lrnInsideStep ((M B Q class) (x k i z set) (bound u set))
			#"(A. u (u es. i -> u ec. sxuOf (lrn_outerRule M B Q)) /\ lrn_outerEdge M B Q i z) /\ z = pr x k -> lrnInside M B Q x k"
			`(:steps (by decide lrn_slot lrn_around lrn_outer lrnInside (through lrnOuterOut lrnInsideRoot lrnInsideMore) (same lrnInsideC ,@(cdr same)))))
		(theorem F lrnInsideOf ((M B Q class) (x k set)) #"lrn_outer M B Q x k -> lrnInside M B Q x k"
			'(!! sxuInv z i u lrnOuterMono (Lsyl (!! lrnInsideStep u) (anim1 (anim2 (bi1i lrnOuterAt))))))
		(theorem F lrnLessSelf ((Q class)) #"lrn_less Q Q" '(ax_mp tru (!! iald z1 (exp anr))))
		(theorem F lrnJoinedStays ((M N B Q K class) (p o set)) #"lrn_joined M B Q p o K /\ lrn_kept M N B mz o o -> lrn_joined N B Q p o K"
			(open 'anl (list '(f j)
				(let ((held `(Lsyl (!! lrnHeldStays k1 v1 a1) (iand ,(fst (fst 'anr)) (iand anlr (La1i lrnLessSelf))))))
					(ex '(f j) `(iand (iand ,(fst held)
						(Lsyl lrn_outerStays (iand ,(snd (fst 'anr)) (iand (Lsyl lrnFixedBelow (iand anlr ,(snd held))) (La1i lrnLessSelf)))))
						,(snd 'anr)))))))

		(theorem F lrnKindStays ((M N B Q K class) (p o set)) #"(lrn_joined M B Q p o K /\ lrn_kept M N B mz o o) /\ ~ lrn_slot M B p mz (Tb1 u2) -> ~ lrn_slot N B p mz (Tb1 u2)"
			(open (fst 'anl) (list '(f j)
				(let ((ends `(Lsyl anr (Lsyl (!! lrnHeldStays k1 v1 a1) (iand ,(fst (fst 'anr)) (iand ,(down (snd 'anl)) (La1i lrnLessSelf)))))))
					(open (fst (fst 'anr)) (list '(k v a)
						`(mtand ,(downs 2 'anr) (mpbid (Lsyl lrnSlotC (iand ,refl (iand ,refl (iand ,refl (iand ,refl
								(Lsyl lrnSlotOne (iand (Lsyl (lrnBelowSlot ,(field 0)) (iand (iand ,(downs 3 (snd 'anl)) (iand ,(downs 2 (fst ends)) ,(downs 2 (snd (snd ends))))) ,(down (fst (fst 'anr))))) anr)))))))
							,(down (fst (fst 'anr)))))))))))

		# -- The datum of the list O, whose kind is W now
		(def F lrn_gets ((M B Q O X E D K class)) wff #"lrn_given M B Q O X E D K /\ ~ lrn_slot M B O mz (Tb1 u2)")
		(def F local lrnGiven ((M N B Q O E D K class) (dummy p set)) wff #"E. p (lrn_slot M B O u2 (lrn_at B p) /\ lrn_gets N B Q p O E D K)")
		(theorem F lrnPutGiven ((M N B Q D class) (o e j set))
			#"((lrn_outer M B Q o j /\ ~ lrn_slot M B o mz (Tb0 (Tb1 u1))) /\ (lrn_kept M N B mz o o /\ lrn_slot N B o u2 mz)) /\ lrn_is N B Q o e D -> lrnGiven M N B Q o e D j"
			(open `(Lmpd (Lsyl lrnInsideOf ,(fst (fst 'anl))) (eord (Lsyl absurd ,(snd (fst 'anl))) (La1i Lid))) (list '(p)
				(let ((joined `(iand ,(fst (snd 'anr)) ,(fst (snd (fst 'anl))))))
					(ex '(p) `(iand ,(fst 'anr) (iand (iand (Lsyl lrnJoinedStays ,joined) (iand anlr ,(snd (snd (fst 'anl)))))
						(Lsyl lrnKindStays (iand ,joined ,(snd (snd 'anr)))))))))))
		(theorem F lrnShutGiven ((M N B Q W D class) (o e j set))
			#"((lrn_outer M B Q o j /\ ~ lrn_slot M B o mz (Tb0 (Tb1 u1))) /\ lrn_shuts M N B o e W) /\ lrn_is N B Q o e D -> lrnGiven M N B Q o e D j"
			`(Lsyl lrnPutGiven (iand (iand ,(fst 'anl) (iand ,(fst (fst (snd 'anl))) ,(snd (snd (snd 'anl))))) anr)))
		(theorem F lrnListAfter ((M N B Q W class) (o e t v set) (hw #"xSet W")) #"lrn_list M B Q W v (ms o) e t /\ lrn_kept M N B (ms o) e e -> lrn_list N B Q W v (ms o) e t"
			(let ((is `(Lsyl lrnListC (iand ,(at 2 1) (iand ,refl (iand ,(at 2 2) (iand ,refl ,refl)))))))
				`(!! opsUse w1 (La1i hw) (!! opsUse s1 (La1i lrnSuccSet) (mpbid ,is
					(Lsyl lrn_listStays (iand (mpbird ,is ,(fst (up 2))) (iand (mpbird (Lsyl lrnKeptFromC ,(at 2 2)) ,(snd (up 2))) (La1i lrnLessSelf)))))))))
		(theorem F lrnShutsC ((M N B O E W V class)) #"W = V -> (lrn_shuts M N B O E W <-> lrn_shuts M N B O E V)" (proof (by congr)))
		(define shut-facts #"((pNat o /\ lrn_slot M B o u1 v) /\ lrn_shuts M N B o e w) /\ ")
		(define (shut-node node w-set after)
			(let* ((slots '(Lsyl anr (Lsyl anr anl))) (o '(Lsyl anl (Lsyl anl anl))))
				`(!! opsUse s1 (La1i lrnSuccSet) (Lsyl ,node (iand (iand
					,after
					(iand ,(fst (fst (down slots))) (Lsyl lrnStays (iand ,(snd (fst (down slots))) (Lsyl anr (Lsyl anl (Lsyl anl anl)))))))
					(mpbird (Lsyl lrnListC (iand ,refl (iand ,refl (iand anr (iand ,refl ,refl))))) (Lsyl (lrnListAfter ,w-set) (iand ,(snd (snd (up 1))) ,(snd (fst (snd (fst (up 1)))))))))))))
		(define above `(iand ,(down '(Lsyl anl (Lsyl anl anl))) (mpbird (Lsyl lrnLtRightC anr) (Lsyl ordLtSuccSelf ,(down '(Lsyl anl (Lsyl anl anl)))))))
		(theorem F lrnShutIs ((M N B Q class) (o e v w t set)) (str shut-facts #"(lrn_listing w t /\ lrn_list M B Q w v (ms o) e t) -> lrn_is N B Q o e t")
			(shut-node 'lrn_listNode 'xSetS `(iand ,(fst (snd (up 1))) ,above)))
		(theorem F lrnShutOctets ((M N B Q class) (o e v t c set))
			#"((pNat o /\ lrn_slot M B o u1 v) /\ lrn_shuts M N B o e (Tb1 u2)) /\ (lp_octets t c /\ lrn_list M B Q (Tb1 u1) v (ms o) e t) -> lrn_is N B Q o e (lp_bytes c)"
			(shut-node 'lrn_octetsNode (num-set 3) `(iand ,(fst (snd (up 1))) ,above)))

		# -- The datums of the nodes before it, turned round
		(theorem F lrnClosedArgsC ((M B Q V S A W E D C G class)) #"A = C /\ D = G -> (lrnClosed M B Q V S A W E D <-> lrnClosed M B Q V S C W E G)" (proof (by congr)))
		(define nil-set (tset '(0 . 0)))
		(define turn-set (λ (a b w) `(xSetP ,(num-set 22) (xSetP (xSetP ,a ,b) ,w))))
		(theorem F lrnClosedAllC ((M B Q V S T A W E D G U class)) #"S = T /\ (D = G /\ W = U) -> (lrnClosed M B Q V S A W E D <-> lrnClosed M B Q V T A U E G)" (proof (by congr)))
		(theorem F lrnClosedPair ((M B Q V S W E class) (d c x set) (bound u set)) #"lrnClosed M B Q V S c W E (lm_pair d x) -> lrnClosed M B Q V S (lm_pair d c) W E x"
			(open 'Lid (list '(t) `(Lsyl (!! lrnClosedPut u) (iand ,(fst 'anr) (Lsyl lrn_ontoMore ,(snd 'anr)))))))
		(theorem F lrnClosedMore ((M B Q V S W E X class) (d c set) (hx #"xSet X")) #"lrnClosed M B Q V S c W E (lm_pair d X) -> lrnClosed M B Q V S (lm_pair d c) W E X"
			`(!! opsUse x1 (La1i hx) (mpbid (Lsyl lrnClosedArgsC (iand ,refl anr)) (Lsyl (!! lrnClosedPair u1)
				(mpbird (Lsyl lrnClosedArgsC (iand ,refl ,(pair refl (pair refl 'anr)))) ,(up 1))))))
		(theorem F lrnClosedAt ((M B Q W X class) (v o z c e set) (bound t set) (hw #"xSet W") (hx #"xSet X"))
			#"lrn_seg M B Q v (lrn_at B z) (ms o) z c /\ lrn_list M B Q W (lrn_at B z) z e X -> lrnClosed M B Q v (ms o) c W e X"
			`(!! opsUse r1 (La1i lqaAddSet) (!! opsUse s1 (La1i lrnSuccSet) (!! opsUse x1 (La1i hx) (!! opsUse w1 (La1i hw)
				(mpbid (Lsyl lrnClosedAllC (iand ,(at 4 2) (iand ,(at 4 3) ,(at 4 4)))) (Lsyl (!! lrn_segClose t) (iand
					(mpbird (Lsyl lrnSegC (iand ,refl (iand ,(at 4 1) (iand ,(at 4 2) (iand ,refl ,refl))))) ,(fst (up 4)))
					(mpbird (Lsyl lrnListC (iand ,(at 4 4) (iand ,(at 4 1) (iand ,refl (iand ,refl ,(at 4 3)))))) ,(snd (up 4)))))))))))
		(theorem F lrnListEnd ((M B Q class) (z e d set)) #"lrn_is M B Q z e d /\ lrn_slot M B z u2 mz -> lrn_list M B Q (Tb1 u1) (lrn_at B z) z e (lm_pair d lm_nil)"
			(let ((ends '(Lsyl lrn_isEnds anl)))
				`(!! opsUse r1 (La1i ,(num-set 0)) (!! opsUse x1 (La1i ,nil-set) (!! opsUse w1 (La1i ,(num-set 3))
					(mpbid (Lsyl lrnListC (iand ,(at 3 3) (iand ,refl (iand ,refl (iand ,refl ,(pair refl (pair refl (at 3 2)))))))) (Lsyl lrnMoreAt (iand
						(iand ,(fst (fst (downs 3 ends))) (mpbird (Lsyl lrnSlotC (iand ,refl (iand ,refl (iand ,refl (iand ,refl ,(at 3 1)))))) ,(snd (up 3))))
						(iand ,(fst (up 3)) (mpbird (Lsyl lrnListC (iand ,(at 3 3) (iand ,(at 3 1) (iand ,refl (iand ,refl ,(at 3 2))))))
							,(downs 3 `(Lsyl lrn_none (iand (iand ,(snd (fst ends)) ,(snd (fst ends))) (Lsyl ordIrrefl ,(snd (fst ends))))))))))))))))
		(theorem F lrnListNone ((M B Q class) (o e set)) #"(pNat (ms o) /\ pNat e) /\ ~ paLT e (ms o) -> lrn_list M B Q (Tb1 u1) mz (ms o) e lm_nil"
			`(!! opsUse s1 (La1i lrnSuccSet) (mpbid (Lsyl lrnListC (iand ,refl (iand ,refl (iand anr (iand ,refl ,refl)))))
				(Lsyl lrn_none (mpbird (Lsyl lrnBoundsC anr) ,(up 1))))))
		(theorem F lrnOntoNil0 () #"lrn_onto lm_nil lm_nil lm_nil"
			`(ax_mp tru (!! opsUse d1 (La1i ,nil-set) (mpbid (Lsyl lrnOntoC (iand ,refl (iand anr anr))) (La1i lrn_ontoNil)))))
		(theorem F lrnClosedNone ((M B Q class) (o e set) (bound u set)) #"(pNat (ms o) /\ pNat e) /\ ~ paLT e (ms o) -> lrnClosed M B Q mz (ms o) lm_nil (Tb1 u1) e lm_nil"
			`(!! opsUse t1 (La1i ,nil-set) (Lsyl (!! lrnClosedPut u) (iand
				(mpbird (Lsyl lrnListC (iand ,refl (iand ,refl (iand ,refl (iand ,refl anr))))) (Lsyl lrnListNone ,(up 1)))
				(mpbird (Lsyl lrnOntoC (iand ,refl (iand ,refl anr))) (La1i lrnOntoNil0))))))
		(theorem F lrnClosedIs ((M B Q V S A W E D U C class)) #"V = U /\ A = C -> (lrnClosed M B Q V S A W E D <-> lrnClosed M B Q U S C W E D)" (proof (by congr)))
		(theorem F lrnWhole ((M B Q class) (o e v l a set) (bound u set)) #"lrn_part M B Q v l (ms o) e a -> lrnClosed M B Q v (ms o) a (Tb1 u1) e lm_nil"
			(open 'Lid
				(list '() `(mpbird (Lsyl lrnClosedIs (iand ,(snd (fst 'anr)) ,(fst (snd 'anr)))) (Lsyl (!! lrnClosedNone u) ,(snd (snd 'anr)))))
				(list '(z d c) `(mpbird (Lsyl lrnClosedIs (iand ,refl ,(snd (fst 'anr)))) (Lsyl (lrnClosedMore ,nil-set) (Lsyl (!! lrnClosedAt u ,(num-set 3) ,(tset '(2 d 0 . 0))) (iand
					,(fst (snd 'anr)) (Lsyl lrnListEnd ,(snd (snd 'anr))))))))))

		# -- The run of the machine for a )
		(theorem F lrnCloseRun ((K D W V class) (a t j y set) (hk #"xSet K") (hd #"xSet D") (hw #"xSet W") (hv #"xSet V"))
			#"(lrn_onto a D t /\ lr_made W t V) /\ lr_take sxt_close lr_none K (lr_turn a D W) j -> lhtPath sxt_close lr_none K (lr_give V) j y"
			`(Lsyl (!! lhtPathRun r1) (iand
				(Lsyl (!! lhtTakes r1 ,(num-set 41) ,(num-set 0) hk ,(turn-set 'xSetS 'hd 'hw) xSetS) (iand (La1i lrnCloseAscii) anr))
				(Lsyl (lrnTurnRun hd hw hv) anl))))
		(theorem F lrnMadeList ((t set)) #"lr_made mz t t" (with-dummies (o1 s1) `(ax_mp tru (orld (orld (iand ,refl ,refl))))))
		(theorem F lrnMadeOctets ((t c set)) #"lp_octets t c -> lr_made lt_c8 t (lp_bytes c)"
			`(orrd (orrd (!! xPut o1 xSetS (!! xPut s1 xSetS (iand (mpbird (Lsyl lhoOctetsC (iand ,(at 2 1) ,(at 2 2))) ,(up 2))
				(orrd (iand ,refl (iand ,(at 2 1) ,(pair refl (sym (at 2 2))))))))))))
		(def F local lrnDoneAs ((M N B Q O E K D J class)) wff #"lrnGiven M N B Q O E D J /\ lrn_goPath sxt_close lr_none K (lr_give D) J")
		(def F local lrnDone ((M N B Q O E K class) (dummy d j set)) wff #"E. d E. j lrnDoneAs M N B Q O E K d j")
		(theorem F lrnDoneC ((M N B Q O E K D J C I class)) #"D = C /\ J = I -> (lrnDoneAs M N B Q O E K D J <-> lrnDoneAs M N B Q O E K C I)" (proof (by congr)))
		(theorem F lrnDonePut ((M N B Q O E K D class) (j set) (hd #"xSet D")) #"lrnDoneAs M N B Q O E K D j -> lrnDone M N B Q O E K"
			`(!! xPut d1 hd (!! xPut j1 xSetS (mpbird (Lsyl lrnDoneC (iand ,(at 2 1) ,(at 2 2))) ,(up 2)))))
		(theorem F lrnDoneOpenC ((M N B Q O E K J class)) #"K = J -> (lrnDone M N B Q O E K <-> lrnDone M N B Q O E J)" (proof (by congr)))
		(define opened '(:steps (by decide lrn_some lrn_each)))
		(theorem F lrnOpenedList ((f a set)) #"lrn_opens (Tb1 u1) f a -> f = lr_open mz a" opened)
		(theorem F lrnOpenedOctets ((f a set)) #"lrn_opens (Tb1 u2) f a -> f = lr_open lt_c8 a /\ lrn_each a" opened)

		(theorem F lrnShutIsOf ((M N B Q W class) (o e v t set) (hw #"xSet W"))
			#"(((pNat o /\ lrn_slot M B o u1 v) /\ lrn_shuts M N B o e W) /\ lrn_list M B Q W v (ms o) e t) /\ lrn_listing W t -> lrn_is N B Q o e t"
			`(!! opsUse w1 (La1i hw) (Lsyl lrnShutIs (iand
				(iand ,(fst (fst (fst (up 1)))) (mpbird (Lsyl lrnShutsC anr) ,(snd (fst (fst (up 1))))))
				(iand (mpbird (Lsyl lrnListingC (iand anr ,refl)) ,(snd (up 1))) (mpbird (Lsyl lrnListC (iand anr (iand ,refl (iand ,refl (iand ,refl ,refl))))) ,(snd (fst (up 1)))))))))
		(theorem F lrnListing3 ((T class)) #"lrn_listing (Tb1 u1) T" `(iani (ax_mp mEqId (ax_mp tru (exp (orld anr)))) (sylc absurd (La1i ,(ne 3 4)) Lid)))
		(theorem F lrnShutIs3 ((M N B Q class) (o e v t set))
			#"((pNat o /\ lrn_slot M B o u1 v) /\ lrn_shuts M N B o e (Tb1 u1)) /\ lrn_list M B Q (Tb1 u1) v (ms o) e t -> lrn_is N B Q o e t"
			`(Lsyl (lrnShutIsOf ,(num-set 3)) (iand Lid (La1i lrnListing3))))
		(theorem F lrnOctetsPlain ((bound r set) (a t set)) #"lrn_onto a lm_nil t /\ lrn_each a -> E. r lp_octets t r"
			`(!! opsUse d1 (La1i ,nil-set) (!! opsUse s1 (La1i ,(num-set 0))
				(Lsyl (!! lrn_ontoOctets r) (iand (mpbird (Lsyl lrnOntoC (iand ,refl (iand ,(at 2 1) ,refl))) ,(fst (up 2)))
					(iand ,(snd (up 2)) (mpbird (Lsyl lhoOctetsC (iand ,(at 2 1) ,(at 2 2))) (La1i lhoEmpty))))))))

		# -- A ) behind a list, and behind octets
		# what `lrn_top` has, when it is opened; W is the kind of the list
		(define slots (fst (fst (fst 'anr))))
		(define nat-o (fst (snd (fst (fst 'anr)))))
		(define part (snd (snd (fst (fst 'anr)))))
		(define outer (snd (snd (fst 'anr))))
		(define kind '(Lsyl anr (Lsyl anl anl)))
		(define opens `(mpbid (Lsyl lrnOpensC (Lsyl lrnSlotOne (iand ,(fst slots) ,kind))) ,(fst (snd (fst 'anr)))))
		(define shuts '(Lsyl anr anl))
		(define (not-text w) `(mtand (La1i ,(ne w 6)) (Lsyl lrnSlotOne (iand ,(down kind) anr))))
		(define (closed-top w is-open . rest)
			(open '(Lsyl anl anl) (list '(c v a f j) `(mpbird (Lsyl lrnDoneOpenC ,(tr (snd 'anr) (pair is-open refl))) ,@rest))))
		(define (shut-given w node) `(Lsyl lrnShutGiven (iand (iand (iand ,(down outer) ,(down (not-text w))) ,(down shuts)) ,node)))
		(define before-node `(iand (iand ,(down nat-o) ,(down (snd slots))) ,(down shuts)))
		(theorem F lrn_closesList ((M N B Q class) (o l e k set))
			#"(lrn_top M B Q o l e k /\ lrn_slot M B o mz (Tb1 u1)) /\ lrn_shuts M N B o e (Tb1 u1) -> lrnDone M N B Q o e k"
			(closed-top 3 `(Lsyl lrnOpenedList ,opens)
				(open `(Lsyl (!! lrnWhole u1) ,part) (list '(t) `(Lsyl (lrnDonePut xSetS) (iand
					,(shut-given 3 `(Lsyl lrnShutIs3 (iand ,before-node ,(fst 'anr))))
					(!! lrnGoPathAll y1 (Lsyl (lrnCloseRun ,(tset '((0 0 . a) . j)) ,nil-set ,(num-set 0) xSetS) (iand (iand ,(snd 'anr) (La1i lrnMadeList))
						(La1i (ax_mp (iani mEqId ,(ne 0 1)) (lhtClose ,(num-set 0) xSetS xSetS))))))))))))
		(theorem F lrn_closesOctets ((M N B Q class) (o l e k set))
			#"(lrn_top M B Q o l e k /\ lrn_slot M B o mz (Tb1 u2)) /\ lrn_shuts M N B o e (Tb1 u2) -> lrnDone M N B Q o e k"
			(closed-top 5 `(Lsyl anl (Lsyl lrnOpenedOctets ,opens))
				(open `(Lsyl (!! lrnWhole u1) ,part) (list '(t)
					(open `(Lsyl (!! lrnOctetsPlain b) (iand ,(snd 'anr) (Lsyl anr (Lsyl lrnOpenedOctets ,(down opens))))) (list '(b)
						`(Lsyl (lrnDonePut ,(tset '(4 . b))) (iand
							(Lsyl lrnShutGiven (iand (iand (iand ,(downs 2 outer) ,(downs 2 (not-text 5))) ,(downs 2 shuts))
								(Lsyl lrnShutOctets (iand ,(down before-node) (iand anr ,(fst (at 2 1)))))))
							(!! lrnGoPathAll y1 (Lsyl (lrnCloseRun ,(tset '((0 56 . a) . j)) ,nil-set ,(num-set 56) ,(tset '(4 . b))) (iand (iand ,(snd (at 2 1)) (Lsyl lrnMadeOctets anr))
								(La1i (ax_mp (iani mEqId ,(ne 56 1)) (lhtClose ,(num-set 56) xSetS xSetS))))))))))))))
))
