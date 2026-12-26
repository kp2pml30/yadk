# A ) behind the datum that stands behind a dot
(define-library (frontend lisp reader proof tails)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp push ops) use-all)
		(prefix (only (frontend lisp reader proof dots) F) frontend/lisp/reader/proof/dots:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/tails"))
		(import-unit F frontend/lisp/reader/proof/dots:F)
		(define (field j) `(ax_mp tru (iand (La1i ,(nat j)) (La1i ,(lt j 4)))))
		(define (pair a b) `(sylc xPairEq ,a ,b))
		(define nil-set (tset '(0 . 0)))
		(define refl4 `(iand ,refl (iand ,refl ,refl)))

		(def F lrn_dottedBy ((M B Q O L E K Z T V A D H C J class)) wff
			(flat #"(((lrn_slot M B O u1 V /\ pNat O) /\ L = lrn_at B T) /\
				((lrn_seg M B Q V (lrn_at B Z) (ms O) Z A /\ lrn_is M B Q Z C H) /\
					(lrn_seg M B Q V (lrn_at B T) (ms O) T (lm_pair H A) /\ ((pNat T /\ ~ paLT T C) /\ lrn_slot M B Z u2 (lrn_at B T))))) /\
				((lrn_is M B Q T E D /\ lrn_slot M B T u2 mz) /\ (lrn_outer M B Q O J /\ K = pr (lr_shut (lm_pair H A) D) J))"))
		(def F lrn_dotted ((M B Q O L E K Z T class) (dummy v a d h c j set)) wff #"E. v E. a E. d E. h E. c E. j lrn_dottedBy M B Q O L E K Z T v a d h c j")

		# -- The last node of a segment
		(def F local lrnBackAt ((M B Q V R S C H L A D class)) wff #"((lrn_is M B Q A D H /\ (pNat C /\ ~ paLT C D)) /\ lrn_slot M B A u2 R) /\ lrn_seg M B Q V (lrn_at B A) S A L")
		(def F local lrnBack ((M B Q V R S C H L class) (dummy a d set)) wff #"E. a E. d lrnBackAt M B Q V R S C H L a d")
		(theorem F lrnBackAtC ((M B Q V R S C H L A D X Y class)) #"A = X /\ D = Y -> (lrnBackAt M B Q V R S C H L A D <-> lrnBackAt M B Q V R S C H L X Y)" (proof (by congr)))
		(theorem F lrnBackC ((M B Q V R S C H L T U class)) #"R = T /\ S = U -> (lrnBack M B Q V R S C H L <-> lrnBack M B Q V T U C H L)" (proof (by congr)))
		(theorem F lrnBackAllC ((M B Q V R S C H L W T U D G K class))
			#"V = W /\ (R = T /\ (S = U /\ (C = D /\ (H = G /\ L = K)))) -> (lrnBack M B Q V R S C H L <-> lrnBack M B Q W T U D G K)" (proof (by congr)))
		(theorem F lrnBackPut ((M B Q class) (v r s c h l a d set))
			#"((lrn_is M B Q a d h /\ (pNat c /\ ~ paLT c d)) /\ lrn_slot M B a u2 r) /\ lrn_seg M B Q v (lrn_at B a) s a l -> lrnBack M B Q v r s c h l"
			`(!! xPut a1 xSetS (!! xPut d1 xSetS (mpbird (Lsyl lrnBackAtC (iand ,(at 2 1) ,(at 2 2))) ,(up 2)))))
		(theorem F lrnSegOutAt ((M B Q class) (v a s c l set)) #"lrn_run v (lrn_at B a) s c l e. sxuOf (lrn_segRule M B Q) -> lrn_seg M B Q v (lrn_at B a) s c l" 'sxuOfAt)
		(theorem F lrnBackStep ((M B Q class) (v r s c h l i z set) (bound u set))
			#"(A. u (u es. i -> u ec. sxuOf (lrn_segRule M B Q)) /\ lrn_segEdge M B Q i z) /\ z = lrn_run v r s c (lm_pair h l) -> lrnBack M B Q v r s c h l"
			'(:steps (by decide lrn_slot lrn_is lrn_seg lrnBack (through lrnSegOutAt lrnBackPut) (same lrnBackAllC lrnSlotC lrnAtC lrnIsC lrnSegC))))
		(theorem F lrnSegBack ((M B Q class) (v r s c h l set)) #"lrn_seg M B Q v r s c (lm_pair h l) -> lrnBack M B Q v r s c h l"
			'(!! sxuInv z i u lrnSegMono (Lsyl (!! lrnBackStep u) (anim1 (anim2 (bi1i lrnSegAt))))))
		(theorem F lrnSegBackAt ((M B Q class) (v t o c h l set)) #"lrn_seg M B Q v (lrn_at B t) (ms o) c (lm_pair h l) -> lrnBack M B Q v (lrn_at B t) (ms o) c h l"
			`(!! opsUse r1 (La1i lqaAddSet) (!! opsUse s1 (La1i lrnSuccSet) (mpbid (Lsyl lrnBackC (iand ,(at 2 1) ,(at 2 2)))
				(Lsyl lrnSegBack (mpbird (Lsyl lrnSegC (iand ,refl (iand ,(at 2 1) (iand ,(at 2 2) (iand ,refl ,refl))))) ,(up 2)))))))

		# -- The list, from what is open
		(define opened '(:steps (by decide lrn_some lrn_each (same lrnSomeC))))
		(theorem F lrnShutNil ((f set)) #"lrn_opens u4 f lm_nil -> mz = u1" opened)
		(theorem F lrnShutPair ((f d c set)) #"lrn_opens u4 f (lm_pair d c) -> f = lr_shut c d /\ lrn_some c" opened)
		(theorem F lrnOpensAC ((K F A C class)) #"A = C -> (lrn_opens K F A <-> lrn_opens K F C)" (proof (by congr)))
		(theorem F lrnSegAC ((M B Q V R S C A D class)) #"A = D -> (lrn_seg M B Q V R S C A <-> lrn_seg M B Q V R S C D)" (proof (by congr)))
		(theorem F lrnDottedByC ((M B Q O L E K Z T V A D H C J Y I X G P N S R class))
			(flat #"(Z = P /\ T = N) /\ (V = Y /\ (A = I /\ (D = X /\ (H = G /\ (C = S /\ J = R))))) ->
				(lrn_dottedBy M B Q O L E K Z T V A D H C J <-> lrn_dottedBy M B Q O L E K P N Y I X G S R)") (proof (by congr)))
		(theorem F lrnDottedPut ((M B Q O L E K class) (x y v a d h c j set) (bound z t set)) #"lrn_dottedBy M B Q O L E K x y v a d h c j -> E. z E. t lrn_dotted M B Q O L E K z t"
			`(!! xPut z xSetS (!! xPut t xSetS (!! xPut v1 xSetS (!! xPut a1 xSetS (!! xPut d1 xSetS (!! xPut h1 xSetS (!! xPut c1 xSetS (!! xPut j1 xSetS
				(mpbird (Lsyl lrnDottedByC (iand (iand ,(at 8 1) ,(at 8 2)) (iand ,(at 8 3) (iand ,(at 8 4) (iand ,(at 8 5) (iand ,(at 8 6) (iand ,(at 8 7) ,(at 8 8)))))))) ,(up 8)))))))))))
		(theorem F pub lrn_topDotted ((bound z t set) (M B Q class) (o l e k set)) #"lrn_top M B Q o l e k /\ lrn_slot M B o mz u4 -> E. z E. t lrn_dotted M B Q o l e k z t"
			(open 'anl (list '(q v x f j)
				(let* ((slots (fst (fst (fst 'anr)))) (o (fst (snd (fst (fst 'anr))))) (part (snd (snd (fst (fst 'anr))))) (outer (snd (snd (fst 'anr)))) (k-is (snd 'anr))
						(opens `(mpbid (Lsyl lrnOpensC (Lsyl lrnSlotOne (iand ,(fst slots) ,(snd (up 1))))) ,(fst (snd (fst 'anr))))))
					(open part
						(list '() `(sylc absurd (La1i ,(ne 0 1)) (Lsyl lrnShutNil (mpbid (Lsyl lrnOpensAC ,(fst (snd 'anr))) ,(down opens)))))
						(list '(y d c)
							(let ((shut `(Lsyl lrnShutPair (mpbid (Lsyl lrnOpensAC ,(snd (fst 'anr))) ,(down opens)))) (last '(Lsyl anr anr)))
								(open (snd shut) (list '(h a)
									(let ((seg `(mpbid (Lsyl lrnSegAC anr) ,(down (fst last)))))
										(open `(Lsyl lrnSegBackAt ,seg) (list '(w b)
											`(Lsyl (!! lrnDottedPut z t) (iand
												(iand (iand (iand ,(downs 3 (snd slots)) ,(downs 3 o)) ,(downs 2 (fst (fst 'anr))))
													(iand (iand ,(snd 'anr) ,(fst (fst (fst 'anr)))) (iand ,(down seg) (iand ,(snd (fst (fst 'anr))) ,(snd (fst 'anr))))))
												(iand ,(downs 2 (snd last)) (iand ,(downs 3 outer)
													,(tr (downs 3 k-is) (pair (tr (downs 2 (fst shut)) (pair refl (pair (down 'anr) refl))) refl))))))))))))))))))

		# -- The nodes behind the dot are a list too
		(def F lrn_leaves ((Q class) (dummy k v q d set)) wff #"A. k A. v A. q A. d (pr k (pr v (pr q d)) e. Q -> paLT k (Tb1 u1))")
		(def F local lrnLeafLow ((Q K V P D class)) wff #"pr K (pr V (pr P D)) e. Q -> paLT K (Tb1 u1)")
		(theorem F lrnLeafLowC ((Q K V P D X Y Z W class)) #"K = X /\ (V = Y /\ (P = Z /\ D = W)) -> (lrnLeafLow Q K V P D <-> lrnLeafLow Q X Y Z W)" (proof (by congr)))
		(theorem F lrnLeavesAt ((Q class) (k v q d set)) #"lrn_leaves Q -> lrnLeafLow Q k v q d" (use-all '(k1 v1 q1 d1) '(k v q d) 'lrnLeafLowC))
		(def F local lrnTailAt ((M B Q W P T E D S class)) wff #"paLT T S /\ lrn_list M B Q W P S E D")
		(def F local lrnTail ((M B Q W P T E D class) (dummy s set)) wff #"E. s lrnTailAt M B Q W P T E D s")
		(theorem F lrnTailAtC ((M B Q W P T E D S R class)) #"S = R -> (lrnTailAt M B Q W P T E D S <-> lrnTailAt M B Q W P T E D R)" (proof (by congr)))
		(theorem F lrnTailC ((M B Q W P T E D V O U F C class))
			#"W = V /\ (P = O /\ (T = U /\ (E = F /\ D = C))) -> (lrnTail M B Q W P T E D <-> lrnTail M B Q V O U F C)" (proof (by congr)))
		(define tail-facts #"(lrn_slot M B x mz w /\ lrn_slot M B x u1 p) /\ (lrn_listed w /\ lrn_leaves Q)")
		(theorem F lrnListedLow () #"~ paLT (Tb1 u1) (Tb1 u1) /\ ~ paLT u4 (Tb1 u1)" (proof (by ground)))
		(theorem F lrnListedNo ((W class)) #"lrn_listed W -> ~ paLT W (Tb1 u1) /\ ~ W = Tb1 u2"
			(let ((case (λ (n low) `(iand (mpbird (noteqd (Lsyl word_ltCongL anr)) (La1i (ax_mp lrnListedLow ,low))) (mpbird (noteqd (Lsyl Teqeq1 anr)) (La1i ,(ne n 5)))))))
				(cases* 'Lid (case 3 'anl) (case 4 'anr))))
		(theorem F lrnTailLeaf ((M B Q class) (x e d k v q w p set))
			(str #"((pr k (pr v (pr q d)) e. Q /\ lrn_slot M B x mz k) /\ (pNat x /\ pNat e)) /\ (" tail-facts ") -> lrnTail M B Q w p x e d")
			(let ((w-is `(Lsyl lrnSlotOne (iand ,(fst (fst 'anr)) ,(snd (fst 'anl))))))
				`(sylc absurd (Lsyl anl (Lsyl lrnListedNo ,(fst (snd 'anr))))
					(mpbird (Lsyl word_ltCongL ,w-is) (Lmpd ,(fst (fst 'anl)) (Lsyl lrnLeavesAt ,(snd (snd 'anr))))))))
		(theorem F lrnTailOctets ((M B Q class) (x e d w p set)) (str "(lrn_slot M B x mz (Tb1 u2) /\\ pNat x) /\\ (" tail-facts ") -> lrnTail M B Q w p x e d")
			`(sylc absurd (Lsyl anr (Lsyl lrnListedNo ,(fst (snd 'anr)))) (Lsyl lrnSlotOne (iand ,(fst (fst 'anr)) ,(fst 'anl)))))
		(theorem F lrnTailList ((M B Q class) (x e d w p v o s set))
			(str "((paLT x s /\\ (lrn_slot M B x mz v /\\ lrn_slot M B x u1 o)) /\\ lrn_list M B Q v o s e d) /\\ (" tail-facts ") -> lrnTail M B Q w p x e d")
			(let ((slots (snd (fst 'anl))) (mine (fst 'anr)))
				`(!! xPut s1 xSetS (mpbird (Lsyl lrnTailAtC anr) (iand ,(fst (fst (fst (up 1))))
					(mpbird (Lsyl lrnListC (iand (Lsyl lrnSlotOne (iand ,(down (fst mine)) ,(down (fst slots)))) (iand (Lsyl lrnSlotOne (iand ,(down (snd mine)) ,(down (snd slots)))) ,refl4))) ,(snd (fst (up 1)))))))))
		(theorem F lrnTailStep ((M B Q class) (x e d w p i z set) (bound u set))
			(str "((A. u (u es. i -> u ec. sxuOf (lrn_rule M B Q)) /\\ lrnStep M B Q i z) /\\ z = lrn_node x e d) /\\ (" tail-facts ") -> lrnTail M B Q w p x e d")
			'(:steps (by decide lrn_slot lrn_is lrn_list lrn_listed lrn_listing lrn_leaves lp_octets lrnTail (through lrnIsOut lrnListOut lrnTailLeaf lrnTailOctets lrnTailList)
				(same lrnTailC lrnSlotC lrnAtC lrnIsC lrnListC lrnListedC lrnListingC))))
		(theorem F lrnTailOf ((M B Q class) (x e d w p set)) (str "lrn_is M B Q x e d /\\ (" tail-facts ") -> lrnTail M B Q w p x e d")
			'(imp (!! sxuInv z i u lrnMono (exp (Lsyl (!! lrnTailStep u) (anim1 (anim1 (anim2 (bi1i lrnAt)))))))))

		# -- The run of the machine, and the list when it is complete
		(define shut-set (tset '((2 (2 h . a) . d) . j)))
		(define list-set (tset '(2 h . a)))
		(theorem F lrnPathC ((A B D J G class) (y set)) #"A = B -> (lhtPath sxt_close lr_none (pr (lr_shut A D) J) G J y <-> lhtPath sxt_close lr_none (pr (lr_shut B D) J) G J y)" (proof (by congr)))
		(theorem F lrnDotRun ((a h d t j y set)) #"lrn_onto (lm_pair h a) d t -> lhtPath sxt_close lr_none (pr (lr_shut (lm_pair h a) d) j) (lr_give t) j y"
			`(!! opsUse b1 (La1i ,list-set) (mpbid (Lsyl lrnPathC anr) (Lsyl (lrnCloseRun ,(tset '((2 b1 . d) . j)) xSetS ,(num-set 0) xSetS) (iand
				(iand (mpbird (Lsyl lrnOntoC (iand anr (iand ,refl ,refl))) anl) (La1i lrnMadeList))
				(La1i (ax_mp mEqId (lhtCloseShut xSetS xSetS xSetS))))))))
		(theorem F lrnLastAt ((M B Q class) (t e d set)) #"lrn_is M B Q t e d /\ lrn_slot M B t u2 mz -> lrn_list M B Q u4 (lrn_at B t) t e d"
			(let* ((ends '(Lsyl anl (Lsyl lrn_isEnds anl))) (t (fst ends)) (e (snd ends)))
				`(!! opsUse p1 (La1i lqaAddSet) (mpbid (Lsyl lrnListC (iand ,refl (iand anr ,refl4)))
					(Lsyl lrn_last (iand (iand (iand anr ,(down `(iand ,t (Lsyl ordIrrefl ,t)))) (iand ,(down `(iand ,e (Lsyl ordIrrefl ,e))) ,(snd (up 1)))) ,(fst (up 1))))))))
		(theorem F lrnClosedPairAt ((M B Q W class) (v o z h a e d set) (bound u set) (hw #"xSet W"))
			#"lrn_seg M B Q v (lrn_at B z) (ms o) z (lm_pair h a) /\ lrn_list M B Q W (lrn_at B z) z e d -> lrnClosed M B Q v (ms o) (lm_pair h a) W e d"
			`(!! opsUse c1 (La1i ,list-set) (mpbid (Lsyl lrnClosedArgsC (iand anr ,refl))
				(Lsyl (!! lrnClosedAt u hw xSetS) (iand (mpbird (Lsyl lrnSegAC anr) ,(fst (up 1))) ,(snd (up 1)))))))

		# what `lrn_dotted` has, when it is opened
		(define before (fst 'anr))
		(define slots-o (fst (fst before)))
		(define nodes (snd before))
		(define tail (fst (snd 'anr)))
		(define outer (fst (snd (snd 'anr))))
		(define k-is (snd (snd (snd 'anr))))
		(define kind '(Lsyl anr (Lsyl anl anl)))
		(define shuts '(Lsyl anr anl))
		(define not-text `(mtand (La1i ,(ne 4 6)) (Lsyl lrnSlotOne (iand ,(down kind) anr))))
		(theorem F lrn_closesDot ((M N B Q class) (o l e k z t set))
			#"(lrn_dotted M B Q o l e k z t /\ lrn_slot M B o mz u4) /\ lrn_shuts M N B o e u4 -> lrnDone M N B Q o e k"
			(open '(Lsyl anl anl) (list '(v a d h c j) `(mpbird (Lsyl lrnDoneOpenC ,k-is)
				,(open `(Lsyl (!! lrnClosedPairAt u1 ,(num-set 4)) (iand ,(fst (snd nodes)) (Lsyl lrnLastAt ,tail))) (list '(r)
					`(Lsyl (lrnDonePut xSetS) (iand
						(Lsyl lrnShutGiven (iand (iand (iand ,(down outer) ,(down not-text)) ,(down shuts))
							(Lsyl (lrnShutIsOf ,(num-set 4)) (iand (iand (iand (iand ,(down (snd slots-o)) ,(down (fst slots-o))) ,(down shuts)) ,(fst 'anr))
								(iand (La1i (ax_mp mEqId (ax_mp tru (exp (orrd anr))))) (Lsyl ax_1 (Lsyl lrnOntoPair ,(snd 'anr))))))))
						(!! lrnGoPathAll y1 (Lsyl lrnDotRun ,(snd 'anr)))))))))))

		# -- The nodes of the list behind the dot become its own
		(def F lrn_splices ((M N B O E W Z P class)) wff
			(flat #"((lrn_kept M N B mz O O /\ lrn_kept M N B (ms O) E Z) /\ lrn_slot N B Z u2 P) /\
				((lrn_slot N B O mz W /\ lrn_stays M N B O u1) /\ lrn_slot N B O u2 mz)"))
		(theorem F lrnOrder ((O Z C T S E class))
			(flat #"(((pNat O /\ ~ paLT Z O) /\ ((pNat Z /\ pNat C) /\ paLT Z C)) /\ ((pNat T /\ ~ paLT T C) /\ paLT T S)) /\ ((pNat S /\ pNat E) /\ ~ paLT E S) ->
				((~ paLT S C /\ ~ paLT E C) /\ ~ paLT E Z) /\ ~ paLT C O")
			(proof (by lia :cert (((((2 1) (3 1)) ((2 1) (3 1) (4 1))) ((1 1) (2 1) (3 1) (4 1))) ((0 1) (1 1))))))
		(theorem F lrnSpliced ((M N B Q class) (v o z a c h t w p e d set) (bound u set))
			(flat #"(((lrn_seg M B Q v (lrn_at B z) (ms o) z a /\ lrn_is M B Q z c h) /\ (pNat o /\ (pNat t /\ ~ paLT t c))) /\ lrnTail M B Q w p t e d) /\
				(lrn_kept M N B (ms o) e z /\ lrn_slot N B z u2 p) -> lrnClosed N B Q v (ms o) (lm_pair h a) w e d")
			(open (snd 'anl) (list '(s)
				(let* ((g (fst 'anl)) (seg (fst (fst (fst g)))) (is (snd (fst (fst g)))) (o (fst (snd (fst g)))) (t-c (snd (snd (fst g)))) (kept (fst (snd 'anl))) (slot (snd (snd 'anl)))
						(up-o `(iand ,o ,seg)) (up-ends `(Lsyl lrnUpEnds ,up-o)) (mso (fst (fst (fst up-ends)))) (z (snd (fst (fst up-ends)))) (is-ends `(Lsyl lrn_isEnds ,is))
						(c (snd (fst is-ends))) (z-c (snd is-ends)) (list-m (snd 'anr)) (list-ends `(Lsyl lrn_listEnds ,list-m)) (e (snd (fst list-ends)))
						(order `(Lsyl lrnOrder (iand (iand (iand (iand ,mso ,(snd (fst up-ends))) ,is-ends) (iand ,t-c ,(fst 'anr))) ,list-ends)))
						(s-c (fst (fst (fst order)))) (e-c (snd (fst (fst order)))) (e-z (snd (fst order))) (c-o (snd order))
						(self (λ (n) `(Lsyl ordIrrefl ,n))) (less '(La1i lrnLessSelf)))
					`(Lsyl (lrnClosedMore xSetS) (Lsyl (!! lrnClosedAt u xSetS ,(tset '(2 h . d))) (iand
						(Lsyl lrnUpStays (iand ,up-o (iand
							(Lsyl lrnNarrow (iand ,kept (iand (iand (iand ,mso ,e) (iand ,mso ,z)) (iand (iand ,(self mso) ,e-z) (orrd ,(self z)))))) ,less)))
						(Lsyl lrnMoreAt (iand (iand ,z ,slot) (iand
							(Lsyl lrn_isStays (iand ,is (iand
								(Lsyl lrnNarrowSame (iand ,kept (iand (iand (iand ,mso ,e) (iand ,z ,c)) (iand ,(snd (fst up-ends)) ,e-c)))) ,less)))
							(Lsyl lrn_listStays (iand (Lsyl lrn_listFrom (iand ,list-m (iand ,c ,s-c))) (iand
								(Lsyl lrnNarrow (iand ,kept (iand (iand (iand ,mso ,e) (iand ,c ,e)) (iand (iand ,c-o ,(self e)) (orld ,z-c))))) ,less)))))))))))))
		(theorem F lrnListNodeUp ((M B Q class) (o e t w v set))
			#"((lrn_listing w t /\ pNat o) /\ (lrn_slot M B o mz w /\ lrn_slot M B o u1 v)) /\ lrn_list M B Q w v (ms o) e t -> lrn_is M B Q o e t"
			`(!! opsUse s1 (La1i lrnSuccSet) (Lsyl lrn_listNode (iand (iand
				(iand ,(fst (fst (fst (up 1)))) (iand ,(snd (fst (fst (up 1)))) (mpbird (Lsyl lrnLtRightC anr) (Lsyl ordLtSuccSelf ,(snd (fst (fst (up 1)))))))) ,(snd (fst (up 1))))
				(mpbird (Lsyl lrnListC (iand ,refl (iand ,refl (iand anr (iand ,refl ,refl))))) ,(snd (up 1)))))))
		(theorem F lrn_closesTail ((M N B Q class) (o l e k z t w p set))
			(flat #"((lrn_dotted M B Q o l e k z t /\ lrn_slot M B o mz u4) /\ ((lrn_slot M B t mz w /\ lrn_slot M B t u1 p) /\ (lrn_listed w /\ lrn_leaves Q))) /\
				lrn_splices M N B o e w z p -> lrnDone M N B Q o e k")
			(open '(Lsyl anl (Lsyl anl anl)) (list '(v a d h c j)
				(let* ((facts '(Lsyl anr (Lsyl anl anl))) (splices '(Lsyl anr anl)) (kept (fst (fst splices))) (kind '(Lsyl anr (Lsyl anl (Lsyl anl anl))))
						(o (snd slots-o)) (value `(Lsyl lrnStays (iand ,(snd (fst (snd splices))) ,(fst slots-o))))
						(not-text `(mtand (La1i ,(ne 4 6)) (Lsyl lrnSlotOne (iand ,(down kind) anr)))))
					`(mpbird (Lsyl lrnDoneOpenC ,k-is)
						,(open `(Lsyl (!! lrnSpliced u1) (iand
								(iand (iand ,(fst nodes) (iand ,o ,(fst (snd (snd nodes))))) (Lsyl lrnTailOf (iand ,(fst tail) ,facts)))
								(iand ,(snd kept) ,(snd (fst splices)))))
							(list '(r) `(Lsyl (lrnDonePut xSetS) (iand
								(Lsyl lrnPutGiven (iand (iand (iand ,(down outer) ,(down not-text)) (iand ,(down (fst kept)) ,(down (snd (snd splices)))))
									(Lsyl lrnListNodeUp (iand (iand (iand (iand ,(down (fst (snd facts))) (Lsyl ax_1 (Lsyl lrnOntoPair ,(snd 'anr)))) ,(down o)) (iand ,(down (fst (fst (snd splices)))) ,(down value))) ,(fst 'anr)))))
								(!! lrnGoPathAll y1 (Lsyl lrnDotRun ,(snd 'anr))))))))))))
))
