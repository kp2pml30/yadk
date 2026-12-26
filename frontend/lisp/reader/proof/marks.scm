# A ' before a datum, and the text, which is the outermost list
(define-library (frontend lisp reader proof marks)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source machine) flat)
		(prefix (only (frontend lisp reader proof closes) F) frontend/lisp/reader/proof/closes:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/marks"))
		(import-unit F frontend/lisp/reader/proof/closes:F)
		(define (field j) `(ax_mp tru (iand (La1i ,(nat j)) (La1i ,(lt j 4)))))
		(define (pair a b) `(sylc xPairEq ,a ,b))
		(define nil-set (tset '(0 . 0)))
		(define quote-parts '(10 2 (8 . 113) 2 (8 . 117) 2 (8 . 111) 2 (8 . 116) 2 (8 . 101) 0 . 0))
		(define quote-set (tset quote-parts))
		(theorem F lrnTopC ((M B Q O L E K J class)) #"K = J -> (lrn_top M B Q O L E K <-> lrn_top M B Q O L E J)" (proof (by congr)))
		(theorem F lrnTopOC ((M B Q O P L E K class)) #"O = P -> (lrn_top M B Q O L E K <-> lrn_top M B Q P L E K)" (proof (by congr)))
		(theorem F lrnNatC ((A B class)) #"A = B -> (pNat A <-> pNat B)" (proof (by congr)))
		(theorem F lrnPartC ((M B Q V L S E A C class)) #"A = C -> (lrn_part M B Q V L S E A <-> lrn_part M B Q V L S E C)" (proof (by congr)))

		# -- What is open stays
		(theorem F lrnBelowEnd ((O E class)) #"(pNat (ms O) /\ pNat E) /\ ~ paLT E (ms O) -> pNat O -> paLT O E" (proof (by lia :cert ((0 1)))))
		(theorem F lrnAllKept ((M N B E A C Y class)) #"lrn_kept M N B mz E E /\ ((pNat E /\ (pNat A /\ pNat C)) /\ ~ paLT E C) -> lrn_kept M N B A C Y"
			(let ((e (snd 'anr)) (nats (fst 'anr)))
				`(Lsyl lrnNarrow (iand anl (iand (iand (iand (La1i ,(nat 0)) ,(fst nats)) ,(snd nats)) (iand (iand (Lsyl ordZeroLeast ,(fst (snd nats))) ,e) (orrd ,e)))))))
		(define stays #"lrn_kept M N B mz e e /\ lrn_less Q R")
		(theorem F lrnLastStays ((M N B Q R class) (v z o e d c set))
			(flat (str "((" stays #") /\ pNat o) /\ (lrn_seg M B Q v (lrn_at B z) (ms o) z c /\ (lrn_is M B Q z e d /\ lrn_slot M B z u2 mz)) ->
				lrn_seg N B R v (lrn_at B z) (ms o) z c /\ (lrn_is N B R z e d /\ lrn_slot N B z u2 mz)"))
			(let* ((kept (fst (fst 'anl))) (less (snd (fst 'anl))) (is (fst (snd 'anr))) (ends `(Lsyl lrn_isEnds ,is)) (z (fst (fst ends))) (e (snd (fst ends))) (z-e (snd ends))
					(zero `(La1i ,(nat 0))))
				`(iand
					(Lsyl lrnUpLow (iand (iand ,(snd 'anl) ,(fst 'anr)) (iand
						(Lsyl lrnAllKept (iand ,kept (iand (iand ,e (iand ,zero ,z)) (Lsyl lrnLtNot (iand (iand ,z ,e) ,z-e))))) ,less)))
					(iand
						(Lsyl lrn_isStays (iand ,is (iand (Lsyl lrnAllKept (iand ,kept (iand (iand ,e (iand ,z ,e)) (Lsyl ordIrrefl ,e)))) ,less)))
						(Lsyl (lrnBelowSlot ,(field 2)) (iand (iand ,kept (iand ,z ,z-e)) ,(snd (snd 'anr))))))))
		(theorem F lrnPartEmpty ((M B Q V L S E A class)) #"(L = mz /\ V = mz) /\ (A = lm_nil /\ ((pNat S /\ pNat E) /\ ~ paLT E S)) -> lrn_part M B Q V L S E A"
			(with-dummies (z1 d1 l1) '(orld Lid)))
		(theorem F lrnPartStays ((M N B Q R class) (v l o e a set)) (str "((" stays #") /\ pNat o) /\ lrn_part M B Q v l (ms o) e a -> lrn_part N B R v l (ms o) e a")
			(open 'anr
				(list '() '(Lsyl lrnPartEmpty anr))
				(list '(z d c) `(orrd ,(ex '(z d c) `(iand ,(fst 'anr) (Lsyl lrnLastStays (iand ,(down 'anl) ,(snd 'anr)))))))))
		(theorem F pub lrn_topStays ((M N B Q R class) (o l e k set)) #"(lrn_top M B Q o l e k /\ lrn_kept M N B mz e e) /\ lrn_less Q R -> lrn_top N B R o l e k"
			(open (fst 'anl) (list '(c v a f j)
				(let* ((kept '(Lsyl anr (Lsyl anl anl))) (less '(Lsyl anr anl)) (slots (fst (fst (fst 'anr)))) (o (fst (snd (fst (fst 'anr))))) (part (snd (snd (fst (fst 'anr)))))
						(ends `(Lsyl lrnPartEnds (iand ,o ,part))) (e (snd (fst ends))) (o-e `(Lmpd ,o (Lsyl lrnBelowEnd ,ends))) (o-kept `(iand ,kept (iand ,o ,o-e)))
						(slot (λ (j p) `(Lsyl (lrnBelowSlot ,(field j)) (iand ,o-kept ,p)))))
					(ex '(c v a f j) `(iand (iand
						(iand (iand ,(slot 0 (fst slots)) ,(slot 1 (snd slots))) (iand ,o (Lsyl lrnPartStays (iand (iand (iand ,kept ,less) ,o) ,part))))
						(iand ,(fst (snd (fst 'anr))) (Lsyl lrn_outerStays (iand ,(snd (snd (fst 'anr))) (iand (Lsyl lrnFixedBelow (iand ,kept (iand ,o (iand ,e ,o-e)))) ,less)))))
						,(snd 'anr)))))))

		# -- The text
		(theorem F lrnOneBounds () #"(pNat (ms mz) /\ pNat u1) /\ ~ paLT u1 (ms mz)" (proof (by ground)))
		(theorem F pub lrn_topRoot((M B Q class)) #"(lrn_slot M B mz mz (Tb0 (Tb1 u1)) /\ lrn_slot M B mz u1 mz) /\ lrn_slot M B mz u2 mz -> lrn_top M B Q mz mz u1 (pr (lr_open u1 lm_nil) mz)"
			`(!! opsUse o1 (La1i ,(num-set 0)) (mpbid (Lsyl lrnTopC ,(pair refl 'anr)) (Lsyl (lrnTopPut ,(num-set 6) ,(num-set 0) ,nil-set ,(tset '(0 1 0 . 0))) (iand
				(iand ,(fst (up 1)) (iand (La1i ,(nat 0)) (Lsyl lrnPartNone (La1i lrnOneBounds))))
				(iand (La1i lrnOpensText) (mpbid (Lsyl lrnOuterC (iand anr ,refl)) (mpbird (Lsyl lrnOuterPrC anr) (Lsyl lrn_outerRoot (iand
					(iand (mpbird (Lsyl lrnNatC anr) (La1i ,(nat 0))) (mpbird (Lsyl lrnSlotC (iand ,refl (iand ,refl (iand anr (iand ,refl ,refl))))) ,(fst (fst (up 1)))))
					(mpbird (Lsyl lrnSlotC (iand ,refl (iand ,refl (iand anr (iand ,refl ,refl))))) ,(snd (up 1)))))))))))))
		(define ends #"(pNat B /\ ~ B = mz) /\ lrn_slot M B x u2 mz")
		(theorem F lrnEndNo ((M B Q class) (x o f k set)) (str "(" ends #") /\ (lrn_slot M B x u2 (lrn_at B o) /\ lrn_around M B Q o x f) -> k = mz")
			(open (fst (snd 'anr)) (list '(c v a) `(sylc absurd
				(Lsyl lrnAtNot0 (iand ,(fst (fst 'anl)) ,(fst (fst (snd 'anr)))))
				(Lsyl lrnSlotOne (iand ,(fst (down 'anr)) ,(snd (fst 'anl))))))))
		(theorem F lrnEndStep ((M B Q class) (x k i z set) (bound u set))
			(str #"((A. u (u es. i -> u ec. sxuOf (lrn_outerRule M B Q)) /\ lrn_outerEdge M B Q i z) /\ z = pr x k) /\ (" ends ") -> k = mz")
			'(:steps (by decide lrn_slot lrn_around lrn_at (through lrnEndNo) (same lrnSlotC lrnAtC lrnAroundC))))
		(theorem F lrn_outerEnd ((M B Q class) (x k set)) (str "lrn_outer M B Q x k /\\ (" ends ") -> k = mz")
			'(imp (!! sxuInv z i u lrnOuterMono (exp (Lsyl (!! lrnEndStep u) (anim1 (anim1 (anim2 (bi1i lrnOuterAt)))))))))

		# -- A '
		(theorem F lrnPartQuote ((M B Q class) (e z g set)) (str "(lrn_is M B Q z g lr_quote /\\ lrn_slot M B z u2 mz) /\\ (pNat e /\\ ~ paLT z (ms e))" #" -> lrn_part M B Q (lrn_at B z) (lrn_at B z) (ms e) g (lm_pair lr_quote lm_nil)")
			(let ((is `(mpbird (Lsyl lrnIsC (iand ,refl (iand ,refl ,(at 2 1)))) ,(fst (fst (up 2))))))
				`(!! opsUse d1 (La1i ,quote-set) (!! opsUse l1 (La1i ,nil-set) (mpbid (Lsyl lrnPartC ,(pair refl (pair (at 2 1) (at 2 2)))) (Lsyl lrnPartPut (iand
					(mpbird (Lsyl lrnSegC (iand ,refl (iand ,refl (iand ,refl (iand ,refl ,(at 2 2))))))
						(Lsyl lrnSegNoneTo (iand (iand (Lsyl pSuccNat ,(fst (snd (up 2)))) ,(fst (fst `(Lsyl lrn_isEnds ,is)))) ,(snd (snd (up 2))))))
					(iand ,is ,(snd (fst (up 2)))))))))))
		(theorem F lrnOpensQuote () #"lrn_opens u8 (lr_mark lr_quote) (lm_pair lr_quote lm_nil)" (with-dummies (d1 l1) `(ax_mp tru (orrd (orrd (iand ,refl (iand ,refl ,refl)))))))
		(theorem F pub lrn_opensMark ((M B Q class) (o e z g j set))
			(flat #"((lrn_joined M B Q o e j /\ ~ lrn_slot M B o mz (Tb1 u2)) /\ ((pNat e /\ lrn_slot M B e u2 (lrn_at B o)) /\ (lrn_slot M B e mz u8 /\ lrn_slot M B e u1 (lrn_at B z)))) /\
				((lrn_is M B Q z g lr_quote /\ lrn_slot M B z u2 mz) /\ ~ paLT z (ms e)) -> lrn_top M B Q e (lrn_at B z) g (pr (lr_mark lr_quote) j)")
			(let ((e (fst (fst (snd 'anl)))))
				`(Lsyl (lrnTopPut ,(num-set 8) lqaAddSet ,(tset `(2 ,quote-parts 0 . 0)) (xSetP ,(num-set 3) ,quote-set)) (iand
					(iand ,(snd (snd 'anl)) (iand ,e (Lsyl lrnPartQuote (iand ,(fst 'anr) (iand ,e ,(snd 'anr))))))
					(iand (La1i lrnOpensQuote) (Lsyl lrnJoinedOuter (iand ,(fst 'anl) ,(fst (snd 'anl)))))))))
		# a datum came into the list of a '
		(theorem F lrnHeldMark ((f a set)) #"lrn_holds u8 f a -> f = lr_mark lr_quote /\ a = lm_pair lr_quote lm_nil"
			'(:steps (by decide lrn_some lrn_each lr_quote)))
		(theorem F lrnOntoTwo ((d t set)) #"lrn_onto (lm_pair lr_quote lm_nil) (lm_pair d lm_nil) t -> t = lp_two lr_quote d"
			`(!! opsUse x1 (La1i ,quote-set) (!! opsUse n1 (La1i ,nil-set) (!! opsUse e1 (La1i ,(tset '(2 d 0 . 0))) (!! opsUse p1 (La1i ,(tset `(2 ,quote-parts 2 d 0 . 0)))
				,(tr `(Lsyl lrnOntoNilIs (mpbid (Lsyl lrnOntoC (iand ,(at 4 2) (iand ,(tr (pair refl (pair (at 4 1) (at 4 3))) (sym (at 4 4))) ,refl)))
						(Lsyl lrnOntoMoreIs (mpbird (Lsyl lrnOntoC (iand ,(pair refl (pair (at 4 1) (at 4 2))) (iand ,(at 4 3) ,refl))) ,(up 4)))))
					(at 4 4)))))))
		(def F local lrnMarkAs ((M N B Q O E D K J class)) wff
			#"lrnGiven M N B Q O E (lp_two lr_quote D) J /\ lrn_go (lr_give D) K (lr_give (lp_two lr_quote D)) J")
		(def F local lrnMarked ((M N B Q O E D K class) (dummy j set)) wff #"E. j lrnMarkAs M N B Q O E D K j")
		(theorem F lrnMarkAsC ((M N B Q O E D K J C class)) #"J = C -> (lrnMarkAs M N B Q O E D K J <-> lrnMarkAs M N B Q O E D K C)" (proof (by congr)))
		(theorem F lrnMarkedPut ((M N B Q O E D K class) (j set)) #"lrnMarkAs M N B Q O E D K j -> lrnMarked M N B Q O E D K"
			`(!! xPut j1 xSetS (mpbird (Lsyl lrnMarkAsC anr) anl)))
		(theorem F lrnHoldsKC ((K J F A class)) #"K = J -> (lrn_holds K F A <-> lrn_holds J F A)" (proof (by congr)))
		(theorem F lrnMarkList ((M N B Q class) (o x e d v a set) (bound u set))
			(flat #"((pNat o /\ lrn_slot M B o u1 v) /\ lrn_shuts M N B o e (Tb1 u1)) /\ ((lrn_seg M B Q v (lrn_at B x) (ms o) x a /\ a = lm_pair lr_quote lm_nil) /\
				(lrn_is M B Q x e d /\ lrn_slot M B x u2 mz)) -> lrn_is N B Q o e (lp_two lr_quote d)")
			(open `(Lsyl (!! lrnClosedAt u ,(num-set 3) ,(tset '(2 d 0 . 0))) (iand ,(fst (fst (snd 'Lid))) (Lsyl lrnListEnd ,(snd (snd 'Lid)))))
				(list '(t) `(mpbid (Lsyl lrnIsC (iand ,refl (iand ,refl (Lsyl lrnOntoTwo (mpbid (Lsyl lrnOntoC (iand ,(snd (fst (snd 'anl))) (iand ,refl ,refl))) ,(snd 'anr))))))
					(Lsyl lrnShutIs3 (iand ,(fst 'anl) ,(fst 'anr)))))))
		(theorem F lrn_closesMark ((M N B Q class) (o x e d k set))
			#"(lrn_given M B Q o x e d k /\ lrn_slot M B o mz u8) /\ lrn_shuts M N B o e (Tb1 u1) -> lrnMarked M N B Q o e d k"
			(open (fst (fst 'anl)) (list '(f j) (open (fst (fst 'anr)) (list '(c v a)
				(let* ((slots (fst 'anr)) (o (fst (fst (snd 'anr)))) (seg (snd (fst (snd 'anr)))) (top (up 2)) (node (snd (fst (fst top)))) (kind (snd (fst top)))
						(holds `(Lsyl lrnHeldMark (mpbid (Lsyl lrnHoldsKC (Lsyl lrnSlotOne (iand ,(fst slots) ,kind))) ,(snd (snd 'anr)))))
						(outer (snd (fst (at 2 1)))) (k-is (tr (snd (at 2 1)) (pair (fst holds) refl))))
					`(Lsyl lrnMarkedPut (iand
						(Lsyl lrnShutGiven (iand (iand (iand ,outer (mtand (La1i ,(ne 8 6)) (Lsyl lrnSlotOne (iand ,(down kind) anr)))) ,(snd top))
							(Lsyl (!! lrnMarkList u1) (iand (iand (iand ,o ,(snd slots)) ,(snd top)) (iand (iand ,seg ,(snd holds)) ,node)))))
						(!! lrnGoAll y1 (mpbird (Lsyl lrnGiveRunC ,k-is) (La1i (ax_mp (lhtGiveMark xSetS ,quote-set xSetS)
							(!! lhtAlone r1 ,(tset '(23 . d)) (xSetP (xSetP ,(num-set 3) ,quote-set) xSetS) ,(tset `(23 2 ,quote-parts 2 d 0 . 0)) xSetS)))))))))))))

		# -- The end of the text
		(theorem F lrnOpenedText ((f a set)) #"lrn_opens (Tb0 (Tb1 u1)) f a -> f = lr_open u1 a" '(:steps (by decide lrn_some lrn_each)))
		(theorem F lrnRunOneC ((M K N R S class) (y set)) #"K = mz /\ R = S -> (lhtRunOne M K N K R y <-> lhtRunOne M mz N mz S y)" (proof (by congr)))
		(theorem F lrnTurnEnd ((a t y set)) #"lrn_onto a lm_nil t -> lhtRunOne (lr_turn a lm_nil mz) mz (lr_give t) mz lm_nil y"
			`(!! opsUse k1 (La1i ,(num-set 0)) (!! opsUse r1 (La1i ,nil-set) (mpbid (Lsyl lrnRunOneC (iand ,(at 2 1) ,(at 2 2)))
				(Lsyl lhtRunAt (Lsyl (lrnTurnRun ,nil-set ,(num-set 0) xSetS) (iand ,(up 2) (La1i lrnMadeList))))))))
		(theorem F lrnEndRun ((a t y set)) #"lrn_onto a lm_nil t -> lhtRunOne lr_none (pr (lr_open u1 a) mz) (lr_give t) mz lm_nil y"
			(let* ((at3-set (λ (m k) `(xSetP ,nil-set (xSetP ,m ,k)))) (from (at3-set (num-set 0) (tset '((0 1 . a) . 0)))) (to (at3-set (tset '(22 (a 0 . 0) . 0)) (num-set 0))))
				`(exp (Lsyl (lhtBack ,from ,to) (iand (La1i (ax_mp (lhtEndStep xSetS) (lhtEdge ,from ,to)))
					(Lmpd anr (Lsyl lrnTurnEnd anl)))))))
		(def F lrn_goEnd ((M K N J class) (dummy y set)) wff #"A. y (lrn_reaches (lr_at3 lm_nil N J) y -> lrn_reaches (lr_at3 lm_nil M K) y)")
		(def F lrn_textAs ((M B Q O E K V D class)) wff
			#"(lrn_slot M B O u1 V /\ lrn_list M B Q (Tb1 u1) V (ms O) E D) /\ lrn_goEnd lr_none K (lr_give D) mz")
		(theorem F lrnRunFromC ((M K N J R G class) (y set)) #"K = G -> (lhtRunOne M K N J R y <-> lhtRunOne M G N J R y)" (proof (by congr)))
		(theorem F lrnTextAsC ((M B Q O E K V D W C class)) #"V = W /\ D = C -> (lrn_textAs M B Q O E K V D <-> lrn_textAs M B Q O E K W C)" (proof (by congr)))
		(theorem F lrnTextPut ((M B Q O E K class) (w t set) (bound v d set)) #"lrn_textAs M B Q O E K w t -> E. v E. d lrn_textAs M B Q O E K v d"
			`(!! xPut v xSetS (!! xPut d xSetS (mpbird (Lsyl lrnTextAsC (iand ,(at 2 1) ,(at 2 2))) ,(up 2)))))
		(theorem F pub lrn_textEnds ((M B Q class) (o l e k set) (bound v d set))
			(flat #"((pNat B /\ ~ B = mz) /\ lrn_top M B Q o l e k) /\ (lrn_slot M B o mz (Tb0 (Tb1 u1)) /\ lrn_slot M B o u2 mz) -> E. v E. d lrn_textAs M B Q o e k v d")
			(open (snd 'anl) (list '(c w a f j)
				(let* ((slots (fst (fst (fst 'anr)))) (part (snd (snd (fst (fst 'anr))))) (outer (snd (snd (fst 'anr))))
						(f-is `(Lsyl lrnOpenedText (mpbid (Lsyl lrnOpensC (Lsyl lrnSlotOne (iand ,(fst slots) ,(fst (snd (up 1)))))) ,(fst (snd (fst 'anr))))))
						(j-is `(Lsyl lrn_outerEnd (iand ,outer (iand ,(fst (fst (up 1))) ,(snd (snd (up 1))))))))
					(open `(Lsyl (!! lrnWhole u1) ,part) (list '(t)
						`(Lsyl (!! lrnTextPut v d) (iand (iand ,(down (snd slots)) ,(fst 'anr))
							(!! iald y1 (mpbird (Lsyl lrnRunFromC ,(down (tr (snd 'anr) (pair f-is j-is)))) (Lsyl lrnEndRun ,(snd 'anr))))))))))))
))
