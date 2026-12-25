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
		(theorem F lrnEndNo ((M B Q class) (x o f k set)) (str "(" ends #") /\ (lrn_slot M B x u2 (lrn_at B o) /\ lrn_held M B Q o x f) -> k = mz")
			(open (snd 'anr) (list '(c v a) `(sylc absurd
				(Lsyl lrnAtNot0 (iand ,(fst (fst 'anl)) ,(fst (fst (snd 'anr)))))
				(Lsyl lrnSlotOne (iand ,(fst (down 'anr)) ,(snd (fst 'anl))))))))
		(theorem F lrnEndStep ((M B Q class) (x k i z set) (bound u set))
			(str #"((A. u (u es. i -> u ec. sxuOf (lrn_outerRule M B Q)) /\ lrn_outerEdge M B Q i z) /\ z = pr x k) /\ (" ends ") -> k = mz")
			'(:steps (by decide lrn_slot lrn_held lrn_at (through lrnEndNo) (same lrnSlotC lrnAtC lrnHeldC))))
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
			(flat #"(lrn_joined M B Q o e j /\ ((pNat e /\ lrn_slot M B e u2 (lrn_at B o)) /\ (lrn_slot M B e mz u8 /\ lrn_slot M B e u1 (lrn_at B z)))) /\
				((lrn_is M B Q z g lr_quote /\ lrn_slot M B z u2 mz) /\ ~ paLT z (ms e)) -> lrn_top M B Q e (lrn_at B z) g (pr (lr_mark lr_quote) j)")
			(let ((e (fst (fst (snd 'anl)))))
				`(Lsyl (lrnTopPut ,(num-set 8) lqaAddSet ,(tset `(2 ,quote-parts 0 . 0)) (xSetP ,(num-set 3) ,quote-set)) (iand
					(iand ,(snd (snd 'anl)) (iand ,e (Lsyl lrnPartQuote (iand ,(fst 'anr) (iand ,e ,(snd 'anr))))))
					(iand (La1i lrnOpensQuote) (Lsyl lrnJoinedOuter (iand ,(fst 'anl) ,(fst (snd 'anl)))))))))
))
