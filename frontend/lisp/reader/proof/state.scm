# The innermost open list, and a node that comes into it
(define-library (frontend lisp reader proof state)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp push ops) use-all)
		(prefix (only (frontend lisp reader proof opens) F) frontend/lisp/reader/proof/opens:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/state"))
		(import-unit F frontend/lisp/reader/proof/opens:F)
		(define (field j) `(ax_mp tru (iand (La1i ,(nat j)) (La1i ,(lt j 4)))))

		(def F lrn_part ((M B Q V L S E A class) (dummy z d l set)) wff
			(flat #"(L = mz /\ V = mz) /\ (A = lm_nil /\ ((pNat S /\ pNat E) /\ ~ paLT E S)) \/
				E. z E. d E. l ((L = lrn_at B z /\ A = lm_pair d l) /\ (lrn_seg M B Q V (lrn_at B z) S z l /\ (lrn_is M B Q z E d /\ lrn_slot M B z u2 mz)))"))
		(def F lrn_opens ((K F A class) (dummy d l set)) wff
			(flat #"((K = Tb0 (Tb1 u1) /\ F = lr_open u1 A \/ K = Tb1 u1 /\ F = lr_open mz A) \/ (K = Tb1 u2 /\ (F = lr_open lt_c8 A /\ lrn_each A) \/
					K = Tb1 (Tb1 u1) /\ (F = lr_tail A /\ lrn_some A))) \/
				(E. d E. l ((K = u4 /\ A = lm_pair d l) /\ (F = lr_shut l d /\ lrn_some l)) \/ K = u8 /\ (F = lr_mark lr_quote /\ A = lm_pair lr_quote lm_nil))"))
		(def F lrn_top ((M B Q O L E K class) (dummy k v a f j set)) wff
			(flat #"E. k E. v E. a E. f E. j ((((lrn_slot M B O mz k /\ lrn_slot M B O u1 v) /\
				(pNat O /\ lrn_part M B Q v L (ms O) E a)) /\ (lrn_opens k f a /\ lrn_outer M B Q O j)) /\ K = pr f j)"))
		(def F lrn_joined ((M B Q O X K class) (dummy f j set)) wff #"E. f E. j ((lrn_held M B Q O X f /\ lrn_outer M B Q O j) /\ K = pr f j)")
		(def F lrn_given ((M B Q O X E D K class)) wff #"lrn_joined M B Q O X K /\ (lrn_is M B Q X E D /\ lrn_slot M B X u2 mz)")
		(def F lrn_linked ((M N B O L E class) (dummy z set)) wff
			(flat #"(lrn_kept M N B mz O O /\ lrn_stays M N B O u2) /\
				(((~ lrn_slot M B O mz (Tb1 (Tb1 u1)) -> lrn_stays M N B O mz) /\ (lrn_slot M B O mz (Tb1 (Tb1 u1)) -> lrn_slot N B O mz u4)) /\
					(((L = mz -> lrn_slot N B O u1 (lrn_at B E)) /\ (~ L = mz -> lrn_stays M N B O u1)) /\
						A. z (pNat z /\ L = lrn_at B z -> lrn_kept M N B (ms O) E z /\ lrn_slot N B z u2 (lrn_at B E))))"))

		# -- The kind of a list to which a node is added
		(define step '(:steps (by decide lrn_some lrn_each)))
		(theorem F lrnHoldsTail ((F A class)) #"lrn_opens (Tb1 (Tb1 u1)) F A -> lrn_holds u4 F A" step)
		(theorem F lrnHoldsOther ((f a k set)) #"(lrn_opens k f a /\ ~ k = Tb1 (Tb1 u1)) /\ ~ k = u4 -> lrn_holds k f a" step)
		(theorem F lrnAtNot0 ((B I class)) #"(pNat B /\ ~ B = mz) /\ pNat I -> ~ lrn_at B I = mz"
			(proof
				(p #"(pNat B /\ ~ B = mz) /\ pNat I -> paLT mz B" (sylc ordNonzero anll anlr))
				(by lia :cert (gt ((0 1))))))

		# -- The nodes before the new one lead to it
		(theorem F lrnNarrowSame ((M N B L H Z A C class)) #"lrn_kept M N B L H Z /\ (((pNat L /\ pNat H) /\ (pNat A /\ pNat C)) /\ (~ paLT A L /\ ~ paLT H C)) -> lrn_kept M N B A C Z"
			(let* ((nats (fst (snd (up 1)))) (ends (snd (snd (up 1)))) (in (fst (fst 'anr))) (i (fst (fst in))))
				`(!! iald i1 (!! iald j1 (!! iald x1 (exp (Lsyl lrnKept (iand ,(fst (up 1)) (iand (iand (iand (iand
					,i
					(Lsyl lrnFrom (iand (iand (iand ,i ,(fst (snd nats))) ,(fst (fst nats))) (iand ,(snd (fst in)) ,(fst ends)))))
					(Lsyl lrnBelow2 (iand (iand (iand ,i ,(snd (snd nats))) ,(snd (fst nats))) (iand ,(snd in) ,(snd ends)))))
					,(snd (fst 'anr))) ,(snd 'anr))))))))))
		(define refl3 `(iand ,refl (iand ,refl ,refl)))
		(theorem F lrnSegNoneTo ((M B Q class) (o x set)) #"(pNat (ms o) /\ pNat x) /\ ~ paLT x (ms o) -> lrn_seg M B Q (lrn_at B x) (lrn_at B x) (ms o) x lm_nil"
			`(!! opsUse r1 (La1i lqaAddSet) (!! opsUse s1 (La1i lrnSuccSet)
				(mpbid (Lsyl lrnSegC (iand ,(at 2 1) (iand ,(at 2 1) (iand ,(at 2 2) (iand ,refl ,refl)))))
					(Lsyl lrn_segNone (mpbird (Lsyl lrnBoundsC ,(at 2 2)) ,(up 2)))))))
		(theorem F lrnSegMoreTo ((M B Q class) (v o x l a d set))
			#"(lrn_is M B Q a x d /\ lrn_slot M B a u2 (lrn_at B x)) /\ lrn_seg M B Q v (lrn_at B a) (ms o) a l -> lrn_seg M B Q v (lrn_at B x) (ms o) x (lm_pair d l)"
			(let* ((h (up 2)) (x `(Lsyl anr (Lsyl anl (Lsyl lrn_isEnds ,(fst (fst h)))))))
				`(!! opsUse r1 (La1i lqaAddSet) (!! opsUse s1 (La1i lrnSuccSet)
					(mpbid (Lsyl lrnSegC (iand ,refl (iand ,(at 2 1) (iand ,(at 2 2) (iand ,refl ,refl)))))
						(Lsyl lrn_segMore (iand
							(iand (iand ,(fst (fst h)) (iand ,x (Lsyl ordIrrefl ,x))) (mpbird (Lsyl lrnSlotC (iand ,refl (iand ,refl (iand ,refl (iand ,refl ,(at 2 1)))))) ,(snd (fst h))))
							(mpbird (Lsyl lrnSegC (iand ,refl (iand ,refl (iand ,(at 2 2) (iand ,refl ,refl))))) ,(snd h)))))))))
		(def F local lrnLinkOf ((M N B O L E Z class)) wff #"pNat Z /\ L = lrn_at B Z -> lrn_kept M N B (ms O) E Z /\ lrn_slot N B Z u2 (lrn_at B E)")
		(theorem F lrnLinkOfC ((M N B O L E Z X class)) #"Z = X -> (lrnLinkOf M N B O L E Z <-> lrnLinkOf M N B O L E X)" (proof (by congr)))
		(def F local lrnLinksOf ((M N B O L E class) (dummy z set)) wff #"A. z lrnLinkOf M N B O L E z")
		(theorem F lrnLinks ((M N B O L E class) (z set)) #"lrnLinksOf M N B O L E -> lrnLinkOf M N B O L E z" (use-all '(z1) '(z) 'lrnLinkOfC))
		(theorem F lrnLinkedAt ((M N B O L E class) (z set)) #"lrn_linked M N B O L E -> lrnLinkOf M N B O L E z" (with-dummies (w1) `(Lsyl lrnLinks ,(snd (snd 'anr)))))
		(theorem F lrnLinkedList ((M N B O L E class)) #"lrn_linked M N B O L E -> lrn_kept M N B mz O O /\ lrn_stays M N B O u2" (with-dummies (w1) 'anl))
		(theorem F lrnLinkedKind ((M N B O L E class))
			(flat #"lrn_linked M N B O L E -> (~ lrn_slot M B O mz (Tb1 (Tb1 u1)) -> lrn_stays M N B O mz) /\ (lrn_slot M B O mz (Tb1 (Tb1 u1)) -> lrn_slot N B O mz u4)")
			(with-dummies (w1) (fst 'anr)))
		(theorem F lrnLinkedHead ((M N B O L E class)) #"lrn_linked M N B O L E -> (L = mz -> lrn_slot N B O u1 (lrn_at B E)) /\ (~ L = mz -> lrn_stays M N B O u1)"
			(with-dummies (w1) (fst (snd 'anr))))
		(def F local lrnHeadOf ((N B R O E A U class)) wff #"lrn_slot N B O u1 U /\ lrn_seg N B R U (lrn_at B E) (ms O) E A")
		(def F local lrnHead ((N B R O E A class) (dummy u set)) wff #"E. u lrnHeadOf N B R O E A u")
		(theorem F lrnHeadOfC ((N B R O E A U V class)) #"U = V -> (lrnHeadOf N B R O E A U <-> lrnHeadOf N B R O E A V)" (proof (by congr)))
		(theorem F lrnHeadPut ((N B R O E A U class) (bound u set) (hu #"xSet U")) #"lrnHeadOf N B R O E A U -> lrnHead N B R O E A" '(!! xPut u hu (mpbird (Lsyl lrnHeadOfC anr) anl)))
		(define base #"(pNat B /\ ~ B = mz) /\ lrn_less Q R")
		# there is no node before it
		(theorem F lrnHeadFirst ((M N B R class) (o v l e a set))
			#"((l = mz /\ v = mz) /\ (a = lm_nil /\ ((pNat (ms o) /\ pNat e) /\ ~ paLT e (ms o)))) /\ lrn_linked M N B o l e -> lrnHead N B R o e a"
			`(Lsyl (!! lrnHeadPut u lqaAddSet) (iand
				(Lmpd ,(fst (fst 'anl)) (Lsyl anl (Lsyl lrnLinkedHead anr)))
				(mpbird (Lsyl lrnSegC (iand ,refl (iand ,refl (iand ,refl (iand ,refl ,(fst (snd 'anl))))))) (Lsyl lrnSegNoneTo ,(snd (snd 'anl)))))))
		# Z is the last one
		(define last #"(l = lrn_at B z /\ a = lm_pair d c) /\ (lrn_seg M B Q v (lrn_at B z) (ms o) z c /\ (lrn_is M B Q z e d /\ lrn_slot M B z u2 mz))")
		(theorem F lrnFinalEnds ((M B Q class) (o v l e a z d c set)) (str "pNat o /\\ (" last #") -> ((pNat (ms o) /\ pNat z) /\ ~ paLT z (ms o)) /\ ((pNat z /\ pNat e) /\ paLT z e)")
			`(iand (Lsyl anl (Lsyl lrnUpEnds (iand anl ,(fst (snd 'anr))))) (Lsyl lrn_isEnds ,(fst (snd (snd 'anr))))))
		(theorem F lrnHeadLast ((M N B Q R class) (o v l e a z d c set))
			(str "((" base #") /\ (pNat o /\ lrn_slot M B o u1 v)) /\ ((" last #") /\ lrn_linked M N B o l e) -> lrnHead N B R o e a")
			(let* ((l-is (fst (fst (fst 'anr)))) (a-is (snd (fst (fst 'anr)))) (o (fst (snd 'anl))) (less (snd (fst 'anl)))
					(seg (fst (snd (fst 'anr)))) (node (fst (snd (snd (fst 'anr))))) (linked (snd 'anr))
					(ends `(Lsyl lrnFinalEnds (iand ,o ,(fst 'anr)))) (s (fst (fst (fst ends)))) (z (snd (fst (fst ends)))) (s-z (snd (fst ends))) (e (snd (fst (snd ends)))) (z-e (snd (snd ends)))
					(link `(Lmpd (iand ,z ,l-is) (Lsyl lrnLinkedAt ,linked))) (kept (fst link)) (e-z `(Lsyl lrnLtNot (iand (iand ,z ,e) ,z-e)))
					(self (λ (n) `(Lsyl ordIrrefl ,n))))
				`(Lsyl (!! lrnHeadPut u xSetS) (iand
					(Lsyl lrnStays (iand
						(Lmpd (mpbird (noteqd (Lsyl Teqeq1 ,l-is)) (Lsyl lrnAtNot0 (iand ,(fst (fst 'anl)) ,z))) (Lsyl anr (Lsyl lrnLinkedHead ,linked)))
						,(snd (snd 'anl))))
					(mpbird (Lsyl lrnSegC (iand ,refl (iand ,refl (iand ,refl (iand ,refl ,a-is)))))
						(Lsyl lrnSegMoreTo (iand
							(iand
								(Lsyl lrn_isStays (iand ,node (iand
									(Lsyl lrnNarrowSame (iand ,kept (iand (iand (iand ,s ,e) (iand ,z ,e)) (iand ,s-z ,(self e))))) ,less)))
								,(snd link))
							(Lsyl lrnUpStays (iand (iand ,o ,seg) (iand
								(Lsyl lrnNarrow (iand ,kept (iand (iand (iand ,s ,e) (iand ,s ,z)) (iand (iand ,(self s) ,e-z) (orrd ,(self z)))))) ,less))))))))))
		(theorem F lrnHeadAny ((M N B Q R class) (o v l e a set))
			(str "((" base #") /\ (pNat o /\ lrn_slot M B o u1 v)) /\ (lrn_part M B Q v l (ms o) e a /\ lrn_linked M N B o l e) -> lrnHead N B R o e a")
			(open (fst 'anr)
				(list '() `(Lsyl lrnHeadFirst (iand anr ,(down (snd 'anr)))))
				(list '(z d c) `(Lsyl lrnHeadLast (iand ,(down 'anl) (iand anr ,(down (snd 'anr))))))))
		(theorem F lrnSixSeven () #"~ Tb0 (Tb1 u1) = Tb1 (Tb1 u1)" (proof (by ground)))
		(theorem F lrnLastFar ((S Z E class)) #"((pNat S /\ pNat Z) /\ ~ paLT Z S) /\ ((pNat Z /\ pNat E) /\ paLT Z E) -> (pNat S /\ pNat E) /\ ~ paLT E S" (proof (by lia :cert (#false ((0 1) (1 1))))))
		(theorem F lrnPartEnds ((M B Q class) (o v l e a set)) #"pNat o /\ lrn_part M B Q v l (ms o) e a -> (pNat (ms o) /\ pNat e) /\ ~ paLT e (ms o)"
			(open 'anr
				(list '() (snd (snd 'anr)))
				(list '(z d c) (let ((ends '(Lsyl lrnFinalEnds (iand (Lsyl anl anl) anr))))
					`(Lsyl lrnLastFar (iand ,(fst ends) ,(snd ends)))))))

		# -- The list with a new node
		(define sevens #"(lrn_opens k f a /\ lrn_slot M B o mz k) /\ (lrn_linked M N B o l e /\ ~ lrn_slot M B o mz u4)")
		(def F local lrnKindOf ((N B O F A K class)) wff #"lrn_slot N B O mz K /\ lrn_holds K F A")
		(def F local lrnKind ((N B O F A class) (dummy k set)) wff #"E. k lrnKindOf N B O F A k")
		(theorem F lrnKindOfC ((N B O F A K J class)) #"K = J -> (lrnKindOf N B O F A K <-> lrnKindOf N B O F A J)" (proof (by congr)))
		(theorem F lrnKindPut ((N B O F A K class) (bound k set) (hk #"xSet K")) #"lrnKindOf N B O F A K -> lrnKind N B O F A" '(!! xPut k hk (mpbird (Lsyl lrnKindOfC anr) anl)))
		(theorem F lrnKindC ((M B O K J class)) #"K = J -> (lrn_slot M B O mz K <-> lrn_slot M B O mz J)" (proof (by congr)))
		(theorem F lrnOpensC ((K J F A class)) #"K = J -> (lrn_opens K F A <-> lrn_opens J F A)" (proof (by congr)))
		(theorem F lrnKindAny ((M N B class) (o l e k f a set)) (str sevens " -> lrnKind N B o f a")
			(let ((slot '(Lsyl anr (Lsyl anl anl))) (opens '(Lsyl anl (Lsyl anl anl))) (kinds '(Lsyl lrnLinkedKind (Lsyl anl (Lsyl anr anl)))))
				(cases* '(La1i em)
					`(Lsyl (!! lrnKindPut j1 ,(num-set 4)) (iand
						(Lmpd (mpbid (Lsyl lrnKindC anr) ,slot) (Lsyl anr ,kinds)) (Lsyl lrnHoldsTail (mpbid (Lsyl lrnOpensC anr) ,opens))))
					`(Lsyl (!! lrnKindPut j1 xSetS) (iand
						(Lsyl lrnStays (iand (Lmpd (mtand anr (Lsyl lrnSlotOne (iand ,(down slot) anr))) (Lsyl anl ,kinds)) ,slot))
						(Lsyl lrnHoldsOther (iand (iand ,opens anr) (mtand ,(snd (snd 'anl)) (mpbid (Lsyl lrnKindC anr) ,(down slot))))))))))
		(theorem F lrnFixedTop ((M N B class) (o l e k f a set)) (str sevens " -> lrn_fixed M N B o")
			(let ((list '(Lsyl lrnLinkedList (Lsyl anl anr))) (kinds '(Lsyl lrnLinkedKind (Lsyl anl anr))))
				`(iand ,(fst list) (iand ,(snd list) (exp (Lsyl lrnStays (iand
					(Lmpd (mtand (La1i lrnSixSeven) (Lsyl lrnSlotOne (iand anlr anr))) (Lsyl anl ,(down kinds))) anr)))))))
		(theorem F lrnHeldMake ((N B R class) (o e f set) (bound a k u set)) #"lrnKind N B o f a /\ (pNat o /\ lrnHead N B R o e a) -> lrn_held N B R o e f"
			(open 'anl (list '(k) (open '(Lsyl anr (Lsyl anr anl)) (list '(u)
				(ex '(k u a) `(iand (iand ,(fst (at 2 1)) ,(fst 'anr)) (iand (iand (Lsyl anl (Lsyl anr ,(up 2))) ,(snd 'anr)) ,(snd (at 2 1))))))))))
		(theorem F pub lrn_joins((M N B Q R K class) (o l e set))
			(str "((" base #") /\ lrn_top M B Q o l e K) /\ (lrn_linked M N B o l e /\ ~ lrn_slot M B o mz u4) -> lrn_joined N B R o e K")
			(open (snd 'anl) (list '(k v a f j)
				(let* ((slots (fst (fst (fst 'anr)))) (o (fst (snd (fst (fst 'anr))))) (part (snd (snd (fst (fst 'anr))))) (opens (fst (snd (fst 'anr)))) (outer (snd (snd (fst 'anr))))
						(base '(Lsyl anl (Lsyl anl anl))) (linked '(Lsyl anr anl)) (seven `(iand (iand ,opens ,(fst slots)) ,linked)))
					(ex '(f j) `(iand (iand
						(Lsyl (!! lrnHeldMake a k1 u1) (iand (Lsyl lrnKindAny ,seven) (iand ,o (Lsyl lrnHeadAny (iand (iand ,base (iand ,o ,(snd slots))) (iand ,part ,(fst linked)))))))
						(Lsyl lrn_outerStays (iand ,outer (iand (Lsyl lrnFixedTop ,seven) ,(snd base)))))
						,(snd 'anr)))))))
))
