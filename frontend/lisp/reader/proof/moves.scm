# What is open changes in the arena as in the machine: a list is opened, a datum comes into it, and it is closed
(define-library (frontend lisp reader proof moves)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp push ops) use-all)
		(prefix (only (frontend lisp reader proof state) F) frontend/lisp/reader/proof/state:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/moves"))
		(import-unit F frontend/lisp/reader/proof/state:F)
		(define (field j) `(ax_mp tru (iand (La1i ,(nat j)) (La1i ,(lt j 4)))))
		(define (pair a b) `(sylc xPairEq ,a ,b))

		# -- A datum comes into the innermost list
		(def F local lrnTook ((D F J K A G class)) wff #"lrn_opens K G (lm_pair D A) /\ lr_alone (lr_give D) (pr F J) lr_none (pr G J)")
		(def F local lrnTakes ((D F J K A class) (dummy g set)) wff #"E. g lrnTook D F J K A g")
		(theorem F lrnTookC ((D F J K A G H class)) #"G = H -> (lrnTook D F J K A G <-> lrnTook D F J K A H)" (proof (by congr)))
		(theorem F lrnTookPut ((D F J K A G class) (bound g set) (hg #"xSet G")) #"lrnTook D F J K A G -> lrnTakes D F J K A" '(!! xPut g hg (mpbird (Lsyl lrnTookC anr) anl)))
		(theorem F lrnFrameC ((V F G J N H class)) #"F = G -> (lr_alone V (pr F J) N H <-> lr_alone V (pr G J) N H)" (proof (by congr)))
		(define (kinds p) (with-dummies (d1 l1) p))
		(theorem F lrnSomeC ((A B class)) #"A = B -> (lrn_some A <-> lrn_some B)" (proof (by congr)))
		(theorem F lrnOpensText ((A class)) #"lrn_opens (Tb0 (Tb1 u1)) (lr_open u1 A) A" (kinds `(ax_mp tru (orld (orld (orld (iand ,refl ,refl)))))))
		(theorem F lrnOpensList ((A class)) #"lrn_opens (Tb1 u1) (lr_open mz A) A" (kinds `(ax_mp tru (orld (orld (orrd (iand ,refl ,refl)))))))
		(theorem F lrnOpensOctets ((A class)) #"lrn_each A -> lrn_opens (Tb1 u2) (lr_open lt_c8 A) A" (kinds `(orld (orrd (orld (iand ,refl (iand ,refl Lid)))))))
		(theorem F lrnOpensTail ((A class)) #"lrn_some A -> lrn_opens (Tb1 (Tb1 u1)) (lr_tail A) A" (kinds `(orld (orrd (orrd (iand ,refl (iand ,refl Lid)))))))
		(theorem F lrnOpensShut ((d a set)) #"lrn_some a -> lrn_opens u4 (lr_shut a d) (lm_pair d a)"
			`(orrd (orld (!! xPut d1 xSetS (!! xPut l1 xSetS
				(iand (iand ,refl ,(pair refl (pair (sym (at 2 1)) (sym (at 2 2))))) (iand ,(pair refl (pair (sym (at 2 2)) (sym (at 2 1)))) (mpbird (Lsyl lrnSomeC ,(at 2 2)) ,(up 2)))))))))
		(theorem F lrnOctetC ((X Y class)) #"X = Y -> (lrn_octet X <-> lrn_octet Y)" (proof (by congr)))
		(theorem F lrnEachC ((X Y A class)) #"X = Y -> (lrn_each (lm_pair X A) <-> lrn_each (lm_pair Y A))" (proof (by congr)))
		(theorem F lrnEachOne ((d a set)) #"lrn_octet d /\ lrn_each a -> lrn_each (lm_pair d a)"
			(open 'anl (list '(b) `(mpbird (Lsyl lrnEachC ,(fst 'anr)) (Lsyl lrn_eachMore (iand ,(snd 'anr) (Lsyl anr anl)))))))
		(theorem F lrnTakesC ((D F J K A G L class)) #"K = L /\ F = G -> (lrnTakes D F J K A <-> lrnTakes D G J L A)" (proof (by congr)))
		(theorem F lrnTakesText ((d j a set)) #"lrnTakes d (lr_open u1 a) j (Tb0 (Tb1 u1)) a"
			`(ax_mp (iani lrnOpensText (lhtGiveList xSetS ,(num-set 1) xSetS xSetS)) (!! lrnTookPut g ,(tset '(0 1 2 d . a)))))
		(theorem F lrnTakesList ((d j a set)) #"lrnTakes d (lr_open mz a) j (Tb1 u1) a"
			`(ax_mp (iani lrnOpensList (lhtGiveList xSetS ,(num-set 0) xSetS xSetS)) (!! lrnTookPut g ,(tset '(0 0 2 d . a)))))
		(theorem F lrnTakesOctets ((d j a set)) #"lrn_octet d /\ lrn_each a -> lrnTakes d (lr_open lt_c8 a) j (Tb1 u2) a"
			`(Lsyl (!! lrnTookPut g ,(tset '(0 56 2 d . a))) (iand (Lsyl lrnOpensOctets lrnEachOne) (La1i (lhtGiveList xSetS ,(num-set 56) xSetS xSetS)))))
		(theorem F lrnTakesTail ((d j a set)) #"lrn_some a -> lrnTakes d (lr_tail a) j u4 a"
			`(Lsyl (!! lrnTookPut g ,(tset '(2 a . d))) (iand lrnOpensShut (La1i (lhtGiveTail xSetS xSetS xSetS)))))
		(theorem F lrnTakesAny ((d f j k a set)) #"lrn_holds k f a /\ (~ k = u8 /\ (k = Tb1 u2 -> lrn_octet d)) -> lrnTakes d f j k a"
			(let ((for (λ (f p) `(mpbird (Lsyl lrnTakesC (iand ,(fst 'anr) ,f)) ,p))))
				(cases* 'anl
					(cases* 'anr
						(cases* 'anr (for (snd 'anr) '(La1i lrnTakesText)) (for (snd 'anr) '(La1i lrnTakesList)))
						(cases* 'anr
							(for (fst (snd 'anr)) `(Lsyl lrnTakesOctets (iand (Lmpd ,(fst 'anr) ,(downs 3 (snd (snd 'Lid)))) ,(snd (snd 'anr)))))
							(for (fst (snd 'anr)) `(Lsyl lrnTakesTail ,(snd (snd 'anr))))))
					`(sylc absurd ,(down (fst 'anr)) ,(fst 'anr)))))
		(def F local lrnTopOf ((M B Q O L E J K V A F class)) wff
			#"((lrn_slot M B O mz K /\ lrn_slot M B O u1 V) /\ (pNat O /\ lrn_part M B Q V L (ms O) E A)) /\ (lrn_opens K F A /\ lrn_outer M B Q O J)")
		(theorem F lrnTopOfC ((M B Q O L E J K V A F C W D G class))
			#"K = C /\ (V = W /\ (A = D /\ F = G)) -> (lrnTopOf M B Q O L E J K V A F <-> lrnTopOf M B Q O L E J C W D G)" (proof (by congr)))
		(theorem F lrnTopOfAllC ((M B Q O L E J K V A F I C W D G class))
			#"J = I /\ (K = C /\ (V = W /\ (A = D /\ F = G))) -> (lrnTopOf M B Q O L E J K V A F <-> lrnTopOf M B Q O L E I C W D G)" (proof (by congr)))
		(theorem F lrnLastOfC ((M B Q V S E Z D A Y C G class))
			(flat #"Z = Y /\ (D = C /\ A = G) -> (lrn_seg M B Q V (lrn_at B Z) S Z A /\ (lrn_is M B Q Z E D /\ lrn_slot M B Z u2 mz) <->
				lrn_seg M B Q V (lrn_at B Y) S Y G /\ (lrn_is M B Q Y E C /\ lrn_slot M B Y u2 mz))") (proof (by congr)))
		(theorem F lrnTopPut ((M B Q O L E K V A F class) (j set) (hk #"xSet K") (hv #"xSet V") (ha #"xSet A") (hf #"xSet F"))
			#"lrnTopOf M B Q O L E j K V A F -> lrn_top M B Q O L E (pr F j)"
			`(!! xPut k1 hk (!! xPut v1 hv (!! xPut a1 ha (!! xPut f1 hf (!! xPut j1 xSetS
				(iand
					(mpbird (Lsyl lrnTopOfAllC (iand ,(at 5 5) (iand ,(at 5 1) (iand ,(at 5 2) (iand ,(at 5 3) ,(at 5 4)))))) ,(up 5))
					,(pair (sym (at 5 4)) (sym (at 5 5))))))))))
		(theorem F lrnPartPut ((M B Q V class) (x o e a d set)) #"lrn_seg M B Q V (lrn_at B x) (ms o) x a /\ (lrn_is M B Q x e d /\ lrn_slot M B x u2 mz) -> lrn_part M B Q V (lrn_at B x) (ms o) e (lm_pair d a)"
			`(orrd (!! xPut z1 xSetS (!! xPut d1 xSetS (!! xPut l1 xSetS
				(iand (iand (Lsyl lrnAtC (iand ,refl ,(sym (at 3 1)))) ,(pair refl (pair (sym (at 3 2)) (sym (at 3 3)))))
					(mpbird (Lsyl lrnLastOfC (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))) ,(up 3))))))))
		# -- Runs of the machine to any end: one that looks at no octet, one that looks at C, and one that takes C
		(def F lrn_reaches ((S class) (y set) (dummy s set)) wff #"E. s (s = S /\ io_chain s lr_step y)")
		(def F lrn_go ((M K N J class) (dummy r y set)) wff #"A. y A. r (lrn_reaches (lr_at3 r N J) y -> lrn_reaches (lr_at3 r M K) y)")
		(def F lrn_goHeld ((C M K N J class) (dummy r y set)) wff #"A. y A. r (lrn_reaches (lr_at3 (lp_c C r) N J) y -> lrn_reaches (lr_at3 (lp_c C r) M K) y)")
		(def F lrn_goPath ((C M K N J class) (dummy r y set)) wff #"A. y A. r (lrn_reaches (lr_at3 r N J) y -> lrn_reaches (lr_at3 (lp_c C r) M K) y)")
		(theorem F lrnGoAt ((M K N J class) (bound y set)) #"lrn_go M K N J -> lhtRun M K N J y" (with-dummies (r1) '(!! eal y)))
		(theorem F lrnGoHeldAt ((C M K N J class) (bound y set)) #"lrn_goHeld C M K N J -> lhtHeld C M K N J y" (with-dummies (r1) '(!! eal y)))
		(theorem F lrnGoPathAt ((C M K N J class) (bound y set)) #"lrn_goPath C M K N J -> lhtPath C M K N J y" (with-dummies (r1) '(!! eal y)))
		(theorem F lrnGoAll ((G wff) (M K N J class) (bound y set) (h #"G -> lhtRun M K N J y")) #"G -> lrn_go M K N J" (with-dummies (r1) '(!! iald y h)))
		(theorem F lrnGoHeldAll ((G wff) (C M K N J class) (bound y set) (h #"G -> lhtHeld C M K N J y")) #"G -> lrn_goHeld C M K N J" (with-dummies (r1) '(!! iald y h)))
		(theorem F lrnGoPathAll ((G wff) (C M K N J class) (bound y set) (h #"G -> lhtPath C M K N J y")) #"G -> lrn_goPath C M K N J" (with-dummies (r1) '(!! iald y h)))
		(define (behind all both first second) `(!! ,all y (Lsyl (!! ,both r) (iand (Lsyl (!! ,first y) anl) (Lsyl (!! ,second y) anr)))))
		(theorem F pub lrn_goMore ((M K N J O P class) (bound r y set)) #"lrn_go M K N J /\ lrn_go N J O P -> lrn_go M K O P" (behind 'lrnGoAll 'lhtRunRun 'lrnGoAt 'lrnGoAt))
		(theorem F pub lrn_goHeldMore ((C M K N J O P class) (bound r y set)) #"lrn_goHeld C M K N J /\ lrn_goHeld C N J O P -> lrn_goHeld C M K O P" (behind 'lrnGoHeldAll 'lhtHeldHeld 'lrnGoHeldAt 'lrnGoHeldAt))
		(theorem F pub lrn_goHeldPath ((C M K N J O P class) (bound r y set)) #"lrn_goHeld C M K N J /\ lrn_goPath C N J O P -> lrn_goPath C M K O P" (behind 'lrnGoPathAll 'lhtHeldPath 'lrnGoHeldAt 'lrnGoPathAt))
		(theorem F pub lrn_goPathMore ((C M K N J O P class) (bound r y set)) #"lrn_goPath C M K N J /\ lrn_go N J O P -> lrn_goPath C M K O P" (behind 'lrnGoPathAll 'lhtPathRun 'lrnGoPathAt 'lrnGoAt))
		(theorem F lrnGoHeldOf ((C M K N J class) (bound r y set) (hc #"xSet C")) #"lrn_go M K N J -> lrn_goHeld C M K N J" '(!! lrnGoHeldAll y (Lsyl (!! lhtRunHeld r hc) (!! lrnGoAt y))))
		(theorem F lrnGoId ((M K class) (bound r y set)) #"lrn_go M K M K" '(ax_mp tru (!! lrnGoAll y (La1i (!! lrnRunId r)))))

		(def F local lrnMoved ((M B Q O L E V K J class)) wff #"lrn_top M B Q O L E J /\ lrn_go V K lr_none J")
		(def F local lrnMoves ((M B Q O L E V K class) (dummy j set)) wff #"E. j lrnMoved M B Q O L E V K j")
		(theorem F lrnMovedC ((M B Q O L E V K J H class)) #"J = H -> (lrnMoved M B Q O L E V K J <-> lrnMoved M B Q O L E V K H)" (proof (by congr)))
		(theorem F lrnMovesPut ((M B Q O L E V K J class) (bound j set) (hj #"xSet J")) #"lrnMoved M B Q O L E V K J -> lrnMoves M B Q O L E V K"
			'(!! xPut j hj (mpbird (Lsyl lrnMovedC anr) anl)))
		(theorem F lrnGiveRunC ((V K J N H class) (y set)) #"K = J -> (lhtRun V K N H y <-> lhtRun V J N H y)" (proof (by congr)))
		(theorem F lrnTakesGiven ((M B Q K class) (o x e d c set))
			#"lrn_given M B Q o x e d K /\ ((lrn_slot M B o mz c /\ ~ c = u8) /\ (c = Tb1 u2 -> lrn_octet d)) -> lrnMoves M B Q o (lrn_at B x) e (lr_give d) K"
			(open (fst 'anl) (list '(f j) (open (fst (fst 'anr)) (list '(k v a)
				(let* ((slots (fst 'anr)) (o (fst (fst (snd 'anr)))) (seg (snd (fst (snd 'anr)))) (holds (snd (snd 'anr)))
						(top (up 2)) (c (snd top)) (c-is `(Lsyl lrnSlotOne (iand ,(fst slots) ,(fst (fst c))))) (outer (snd (fst (at 2 1)))) (k-is (snd (at 2 1))) (node (snd (fst top))))
					(open `(Lsyl lrnTakesAny (iand ,holds (iand (mpbird (noteqd (Lsyl Teqeq1 ,c-is)) ,(snd (fst c))) (mpbird (imeq1d (Lsyl Teqeq1 ,c-is)) ,(snd c)))))
						(list '(g)
							`(Lsyl (!! lrnMovesPut q1 (xSetP xSetS xSetS)) (iand
								(Lsyl (lrnTopPut xSetS xSetS ,(tset '(2 d . a)) xSetS) (iand
									(iand ,(down slots) (iand ,(down o) (Lsyl lrnPartPut (iand ,(down seg) ,(down node)))))
									(iand (Lsyl anl anr) ,(down outer))))
								(!! lrnGoAll y1 (mpbird (Lsyl lrnGiveRunC ,(down k-is))
									(Lsyl (!! lhtAlone r1 ,(tset '(23 . d)) (xSetP xSetS xSetS) ,(num-set 0) (xSetP xSetS xSetS)) (Lsyl anr anr))))))))))))))

		# -- A list is opened: the node E, which is linked to the list O
		(define joined (λ (body) (open (fst 'anl) (list '(f i) body))))
		(theorem F lrnOuterPrC ((M B Q X K J class)) #"K = J -> (lrn_outer M B Q X K <-> lrn_outer M B Q X J)" (proof (by congr)))
		(theorem F lrnJoinedOuter ((M B Q class) (o e j set)) #"(lrn_joined M B Q o e j /\ ~ lrn_slot M B o mz (Tb1 u2)) /\ (pNat e /\ lrn_slot M B e u2 (lrn_at B o)) -> lrn_outer M B Q e j"
			(open (fst 'anl) (list '(f i) `(mpbird (Lsyl lrnOuterPrC ,(snd 'anr)) (Lsyl lrn_outerMore (iand
				(iand (Lsyl anr anl) (Lsyl lrn_aroundOf (iand ,(fst (fst 'anr)) (Lsyl anr (Lsyl anl anl))))) ,(snd (fst 'anr))))))))
		(theorem F lrnPartNone ((M B Q S E class)) #"(pNat S /\ pNat E) /\ ~ paLT E S -> lrn_part M B Q mz mz S E lm_nil"
			(with-dummies (z1 d1 l1) `(orld (iand (iand ,refl ,refl) (iand ,refl Lid)))))
		(theorem F lrnOpened ((M B Q K F class) (o e j set) (hk #"xSet K") (hf #"xSet F") (h #"lrn_opens K F lm_nil"))
			(flat #"(lrn_joined M B Q o e j /\ ~ lrn_slot M B o mz (Tb1 u2)) /\ ((pNat e /\ lrn_slot M B e u2 (lrn_at B o)) /\ (lrn_slot M B e mz K /\ lrn_slot M B e u1 mz)) ->
				lrn_top M B Q e mz (ms e) (pr F j)")
			(let* ((e '(Lsyl anl (Lsyl anl anr))) (next `(Lsyl pSuccNat ,e)))
				`(Lsyl (lrnTopPut hk ,(num-set 0) ,(tset '(0 . 0)) hf) (iand
					(iand ,(snd 'anr) (iand ,e (Lsyl lrnPartNone (iand (iand ,next ,next) (Lsyl ordIrrefl ,next)))))
					(iand (La1i h) (Lsyl lrnJoinedOuter (iand anl ,(fst 'anr))))))))

		# -- What the machine does at the end of a list
		(define turn-set (λ (a b w) `(xSetP ,(num-set 22) (xSetP (xSetP ,a ,b) ,w))))
		(define give-set (λ (v) `(xSetP ,(num-set 23) ,v)))
		(define nil-set (tset '(0 . 0)))
		(define (as-set k) (if (number? k) (num-set k) k))
		(define ascii `(La1i lrnCloseAscii))
		(theorem F lrnCloseAscii () #"paLT sxt_close u80" (proof (by ground)))
		(theorem F lrnOntoC ((A D T C E U class)) #"A = C /\ (D = E /\ T = U) -> (lrn_onto A D T <-> lrn_onto C E U)" (proof (by congr)))
		(theorem F lrnTurnC ((A D E V W T class) (k o set)) #"D = E /\ V = W -> (lhtRun (lr_turn A D V) k (lr_turn lm_nil T V) k o <-> lhtRun (lr_turn A E W) k (lr_turn lm_nil T W) k o)" (proof (by congr)))
		(theorem F lrnTurnRun ((D W V class) (a t k o set) (hd #"xSet D") (hw #"xSet W") (hv #"xSet V")) #"lrn_onto a D t /\ lr_made W t V -> lhtRun (lr_turn a D W) k (lr_give V) k o"
			`(Lsyl (!! lhtRunRun r1) (iand
				(!! opsUse d1 (La1i hd) (!! opsUse w1 (La1i hw)
					(mpbid (Lsyl lrnTurnC (iand ,(at 2 1) ,(at 2 2))) (Lsyl lrn_ontoRun (mpbird (Lsyl lrnOntoC (iand ,refl (iand ,(at 2 1) ,refl))) ,(fst (up 2)))))))
				(Lsyl (!! lhtAlone r1 ,(turn-set nil-set 'xSetS 'hw) xSetS ,(give-set 'hv) xSetS) (Lsyl (lhtMade xSetS hw hv) anr)))))
))
