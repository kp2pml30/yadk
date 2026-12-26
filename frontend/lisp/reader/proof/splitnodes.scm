# Taking the head of a proper list without losing the lower bound on its nodes
(define-library (frontend lisp reader proof splitnodes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp push over) over-classes)
		(prefix (only (frontend lisp reader proof again) F) frontend/lisp/reader/proof/again:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/splitnodes"))
		(import-unit F frontend/lisp/reader/proof/again:F)

		# lrcFirst forgets S, but the induction on weight has to charge only nodes at or above S.
		(def F local lrlListFromAt ((M B Q W P S E D A R O H G class)) wff
			#"~ paLT A S /\ lrcFirstAt M B Q W P E D A R O H G")
		(def F local lrlListFrom ((M B Q W P S E D class) (dummy a r o h g set)) wff "E. a E. r E. o E. h E. g lrlListFromAt M B Q W P S E D a r o h g")
		(def F local lrlListFromCase ((M B Q W P S E D class)) wff #"(W = u4 \/ D = lm_nil) \/ lrlListFrom M B Q W P S E D")
		(theorem F lrlListFromAtC ((M B Q W P S E D A R O H G I T U K J class))
			#"A = I /\ (R = T /\ (O = U /\ (H = K /\ G = J))) -> (lrlListFromAt M B Q W P S E D A R O H G <-> lrlListFromAt M B Q W P S E D I T U K J)" (proof (by congr)))
		(theorem F lrlListFromPut ((M B Q W P S E D class) (a r o h g set)) "lrlListFromAt M B Q W P S E D a r o h g -> lrlListFrom M B Q W P S E D"
			`(!! xPut a1 xSetS (!! xPut r1 xSetS (!! xPut o1 xSetS (!! xPut h1 xSetS (!! xPut g1 xSetS
				(mpbird (Lsyl lrlListFromAtC (iand ,(at 5 1) (iand ,(at 5 2) (iand ,(at 5 3) (iand ,(at 5 4) ,(at 5 5)))))) ,(up 5))))))))
		(theorem F lrlListFromCaseC ((M B Q W P S E D V O T K C class))
			#"W = V /\ (P = O /\ (S = T /\ (E = K /\ D = C))) -> (lrlListFromCase M B Q W P S E D <-> lrlListFromCase M B Q V O T K C)" (proof (by congr)))
		(theorem F lrlListFromNone ((M B Q class) (s e set)) "lrlListFromCase M B Q (Tb1 u1) mz s e lm_nil" `(ax_mp tru (orld (orrd ,refl))))
		(theorem F lrlListFromLast ((M B Q class) (p s e d set)) "lrlListFromCase M B Q u4 p s e d" `(ax_mp tru (orld (orld ,refl))))
		(theorem F lrlListFromMore ((M B Q class) (w s e p r a b c d set))
			#"((p = lrn_at B a /\ (pNat s /\ ~ paLT a s)) /\ lrn_slot M B a u2 r) /\ (lrn_is M B Q a b c /\ lrn_list M B Q w r b e d) -> lrlListFromCase M B Q w p s e (lm_pair c d)"
			`(orrd (Lsyl lrlListFromPut (iand ,(snd (snd (fst 'anl))) (iand
				(iand (iand ,(fst (fst 'anl)) (Lsyl anl (Lsyl anl (Lsyl lrn_isEnds ,(fst 'anr))))) ,(snd 'anl)) (iand anr ,refl))))))
		(theorem F lrlListFromStep ((M B Q class) (w p s e d i z set) (bound u set))
			#"(A. u (u es. i -> u ec. sxuOf (lrn_rule M B Q)) /\ lrnStep M B Q i z) /\ z = lrn_row w p s e d -> lrlListFromCase M B Q w p s e d"
			'(:steps (by decide lrn_slot lrn_is lrn_list lrn_listing lp_octets lrlListFromCase (through lrnIsOut lrnListOut lrlListFromMore) (back lrlListFromNone lrlListFromLast)
				(same lrlListFromCaseC lrnSlotC lrnAtC lrnIsC lrnListC lrnListingC lrnOctetsC))))
		(theorem F lrlListFromOf ((M B Q class) (w p s e d set)) "lrn_list M B Q w p s e d -> lrlListFromCase M B Q w p s e d"
			'(!! sxuInv z i u lrnMono (Lsyl (!! lrlListFromStep u) (anim1 (anim2 (bi1i lrnAt))))))
		(define F ((over-classes '(M B Q)) F '(lrlListFromOf (W P S E D) "lrn_list M B Q W P S E D -> lrlListFromCase M B Q W P S E D")))
		(define (pair-set a b) `(xSetP ,(num-set 2) (xSetP ,a ,b)))
		(theorem F lrlListFromPair ((M B Q P S E C D class) (hP "xSet P") (hS "xSet S") (hE "xSet E") (hC "xSet C") (hD "xSet D"))
			"lrn_list M B Q (Tb1 u1) P S E (lm_pair C D) -> lrlListFrom M B Q (Tb1 u1) P S E (lm_pair C D)"
			(cases* `(Lsyl (lrlListFromOfAt ,(num-set 3) hP hS hE ,(pair-set 'hC 'hD)) Lid)
				(cases* 'anr `(sylc absurd (La1i ,(ne 3 4)) anr)
					`(sylc absurd (La1i ,(ne 2 0)) ,(fst `(xInjD ,(num-set 2) (xSetP hC hD) ,(num-set 0) ,(num-set 0) anr)))) 'anr))

		# The gap between S and the head A need not be empty.
		(theorem F lrlSpanPositive ((A O I class)) #"((pNat A /\ pNat O) /\ paLT A O) /\ (pNat I /\ pAdd A I = O) -> paLT mz I" (proof (by lia :cert ((0 -1) (1 1)))))
		(theorem F lrlSpanFits ((S A O F I J Z class))
			(flat #"(((pNat S /\ pNat A) /\ (pNat O /\ pNat F)) /\ ((pNat I /\ pNat J) /\ pNat Z)) /\
				((~ paLT A S /\ F = pAdd S Z) /\ (pAdd A I = O /\ pAdd O J = F)) -> ~ paLT Z (pAdd I J)")
			(proof (by lia :cert ((0 1) (1 1) (2 1) (3 1)))))
		(theorem F lrlSpanOrdered ((A O class)) #"(pNat A /\ pNat O) /\ paLT A O -> ~ paLT O A" (proof (by lia :cert ((0 1)))))
		(define parts (flat #"E. r E. i E. j ((lrl_next M B E p r /\ (lrl_node M B V E p i c /\ lrl_nodes M B V E r j D)) /\
			(paLT mz i /\ ~ paLT Z (pAdd i j)))"))
		(def F local lrlTakenPair ((M B V E Z D class) (p c set) (dummy r i j set)) wff parts)
		(define given #"(pNat B /\ pNat E) /\ lrl_nodes M B V E p Z (lm_pair c D) -> ")
		(define (difference n nats order) `(Lmpd ,order (Lsyl (!! cgc_left ,n) ,nats)))
		(define (finite p) `(Lsyl indNatCv ,(fst p)))
		(define (pieces nats old from hd tl)
			(let* ((first (snd from)) (addr (fst (fst (fst first)))) (slot (snd (fst first))) (body (fst (snd first)))
					(eq (snd (snd first))) (pr-eq (snd `(xInjD ,(num-set 2) (xSetP xSetS hD) ,(num-set 2) (xSetP xSetS xSetS) ,eq)))
					(cd `(xInjD xSetS hD xSetS xSetS ,pr-eq)) (is (fst body)) (tail (snd body))
					(head-ends `(Lsyl lrn_isEnds ,is)) (ends `(Lsyl (lrn_listEndsAt ,(num-set 3) xSetS xSetS xSetS xSetS) ,tail))
					(sizes (fst old)) (below (snd (snd sizes))) (limit `(Lsyl lrlEndLia (iand (iand ,nats ,(fst ends)) (iand ,(snd ends) ,below))))
					(next `(iand (Lsyl lrlPlaceOf (iand ,nats (iand ,addr (iand ,head-ends ,limit)))) (mpbird (Lsyl lrlNextSlot ,addr) ,slot)))
					(node (ex '(a1 o1) `(iand (iand (iand ,addr ,(sym (snd hd))) (iand ,(finite hd) ,limit))
						(mpbird (Lsyl lrnIsC (iand ,refl (iand ,refl ,(fst cd)))) ,is))))
					(nodes (ex '(o1 e1) `(iand (iand (iand ,(fst (fst ends)) ,(sym (snd tl))) (iand ,(finite tl) ,below))
						(mpbird (Lsyl lrnListC (iand ,refl (iand ,refl (iand ,refl (iand ,refl ,(snd cd)))))) ,tail))))
					(total `(Lsyl lrlSpanFits (iand (iand (iand (iand ,(fst (fst sizes)) ,(fst (fst head-ends))) ,(fst ends))
						(iand (iand ,(finite hd) ,(finite tl)) ,(fst (snd sizes)))) (iand (iand ,(fst from) ,(snd (fst sizes))) (iand ,(snd hd) ,(snd tl)))))))
				(ex '(r1 i1 j1) `(iand (iand ,next (iand ,node ,nodes)) (iand (Lsyl lrlSpanPositive (iand ,head-ends (iand ,(finite hd) ,(snd hd)))) ,total)))))
		(theorem F lrlTakePair ((M B V E Z D class) (p c set) (hD "xSet D")) (string-append given "lrlTakenPair M B V E Z D p c")
			(open 'anr (list '(s1 e1) (open `(Lsyl (lrlListFromPair xSetS xSetS xSetS xSetS hD) ,(snd 'anr)) (list '(a1 r1 o1 h1 g1)
				(let* ((body (fst (snd (snd 'anr)))) (head `(Lsyl lrn_isEnds ,(fst body))) (tail `(Lsyl (lrn_listEndsAt ,(num-set 3) xSetS xSetS xSetS xSetS) ,(snd body))))
					(open (difference 'i1 (fst head) `(Lsyl lrlSpanOrdered ,head)) (list '(i1)
						(open (difference 'j1 (down (fst tail)) (down (snd tail))) (list '(j1)
							(pieces (downs 4 'anl) (at 4 1) (at 4 2) (at 4 3) 'anr)))))))))))
		(theorem F pub lrl_takePair ((M B V E Z D class) (p c set) (bound r i j set) (hD "xSet D")) (string-append given parts) '(lrlTakePair hD))
))
