# What a list of nodes begins with, and from which number on its nodes are; and whether a node is a name
(define-library (frontend lisp reader proof rowed)
	(import (owl toplevel)
		(core file)
		(frontend sx text terms)
		(only (backend object proof tac) named)
		(prefix (only (frontend lisp reader proof kinds) F) frontend/lisp/reader/proof/kinds:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/rowed"))
		(import-unit F frontend/lisp/reader/proof/kinds:F)

		(define at-start #"((P = lrn_at B A /\ (pNat A /\ ~ paLT A S)) /\ lrn_slot M B A u2 ")
		(def F local lrlMoreAt ((M B Q W P S E D A R O H G class)) wff
			(string-append at-start #"R) /\ ((lrn_is M B Q A O H /\ lrn_list M B Q W R O E G) /\ D = lm_pair H G)"))
		(def F local lrlFinalAt ((M B Q P S E D A O class)) wff (string-append at-start #"mz) /\ (lrn_is M B Q A O D /\ (pNat E /\ ~ paLT E O))"))
		(theorem F lrlMoreAtC ((M B Q W P S E D A R O H G I V U K J class))
			#"A = I /\ (R = V /\ (O = U /\ (H = K /\ G = J))) -> (lrlMoreAt M B Q W P S E D A R O H G <-> lrlMoreAt M B Q W P S E D I V U K J)" (proof (by congr)))
		(theorem F lrlFinalAtC ((M B Q P S E D A O C K class)) #"A = C /\ O = K -> (lrlFinalAt M B Q P S E D A O <-> lrlFinalAt M B Q P S E D C K)" (proof (by congr)))
		(def F local lrlMoreRow ((M B Q W P S E D class) (dummy a r o h g set)) wff "E. a E. r E. o E. h E. g lrlMoreAt M B Q W P S E D a r o h g")
		(def F local lrlEndRow ((M B Q P S E D class) (dummy a o set)) wff "E. a E. o lrlFinalAt M B Q P S E D a o")
		# nothing, a node with a rest, or the last node with the datum behind the dot
		(def F local lrlRowed ((M B Q W P S E D class)) wff
			#"(W = Tb1 u1 /\ (P = mz /\ D = lm_nil)) \/ (lrlMoreRow M B Q W P S E D \/ (W = u4 /\ lrlEndRow M B Q P S E D))")
		(theorem F lrlRowedC ((M B Q W P S E D V O I K C class))
			#"W = V /\ (P = O /\ (S = I /\ (E = K /\ D = C))) -> (lrlRowed M B Q W P S E D <-> lrlRowed M B Q V O I K C)" (proof (by congr)))
		(theorem F lrlRowedNone ((M B Q class) (s e set)) "lrlRowed M B Q (Tb1 u1) mz s e lm_nil" (named `(ax_mp tru (orld (iand ,refl (iand ,refl ,refl))))))
		(theorem F lrlRowedMore ((M B Q class) (w s e p r a b c d set))
			#"((p = lrn_at B a /\ (pNat s /\ ~ paLT a s)) /\ lrn_slot M B a u2 r) /\ (lrn_is M B Q a b c /\ lrn_list M B Q w r b e d) -> lrlRowed M B Q w p s e (lm_pair c d)"
			(named `(orrd (orld (!! xPut v5 xSetS (!! xPut v6 xSetS (!! xPut v7 xSetS (!! xPut v8 xSetS (!! xPut v9 xSetS
				(mpbird (Lsyl lrlMoreAtC (iand ,(at 5 1) (iand ,(at 5 2) (iand ,(at 5 3) (iand ,(at 5 4) ,(at 5 5))))))
					,(downs 5 `(iand (iand (iand ,(fst (fst 'anl)) (iand (Lsyl anl (Lsyl anl (Lsyl lrn_isEnds ,(fst 'anr)))) ,(snd (snd (fst 'anl))))) ,(snd 'anl)) (iand anr ,refl)))))))))))))
		(theorem F lrlRowedLast ((M B Q class) (s p a b e d set))
			#"((p = lrn_at B a /\ (pNat s /\ ~ paLT a s)) /\ ((pNat e /\ ~ paLT e b) /\ lrn_slot M B a u2 mz)) /\ lrn_is M B Q a b d -> lrlRowed M B Q u4 p s e d"
			(named `(orrd (orrd (iand ,refl (!! xPut v7 xSetS (!! xPut v8 xSetS (mpbird (Lsyl lrlFinalAtC (iand ,(at 2 1) ,(at 2 2)))
				,(downs 2 `(iand (iand (iand ,(fst (fst 'anl)) (iand (Lsyl anl (Lsyl anl (Lsyl lrn_isEnds anr))) ,(snd (snd (fst 'anl))))) ,(snd (snd 'anl))) (iand anr ,(fst (snd 'anl)))))))))))))
		(theorem F lrlRowedStep ((M B Q class) (w p s e d i z set) (bound u set))
			#"(A. u (u es. i -> u ec. sxuOf (lrn_rule M B Q)) /\ lrnStep M B Q i z) /\ z = lrn_row w p s e d -> lrlRowed M B Q w p s e d"
			'(:steps (by decide lrn_slot lrn_is lrn_list lrn_listing lp_octets lrlRowed (through lrnIsOut lrnListOut lrlRowedMore lrlRowedLast) (back lrlRowedNone)
				(same lrlRowedC lrnSlotC lrnAtC lrnIsC lrnListC lrnListingC lrnOctetsC))))
		(theorem F lrl_rowedOf ((M B Q class) (w p s e d set)) "lrn_list M B Q w p s e d -> lrlRowed M B Q w p s e d"
			'(!! sxuInv z i u lrnMono (Lsyl (!! lrlRowedStep u) (anim1 (anim2 (bi1i lrnAt))))))

		# -- A node is a name, or its kind isn't that of one
		(def F local lrlNamedNode ((M B Y X D class) (dummy v set)) wff "E. v lrlNameNode M B Y X D v")
		(def F local lrlNotNamed ((M B X class) (dummy k set)) wff #"E. k (lrn_slot M B X mz k /\ ~ k = mz)")
		(define (not-as k) `(mtand (La1i ,(ne k 0)) (mEqTrd (opsSym (Lsyl anr anl)) anr)))
		(theorem F lrl_namedOr ((M B Y T class) (x e d set)) "lrn_is M B (lrn_leafs Y T) x e d -> lrlNamedNode M B Y x d \\/ lrlNotNamed M B x"
			(named (cases* 'lrl_nodeOf
				(open 'anr (list '(v1) `(orld ,(ex '(v1) 'anr))))
				(cases* 'anr
					(open 'anr (list '(w1 p1 s1) `(orrd ,(ex '(w1) `(iand ,(fst (snd (fst 'anr))) ,(cases* (fst (fst (fst (fst 'anr)))) (not-as 3) (not-as 4)))))))
					(open 'anr (list '(k1) `(orrd ,(ex '(k1) `(iand ,(fst (fst 'anr)) ,(fst (snd (fst 'anr))))))))))))
))
