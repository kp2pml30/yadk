# The nodes of a datum #u8(…) are integers, each with 1 octet
(define-library (frontend lisp reader proof listed)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp source machine) flat)
		(prefix (only (frontend lisp reader proof smalls) F) frontend/lisp/reader/proof/smalls:)
		(prefix (only (frontend lisp reader proof texts) F) frontend/lisp/reader/proof/texts:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/listed"))
		(import-unit F frontend/lisp/reader/proof/smalls:F)
		(import-unit F frontend/lisp/reader/proof/texts:F)

		(def F lrc_octetAt ((M B X C class)) wff #"lrn_slot M B X mz u1 /\ lrn_slot M B X u1 (pMul u2 C)")
		(theorem F lrcOctetAtC ((M B X C Y D class)) #"X = Y /\ C = D -> (lrc_octetAt M B X C <-> lrc_octetAt M B Y D)" (proof (by congr)))

		# -- What a list has first
		(def F local lrcFirstAt ((M B Q W P E D A R O H G class)) wff
			(flat #"((P = lrn_at B A /\ pNat A) /\ lrn_slot M B A u2 R) /\
				((lrn_is M B Q A O H /\ lrn_list M B Q W R O E G) /\ D = lm_pair H G)"))
		(def F local lrcFirst ((M B Q W P E D class) (dummy a r o h g set)) wff "E. a E. r E. o E. h E. g lrcFirstAt M B Q W P E D a r o h g")
		(def F local lrcNext ((M B Q W P E D class)) wff #"(W = u4 \/ P = mz /\ D = lm_nil) \/ lrcFirst M B Q W P E D")
		(theorem F lrcFirstAtC ((M B Q W P E D A R O H G I S U K J class))
			#"A = I /\ (R = S /\ (O = U /\ (H = K /\ G = J))) -> (lrcFirstAt M B Q W P E D A R O H G <-> lrcFirstAt M B Q W P E D I S U K J)" (proof (by congr)))
		(theorem F lrcFirstPut ((M B Q W P E D class) (a r o h g set)) "lrcFirstAt M B Q W P E D a r o h g -> lrcFirst M B Q W P E D"
			`(!! xPut a1 xSetS (!! xPut r1 xSetS (!! xPut o1 xSetS (!! xPut h1 xSetS (!! xPut g1 xSetS
				(mpbird (Lsyl lrcFirstAtC (iand ,(at 5 1) (iand ,(at 5 2) (iand ,(at 5 3) (iand ,(at 5 4) ,(at 5 5)))))) ,(up 5))))))))
		(theorem F lrcNextC ((M B Q W P E D V O K C class)) #"W = V /\ (P = O /\ (E = K /\ D = C)) -> (lrcNext M B Q W P E D <-> lrcNext M B Q V O K C)" (proof (by congr)))
		(theorem F lrcNextNone ((M B Q class) (e set)) "lrcNext M B Q (Tb1 u1) mz e lm_nil" `(ax_mp tru (orld (orrd (iand ,refl ,refl)))))
		(theorem F lrcNextLast ((M B Q class) (p e d set)) "lrcNext M B Q u4 p e d" `(ax_mp tru (orld (orld ,refl))))
		(theorem F lrcNextMore ((M B Q class) (w s e p r a b c d set))
			#"((p = lrn_at B a /\ (pNat s /\ ~ paLT a s)) /\ lrn_slot M B a u2 r) /\ (lrn_is M B Q a b c /\ lrn_list M B Q w r b e d) -> lrcNext M B Q w p e (lm_pair c d)"
			`(orrd (Lsyl lrcFirstPut (iand
				(iand (iand ,(fst (fst 'anl)) (Lsyl anl (Lsyl anl (Lsyl lrn_isEnds ,(fst 'anr))))) ,(snd 'anl)) (iand anr ,refl)))))
		(define hyp #"(A. u (u es. i -> u ec. sxuOf (lrn_rule M B Q)) /\ lrnStep M B Q i z) /\ z = ")
		(theorem F lrcNextStep ((M B Q class) (w p s e d i z set) (bound u set)) (str hyp "lrn_row w p s e d -> lrcNext M B Q w p e d")
			'(:steps (by decide lrn_slot lrn_is lrn_list lrn_listing lp_octets lrcNext (through lrnIsOut lrnListOut lrcNextMore) (back lrcNextNone lrcNextLast)
				(same lrcNextC lrnSlotC lrnAtC lrnIsC lrnListC lrnListingC lrnOctetsC))))
		(define (inverted step) `(!! sxuInv z i u lrnMono (Lsyl (!! ,step u) (anim1 (anim2 (bi1i lrnAt))))))
		(theorem F lrcNextOf ((M B Q class) (w p s e d set)) "lrn_list M B Q w p s e d -> lrcNext M B Q w p e d" (inverted 'lrcNextStep))

		# -- An integer that is no list is a leaf
		(define (never fact) (str fact #" /\ lrcIsNat d b -> lrc_octetAt M B x b"))
		(def F local lrcIsNat ((D C class)) wff "D = lp_nat C")
		(theorem F lrcIsNatC ((D C E K class)) #"D = E /\ C = K -> (lrcIsNat D C <-> lrcIsNat E K)" (proof (by congr)))
		(theorem F lrcBytesNot ((M B class) (c b x p set)) #"lrcIsNat (lp_bytes c) b /\ lrn_slot M B x u1 p -> lrc_octetAt M B x b" '(:steps (by decide lrn_slot lrc_octetAt)))
		(theorem F lrcSomeNot ((M B class) (d b x set)) (never "lrn_some d") '(:steps (by decide lrc_octetAt)))
		(theorem F lrcNilNot ((M B class) (d b x set)) (never "d = lm_nil") '(:steps (by decide lrc_octetAt)))
		(theorem F lrcSymbolNot ((M B Y class) (d b v x set)) (never "lrn_symbol Y v d") '(:steps (by decide lrc_octetAt lrn_spells lrn_onto lrn_true lrn_false)))
		(theorem F lrcStringNot ((M B T class) (d b v q x set)) (never "lrn_string T v q d") '(:steps (by decide lrc_octetAt lrn_stretch lrn_onto lp_octets)))
		(theorem F lrcListedWord ((Y class) (d b v set)) #"lz_small Y d v /\ d = lp_nat b -> v = pMul u2 b" '(:steps (by decide pMul pAdd)))
		(theorem F lrcFirstSome ((M B Q W P E class) (d set)) "lrcFirst M B Q W P E d -> lrn_some d"
			(open 'Lid (list '(a r o h g) `(mpbird (Lsyl lrnSomeC ,(snd (snd 'anr))) (La1i lrnSomeOf)))))
		(theorem F lrcListNot ((M B Q class) (w p s e d b x set)) (never #"((lrn_listing w d /\ lrn_slot M B x mz w) /\ lrn_row w p s e d e. sxuOf (lrn_rule M B Q))")
			(let ((not-some (λ (p k) `(Lsyl lrcSomeNot (iand ,p ,(snd (up k)))))))
				(cases* `(Lsyl lrcNextOf (Lsyl lrnListOut ,(snd 'anl)))
					(cases* 'anr
						(not-some `(Lmpd anr ,(snd (fst (fst (fst (up 2)))))) 2)
						`(Lsyl lrcNilNot (iand ,(snd 'anr) ,(snd (up 2)))))
					(not-some '(Lsyl lrcFirstSome anr) 1))))
		(theorem F lrcRowNot ((M B Y T class) (w p s e d b x set))
			#"lrn_row w p s e d e. sxuOf (lrn_rule M B (lrn_leafs Y T)) /\ ((lrn_slot M B x mz w /\ lrn_listing w d) /\ lrcIsNat d b) -> lrc_octetAt M B x b"
			`(Lsyl (! lrcListNot _ _ _ w p s e d _ _) (iand (iand (iand ,(snd (fst 'anr)) ,(fst (fst 'anr))) anl) ,(snd 'anr))))
		(theorem F lrcLeafNat((M B Y T class) (x d k v q b set))
			(never #"(pr k (pr v (pr q d)) e. lrn_leafs Y T /\ (lrn_slot M B x mz k /\ lrn_slot M B x u1 v))")
			(let ((leaf '(Lsyl lrn_leafsOf (Lsyl anl anl))) (d-is (λ (k) (snd (up k)))))
				(cases* leaf `(Lsyl lrcSymbolNot (iand ,(snd 'anr) ,(d-is 1)))
					(cases* 'anr
						`(iand (mpbid (Lsyl lrnSlotC (iand ,refl (iand ,refl (iand ,refl (iand ,refl ,(fst 'anr)))))) ,(fst (snd (fst (up 2)))))
							(mpbid (Lsyl lrnSlotC (iand ,refl (iand ,refl (iand ,refl (iand ,refl
								(Lsyl lrcListedWord (iand (Lsyl (! lrc_smallInteger Y _ _) ,(snd 'anr)) ,(d-is 2)))))))) ,(snd (snd (fst (up 2))))))
						`(Lsyl lrcStringNot (iand ,(snd 'anr) ,(d-is 2)))))))
		(theorem F lrcNatStep ((M B Y T class) (x e d b i z set) (bound u set))
			#"((A. u (u es. i -> u ec. sxuOf (lrn_rule M B (lrn_leafs Y T))) /\ lrnStep M B (lrn_leafs Y T) i z) /\ z = lrn_node x e d) /\ lrcIsNat d b -> lrc_octetAt M B x b"
			'(:steps (by decide lrn_slot lrn_list lrn_listing lrn_leafs lp_octets lrc_octetAt lrcIsNat (through lrcLeafNat lrcRowNot lrcBytesNot)
				(same lrcOctetAtC lrnSlotC lrnAtC lrnListC lrnListingC lrnOctetsC lrcIsNatC))))
		(theorem F lrcNatIs ((M B Y T class) (x e d b set)) #"lrn_is M B (lrn_leafs Y T) x e d /\ d = lp_nat b -> lrc_octetAt M B x b"
			'(imp (!! sxuInv z i u lrnMono (exp (Lsyl (!! lrcNatStep u) (anim1 (anim1 (anim2 (bi1i lrnAt)))))))))

		# -- 1 turn of the loop over the octets
		(def F lrc_nextOctet ((M B Q P E C class) (dummy a r b o g t set)) wff
			(flat #"E. a E. r E. b E. o E. g E. t (((P = lrn_at B a /\ (pNat a /\ paLT a o)) /\ (lrn_slot M B a u2 r /\ lrc_octetAt M B a b)) /\
				((word_below word_mod8 b /\ C = seq_cons b t) /\ (lrn_list M B Q (Tb1 u1) r o E g /\ lp_octets g t)))"))
		(theorem F lrcPairParts ((d h g k l set)) #"d = lm_pair h g /\ d = lm_pair (lp_nat k) l -> h = lp_nat k /\ g = l" '(:steps (by decide)))
		(def F local lrcOctetsMore ((D C class) (dummy b l s set)) wff #"E. b E. l E. s ((lp_octets l s /\ word_below word_mod8 b) /\ (D = lm_pair (lp_nat b) l /\ C = seq_cons b s))")
		(theorem F lrcOctetsCase ((d c set) (bound b l s set)) #"lp_octets d c -> d = lm_nil /\ c = bytes_empty \/ lrcOctetsMore d c" '(!! lz_octetsCase b l s))
		(theorem F lrcOctetsOf ((d c set)) #"lp_octets d c -> d = lm_nil /\ c = bytes_empty \/ lrcOctetsMore d c" '(!! lrcOctetsCase b l s))
		(theorem F lrcNoneNot((M B Q P E C D class) (x l set)) #"D = lm_nil /\ D = lm_pair x l -> lrc_nextOctet M B Q P E C" '(:steps (by decide lrc_nextOctet)))
		(theorem F lrcMoreNext ((M B Y T class) (p e d c set)) #"lrcFirst M B (lrn_leafs Y T) (Tb1 u1) p e d /\ lp_octets d c -> lrc_nextOctet M B (lrn_leafs Y T) p e c"
			(open 'anl (list '(a r o h g)
				(cases* `(Lsyl lrcOctetsOf ,(down 'anr))
					`(Lsyl lrcNoneNot (iand ,(fst 'anr) ,(snd (snd (snd (up 1))))))
					(open 'anr (list '(b l t)
						(let* ((first (snd (up 2))) (parts `(Lsyl lrcPairParts (iand ,(snd (snd first)) ,(fst (snd 'anr))))))
							(ex '(a r b o l t) `(iand
								(iand (iand ,(fst (fst (fst first))) (iand ,(snd (fst (fst first))) (Lsyl anr (Lsyl lrn_isEnds ,(fst (fst (snd first))))))) (iand ,(snd (fst first)) (Lsyl lrcNatIs (iand ,(fst (fst (snd first))) ,(fst parts)))))
								(iand (iand ,(snd (fst 'anr)) ,(snd (snd 'anr)))
									(iand (mpbid (Lsyl lrnListC (iand ,refl (iand ,refl (iand ,refl (iand ,refl ,(snd parts)))))) ,(snd (fst (snd first)))) ,(fst (fst 'anr)))))))))))))
		(theorem F lrcNilPair ((D A C class) (x l set)) #"D = lm_nil /\ D = lm_pair (lp_nat x) l -> A = C" '(:steps (by decide)))
		(theorem F lrcNilEmpty ((d c set)) #"d = lm_nil /\ lp_octets d c -> c = bytes_empty"
			(cases* '(Lsyl lrcOctetsOf anr) (snd 'anr)
				(open 'anr (list '(b l s) `(Lsyl lrcNilPair (iand ,(fst (up 2)) ,(fst (snd 'anr))))))))
		(theorem F lrcNext3 ((M B Q class) (p s e d set)) "lrn_list M B Q (Tb1 u1) p s e d -> lrcNext M B Q (Tb1 u1) p e d"
			(let ((refl3 `(iand ,refl (iand ,refl ,refl))))
				`(!! opsUse k (La1i ,(num-set 3)) (mpbid (Lsyl lrcNextC (iand anr ,refl3))
					(Lsyl lrcNextOf (mpbird (Lsyl lrnListC (iand anr (iand ,refl ,refl3))) anl))))))
		(theorem F pub lrc_octetsNext ((M B Y T class) (p s e d c set))
			(flat #"lrn_list M B (lrn_leafs Y T) (Tb1 u1) p s e d /\ lp_octets d c ->
				p = mz /\ c = bytes_empty \/ lrc_nextOctet M B (lrn_leafs Y T) p e c")
			(cases* '(Lsyl lrcNext3 anl)
				(cases* 'anr `(sylc absurd (La1i ,(ne 3 4)) anr)
					`(orld (iand ,(fst 'anr) (Lsyl lrcNilEmpty (iand ,(snd 'anr) ,(snd (up 2)))))))
				`(orrd (Lsyl lrcMoreNext (iand anr ,(snd (up 1)))))))
))
