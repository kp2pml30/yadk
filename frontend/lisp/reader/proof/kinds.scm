# What a node with a datum says in its first 2 words, and what a list of nodes begins with
(define-library (frontend lisp reader proof kinds)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp source machine) flat)
		(only (backend object proof tac) named)
		(prefix (only (frontend lisp reader proof listed) F) frontend/lisp/reader/proof/listed:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/kinds"))
		(import-unit F frontend/lisp/reader/proof/listed:F)

		(def F lrl_noName ((Y D class) (dummy w set)) wff "~ E. w lrn_symbol Y w D")
		(def F lrl_noPair ((D class) (dummy a d set)) wff "~ E. a E. d D = lm_pair a d")
		# the node X with the datum D is a symbol, has a list, or neither
		(def F local lrlNameNode ((M B Y X D V class)) wff #"lrn_symbol Y V D /\ (lrn_slot M B X mz mz /\ lrn_slot M B X u1 V)")
		(theorem F lrlNameNodeC ((M B Y X D V W class)) "V = W -> (lrlNameNode M B Y X D V <-> lrlNameNode M B Y X D W)" (proof (by congr)))
		(def F local lrlRowAt ((M B Q X E D W P S class)) wff #"((lrn_listing W D /\ (pNat X /\ paLT X S)) /\ (lrn_slot M B X mz W /\ lrn_slot M B X u1 P)) /\ lrn_list M B Q W P S E D")
		(theorem F lrlRowAtC ((M B Q X E D W P S V O R class)) #"W = V /\ (P = O /\ S = R) -> (lrlRowAt M B Q X E D W P S <-> lrlRowAt M B Q X E D V O R)" (proof (by congr)))
		(def F local lrl_symbolNode ((M B Y X D class) (dummy v set)) wff "E. v lrlNameNode M B Y X D v")
		(def F local lrl_rowNode ((M B Q X E D class) (dummy w p s set)) wff "E. w E. p E. s lrlRowAt M B Q X E D w p s")
		(def F local lrl_otherNode ((M B Y X D class) (dummy k set)) wff #"E. k ((lrn_slot M B X mz k /\ (~ k = mz /\ (~ k = Tb1 u1 /\ ~ k = u4))) /\ (lrl_noName Y D /\ lrl_noPair D))")
		(def F local lrlNodeIs ((M B Q Y X E D class)) wff #"lrl_symbolNode M B Y X D \/ (lrl_rowNode M B Q X E D \/ lrl_otherNode M B Y X D)")

		# -- A datum is of 1 kind only
		(theorem F lrlSymbolPair ((Y A C class) (v d a c set)) #"lrn_symbol Y v d /\ d = lm_pair a c -> A = C" '(:steps (by decide lrn_spells lrn_onto lrn_true lrn_false)))
		(theorem F lrlSymbolNil ((Y A C class) (v d set)) #"lrn_symbol Y v d /\ d = lm_nil -> A = C" '(:steps (by decide lrn_spells lrn_onto lrn_true lrn_false)))
		(theorem F lrlSymbolInteger ((Y A C class) (v w d set)) #"lrn_symbol Y v d /\ lrn_integer w d -> A = C" '(:steps (by decide lrn_spells lrn_onto lrn_true lrn_false lrn_wordOf)))
		(theorem F lrlSymbolString ((Y T A C class) (v w q d set)) #"lrn_symbol Y v d /\ lrn_string T w q d -> A = C" '(:steps (by decide lrn_spells lrn_onto lrn_true lrn_false lrn_stretch lp_octets)))
		(theorem F lrlSymbolBytes ((Y A C class) (v c d set)) #"lrn_symbol Y v d /\ d = lp_bytes c -> A = C" '(:steps (by decide lrn_spells lrn_onto lrn_true lrn_false)))
		(theorem F lrlIntegerPair ((A C class) (w d a c set)) #"lrn_integer w d /\ d = lm_pair a c -> A = C" '(:steps (by decide lrn_wordOf)))
		(theorem F lrlStringPair ((T A C class) (w q d a c set)) #"lrn_string T w q d /\ d = lm_pair a c -> A = C" '(:steps (by decide lrn_onto lrn_stretch lp_octets)))
		(theorem F lrlBytesPair ((A C class) (d a b c set)) #"d = lp_bytes b /\ d = lm_pair a c -> A = C" '(:steps (by decide)))
		(define (never p) `(mtand (La1i ,(ne 0 1)) ,p))
		# from CLASH of the symbol and of the fact P
		(define (no-name clash p) `(!! nexd v8 ,(never `(Lsyl ,clash (iand anr ,(down p))))))
		(define (no-pair clash p) `(!! nexd v8 (!! nexd v9 ,(never `(Lsyl ,clash (iand ,(down p) anr))))))

		# -- The kinds of nodes
		(theorem F lrlNodeC ((M B Q Y X E D V O K class)) #"X = V /\ (E = O /\ D = K) -> (lrlNodeIs M B Q Y X E D <-> lrlNodeIs M B Q Y V O K)" (proof (by congr)))
		(define (kind-is k p) `(mpbid (Lsyl lrnSlotC (iand ,refl (iand ,refl (iand ,refl (iand ,refl ,k))))) ,p))
		(define (is-not k n) `(mtand (La1i ,(ne k n)) (mEqTrd (opsSym (Lsyl anr anl)) anr)))
		(define (other k k-is p name pair)
			`(orrd (orrd (!! xPut k1 ,(num-set k) (iand (iand (mpbird (Lsyl lrnSlotC (iand ,refl (iand ,refl (iand ,refl (iand ,refl anr))))) ,(down (kind-is k-is p)))
				(iand ,(is-not k 0) (iand ,(is-not k 3) ,(is-not k 4)))) (iand ,(down name) ,(down pair)))))))
		(theorem F lrlLeafNode ((M B Y T class) (x e d k v q set))
			#"pr k (pr v (pr q d)) e. lrn_leafs Y T /\ (lrn_slot M B x mz k /\ lrn_slot M B x u1 v) -> lrlNodeIs M B (lrn_leafs Y T) Y x e d"
			(named (cases* '(Lsyl lrn_leafsOf anl)
				`(orld (!! xPut v7 xSetS (mpbird (Lsyl lrlNameNodeC anr) ,(down `(iand ,(snd 'anr) (iand ,(kind-is (fst 'anr) (fst (snd 'anl))) ,(snd (snd 'anl))))))))
				(cases* 'anr
					(other 1 (fst 'anr) (fst (snd (up 2))) (no-name 'lrlSymbolInteger (snd 'anr)) (no-pair 'lrlIntegerPair (snd 'anr)))
					(other 2 (fst 'anr) (fst (snd (up 2))) (no-name 'lrlSymbolString (snd 'anr)) (no-pair 'lrlStringPair (snd 'anr)))))))
		(theorem F lrlRowNode ((M B Y T class) (x w p s e d set))
			(flat #"lrn_row w p s e d e. sxuOf (lrn_rule M B (lrn_leafs Y T)) /\ (((lrn_listing w d /\ (pNat x /\ paLT x s)) /\ (lrn_slot M B x mz w /\ lrn_slot M B x u1 p))) ->
				lrlNodeIs M B (lrn_leafs Y T) Y x e d")
			(named `(orrd (orld (!! xPut v7 xSetS (!! xPut v8 xSetS (!! xPut v9 xSetS
				(mpbird (Lsyl lrlRowAtC (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))) ,(downs 3 '(iand anr (Lsyl lrnListOut anl)))))))))))
		(theorem F lrlBytesNode ((M B Y T class) (x e d c set)) #"lrn_slot M B x mz (Tb1 u2) /\ d = lp_bytes c -> lrlNodeIs M B (lrn_leafs Y T) Y x e d"
			(named (other 5 refl 'anl (no-name 'lrlSymbolBytes 'anr) (no-pair 'lrlBytesPair 'anr))))
		(define (hyp row) (string-append #"(A. u (u es. i -> u ec. sxuOf (lrn_rule M B Q)) /\ lrnStep M B Q i z) /\ z = " row))
		(theorem F lrlNodeStep ((M B Y T class) (x e d i z set) (bound u set))
			#"(A. u (u es. i -> u ec. sxuOf (lrn_rule M B (lrn_leafs Y T))) /\ lrnStep M B (lrn_leafs Y T) i z) /\ z = lrn_node x e d -> lrlNodeIs M B (lrn_leafs Y T) Y x e d"
			'(:steps (by decide lrn_slot lrn_list lrn_listing lrn_leafs lp_octets lrlNodeIs (through lrlLeafNode lrlRowNode lrlBytesNode)
				(same lrlNodeC lrnSlotC lrnAtC lrnListC lrnListingC lrnOctetsC))))
		(define (inverted step) `(!! sxuInv z i u lrnMono (Lsyl (!! ,step u) (anim1 (anim2 (bi1i lrnAt))))))
		(theorem F lrl_nodeOf ((M B Y T class) (x e d set)) "lrn_is M B (lrn_leafs Y T) x e d -> lrlNodeIs M B (lrn_leafs Y T) Y x e d" (inverted 'lrlNodeStep))

		# -- The first node of a list
		(def F local lrlLastAt ((M B Q P E D A O class)) wff #"((P = lrn_at B A /\ pNat A) /\ lrn_slot M B A u2 mz) /\ (lrn_is M B Q A O D /\ (pNat E /\ ~ paLT E O))")
		(theorem F lrlLastAtC ((M B Q P E D A O C K class)) #"A = C /\ O = K -> (lrlLastAt M B Q P E D A O <-> lrlLastAt M B Q P E D C K)" (proof (by congr)))
		# nothing, a node with a rest, or the last node with the datum behind the dot
		(def F local lrlRowIs ((M B Q W P E D class) (dummy a o set)) wff
			#"(W = Tb1 u1 /\ (P = mz /\ D = lm_nil)) \/ (lrcFirst M B Q W P E D \/ (W = u4 /\ E. a E. o lrlLastAt M B Q P E D a o))")
		(theorem F lrlRowC ((M B Q W P E D V O K C class)) #"W = V /\ (P = O /\ (E = K /\ D = C)) -> (lrlRowIs M B Q W P E D <-> lrlRowIs M B Q V O K C)" (proof (by congr)))
		(theorem F lrlRowNone ((M B Q class) (e set)) "lrlRowIs M B Q (Tb1 u1) mz e lm_nil" (named `(ax_mp tru (orld (iand ,refl (iand ,refl ,refl))))))
		(theorem F lrlRowLast ((M B Q class) (s p a b e d set))
			#"((p = lrn_at B a /\ (pNat s /\ ~ paLT a s)) /\ ((pNat e /\ ~ paLT e b) /\ lrn_slot M B a u2 mz)) /\ lrn_is M B Q a b d -> lrlRowIs M B Q u4 p e d"
			`(orrd (orrd (iand ,refl (!! xPut v7 xSetS (!! xPut v8 xSetS (mpbird (Lsyl lrlLastAtC (iand ,(at 2 1) ,(at 2 2)))
				,(downs 2 `(iand (iand (iand ,(fst (fst 'anl)) (Lsyl anl (Lsyl anl (Lsyl lrn_isEnds anr)))) ,(snd (snd 'anl))) (iand anr ,(fst (snd 'anl))))))))))))
		(theorem F lrlRowMore ((M B Q class) (w s e p r a b c d set))
			#"((p = lrn_at B a /\ (pNat s /\ ~ paLT a s)) /\ lrn_slot M B a u2 r) /\ (lrn_is M B Q a b c /\ lrn_list M B Q w r b e d) -> lrlRowIs M B Q w p e (lm_pair c d)"
			(named `(orrd (orld (Lsyl lrcFirstPut (iand (iand (iand ,(fst (fst 'anl)) (Lsyl anl (Lsyl anl (Lsyl lrn_isEnds ,(fst 'anr))))) ,(snd 'anl)) (iand anr ,refl)))))))
		(theorem F lrlRowStep ((M B Q class) (w p s e d i z set) (bound u set)) (string-append (hyp "lrn_row w p s e d") " -> lrlRowIs M B Q w p e d")
			'(:steps (by decide lrn_slot lrn_is lrn_list lrn_listing lp_octets lrlRowIs (through lrnIsOut lrnListOut lrlRowMore lrlRowLast) (back lrlRowNone)
				(same lrlRowC lrnSlotC lrnAtC lrnIsC lrnListC lrnListingC lrnOctetsC))))
		(theorem F lrl_rowOf ((M B Q class) (w p s e d set)) "lrn_list M B Q w p s e d -> lrlRowIs M B Q w p e d" (inverted 'lrlRowStep))
		(theorem F lrlSomeNoName ((Y class) (d set)) "lrn_some d -> lrl_noName Y d"
			(named (open 'Lid (list '(v6 v7) (no-name 'lrlSymbolPair 'anr)))))
		(theorem F pub lrl_rowNoName ((M B Q Y class) (w p s e d set)) #"lrn_listing w d /\ lrn_list M B Q w p s e d -> lrl_noName Y d"
			(named (cases* '(Lsyl lrl_rowOf anr)
				(no-name 'lrlSymbolNil (snd (snd 'anr)))
				(cases* 'anr
					(open 'anr (list '(a1 r1 o1 h1 g1) (no-name 'lrlSymbolPair (snd (snd 'anr)))))
					`(Lsyl lrlSomeNoName (mpd ,(fst 'anr) ,(snd (fst (up 2)))))))))
))
