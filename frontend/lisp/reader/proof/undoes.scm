# The names that the second loop has bound, as the list of what they had before and the stack of scopes
(define-library (frontend lisp reader proof undoes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset the)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp push intro) close-0 close-1)
		(only (frontend lisp reader proof rounds) ruled with-class in-class)
		(prefix (only (frontend lisp reader proof stack) F) frontend/lisp/reader/proof/stack:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/undoes"))
		(import-unit F frontend/lisp/reader/proof/stack:F)
		(def F lrl_levels ((M B Y class) (dummy z w d k j set)) class
			#"{z | E. w E. d E. k E. j (z = pr d (pr k j) /\ (lrn_symbol Y w d /\ (lrn_slot M B w mz k /\ lrn_slot M B w u1 j)))}")
		(define words "(blv_word M u mz w /\\ (blv_word M u u1 k /\\ blv_word M u u2 n))")
		(define hidden-rows
			(str "y = pr R K \\/ E. u E. j E. w E. d E. k E. n ((pr u (yb_set j d (pr k n)) e. i /\\ ((pNat u /\\ lrn_symbol Y w d) /\\ " words ")) /\\ y = pr (pAdd u u20) j)"))
		(def F lrl_hiddenRule ((M Y R K class) (dummy i y u j w d k n set)) class (str "relationClass i y (" hidden-rows ")"))
		(def F local lrlHiddenEdge ((M Y R K class) (i y set) (dummy u j w d k n set)) wff hidden-rows)
		(def F lrl_hidden ((M Y R K U J class)) wff "sx_ind (lrl_hiddenRule M Y R K) (pr U J)")
		(def F lrl_scoped ((S I U J E N Z class)) class "pr S (pr I (pr U (pr J (pr E (pr N Z)))))")
		(define scopes-rows
			(flat #"E. b ((pNat A /\ lrl_names b mz mz mz) /\ y = lrl_scoped mz mz A b mz mz mz) \/
				E. s E. j E. u E. b E. e E. n E. z (lrl_scoped s j u b e n z e. i /\ (
					E. w E. r E. x E. f E. g E. k E. l E. t ((paLT w (Tb1 (Tb1 u2)) /\ ~ w = Tb1 u4) /\ y = lrl_scoped (pr (lrl_todo w x f g k l t) s) (pr r j) u b e n z) \/
					E. f E. x (y = lrl_scoped (pr (lrl_todo (Tb1 (Tb1 u2)) f mz mz mz mz mz) (pr (lrl_todo (Tb0 (Tb1 (Tb1 u1))) mz mz mz mz x mz) s)) j u b e n z) \/
					E. v E. c E. m E. t ((lrl_hidden M Y u b v c /\ lrl_names c (ms e) m t) /\
						y = lrl_scoped (pr (lrl_todo (Tb1 u4) mz mz mz mz u mz) s) (pr (lra_leave n z) j) v c (ms e) m t)))"))
		(def F lrl_scopesRule ((M Y A class) (dummy i y s j u b e n z r x v w c m t f g k l set)) class (str "relationClass i y (" scopes-rows ")"))
		(def F local lrlScopesEdge ((M Y A class) (i y set) (dummy s j u b e n z r x v w c m t f g k l set)) wff scopes-rows)
		(def F lrl_scopes ((M Y A S I U J E N Z class)) wff "sx_ind (lrl_scopesRule M Y A) (lrl_scoped S I U J E N Z)")

		# -- The names that are hidden
		(theorem F lrlSymbolC ((Y W D V E class)) #"W = V /\ D = E -> (lrn_symbol Y W D <-> lrn_symbol Y V E)" (proof (by congr)))
		(theorem F lrlWordAtC ((M U J W V X class)) #"U = V /\ W = X -> (blv_word M U J W <-> blv_word M V J X)" (proof (by congr)))
		(define F (ruled F "lrlHidden" '((M Y R K class)) "lrlHiddenEdge" "lrl_hiddenRule" '(lrn_symbol blv_word) '(lrlSymbolC lrlWordAtC) 'd1 'd2 'd3 'd4 'd5 'd6))
		(theorem F lrlHiddenNoneStep ((M Y R K class) (y i set)) #"xSet (pr R K) /\ y = pr R K -> lrlHiddenEdge M Y R K i y" (with-dummies (u1 j1 w1 d1 k1 n1) '(orld anr)))
		(theorem F pub lrl_hiddenNone ((M Y R K class)) "xSet (pr R K) -> lrl_hidden M Y R K R K"
			'(Lsyl (!! lpiLeaf y1 i1 (Lsyl (bi2i lrlHiddenAt) lrlHiddenNoneStep)) (iand Lid Lid)))
		(define bound (str "(((pNat u /\\ lrn_symbol Y w d) /\\ " words ") /\\ q = pAdd u u20)"))
		(theorem F lrlHiddenMoreStep ((M Y R K class) (u j w d k n q x z y i set))
			(str "((((" bound #" /\ x = pr u (yb_set j d (pr k n))) /\ z = pr u (yb_set j d (pr k n))) /\ y = pr q j) /\ x es. i) /\ z es. i -> lrlHiddenEdge M Y R K i y")
			'(:steps (by decide lrn_symbol blv_word (same lrlSymbolC lrlWordAtC))))
		(theorem F lrlHiddenMore ((M Y R K class) (u j w d k n q set)) (str bound #" /\ lrl_hidden M Y R K u (yb_set j d (pr k n)) -> lrl_hidden M Y R K q j")
			(close-1 'lrlHiddenAt 'lrlHiddenMoreStep '(q . j) 'anl 'anr))
		(theorem F lrlHiddenC ((M Y R K U J V L class)) #"U = V /\ J = L -> (lrl_hidden M Y R K U J <-> lrl_hidden M Y R K V L)" (proof (by congr)))
		(theorem F pub lrl_hiddenMore ((M Y R K class) (u j w d k n set))
			(str #"(lrl_hidden M Y R K u (yb_set j d (pr k n)) /\ (pNat u /\ lrn_symbol Y w d)) /\ " words " -> lrl_hidden M Y R K (pAdd u u20) j")
			`(!! opsUse q (La1i blm_addSet) (mpbid (Lsyl lrlHiddenC (iand anr ,refl)) (Lsyl lrlHiddenMore (iand (iand (iand ,(down '(Lsyl anr anl)) ,(down 'anr)) anr) ,(down '(Lsyl anl anl)))))))

		# -- The way back
		(theorem F lrlDerivedAs ((R X class) (j set) (bound z set) (h "xSet X")) #"A. z (z es. j -> sx_ind R z) /\ X e. j -> sx_ind R X"
			`(!! opsUse w (La1i h) (mpbid (Lsyl lrlRuleAtC anr) (Lmpd
				(Lsyl (bi1i mMember) (Lsyl sx_elAt (mpbird (Lsyl lrlMemberC anr) ,(down 'anr)))) (Lsyl lrlDerivedOne ,(down 'anl))))))
		(def F local lrlUnbound ((M Y R K U J class) (dummy v w d k n set)) wff
			(flat #"E. v E. w E. d E. k E. n ((U = pAdd v u20 /\ (pNat v /\ lrn_symbol Y w d)) /\
				((blv_word M v mz w /\ (blv_word M v u1 k /\ blv_word M v u2 n)) /\ lrl_hidden M Y R K v (yb_set J d (pr k n))))"))
		(theorem F lrlHiddenSetC ((M Y R K V J L D P class)) "J = L -> (lrl_hidden M Y R K V (yb_set J D P) <-> lrl_hidden M Y R K V (yb_set L D P))" (proof (by congr)))
		(define hidden-set '(xSetP xSetS (smSetSet xSetS (xSetP xSetS (xSetP xSetS xSetS)))))
		(theorem F lrlHiddenOut ((M Y class) (r q u j set)) #"lrl_hidden M Y r q u j /\ ~ u = r -> lrlUnbound M Y r q u j"
			`(Lmpd anr (Lsyl (!! srdInv y1 i1 z1 lrlHiddenMono
				,(open `(Lsyl (bi1i lrlHiddenAt) ,(snd 'anl))
					(list '() `(exp (sylc absurd anr ,(down (fst `(xInjD xSetS xSetS xSetS xSetS ,(tr (sym (snd 'anl)) 'anr)))))))
					(list '(u1 j1 w1 d1 k1 n1) (let* ((is `(xInjD xSetS xSetS blm_addSet xSetS ,(tr (sym (down 'anr)) (snd 'anr)))) (had (snd (fst 'anr))))
						`(exp ,(down (ex '(u1 w1 d1 k1 n1) `(iand (iand ,(fst is) ,(fst had)) (iand ,(snd had)
							(mpbird (Lsyl lrlHiddenSetC ,(snd is))
								(Lsyl (!! lrlDerivedAs z1 ,hidden-set) (iand ,(down (fst 'anl)) ,(fst (fst 'anr))))))))))))))
				anl)))
		(theorem F pub lrl_hiddenLess ((M Y class) (r q u j set) (bound v w d k n set))
			(flat #"lrl_hidden M Y r q u j /\ ~ u = r -> E. v E. w E. d E. k E. n ((u = pAdd v u20 /\ (pNat v /\ lrn_symbol Y w d)) /\
				((blv_word M v mz w /\ (blv_word M v u1 k /\ blv_word M v u2 n)) /\ lrl_hidden M Y r q v (yb_set j d (pr k n))))") 'lrlHiddenOut)

		# -- What lies apart from a change stays, for all of the list between A and E
		(def F local lrlApartTo ((D M N A E P class)) wff #"(blm_same D M N /\ blm_far D (blm_span A E)) /\ (pNat E /\ ~ paLT E P)")
		(theorem F lrlFourthEnds ((E P J class)) #"((pNat E /\ pNat P) /\ pNat J) /\ (~ paLT E (pAdd P u20) /\ paLT J u4) -> ~ paLT E (pAdd (pAdd P (pMul u8 J)) u8)"
			(proof (by lia :cert ((0 1) (1 8)))))
		(theorem F lrlUndoneMore ((P B Q class)) #"((pNat P /\ pNat B) /\ ~ paLT P B) /\ Q = pAdd P u20 -> ~ paLT Q B" (proof (by lia :cert ((1 1) (0 -1)))))
		(theorem F lrlUndoneLess ((P E Q class)) #"((pNat P /\ pNat E) /\ Q = pAdd P u20) /\ ~ paLT E Q -> ~ paLT E P" (proof (by lia :cert ((0 -1) (1 1)))))
		(theorem F lrlUndoneNat ((P Q class)) #"pNat P /\ Q = pAdd P u20 -> pNat Q" `(mpbird (Lsyl bNatCong anr) (sylc pAddNat anl (La1i ,(nat 32)))))
		(theorem F lrlAboveBoth ((P Q R class)) #"((pNat P /\ pNat Q) /\ pNat R) /\ (~ paLT P Q /\ ~ paLT Q R) -> ~ paLT P R" (proof (by lia :cert ((1 1) (0 1)))))
		(define ends #"((pNat A /\ pNat E) /\ (pNat p /\ (~ paLT p A /\ ~ paLT E (pAdd p u20))))")
		(theorem F lrlApartWord ((D M N A E J class) (p v set) (hj "pNat J") (hl "paLT J u4")) (str #"(blm_same D M N /\ blm_far D (blm_span A E)) /\ " ends " -> blv_word M p J v -> blv_word N p J v")
			(let* ((b (fst (fst 'anr))) (e (snd (fst 'anr))) (p (fst (snd 'anr))) (at `(sylc pAddNat ,p (La1i (ax_mp hj (ax_mp ,(nat 8) pMulNat))))) (j '(La1i hj)))
				`(Lsyl (blm_sameLoad blm_addSet xSetS) (iand ,(fst 'anl) (iand ,at (Lsyl blm_farClear (iand ,(snd 'anl) (iand ,at
					(Lsyl blm_underEnds (iand (iand (iand ,at (sylc pAddNat ,at (La1i ,(nat 8)))) (iand ,b ,e))
						(iand (Lsyl lrlWordStarts (iand (iand (iand ,b ,p) ,j) ,(fst (snd (snd 'anr)))))
							(Lsyl lrlFourthEnds (iand (iand (iand ,e ,p) ,j) (iand ,(snd (snd (snd 'anr))) (La1i hl)))))))))))))))
		(def F local lrlHidFar ((D M N S A E R K U J class)) wff
			#"(pNat A /\ (pNat R /\ ~ paLT R A)) -> (pNat U /\ ~ paLT U R) /\ (lrlApartTo D M N A E U -> lrl_hidden N S R K U J)")
		(theorem F lrlHidFarC ((D M N S A E R K U J V L class)) #"U = V /\ J = L -> (lrlHidFar D M N S A E R K U J <-> lrlHidFar D M N S A E R K V L)" (proof (by congr)))
		(theorem F lrlHidFarNone ((D M N S A E class) (r k y set)) "y = pr r k -> lrlHidFar D M N S A E r k r k"
			`(exp (iand (iand ,(fst (snd 'anr)) (Lsyl lrlAboveSelf ,(fst (snd 'anr)))) (exp (La1i (ax_mp (xSetP xSetS xSetS) lrl_hiddenNone))))))
		(define bound-here #"(((pNat u /\ lrn_symbol S w d) /\ (blv_word M u mz w /\ (blv_word M u u1 l /\ blv_word M u u2 n))) /\ q = pAdd u u20)")
		(theorem F lrlHidFarMore ((D M N S A E class) (r k u j w d l n q set))
			(str bound-here #" /\ lrlHidFar D M N S A E r k u (yb_set j d (pr l n)) -> lrlHidFar D M N S A E r k q j")
			(let* ((here (λ (d) (downs d '(Lsyl anl (Lsyl anl anl))))) (nu (λ (d) (downs d (fst (fst (fst (fst 'anl))))))) (is (λ (d) (downs d (snd (fst 'anl)))))
					(ws (λ (d) (downs d (snd (fst (fst 'anl)))))) (sym-w (λ (d) (downs d (snd (fst (fst (fst 'anl)))))))
					(old (λ (d) (downs d `(Lmpd anr ,(snd 'anl))))) (na (λ (d) (downs d (fst 'anr)))) (nr (λ (d) (downs d (fst (snd 'anr))))) (above-a (λ (d) (downs d (snd (snd 'anr)))))
					(ne (fst (snd 'anr)))
					(moved (λ (j p) `(Lmpd ,p (Lsyl (lrlApartWord ,(nat j) ,(lt j 4)) (iand ,(fst 'anr) (iand (iand ,(na 1) ,ne) (iand ,(nu 1) (iand
						(Lsyl lrlAboveBoth (iand (iand (iand ,(nu 1) ,(nr 1)) ,(na 1)) (iand ,(snd (fst (old 1))) ,(above-a 1))))
						(Lsyl lrlAboveSame (iand ,(is 1) ,(snd (snd 'anr)))))))))))))
				`(exp (iand (iand (Lsyl lrlUndoneNat (iand ,(nu 0) ,(is 0))) (Lsyl lrlUndoneMore (iand (iand (iand ,(nu 0) ,(nr 0)) ,(snd (fst (old 0)))) ,(is 0))))
					(exp (Lsyl lrlHiddenMore (iand
						(iand (iand (iand ,(nu 1) ,(sym-w 1)) (iand ,(moved 0 (fst (ws 1))) (iand ,(moved 1 (fst (snd (ws 1)))) ,(moved 2 (snd (snd (ws 1))))))) ,(is 1))
						(Lmpd (iand ,(fst 'anr) (iand ,ne (Lsyl lrlUndoneLess (iand (iand (iand ,(nu 1) ,ne) ,(is 1)) ,(snd (snd 'anr)))))) ,(snd (old 1))))))))))
		(theorem F lrlHidFarPast ((D M N S A E class) (r k u j w d l n set))
			(flat #"((pNat u /\ lrn_symbol S w d) /\ (blv_word M u mz w /\ (blv_word M u u1 l /\ blv_word M u u2 n))) /\ lrlHidFar D M N S A E r k u (yb_set j d (pr l n)) ->
				lrlHidFar D M N S A E r k (pAdd u u20) j")
			`(!! opsUse q (La1i blm_addSet) (mpbid (Lsyl lrlHidFarC (iand anr ,refl)) (Lsyl lrlHidFarMore (iand (iand ,(down 'anl) anr) ,(down 'anr))))))
		(define hid-groups '((D M N S A E class) (r k set)))
		(define hid-tuple (λ (vs) (str "pr " (car vs) " " (cadr vs))))
		(define hid-claim (λ (vs) (str "lrlHidFar D M N S A E r k " (car vs) " " (cadr vs))))
		(define F (with-class F "lrlHids" hid-groups '(u j) hid-tuple '(u . j) hid-claim))
		(theorem F lrlHidsNext ((D M N S A E class) (r k u j d l n set)) "pr u (yb_set j d (pr l n)) e. lrlHidsAll D M N S A E r k -> lrlHidFar D M N S A E r k u (yb_set j d (pr l n))"
			`(!! opsUse q (La1i (smSetSet xSetS (xSetP xSetS (xSetP xSetS xSetS)))) (mpbid (Lsyl lrlHidFarC (iand ,refl anr))
				(Lsyl lrlHidsUse (mpbird (Lsyl lnInC (iand (sylc xPairEq ,refl anr) ,refl)) anl)))))
		(theorem F lrlSumSet ((A B class) (ha "xSet A") (hb "xSet B")) "xSet (pAdd A B)" 'blm_addSet)
		(theorem F lrlHidsStep((D M N S A E class) (r k i y u j set) (bound z set))
			#"(A. z (z es. i -> z ec. lrlHidsAll D M N S A E r k) /\ lrlHiddenEdge M S r k i y) /\ y = pr u j -> lrlHidFar D M N S A E r k u j"
			'(:steps (by decide lrlHidFar lrlHidsAll lrn_symbol blv_word lrlHidFarPast (through lrlHidsNext) (back lrlHidFarNone) (sets lrlSumSet) (same lrlHidFarC lrlSymbolC lrlWordAtC))))
		(define F (in-class F "lrlHids" hid-groups '(u j) hid-tuple hid-claim "lrl_hiddenRule M S r k" 'lrlHiddenAt))
		(define (in-list each p) `(Lmpd (iand ,(fst p) (iand ,(fst p) (Lsyl lrlAboveSelf ,(fst p)))) (Lsyl ,each ,(snd p))))
		(theorem F pub lrl_hiddenFrom ((M Y class) (r q u j set)) #"pNat r /\ lrl_hidden M Y r q u j -> pNat u /\ ~ paLT u r"
			(fst (in-list '(! lrlHidsEach mz M mz Y _ mz _ _ _ _) 'Lid)))
		(theorem F pub lrl_hiddenKept ((X M N Y class) (r q u j set)) #"(blm_same X M N /\ blm_far X (blm_span r u)) /\ (pNat r /\ lrl_hidden M Y r q u j) -> lrl_hidden N Y r q u j"
			(let ((nu (fst '(Lsyl lrl_hiddenFrom anr)))) `(Lmpd (iand anl (iand ,nu (Lsyl lrlAboveSelf ,nu))) ,(snd (in-list 'lrlHidsEach 'anr)))))

		# -- The scopes
		(theorem F lrlNamesAsC ((B L N S C K O T class)) #"B = C /\ (L = K /\ (N = O /\ S = T)) -> (lrl_names B L N S <-> lrl_names C K O T)" (proof (by congr)))
		(theorem F lrlHiddenAsC ((M Y R K U J Q L V I class)) #"R = Q /\ (K = L /\ (U = V /\ J = I)) -> (lrl_hidden M Y R K U J <-> lrl_hidden M Y Q L V I)" (proof (by congr)))
		(define opaque '(lrl_names lrl_hidden))
		(define F (ruled F "lrlScopes" '((M Y A class)) "lrlScopesEdge" "lrl_scopesRule" opaque '(lrlNamesAsC lrlHiddenAsC)
			'd1 'd2 'd3 'd4 'd5 'd6 'd7 'd8 'd9 'd10 'd11 'd12 'd13 'd14 'd15 'd16 'd17 'd18))
		(define edge '(:steps (by decide lrl_names lrl_hidden (sets lpqMsSet) (same lrlNamesAsC lrlHiddenAsC))))
		(define before " lrl_scoped s t u j e n c")
		(define scopes-before "lrl_scopes M Y A s t u j e n c")
		# the scopes that a side condition SIDE gives behind these: a tuple as the text OF
		(define (step side of) (str "((((" side " /\\ x =" before ") /\\ z =" before ") /\\ y = lrl_scoped " of ") /\\ x es. i) /\\ z es. i -> lrlScopesEdge M Y A i y"))
		(define (rule side of) (str side " /\\ " scopes-before " -> lrl_scopes M Y A " of))
		(define item-side #"(paLT w (Tb1 (Tb1 u2)) /\ ~ w = Tb1 u4)")
		(define item-of "(pr (lrl_todo w o f g k l m) s) (pr r t) u j e n c")
		(define rest-of "(pr (lrl_todo (Tb1 (Tb1 u2)) f mz mz mz mz mz) (pr (lrl_todo (Tb0 (Tb1 (Tb1 u1))) mz mz mz mz o mz) s)) t u j e n c")
		(define leave-side #"(lrl_hidden M Y u j v b /\ lrl_names b (ms e) m q)")
		(define leave-of "(pr (lrl_todo (Tb1 u4) mz mz mz mz u mz) s) (pr (lra_leave n c) t) v b (ms e) m q")
		(theorem F lrlScopesNoneStep ((M Y class) (a b y i set)) #"(pNat a /\ lrl_names b mz mz mz) /\ y = lrl_scoped mz mz a b mz mz mz -> lrlScopesEdge M Y a i y" edge)
		(theorem F lrlScopesNone ((M Y class) (a b set)) #"pNat a /\ lrl_names b mz mz mz -> lrl_scopes M Y a mz mz a b mz mz mz"
			(close-0 'lrlScopesAt 'lrlScopesNoneStep '(0 0 a b 0 0 . 0)))
		(theorem F lrlScopesItemStep ((M Y A class) (s t u j e n c w o f g k l m r x z y i set)) (step item-side item-of) edge)
		(theorem F lrlScopesItem ((M Y A class) (s t u j e n c w o f g k l m r set)) (rule item-side item-of)
			(close-1 'lrlScopesAt 'lrlScopesItemStep '(((w o f g k l . m) . s) (r . t) u j e n . c) 'anl 'anr))
		(theorem F lrlScopesRestStep ((M Y A class) (s t u j e n c f o x z y i set)) (step "mz = mz" rest-of) edge)
		(theorem F lrlScopesRest ((M Y A class) (s t u j e n c f o set)) (str scopes-before " -> lrl_scopes M Y A " rest-of)
			(close-1 'lrlScopesAt 'lrlScopesRestStep '(((11 f 0 0 0 0 . 0) (14 0 0 0 0 o . 0) . s) t u j e n . c) refl 'Lid))
		(theorem F lrlScopesLeaveStep ((M Y A class) (s t u j e n c v b m q x z y i set)) (step leave-side leave-of) edge)
		(theorem F lrlScopesLeave ((M Y A class) (s t u j e n c v b m q set)) (rule leave-side leave-of)
			(close-1 'lrlScopesAt 'lrlScopesLeaveStep `(((9 0 0 0 0 u . 0) . s) ((6 n . c) . t) v b ,(the 'level 'smMsSet) m . q) 'anl 'anr))

		(def F local lrlScopeFar ((D M N S A E P I U J L O Z class)) wff
			#"((pNat A /\ pNat U) /\ ~ paLT U A) /\ (lrlApartTo D M N A E U -> lrl_scopes N S A P I U J L O Z)")
		(theorem F lrlScopeFarC ((D M N S A E P I U J L O Z Q K V H F R X class))
			#"P = Q /\ (I = K /\ (U = V /\ (J = H /\ (L = F /\ (O = R /\ Z = X))))) -> (lrlScopeFar D M N S A E P I U J L O Z <-> lrlScopeFar D M N S A E Q K V H F R X)" (proof (by congr)))
		(define far "lrlScopeFar D M N S A E ")
		(define far-before (str far "s t u j e n c"))
		(theorem F lrlScopesNoneC ((M Y A B class) (b set)) "A = B -> (lrl_scopes M Y A mz mz A b mz mz mz <-> lrl_scopes M Y B mz mz B b mz mz mz)" (proof (by congr)))
		(theorem F lrlFarScopeNone ((D M N S A E class) (b set)) (str #"pNat A /\ lrl_names b mz mz mz -> " far "mz mz A b mz mz mz")
			`(iand (iand (iand anl anl) (Lsyl lrlAboveSelf anl)) (exp (Lsyl (!! opsUse a (Lsyl blr_natSet anl)
				(mpbid (Lsyl lrlScopesNoneC anr) (Lsyl lrlScopesNone (iand (mpbird (Lsyl bNatCong anr) ,(down 'anl)) ,(down 'anr))))) anl))))
		(theorem F lrlFarScopeItem ((D M N S A E class) (s t u j e n c w o f g k l m r set)) (str item-side " /\\ " far-before " -> " far item-of)
			`(iand ,(fst 'anr) (exp (Lsyl lrlScopesItem (iand ,(down 'anl) (Lmpd anr ,(down (snd 'anr))))))))
		(theorem F lrlFarScopeRest ((D M N S A E class) (s t u j e n c f o set)) (str far-before " -> " far rest-of) '(iand anl (exp (Lsyl lrlScopesRest (Lmpd anr (Lsyl anr anl))))))
		(theorem F lrlFarScopeLeave ((D M N S A E class) (s t u j e n c v b m q set))
			(str #"(lrl_hidden M S u j v b /\ lrl_names b (ms e) m q) /\ " far-before " -> " far leave-of)
			(let* ((na (fst (fst (fst 'anr)))) (nu (snd (fst (fst 'anr)))) (above (snd (fst 'anr)))
					(list-of `(Lmpd (iand ,na (iand ,nu ,above)) (Lsyl (! lrlHidsEach D M N _ _ E _ _ _ _) ,(fst 'anl)))) (nv (fst (fst list-of))) (over (snd (fst list-of)))
					(ne (fst (snd 'anr))) (upto (snd (snd 'anr))))
				`(iand (iand (iand ,na ,nv) (Lsyl lrlAboveBoth (iand (iand (iand ,nv ,nu) ,na) (iand ,over ,above))))
					(exp (Lsyl lrlScopesLeave (iand (iand (Lmpd anr ,(down (snd list-of))) ,(down (snd 'anl)))
						(Lmpd (iand ,(fst 'anr) (iand ,ne (Lsyl lrlAboveBoth (iand (iand (iand ,ne ,(down nv)) ,(down nu)) (iand ,upto ,(down over)))))) ,(down (snd 'anr)))))))))
		(define scope-groups '((D M N S E class) (a set)))
		(define scope-tuple (λ (vs) (str "lrl_scoped" (foldr (λ (v s) (str " " v s)) "" vs))))
		(define far-of "lrlScopeFar D M N S a E")
		(define scope-claim (λ (vs) (str far-of (foldr (λ (v s) (str " " v s)) "" vs))))
		(define F (with-class F "lrlScoped" scope-groups '(s t u j e n c) scope-tuple '(s t u j e n . c) scope-claim))
		(theorem F lrlScopedStep ((D M N S E class) (a i y s t u j e n c set) (bound z set))
			(str #"(A. z (z es. i -> z ec. lrlScopedAll D M N S E a) /\ lrlScopesEdge M S a i y) /\ y =" before " -> " far-of " s t u j e n c")
			'(:steps (by decide lrlScopeFar lrlScopedAll lrl_names lrl_hidden lrlFarScopeLeave (through lrlScopedUse) (back lrlFarScopeNone lrlFarScopeItem lrlFarScopeRest)
				(sets lpqMsSet) (same lrlScopeFarC lrlNamesAsC lrlHiddenAsC))))
		(define F (in-class F "lrlScoped" scope-groups '(s t u j e n c) scope-tuple scope-claim "lrl_scopesRule M S a" 'lrlScopesAt))
		(theorem F lrlScopesFromC ((M Y A B S I U J E N Z class)) "A = B -> (lrl_scopes M Y A S I U J E N Z <-> lrl_scopes M Y B S I U J E N Z)" (proof (by congr)))
		(theorem F lrlScopeFarOf ((D M N S A B E P I U J L O Z class)) "A = B -> (lrlScopeFar D M N S A E P I U J L O Z <-> lrlScopeFar D M N S B E P I U J L O Z)" (proof (by congr)))
		(theorem F lrlScopesAre ((D M N S A E class) (s t u j e n c set) (h "xSet A")) (str "lrl_scopes M S A s t u j e n c -> " far-before)
			'(!! opsUse a (La1i h) (mpbid (Lsyl lrlScopeFarOf anr) (Lsyl lrlScopedEach (mpbird (Lsyl lrlScopesFromC anr) anl)))))
		(theorem F pub lrl_scopesFrom ((M Y A class) (s i u j e n z set) (hA "xSet A")) #"lrl_scopes M Y A s i u j e n z -> (pNat A /\ pNat u) /\ ~ paLT u A"
			'(Lsyl anl (! lrlScopesAre mz M mz Y A mz _ _ _ _ _ _ _ hA)))
		(theorem F pub lrl_scopesKept ((X M N Y A class) (s i u j e n z set) (hA "xSet A"))
			#"(blm_same X M N /\ blm_far X (blm_span A u)) /\ lrl_scopes M Y A s i u j e n z -> lrl_scopes N Y A s i u j e n z"
			(let ((nu (snd (fst '(Lsyl (lrl_scopesFrom hA) anr))))) `(Lmpd (iand anl (iand ,nu (Lsyl lrlAboveSelf ,nu))) (Lsyl anr (Lsyl (lrlScopesAre hA) anr)))))
	))
