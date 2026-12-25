# The end of a sign, a number, a word and a string: the machine has the datum of the new leaf
(define-library (frontend lisp reader proof ends)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source machine) flat)
		(prefix (only (frontend lisp reader proof leaves) F) frontend/lisp/reader/proof/leaves:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/ends"))
		(import-unit F frontend/lisp/reader/proof/leaves:F)
		(define nil-set (tset '(0 . 0)))
		(define (pair p q) `(sylc xPairEq ,p ,q))
		(define (tagged n x) `(xSetP ,(num-set n) ,x))
		(define give-set (λ (v) (tagged 23 v)))
		(define turn-set (λ (a b w) (tagged 22 `(xSetP (xSetP ,a ,b) ,w))))

		# -- A number and its sign
		(def F local lrnNumbered ((S N class) (dummy d set)) wff #"E. d lr_number S N d")
		(theorem F lrnNumberPut ((S N D class) (hd #"xSet D")) #"lr_number S N D -> lrnNumbered S N"
			`(!! xPut d1 hd (mpbird (Lsyl lhtNumC (iand ,refl (iand ,refl anr))) anl)))
		# X is a number, and of the 2 sides of a difference the one that E says is it with X behind it
		(define (difference x nats side e)
			(let ((is (sym (tr 'anr (down (snd 'anr))))))
				`(iand ,nats ,(open x (list '(m1) `(!! xPut n1 xSetS (iand (mpbird (Lsyl opsFiniteEq (Lsyl (bi1i mSetEq) anr)) ,(down (fst 'anr)))
					,(list side `(iand ,(pair refl is) ,(tr (downs 2 e) `(Lsyl Taddeq2 ,(if (eq? side 'orld) is `(Lsyl Tsuceq ,is)))))))))))))
		(define zero `(La1i ,(nat 0)))
		(theorem F lrnZeroAdd ((K class)) #"pNat K -> K = pAdd mz K" (proof (by lia)))
		(theorem F lrnZeroZero ((K class)) #"K = mz -> mz = pAdd K mz" (proof (by lia :cert ((0 -1)))))
		(theorem F lrnPlusNumber ((s k set)) #"~ s = sxt_minus /\ pNat k -> lr_number s k (lp_nat k)"
			`(orrd (iand anl ,(difference 'anr `(iand anr ,zero) 'orld '(Lsyl lrnZeroAdd anr)))))
		(theorem F lrnMinusZero ((s k set)) #"(s = sxt_minus /\ pNat k) /\ k = mz -> lr_number s k (lp_nat mz)"
			`(orld (iand ,(fst 'anl) ,(difference zero `(iand ,zero ,(snd 'anl)) 'orld '(Lsyl lrnZeroZero anr)))))
		(theorem F lrnMinusMore ((s k m set)) #"(s = sxt_minus /\ pNat k) /\ (pNat m /\ k = ms m) -> lr_number s k (lp_neg m)"
			`(orld (iand ,(fst 'anl) ,(difference (fst 'anr) `(iand ,zero ,(snd 'anl)) 'orrd (tr (snd 'anr) `(Lsyl lrnZeroAdd (Lsyl pSuccNat ,(fst 'anr))))))))
		(theorem F pub lrn_numbered ((bound d m set) (s n set)) #"pNat n -> E. d lr_number s n d"
			(cases* '(La1i em)
				(cases* '(La1i em)
					`(Lsyl (lrnNumberPut ,(tset '(8 . 0))) (Lsyl lrnMinusZero (iand (iand ,(snd (up 1)) ,(fst (up 1))) anr)))
					(open `(sylc (!! rec_pdNz x1 y1 m) ,(down 'anl) anr) (list '(m)
						`(Lsyl (lrnNumberPut ,(tset '(9 . m))) (Lsyl lrnMinusMore (iand (iand ,(snd (up 2)) ,(fst (up 2))) anr))))))
				`(Lsyl (lrnNumberPut ,(tset '(8 . n))) (Lsyl lrnPlusNumber (iand anr anl)))))

		# -- The words of `in-word`
		(theorem F lrnNotHash () #"~ lr_inner sxt_hash" (proof (by ground)))
		(theorem F lrnPlainPart ((L C R class) (hc #"xSet C") (hr #"xSet R")) #"lrn_plain L /\ L = lm_pair (lp_nat C) R -> lrn_letterly C /\ lrn_plain R"
			(let ((of `(Lsyl lrn_plainOf (mpbid (Lsyl lrnPlainC ,(tr (snd (up 2)) `(Lsyl lrnPairC (iand ,(sym (at 2 1)) ,(sym (at 2 2)))))) ,(fst (up 2))))))
				`(!! opsUse c (La1i hc) (!! opsUse r (La1i hr)
					(iand (mpbid (Lsyl lrnLetterlyC ,(at 2 1)) ,(fst of)) (mpbid (Lsyl lrnPlainC ,(at 2 2)) ,(snd of)))))))
		(theorem F lrnPlainHash ((L C class) (hc #"xSet C")) #"lrn_plain L /\ L = lp_c2 C sxt_hash lm_nil -> ~ L = L"
			`(sylc absurd (La1i lrnNotHash) ,(fst (fst `(Lsyl (lrnPlainPart ,(num-set 35) ,nil-set) (iand ,(snd `(lrnPlainPart hc ,(tset '(2 (8 . 35) 0 . 0)))) ,refl))))))
		(theorem F lrnPlainPoint ((L R class) (hr #"xSet R")) #"lrn_plain L /\ L = lp_c lr_point R -> ~ L = L"
			`(sylc absurd ,(snd (fst `(lrnPlainPart ,(num-set 46) hr))) ,refl))
		(theorem F lrnPlainPointed ((l set)) #"lrn_plain l /\ lr_pointed l -> ~ l = l"
			(open 'anr
				(list '(s) `(Lsyl (lrnPlainPoint ,(tset '(2 (8 . s) 0 . 0))) (iand ,(fst (up 1)) ,(fst 'anr))))
				(list '(s a b c) `(Lsyl (lrnPlainPoint ,(tset '(2 (8 . c) 2 (8 . b) 2 (8 . a) 2 (8 . s) 0 . 0))) (iand ,(fst (up 1)) ,(fst 'anr))))))
		(theorem F lrnNotOf ((p q wff) (X class) (h #"p /\ q -> ~ X = X")) #"p -> ~ q" (cases* '(La1i em) `(sylc absurd h ,refl) 'anr))
		(theorem F pub lrn_plainNames ((l set)) #"lrn_plain l -> (~ l = lrn_true /\ ~ l = lrn_false) /\ ~ lr_pointed l"
			`(iand (iand (lrnNotOf (lrnPlainHash ,(num-set 116))) (lrnNotOf (lrnPlainHash ,(num-set 102)))) (lrnNotOf lrnPlainPointed)))

		# -- The datum of a leaf, and the run to it
		(theorem F lrnNamedPut ((L D B class) (hb #"xSet B")) #"(~ L = lrn_true /\ ~ L = lrn_false) /\ (lrn_onto L lm_nil B /\ D = lp_sym B) -> lrn_named L D"
			`(orrd (iand anl (!! xPut b1 hb (iand (mpbird (Lsyl lrnOntoC (iand ,refl (iand ,refl anr))) ,(fst (snd 'anl))) ,(tr (snd (snd 'anl)) (pair refl (sym 'anr))))))))
		(theorem F lrnNamedC ((L D K E class)) #"L = K /\ D = E -> (lrn_named L D <-> lrn_named K E)" (proof (by congr)))
		(theorem F lrnWordInC ((Y W V X class)) #"W = X -> (pr W V e. Y <-> pr X V e. Y)" (proof (by congr)))
		(theorem F lrnSymbolPut ((Y V D W L class) (hw #"xSet W") (hl #"xSet L")) #"(pr W V e. Y /\ lrn_spells mz W L) /\ lrn_named L D -> lrn_symbol Y V D"
			`(!! xPut w1 hw (!! xPut l1 hl (iand (iand (mpbird (Lsyl lrnWordInC ,(at 2 1)) ,(fst (fst (up 2))))
					(mpbird (Lsyl lrnSpellsC (iand ,(at 2 1) ,(at 2 2))) ,(snd (fst (up 2)))))
				(mpbird (Lsyl lrnNamedC (iand ,(at 2 2) ,refl)) ,(snd (up 2)))))))
		(def F local lrnStopAt ((Y T C M J K V Q D class)) wff #"lrn_leafy Y T K V Q D /\ lrn_goHeld C M J (lr_give D) J")
		(def F local lrnStop ((Y T C M J K V Q class) (dummy d set)) wff #"E. d lrnStopAt Y T C M J K V Q d")
		(theorem F lrnStopAtC ((Y T C M J K V Q D E class)) #"D = E -> (lrnStopAt Y T C M J K V Q D <-> lrnStopAt Y T C M J K V Q E)" (proof (by congr)))
		(theorem F lrnStopPut ((Y T C M J K V Q D class) (hd #"xSet D")) #"lrnStopAt Y T C M J K V Q D -> lrnStop Y T C M J K V Q"
			'(!! xPut d1 hd (mpbird (Lsyl lrnStopAtC anr) anl)))
		(define here #"((paLT c u80 /\ ~ lr_inner c) /\ ")
		(define ascii (fst (fst 'anl)))
		(define not-inner (snd (fst 'anl)))
		(define (held m n end) `(!! lrnGoHeldAll y1 (Lsyl (!! lhtStays r1 xSetS ,m xSetS ,n xSetS) (iand ,ascii ,end))))
		(theorem F lrnOneOnto ((s set)) #"lrn_onto (lp_c s lm_nil) lm_nil (lp_c s lm_nil)"
			`(ax_mp tru (!! opsUse d (La1i ,nil-set) (!! opsUse t (La1i ,(tset '(2 (8 . s) 0 . 0))) (!! opsUse a (La1i ,nil-set)
				(mpbid (Lsyl lrnOntoC (iand ,(pair refl (pair refl (at 3 3))) (iand ,(at 3 1) ,(at 3 2)))) (Lsyl lrnNatMore
					(mpbird (Lsyl lrnOntoC (iand ,(at 3 3) (iand ,(tr (pair refl (pair refl (at 3 1))) (sym (at 3 2))) ,refl))) (La1i lrn_ontoNil)))))))))
		(theorem F lrnSignTrue ((s set)) #"lp_c s lm_nil = lrn_true -> ~ s = s" (proof (by decide)))
		(theorem F lrnSignFalse ((s set)) #"lp_c s lm_nil = lrn_false -> ~ s = s" (proof (by decide)))
		(theorem F lrnEndsSign ((Y T class) (c s w v q k set))
			(str here #"(s = sxt_plus \/ s = sxt_minus)) /\ (pr w v e. Y /\ lrn_spells mz w (lp_c s lm_nil)) -> lrnStop Y T c (lr_sign s) k mz v q")
			`(Lsyl (lrnStopPut ,(tset '(10 2 (8 . s) 0 . 0))) (iand
				(orld (iand ,refl (Lsyl (lrnSymbolPut xSetS ,(tset '(2 (8 . s) 0 . 0))) (iand anr (Lsyl (lrnNamedPut ,(tset '(2 (8 . s) 0 . 0))) (iand
					(La1i (iani (ax_mp tru (lrnNotOf (Lsyl lrnSignTrue anr))) (ax_mp tru (lrnNotOf (Lsyl lrnSignFalse anr))))) (iand (La1i lrnOneOnto) ,refl)))))))
				,(held (tagged 1 'xSetS) (give-set (tset '(10 2 (8 . s) 0 . 0))) `(Lsyl (lhtEndSign xSetS) (iand ,not-inner (La1i tru)))))))
		(theorem F lrnIntegerC ((S N V D R M class)) #"S = R /\ N = M -> ((pNat N /\ lrn_wordOf S N V) /\ lr_number S N D <-> (pNat M /\ lrn_wordOf R M V) /\ lr_number R M D)" (proof (by congr)))
		(theorem F lrnIntegerPut ((V D class) (s n set)) #"(pNat n /\ lrn_wordOf s n V) /\ lr_number s n D -> lrn_integer V D"
			`(!! xPut s1 xSetS (!! xPut n1 xSetS (mpbird (Lsyl lrnIntegerC (iand ,(at 2 1) ,(at 2 2))) ,(up 2)))))
		(theorem F lrnSpellsFromC ((A B W L class)) #"A = B -> (lrn_spells A W L <-> lrn_spells B W L)" (proof (by congr)))
		(theorem F lrnRootOctets ((w l set)) #"lrn_spells mz w l -> lrn_each l"
			`(!! opsUse a (La1i ,(num-set 0)) (Lsyl lrn_spellsOctets (mpbird (Lsyl lrnSpellsFromC anr) anl))))
		(theorem F lrnEndsNumber ((Y T class) (c s n v q k set) (bound d m set))
			(str here #"pNat n) /\ lrn_wordOf s n v -> lrnStop Y T c (lr_num s n) k u1 v q")
			(open `(Lsyl (!! lrn_numbered d m) ,(snd 'anl)) (list '(d)
				`(Lsyl (lrnStopPut xSetS) (iand
					(orrd (orld (iand ,refl (Lsyl lrnIntegerPut (iand (iand ,(down (snd 'anl)) ,(down 'anr)) anr)))))
					(!! lrnGoHeldAll y1 (Lsyl (!! lhtStays r1 xSetS ,(tagged 2 '(xSetP xSetS xSetS)) xSetS ,(give-set 'xSetS) xSetS)
						(iand ,(down ascii) (Lsyl (lhtEndNumber xSetS xSetS xSetS) (iand ,(down not-inner) anr))))))))))
		(theorem F lrnDecodesC ((L K M class)) #"L = K -> (lp_decodes L M <-> lp_decodes K M)" (proof (by congr)))
		(theorem F lrnUtf8C ((A B class)) #"A = B -> lp_utf8 A = lp_utf8 B" (proof (by congr)))
		(theorem F lrnMadeSymbol ((t set)) #"lr_made lr_bar t (lp_sym t)" (with-dummies (o1 s1) `(ax_mp tru (orld (orrd (iand ,refl ,refl))))))
		(theorem F lrnMadeString ((t s set)) #"lp_octets t s /\ lp_decodes t t -> lr_made lr_double t (lp_utf8 s)"
			`(orrd (orrd (!! xPut o1 xSetS (!! xPut s1 xSetS (iand (mpbird (Lsyl lhoOctetsC (iand ,(at 2 1) ,(at 2 2))) ,(fst (up 2)))
				(orld (iand ,refl (iand (mpbird (Lsyl lrnDecodesC ,(at 2 1)) ,(snd (up 2))) (Lsyl lrnUtf8C ,(sym (at 2 2))))))))))))
		(theorem F lrnEndsWord ((Y T class) (c w v l q k set) (bound t set))
			(str here #"(lrn_plain l /\ ~ lr_unit l)) /\ (pr w v e. Y /\ lrn_spells mz w l) -> lrnStop Y T c (lr_word l) k mz v q")
			(let ((plain '(Lsyl lrn_plainNames (Lsyl anl (Lsyl anr (Lsyl anl anl))))))
				(open `(!! opsUse d1 (La1i ,nil-set) (mpbid (Lsyl lrnTurnedToC anr) (Lsyl (!! lrn_turned t) (Lsyl lrnRootOctets ,(down (snd 'anr)))))) (list '(t)
					`(Lsyl (lrnStopPut (xSetP ,(num-set 10) xSetS)) (iand
						(orld (iand ,refl (Lsyl (lrnSymbolPut xSetS xSetS) (iand ,(down 'anr) (Lsyl (lrnNamedPut xSetS) (iand ,(fst plain) (iand anr ,refl)))))))
						(!! lrnGoHeldAll y1 (Lsyl (!! lhtHeldHeld r1) (iand
							(Lsyl (!! lhtStays r1 xSetS ,(tagged 5 'xSetS) xSetS ,(turn-set 'xSetS nil-set (num-set 124)) xSetS)
								(iand ,(down ascii) (Lsyl (lhtEndWord xSetS) (iand ,(down not-inner) ,(down (snd (snd 'anl)))))))
							(Lsyl (!! lhtRunHeld r1 xSetS) (Lsyl (lrnTurnRun ,nil-set ,(num-set 124) (xSetP ,(num-set 10) xSetS)) (iand anr (La1i lrnMadeSymbol)))))))))))))

		# -- A string
		(def F local lrnTextStop ((T C L V Q K D class)) wff #"lrn_string T V Q D /\ lrn_goPath C (lr_text lr_double L) K (lr_give D) K")
		(theorem F lrnTextStopC ((T C L V Q K D E class)) #"D = E -> (lrnTextStop T C L V Q K D <-> lrnTextStop T C L V Q K E)" (proof (by congr)))
		(theorem F lrnStretchC ((T Q N L P class)) #"Q = P -> (lrn_stretch T Q N L <-> lrn_stretch T P N L)" (proof (by congr)))
		(theorem F lrnStretchGood ((T class) (q n l t set)) #"lrn_stretch T (ms q) n l /\ lrn_onto l lm_nil t -> lrn_each l /\ lp_decodes t t"
			(let ((is `(mpbird (Lsyl lrnStretchC anr) ,(fst (up 1)))))
				`(!! opsUse p (La1i lrnSuccSet) (iand (Lsyl lrn_stretchEach ,is) (Lsyl lrn_stretchDecodes (iand ,is ,(snd (up 1))))))))
		(theorem F lrnStretchTurned ((T class) (q n l set) (bound t set)) #"lrn_stretch T (ms q) n l -> E. t lrn_onto l lm_nil t"
			`(!! opsUse p (La1i lrnSuccSet) (!! opsUse d (La1i ,nil-set) (mpbid (Lsyl lrnTurnedToC anr) (Lsyl (!! lrn_turned t)
				(Lsyl lrn_stretchEach (mpbird (Lsyl lrnStretchC ,(at 2 1)) ,(up 2))))))))
		(theorem F lrnStringC ((T Q N L K B D S R class)) (flat #"L = K /\ (B = D /\ S = R) ->
			((lrn_stretch T Q N L /\ lrn_onto L lm_nil B) /\ lp_octets B S <-> (lrn_stretch T Q N K /\ lrn_onto K lm_nil D) /\ lp_octets D R)") (proof (by congr)))
		(theorem F lrnStringPut ((T Q N class) (l b s set)) #"(lrn_stretch T (ms Q) N l /\ lrn_onto l lm_nil b) /\ lp_octets b s -> lrn_string T N Q (lp_utf8 s)"
			`(!! xPut l1 xSetS (!! xPut b1 xSetS (!! xPut s1 xSetS (iand
				(mpbird (Lsyl lrnStringC (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))) ,(up 3)) (Lsyl lrnUtf8C ,(sym (at 3 3))))))))
		(theorem F lrnEndsString ((T class) (c l n q k set) (bound t s d set)) #"c = lr_double /\ lrn_stretch T (ms q) n l -> E. d lrnTextStop T c l n q k d"
			(let ((good '(Lsyl lrnStretchGood (iand (Lsyl anr anl) anr))) (utf8 (tset '(11 (10 2 (8 . 117) 2 (8 . 116) 2 (8 . 102) 2 (8 . 56) 0 . 0) 4 . s))))
				(open '(Lsyl (!! lrnStretchTurned t) anr) (list '(t)
					(open `(Lsyl (!! lrnOctetsPlain s) (iand anr ,(fst good))) (list '(s)
						`(!! xPut d ,utf8 (mpbird (Lsyl lrnTextStopC anr) (Lsyl (iand
							(Lsyl lrnStringPut (iand (iand ,(downs 2 'anr) ,(down 'anr)) anr))
							(!! lrnGoPathAll y1 (Lsyl (!! lhtPathRun r1) (iand
								(Lsyl (!! lhtTakes r1 xSetS ,(tagged 11 `(xSetP ,(num-set 34) xSetS)) xSetS ,(turn-set 'xSetS nil-set (num-set 34)) xSetS)
									(iand (mpbird (Lsyl lhtLtC ,(downs 2 'anl)) (La1i ,(lt 34 128))) (Lsyl (lhtTextEnd xSetS) ,(downs 2 'anl))))
								(Lsyl (lrnTurnRun ,nil-set ,(num-set 34) ,utf8) (iand ,(down 'anr) (Lsyl lrnMadeString (iand anr ,(down (snd good)))))))))) anl)))))))))
))
