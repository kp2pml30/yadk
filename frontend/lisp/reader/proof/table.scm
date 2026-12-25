# What the machine does for each row of the token and each class of the octet
(define-library (frontend lisp reader proof table)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend lisp push letters) number)
		(only (frontend lisp reader proof classes) kind-text)
		(prefix (only (frontend lisp reader proof token) F) frontend/lisp/reader/proof/token:)
		(prefix (only (logic nat peano ops addend) F) logic/nat/peano/ops/addend:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/table"))
		(import-unit F frontend/lisp/reader/proof/token:F)
		(import-unit F logic/nat/peano/ops/addend:F)
		(define (pair p q) `(sylc xPairEq ,p ,q))
		(define (cat . xs) (string->symbol (foldr (λ (x s) (str x s)) "" xs)))
		(define nil-set (tset '(0 . 0)))
		(define none-set (num-set 0))
		(define (tagged n x) `(xSetP ,(num-set n) ,x))
		(define (text-set l) (tagged 11 `(xSetP ,(num-set 34) ,l)))

		# -- What a class says
		(define classes '((((0 . 1) . (2 . 3)) . ((4 . 5) . (6 . 7))) . ((8 . 9) . (10 . 11))))
		(define (out-of n t p)
			(if (pair? t) (cases* p (out-of n (car t) 'anr) (out-of n (cdr t) 'anr))
				(if (= t n) `(Lsyl anr ,p) `(sylc absurd (La1i ,(ne n t)) (Lsyl anl ,p)))))
		(define F
			(fold (λ (u n) (add-theorem u (cat "lrnClassOf" n) '((C class)) (str "lrn_class C " (number n) " -> " (kind-text n)) (out-of n classes 'Lid)))
				F (iota 0 1 12)))
		(define (kind n p) `(Lsyl ,(cat "lrnClassOf" n) ,p))
		(define (ends-by n nat-c p) `(Lsyl lrn_ends (iand (iand ,nat-c (La1i ,(nat n))) (iand ,p (La1i ,(lt n 4))))))

		# -- The octet C is taken: the token becomes that of the row R, and what is open J
		(def F local lrnWent ((T P R G N S W C X K Z J class) (y set)) wff #"lrn_token T P R G N S W Z /\ lhtPath C X K Z J y")
		(def F local lrnGoes ((T P R G N S W C X K J class) (y set) (dummy z set)) wff #"E. z lrnWent T P R G N S W C X K z J y")
		(theorem F lrnWentC ((T P R G N S W C X K Z J Y class) (y set)) #"Z = Y -> (lrnWent T P R G N S W C X K Z J y <-> lrnWent T P R G N S W C X K Y J y)" (proof (by congr)))
		(theorem F lrnGoesPut ((T P R G N S W C X K Z J class) (y set) (hz #"xSet Z")) #"lrnWent T P R G N S W C X K Z J y -> lrnGoes T P R G N S W C X K J y"
			'(!! xPut z1 hz (mpbird (Lsyl lrnWentC anr) anl)))
		# from what is the token M to N, with J open
		(define (goes m n j token ascii take)
			`(Lsyl (lrnGoesPut ,n) (iand ,token (Lsyl (!! lhtTakes r1 xSetS ,m xSetS ,n ,j) (iand ,ascii ,take)))))
		(define (goes-stay m n token ascii take) (goes m n 'xSetS token ascii take))
		(define (plain-token r) `(Lsyl ,(cat "lrnTokenPut" r) ,refl))
		(define (token r p) `(Lsyl ,(cat "lrnTokenPut" r) ,p))
		(define (is-number n p) `(mpbird (Lsyl lhtLtC ,p) (La1i ,(lt n 128))))
		# TAKE for the token X of the arena, which is M by P, and N by Q
		(define (taking p q take) `(mpbird (Lsyl lhtTakeC (iand ,refl (iand ,p (iand ,refl (iand ,q ,refl))))) ,take))
		(define goes-to
			(λ (row p fields m j) (str "lrnGoes T " p " " (number row) " " fields " c " m " k " j " y")))
		(define nat-c (fst 'anl))
		(define nat-kind #"(pNat c /\ lrn_class c ")

		# -- 0: nothing
		(theorem F lrnAt0White ((T P G N S W class) (c r k y set))
			(str #"(pNat c /\ pNat r) /\ (lrn_class c r /\ paLT r u2) -> " (goes-to 0 "P" "G N S W" "lr_none" "k"))
			(goes-stay none-set none-set (plain-token 0) '(Lsyl anr lrn_white) '(Lsyl lhtWhite (Lsyl anl lrn_white))))
		(define (at0 u name n row out-set j j-set take)
			(add-theorem u name '((T P G N S W class) (c k y set)) (str nat-kind (number n) ") -> " (goes-to row "P" "G N S W" "lr_none" j))
				(goes none-set out-set j-set (plain-token row) (is-number (list-ref '(0 0 40 0 0 0 0 35 39 46 34) n) (kind n 'anr)) `(Lsyl ,take ,(kind n 'anr)))))
		(define F (at0 F 'lrnAt0Open 2 0 none-set "(pr (lr_open mz lm_nil) k)" `(xSetP ,(tset '(0 0 0 . 0)) xSetS) 'lhtOpen))
		(define F (at0 F 'lrnAt0Hash 7 2 (tset '(8 . 0)) "k" 'xSetS 'lhtHash))
		(define F
			(at0 F 'lrnAt0Quote 8 0 none-set "(pr (lr_mark lr_quote) k)"
				`(xSetP (xSetP ,(num-set 3) ,(tset '(10 2 (8 . 113) 2 (8 . 117) 2 (8 . 111) 2 (8 . 116) 2 (8 . 101) 0 . 0))) xSetS) 'lhtTick))
		(define F (at0 F 'lrnAt0Dot 9 3 (tset '(6 . 0)) "k" 'xSetS 'lhtDot))

		# a digit and its value D
		(define digit #"(pNat d /\ c = pAdd d sxt_c0)")
		(theorem F lrnDigitIs ((c d set)) #"sxt_decimal c /\ c = pAdd d sxt_c0 -> sxt_digit lr_ten c d" `(orld (orrd (iand (orld ,refl) Lid))))
		(theorem F lrnDigitSmall ((c d set)) #"sxt_decimal c /\ (pNat d /\ c = pAdd d sxt_c0) -> ~ paLT u20000000 d" (proof (by lia :cert ((0 -1) (2 1)))))
		(theorem F lrnDecimalAscii ((c set)) #"pNat c /\ sxt_decimal c -> paLT c u80" '(Lsyl anr lrnDigitOut))
		(define decimal (kind 4 (snd 'anl)))
		(define digit-is `(Lsyl lrnDigitIs (iand ,decimal ,(snd 'anr))))
		(define digit-small `(Lsyl lrnDigitSmall (iand ,decimal anr)))
		(define digit-ascii `(Lsyl lrnDecimalAscii (iand ,nat-c ,decimal)))
		(theorem F lrnPlusSigned () #"lrn_signed mz sxt_plus" `(ax_mp tru (orld (iand ,refl ,refl))))
		(theorem F lrnAt0Digit ((T P G W class) (c d k y set)) (str nat-kind "u4) /\\ " digit " -> " (goes-to 6 "P" "G d mz W" "lr_none" "k"))
			(goes-stay none-set (tagged 2 `(xSetP ,(num-set 43) xSetS)) (token 6 `(Lsyl (lrnNumFrom ,(num-set 43)) (iand (La1i lrnPlusSigned) (iand ,(fst 'anr) ,digit-small))))
				digit-ascii `(Lsyl (lhtDigit xSetS) ,digit-is)))

		# a word that begins, and one that goes on
		(theorem F lrnSpellsRoot () #"lrn_spells mz mz lm_nil"
			`(ax_mp tru (!! opsUse a (La1i ,none-set) (mpbid (Lsyl lrnSpellsC (iand anr ,refl)) (mpbid (Lsyl lrnSpellsFromC anr) (La1i lrn_spellsNone))))))
		(theorem F lrnSpellsOne ((c w set)) #"lrn_four mz c w -> lrn_spells mz w (lp_c c lm_nil)"
			`(!! opsUse v (La1i ,none-set) (!! opsUse l (La1i ,nil-set) (mpbid (Lsyl lrnSpellsC (iand ,refl ,(pair refl (pair refl (at 2 2)))))
				(Lsyl lrn_spellsMore (iand (mpbird (Lsyl lrnFourC (iand ,(at 2 1) (iand ,refl ,refl))) ,(up 2))
					(mpbird (Lsyl lrnSpellsC (iand ,(at 2 1) ,(at 2 2))) (La1i lrnSpellsRoot))))))))
		(theorem F lrnSpellsMoreIs ((w b v set) (L class) (hl #"xSet L")) #"lrn_four w b v /\ lrn_spells mz w L -> lrn_spells mz v (lm_pair (lp_nat b) L)"
			`(!! opsUse l (La1i hl) (mpbid (Lsyl lrnSpellsC (iand ,refl ,(pair refl (pair refl 'anr))))
				(Lsyl lrn_spellsMore (iand ,(fst (up 1)) (mpbird (Lsyl lrnSpellsC (iand ,refl anr)) ,(snd (up 1))))))))
		(theorem F lrnSpellsHash ((v set)) #"lrn_four mz sxt_hash v -> lrn_spells mz v (lp_c sxt_hash lm_nil)"
			`(!! opsUse c (La1i ,(num-set 35)) (mpbid (Lsyl lrnSpellsC (iand ,refl ,(pair refl (pair (pair refl 'anr) refl))))
				(Lsyl lrnSpellsOne (mpbird (Lsyl lrnFourC (iand ,refl (iand anr ,refl))) anl)))))
		(theorem F lrnSignAscii ((c set)) #"c = sxt_plus \/ c = sxt_minus -> paLT c u80" (cases* 'Lid (is-number 43 'anr) (is-number 45 'anr)))
		(theorem F lrnLetterlyWord ((c set)) #"pNat c /\ lrn_letter c -> lrn_letterly c" '(Lsyl anl lrnWordLetter))
		(theorem F lrnPlainOne ((c set)) #"lrn_letterly c -> lrn_plain (lp_c c lm_nil)"
			`(!! opsUse l (La1i ,nil-set) (mpbid (Lsyl lrnPlainC ,(pair refl (pair refl 'anr))) (Lsyl lrn_plainMore (iand anl (mpbird (Lsyl lrnPlainC anr) (La1i lrn_plainNil)))))))
		(theorem F lrnPlainMoreIs ((c set) (L class) (hl #"xSet L")) #"lrn_letterly c /\ lrn_plain L -> lrn_plain (lm_pair (lp_nat c) L)"
			`(!! opsUse l (La1i hl) (mpbid (Lsyl lrnPlainC ,(pair refl (pair refl 'anr))) (Lsyl lrn_plainMore (iand ,(fst (up 1)) (mpbird (Lsyl lrnPlainC anr) ,(snd (up 1))))))))
		(define (char-set l) (tset `(2 (8 . c) . ,l)))
		(define one-char (tset '(2 (8 . c) 0 . 0)))
		(define word-set (λ (l) (tagged 5 l)))
		(theorem F lrnAt0Sign ((T P G N S class) (c w k y set)) (str nat-kind #"(Tb1 u2)) /\ (lrn_signed S c /\ lrn_four mz c w) -> " (goes-to 5 "P" "G N S w" "lr_none" "k"))
			(goes-stay none-set (tagged 1 'xSetS) (token 5 `(Lsyl lrnSignPut (iand ,(fst 'anr) (Lsyl lrnSpellsOne ,(snd 'anr)))))
				`(Lsyl lrnSignAscii ,(kind 5 (snd 'anl))) `(Lsyl lhtSign ,(kind 5 (snd 'anl)))))
		(theorem F lrnAt0Word ((T P G N S class) (c w k y set)) (str nat-kind #"(Tb0 (Tb1 u1))) /\ lrn_four mz c w -> " (goes-to 7 "P" "G N S w" "lr_none" "k"))
			(let ((fine `(Lsyl lrnLetterFine (iand ,nat-c ,(kind 6 (snd 'anl))))))
				(goes-stay none-set (word-set one-char) (token 7 `(Lsyl (lrnWordPut ,one-char) (iand (Lsyl lrnSpellsOne anr) (Lsyl lrnPlainOne
							(Lsyl lrnLetterlyWord (iand ,nat-c ,(kind 6 (snd 'anl))))))))
					(snd fine) `(Lsyl lhtWord ,(fst fine)))))

		(theorem F lrnNoneOver ((g set)) #"pNat g -> ms g = pAdd (ms g) mz" (proof (by lia)))
		# a string: G is the place of its "
		(theorem F lrnAt0String ((T N S W class) (c g k y set)) (str nat-kind #"(Tb0 (Tb1 u2))) /\ pNat g -> " (goes-to 8 "(ms g)" "g N S W" "lr_none" "k"))
			(goes-stay none-set (text-set nil-set)
				(token 8 `(Lsyl (lrnQuotedPut ,nil-set ,none-set) (iand (iand (La1i ,(nat 0)) (Lsyl lrnNoneOver anr)) (La1i lrn_runNone))))
				(is-number 34 (kind 10 (snd 'anl))) `(Lsyl lhtDouble ,(kind 10 (snd 'anl)))))

		# -- 1: a comment
		(define line-set (tset '(9 . 0)))
		(theorem F lrnAt1Line ((T P G N S W class) (c k y set)) (str nat-kind "mz) -> " (goes-to 0 "P" "G N S W" "lr_line" "k"))
			(goes-stay line-set none-set (plain-token 0) (snd (ends-by 0 'anl 'anr)) `(Lsyl lhtLineEnd ,(kind 0 'anr))))
		(theorem F lrnAt1More ((T P G N S W class) (c r k y set)) (str #"((pNat c /\ lrn_class c r) /\ ~ r = mz) /\ paLT c u80 -> " (goes-to 1 "P" "G N S W" "lr_line" "k"))
			(goes-stay line-set line-set (plain-token 1) 'anr '(Lsyl lhtLineMore (Lsyl lrn_notLine anl))))

		# -- 2: behind #
		(define hash-set (tset '(8 . 0)))
		(theorem F lrnAt2Line ((T P G N S W class) (c k y set)) (str nat-kind "mz) -> " (goes-to 0 "P" "G N S W" "lr_hash" "k"))
			(goes-stay hash-set none-set (plain-token 0) (snd (ends-by 0 'anl 'anr)) `(Lsyl lhtHashLine ,(kind 0 'anr))))
		(theorem F lrnAt2Space ((T P G N S W class) (c k y set)) (str "c = sxt_space -> " (goes-to 1 "P" "G N S W" "lr_hash" "k"))
			(goes-stay hash-set line-set (plain-token 1) (is-number 32 'Lid) '(Lsyl lhtHashSpace Lid)))
		(theorem F lrnSmallAscii ((c set)) #"pNat c /\ sxt_from sxt_a c sxt_z -> paLT c u80" (proof (by lia :cert ((1 1)))))
		(theorem F lrnBehindMoreIs ((X H L M class) (hx #"xSet X") (hl #"xSet L") (hm #"xSet M")) #"lrn_behind H L M -> lrn_behind H (lm_pair X L) (lm_pair X M)"
			`(!! opsUse x (La1i hx) (!! opsUse l (La1i hl) (!! opsUse m (La1i hm)
				(mpbid (Lsyl lrnBehindC (iand ,(pair refl (pair (at 3 1) (at 3 2))) ,(pair refl (pair (at 3 1) (at 3 3)))))
					(Lsyl lrn_behindMore (mpbird (Lsyl lrnBehindC (iand ,(at 3 2) ,(at 3 3))) ,(up 3))))))))
		(theorem F lrnBehindHash () #"lrn_behind sxt_hash lm_nil (lp_c sxt_hash lm_nil)"
			`(ax_mp tru (!! opsUse h (La1i ,(num-set 35)) (mpbid (Lsyl lrnBehindC (iand ,refl ,(pair refl (pair (pair refl 'anr) refl))))
				(mpbid (Lsyl lrnBehindFromC anr) (La1i lrn_behindNone))))))
		(theorem F lrnBehindFirst ((c set)) #"lrn_behind sxt_hash (lp_c c lm_nil) (lp_c2 c sxt_hash lm_nil)"
			`(ax_mp lrnBehindHash (lrnBehindMoreIs ,(tset '(8 . c)) ,nil-set ,(tset '(2 (8 . 35) 0 . 0)))))
		(theorem F lrnAt2Letter ((T P G N S class) (c v w k y set))
			(str #"(pNat c /\ sxt_from sxt_a c sxt_z) /\ (lrn_four mz sxt_hash v /\ lrn_four v c w) -> " (goes-to 4 "P" "G N S w" "lr_hash" "k"))
			(goes-stay hash-set (tagged 19 one-char)
				(token 4 `(Lsyl (lrnConstPut ,one-char ,(tset '(2 (8 . c) 2 (8 . 35) 0 . 0))) (iand
					(Lsyl (lrnSpellsMoreIs ,(tset '(2 (8 . 35) 0 . 0))) (iand ,(snd 'anr) (Lsyl lrnSpellsHash ,(fst 'anr)))) (La1i lrnBehindFirst))))
				'(Lsyl lrnSmallAscii anl) `(Lsyl lhtHashWord (orld (orld ,(snd 'anl))))))

		# -- 3: behind a dot, whose end the machine sees before the octet
		(define ends #"((pNat c /\ pNat r) /\ (lrn_class c r /\ paLT r u4))")
		(theorem F lrnAt3End ((M B Q O L E class) (c r k a j y set))
			(str ends #" /\ lrn_pointed M B Q O L E k a j -> lrn_top M B Q O L E (pr (lr_tail a) j) /\ lhtHeld c lr_dot k lr_none (pr (lr_tail a) j) y")
			`(iand ,(snd 'anr) ,(open (snd (fst 'anr)) (list '(d l)
				`(Lsyl (!! lhtStays r1 xSetS ,(tset '(6 . 0)) xSetS ,none-set (xSetP ,(tagged 1 'xSetS) xSetS)) (iand ,(down '(Lsyl anr (Lsyl lrn_ends anl)))
					(mpbird (Lsyl lhtStayC (iand ,refl (iand ,refl (iand ,(down (fst (fst 'anr))) (iand ,refl ,refl)))))
						(Lsyl (lhtEndDot xSetS xSetS xSetS) (iand ,(down '(Lsyl anl (Lsyl lrn_ends anl))) anr)))))))))

		# -- 4 to 8: the token of the arena is X
		(define (token-is row p fields) (str "lrn_token T " p " " (number row) " " fields " x"))
		(define on #"((pNat c /\ pNat r) /\ (lrn_class c r /\ (~ paLT r u4 /\ paLT r (Tb1 (Tb1 u1)))))")
		(define (on-inner p) (fst (fst `(Lsyl lrn_goesOn ,p))))
		(define (on-letterly p) (fst `(Lsyl lrn_goesOn ,p)))
		(define (on-ascii p) (fst (snd `(Lsyl lrn_goesOn ,p))))
		(define (more-set l) (tset `(2 (8 . c) . ,l)))
		(define given (up 1))
		(theorem F lrnAt4More ((T P G N S A H O I class) (c r w v x k y set))
			(str "(" (token-is 4 "P" "G N S w") #" /\ lrn_four w c v) /\ " on " -> " (goes-to 4 "A" "H O I v" "x" "k"))
			(open `(Lsyl lrnTokenOf4 ,(fst 'anl)) (list '(l m)
				(goes-stay 'xSetS (tagged 19 (more-set 'l))
					(token 4 `(Lsyl (lrnConstPut ,(more-set 'l) ,(more-set 'm)) (iand
						(Lsyl (lrnSpellsMoreIs xSetS) (iand ,(snd (fst given)) ,(fst (snd 'anr)))) (Lsyl (lrnBehindMoreIs ,(tset '(8 . c)) xSetS xSetS) ,(snd (snd 'anr))))))
					(on-ascii (snd given)) (taking (fst 'anr) refl `(Lsyl (lhtConstMore xSetS) ,(on-inner (snd given))))))))
		(theorem F lrnSignedOf ((S C class)) #"lrn_signed S C -> C = sxt_plus \/ C = sxt_minus" (cases* 'Lid `(orld (Lsyl anr anr)) `(orrd (Lsyl anr anr))))
		(theorem F lrnLetterlySigns () #"lrn_letterly sxt_plus /\ lrn_letterly sxt_minus" (proof (by ground)))
		(theorem F lrnSignLetterly ((S class) (s set)) #"lrn_signed S s -> lrn_letterly s"
			(cases* '(Lsyl lrnSignedOf Lid) `(mpbird (Lsyl lrnLetterlyC anr) (La1i (ax_mp lrnLetterlySigns anl))) `(mpbird (Lsyl lrnLetterlyC anr) (La1i (ax_mp lrnLetterlySigns anr)))))
		(theorem F lrnAt5Digit ((T P G N S W A H V class) (c d x k y set))
			(str "(" nat-kind #"u4) /\ " digit #") /\ " (token-is 5 "P" "G N S W") " -> " (goes-to 6 "A" "H d S V" "x" "k"))
			(open '(Lsyl lrnTokenOf5 anr) (list '(s)
				(let ((sub (λ (p) `(Lsyl (Lsyl ,p anl) anl))))
					(goes-stay 'xSetS (tagged 2 '(xSetP xSetS xSetS))
						(token 6 `(Lsyl lrnNumPut (iand ,(fst (snd 'anr)) (iand ,(sub (fst 'anr)) ,(sub digit-small)))))
						(sub digit-ascii) (taking (fst 'anr) refl `(Lsyl (lhtSignDigit xSetS xSetS) ,(sub digit-is))))))))
		(theorem F lrnAt5Word ((T P G N S A H O I class) (c r w v x k y set))
			(str "(" (token-is 5 "P" "G N S w") #" /\ lrn_four w c v) /\ (" on #" /\ ~ r = u4) -> " (goes-to 7 "A" "H O I v" "x" "k"))
			(open `(Lsyl lrnTokenOf5 ,(fst 'anl)) (list '(s)
				(let ((goes-on (fst (snd given))) (one (tset '(2 (8 . s) 0 . 0))) (two (tset '(2 (8 . c) 2 (8 . s) 0 . 0))))
					(goes-stay 'xSetS (word-set two)
						(token 7 `(Lsyl (lrnWordPut ,two) (iand
							(Lsyl (lrnSpellsMoreIs ,one) (iand ,(snd (fst given)) ,(snd (snd 'anr))))
							(Lsyl (lrnPlainMoreIs ,one) (iand ,(on-letterly goes-on) (Lsyl lrnPlainOne (Lsyl lrnSignLetterly ,(fst (snd 'anr)))))))))
						(on-ascii goes-on)
						(taking (fst 'anr) refl `(Lsyl (lhtSignWord xSetS) (iand ,(on-inner goes-on) (mpd ,(snd (snd given)) ,(snd (snd `(Lsyl lrn_goesOn ,goes-on))))))))))))
		(theorem F lrnAt6More ((T P G N S W A H V class) (c d m x k y set))
			(str "((" nat-kind #"u4) /\ " digit #") /\ (m = pAdd (pMul lr_ten N) d /\ (pNat m /\ ~ paLT u20000000 m))) /\ " (token-is 6 "P" "G N S W") " -> "
				(goes-to 6 "A" "H m S V" "x" "k"))
			(open '(Lsyl lrnTokenOf6 anr) (list '(s n)
				(let ((sub (λ (p) `(Lsyl (Lsyl (Lsyl ,p anl) anl) anl))) (m (snd (fst given))))
					(goes-stay 'xSetS (tagged 2 '(xSetP xSetS xSetS))
						(token 6 `(Lsyl lrnNumPut (iand ,(fst (snd 'anr)) ,(snd m))))
						(sub digit-ascii)
						(taking (fst (fst 'anr)) (pair refl (pair refl (tr (fst m) `(Lsyl lhtMoreC (iand ,(snd (fst 'anr)) ,refl)))))
							`(Lsyl (lhtNumber xSetS xSetS xSetS) ,(sub digit-is))))))))
		(theorem F lrnAt7More ((T P G N S A H O I class) (c r w v x k y set))
			(str "(" (token-is 7 "P" "G N S w") #" /\ lrn_four w c v) /\ " on " -> " (goes-to 7 "A" "H O I v" "x" "k"))
			(open `(Lsyl lrnTokenOf7 ,(fst 'anl)) (list '(l)
				(goes-stay 'xSetS (word-set (more-set 'l))
					(token 7 `(Lsyl (lrnWordPut ,(more-set 'l)) (iand
						(Lsyl (lrnSpellsMoreIs xSetS) (iand ,(snd (fst given)) ,(fst (snd 'anr)))) (Lsyl (lrnPlainMoreIs xSetS) (iand ,(on-letterly (snd given)) ,(snd (snd 'anr)))))))
					(on-ascii (snd given))
					(taking (fst 'anr) refl `(Lsyl (lhtWordMore xSetS) (iand ,(on-inner (snd given)) (Lsyl (ax_mp anr con3) (Lsyl anr (Lsyl lrn_plainNames ,(snd (snd 'anr))))))))))))
		(theorem F lrnPlaceMore ((G p n k set)) #"(pNat G /\ pNat n) /\ (p = pAdd (ms G) n /\ k = ms n) -> pNat k /\ ms p = pAdd (ms G) k" (proof (by lia :cert (#false ((1 -1) (0 1))))))
		(theorem F lrnAt8More ((T N S W O I V class) (c g p x k y set))
			(str "((pNat g /\\ " (token-is 8 "p" "g N S W") #") /\ (pr p c e. T /\ pNat c)) /\ (paLT c u80 /\ (~ c = lr_double /\ ~ c = lr_escapes)) -> "
				(goes-to 8 "(ms p)" "g O I V" "x" "k"))
			(open `(Lsyl lrnTokenOf8 ,(snd (fst 'anl))) (list '(l n)
				(let* ((of-x (snd (up 1))) (is (fst (fst of-x))) (nat-n (fst (snd (fst of-x)))) (at-n (snd (snd (fst of-x)))) (octet (snd (fst (up 2)))) (ascii (fst (snd (up 2))))
						(place `(Lsyl lrnPlaceMore (iand (iand ,(fst (fst (fst (up 2)))) ,nat-n) (iand ,at-n anr)))))
					`(!! opsUse q (La1i lrnSuccSet)
						,(goes-stay 'xSetS (text-set (more-set 'l))
							(token 8 `(Lsyl (lrnQuotedPut ,(more-set 'l) xSetS) (iand ,place (Lsyl lrn_runMore (iand (iand ,(snd of-x) (iand ,nat-n anr))
								(iand (mpbid (Lsyl lrnWordInC ,at-n) ,(fst octet)) (iand ,(snd octet) ,ascii)))))))
							ascii (taking is refl `(Lsyl (lhtTextMore xSetS) ,(snd (snd (up 2)))))))))))

		# -- The ends of 4 to 8. V is the number of the word, or the value of the leaf
		(theorem F lrnStopFromC ((Y T C M X J K V Q class) (y set)) #"M = X -> (lrnStop Y T C M J K V Q y <-> lrnStop Y T C X J K V Q y)" (proof (by congr)))
		(define (stops is p) `(mpbird (Lsyl lrnStopFromC ,is) ,p))
		(define (ends-at p) `(iand (Lsyl anr (Lsyl lrn_ends ,p)) (Lsyl anl (Lsyl lrn_ends ,p))))
		(theorem F lrnAt5End ((Y T P G N S class) (c r w v x k q y set))
			(str "(" (token-is 5 "P" "G N S w") #" /\ pr w v e. Y) /\ " ends " -> lrnStop Y T c x k mz v q y")
			(open `(Lsyl lrnTokenOf5 ,(fst 'anl)) (list '(s)
				(stops (fst 'anr) `(Lsyl lrnEndsSign (iand (iand ,(ends-at (snd given)) (Lsyl lrnSignedOf ,(fst (snd 'anr)))) (iand ,(snd (fst given)) ,(snd (snd 'anr)))))))))
		(theorem F lrnWordOfC ((S C N V class)) #"S = C -> (lrn_wordOf S N V <-> lrn_wordOf C N V)" (proof (by congr)))
		# the word V of a number by the sign S of the arena
		(def F local lrnWorth ((S N V class)) wff #"S = mz /\ lrn_wordOf sxt_plus N V \/ S = u1 /\ lrn_wordOf sxt_minus N V")
		(theorem F lrnWorthOf ((S C N V class)) #"lrnWorth S N V /\ lrn_signed S C -> lrn_wordOf C N V"
			(let ((clash (λ (p q) `(sylc absurd (La1i ,(ne 0 1)) ,(tr (sym p) q)))))
				(cases* 'anl
					(cases* (down 'anr) `(mpbird (Lsyl lrnWordOfC (Lsyl anr anr)) ,(down (snd 'anr))) (clash (down (fst 'anr)) (fst 'anr)))
					(cases* (down 'anr) (clash (fst 'anr) (down (fst 'anr))) `(mpbird (Lsyl lrnWordOfC (Lsyl anr anr)) ,(down (snd 'anr)))))))
		(theorem F lrnWordNumberC ((S N M V class)) #"N = M -> (lrn_wordOf S N V <-> lrn_wordOf S M V)" (proof (by congr)))
		(theorem F lrnAt6End ((Y T P G N S W class) (c r v x k q y set) (bound d m set))
			(str "(" (token-is 6 "P" "G N S W") #" /\ lrnWorth S N v) /\ " ends " -> lrnStop Y T c x k u1 v q y")
			(open `(Lsyl lrnTokenOf6 ,(fst 'anl)) (list '(s n)
				(stops (fst (fst 'anr)) `(Lsyl (!! lrnEndsNumber d m) (iand (iand ,(ends-at (snd given)) ,(fst (snd (snd 'anr))))
					(mpbid (Lsyl lrnWordNumberC ,(snd (fst 'anr))) (Lsyl lrnWorthOf (iand ,(snd (fst given)) ,(fst (snd 'anr)))))))))))
		(theorem F lrnAt7End ((Y T P G N S class) (c r w v x k q y set) (bound t set))
			(str "((" (token-is 7 "P" "G N S w") #" /\ pr w v e. Y) /\ (lrn_owns Y /\ "
				#"(paLT v (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 u1))))) \/ paLT (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 u1))))) v))) /\ " ends " -> lrnStop Y T c x k mz v q y")
			(open `(Lsyl lrnTokenOf7 ,(fst (fst 'anl))) (list '(l)
				(let ((named `(iand ,(snd (fst (fst given))) ,(fst (snd 'anr)))))
					(stops (fst 'anr) `(Lsyl (!! lrnEndsWord t) (iand (iand ,(ends-at (snd given))
						(iand ,(snd (snd 'anr)) (Lsyl lrn_noUnit (iand ,(snd (fst given)) ,named)))) ,named)))))))
		(theorem F lrnSameLength ((G p n v set)) #"(pNat G /\ (pNat n /\ pNat v)) /\ (p = pAdd (ms G) n /\ p = pAdd (ms G) v) -> n = v" (proof (by lia :cert ((1 1) (0 -1)))))
		(def F local lrnQuoteStop ((Y T C X V Q K D class) (y set)) wff #"lrn_leafy Y T u2 V Q D /\ lhtPath C X K (lr_give D) K y")
		(theorem F lrnQuoteStopC ((Y T C X V Q K D Z W E class) (y set)) #"X = Z /\ (V = W /\ D = E) -> (lrnQuoteStop Y T C X V Q K D y <-> lrnQuoteStop Y T C Z W Q K E y)" (proof (by congr)))
		(theorem F lrnAt8End ((Y T N S W class) (c g p v x k y set) (bound t s d e set))
			(str "((pNat g /\\ " (token-is 8 "p" "g N S W") #") /\ (pNat v /\ p = pAdd (ms g) v)) /\ c = lr_double -> E. d lrnQuoteStop Y T c x v g k d y")
			(open `(Lsyl lrnTokenOf8 ,(snd (fst 'anl))) (list '(l n)
				(let* ((is (fst 'anr)) (v (snd (fst given)))
						(same `(Lsyl lrnSameLength (iand (iand ,(fst (fst (fst given))) (iand ,(fst (snd is)) ,(fst v))) (iand ,(snd (snd is)) ,(snd v))))))
					(open `(Lsyl (!! lrnEndsString t s e) (iand ,(snd given) ,(snd 'anr))) (list '(e)
						`(!! xPut d xSetS (mpbird (Lsyl lrnQuoteStopC (iand ,(downs 2 (fst is)) (iand ,(downs 2 (sym same)) anr)))
							(iand (orrd (orrd (iand ,refl ,(down (fst 'anr))))) ,(down (snd 'anr)))))))))))

		# -- What #u8( takes: a number whose word is below 512
		(theorem F lrnOctetAtC ((X K B class)) #"K = B -> (X = lp_nat K /\ (pNat K /\ paLT K word_mod8) <-> X = lp_nat B /\ (pNat B /\ paLT B word_mod8))" (proof (by congr)))
		(theorem F lrnOctetPut ((X K class) (hk #"xSet K")) #"X = lp_nat K /\ (pNat K /\ paLT K word_mod8) -> lrnOctet X"
			'(!! xPut b1 hk (mpbird (Lsyl lrnOctetAtC anr) anl)))
		(theorem F lrnZeroBoth ((K class)) #"pNat K -> pAdd K mz = pAdd mz K" (proof (by lia)))
		(theorem F lrnPlusDiff ((s k set)) #"~ s = sxt_minus /\ pNat k -> lp_diff (lp_nat k) k mz"
			(cases* 'lrnPlusNumber `(sylc absurd ,(down 'anl) ,(fst 'anr)) (snd 'anr)))
		(theorem F lrnZeroDiff ((s k set)) #"(s = sxt_minus /\ pNat k) /\ k = mz -> lp_diff (lp_nat mz) mz k"
			(cases* 'lrnMinusZero (snd 'anr) `(sylc absurd ,(fst 'anr) ,(down (fst 'anl)))))
		(theorem F lrnPlusOf ((s d k set)) #"(~ s = sxt_minus /\ pNat k) /\ lp_diff d k mz -> d = lp_nat k"
			`(Lsyl luDiffFun (iand (iand anr (Lsyl lrnPlusDiff anl)) (Lsyl lrnZeroBoth ,(snd 'anl)))))
		(theorem F lrnZeroOf ((s d k set)) #"((s = sxt_minus /\ pNat k) /\ k = mz) /\ lp_diff d mz k -> d = lp_nat mz"
			`(Lsyl luDiffFun (iand (iand anr (Lsyl lrnZeroDiff anl)) ,(sym `(Lsyl lrnZeroBoth ,(snd (fst 'anl)))))))
		(theorem F lrnHalfLarge ((n v set)) #"((pNat n /\ v = pAdd n n) /\ paLT v u200) /\ ~ paLT n u100 -> ~ v = v" (proof (by lia :cert (lt ((0 -1) (1 1) (2 2))))))
		(theorem F lrnHalfSmall ((n v set)) #"(pNat n /\ v = pAdd n n) /\ paLT v u200 -> paLT n u100"
			(cases* '(La1i em) 'anr `(sylc absurd lrnHalfLarge ,refl)))
		(theorem F lrnMinusLarge ((n k v set)) #"((pNat n /\ pNat k) /\ ~ paLT u20000000 n) /\ ((pAdd n k = Tb0 u20000000 /\ v = pAdd k k) /\ paLT v u200) -> ~ v = v"
			(proof (by lia :cert (lt ((0 -1) (2 1) (1 -1) (3 1))))))
		(theorem F lrnTopNot0 () #"~ Tb0 u20000000 = mz" (proof (by ground)))
		(def F local lrnLow ((n v set) (dummy k set)) wff #"E. k (pAdd n k = Tb0 u20000000 /\ v = pAdd k k)")
		(theorem F lrnLowNo ((n v set)) #"((pNat n /\ ~ paLT u20000000 n) /\ paLT v u200) /\ lrnLow n v -> ~ v = v"
			(open 'anr (list '(k)
				`(Lsyl lrnMinusLarge (iand (iand (iand ,(down (fst (fst 'anl)))
					(mpd (mtand (La1i lrnTopNot0) ,(tr (sym (fst (down 'anr))) 'anr)) (La1i pAddNatR)))
					,(down (snd (fst 'anl)))) (iand anr ,(down (snd 'anl))))))))
		(theorem F lrnZeroSmall ()#"pNat mz /\ paLT mz word_mod8" (proof (by ground)))
		(theorem F lrnWordCases ((s n v set)) (flat #"lrn_wordOf s n v -> ~ s = sxt_minus /\ (v = pAdd n n /\ paLT n u20000000) \/
			s = sxt_minus /\ (n = mz /\ v = mz \/ (~ n = mz /\ ~ paLT u20000000 n) /\ lrnLow n v)") 'Lid)
		(theorem F lrnSmallLeaf ((v d set)) #"lrn_integer v d /\ paLT v u200 -> lrnOctet d"
			(open 'anl (list '(s n)
				(let ((nat-n (fst (fst 'anr))) (word `(Lsyl lrnWordCases ,(snd (fst 'anr)))) (value (snd 'anr)) (small (snd (up 1))))
					(cases* word
						(cases* (down value) `(sylc absurd ,(down (fst 'anr)) ,(fst 'anr))
							`(Lsyl (lrnOctetPut xSetS) (iand (Lsyl lrnPlusOf (iand (iand ,(fst 'anr) ,(downs 2 nat-n)) ,(snd 'anr)))
								(iand ,(downs 2 nat-n) (Lsyl lrnHalfSmall (iand (iand ,(downs 2 nat-n) ,(down (fst (snd 'anr)))) ,(downs 2 small)))))))
						(cases* (down value)
							(cases* (down (snd 'anr))
								`(Lsyl (lrnOctetPut ,(num-set 0)) (iand (Lsyl lrnZeroOf (iand (iand (iand ,(down (fst 'anr)) ,(downs 3 nat-n)) ,(fst 'anr)) ,(down (snd 'anr)))) (La1i lrnZeroSmall)))
								`(sylc absurd (Lsyl lrnLowNo (iand (iand (iand ,(downs 3 nat-n) ,(snd (fst 'anr))) ,(downs 3 small)) ,(snd 'anr))) ,refl))
							`(sylc absurd ,(fst 'anr) ,(down (fst 'anr)))))))))

		# -- The whole state when only the token and what is behind the nodes change
		(define state-of "lrn_state M B Y T P R G N S W O L E X K")
		(define plain-top "lrn_top M B (lrn_leafs Y T) O L E K")
		(theorem F lrnStateOf ((M B Y T P R G N S W O L E X K class))
			(str state-of #" -> (lrn_token T P R G N S W X /\ lrn_owns Y) /\ (~ R = Tb1 u1 -> " plain-top ")") (with-dummies (a1 j1) '(anim2 anl)))
		(theorem F lrnStatePut ((M B Y T P R G N S W O L E X K class))
			(str #"((lrn_token T P R G N S W X /\ lrn_owns Y) /\ ~ R = Tb1 u1) /\ " plain-top " -> " state-of)
			(with-dummies (a1 j1) `(iand ,(fst 'anl) (iand (Lsyl ax_1 anr) (exp (sylc absurd ,(down (snd 'anl)) anr))))))
		(theorem F pub lrn_stateStays ((M N B Y Z T P R G J S W X A Q H I C V U class) (o l e k set))
			(flat #"((lrn_state M B Y T P R G J S W o l e X k /\ ~ R = Tb1 u1) /\ (lrn_token T A Q H I C V U /\ ~ Q = Tb1 u1)) /\
				((lrn_kept M N B mz e e /\ lrn_less Y Z) /\ (lrt_once Z /\ lrt_sole Z)) -> lrn_state N B Z T A Q H I C V o l e U k")
			(let* ((state `(Lsyl lrnStateOf ,(fst (fst 'anl)))) (less (snd (fst 'anr))))
				`(Lsyl lrnStatePut (iand
					(iand (iand ,(fst (snd 'anl)) (Lsyl lrn_ownsGrow (iand (iand ,less ,(snd 'anr)) ,(snd (fst state))))) ,(snd (snd 'anl)))
					(Lsyl lrn_topStays (iand (iand (mpd ,(snd (fst 'anl)) ,(snd state)) ,(fst (fst 'anr))) (Lsyl lrn_leafsGrow ,less)))))))

		# the own words behind #
		(define (add-const u n as)
			(add-theorem u (cat "lrnAt4End" n) '((Y T P G N S class) (c r w x k q y set))
				(str "((" (token-is 4 "P" "G N S w") " /\\ pr w " (number n) " e. Y) /\\ lrn_owns Y) /\\ " ends " -> lrnStop Y T c x k mz " (number as) " q y")
				(open `(Lsyl lrnTokenOf4 ,(fst (fst 'anl))) (list '(l m)
					(stops (fst 'anr) `(Lsyl ,(cat "lrnConst" n) (iand (iand ,(ends-at (snd given)) ,(snd (fst given)))
						(iand (iand ,(snd (fst (fst given))) ,(fst (snd 'anr))) ,(snd (snd 'anr))))))))))
		(define F (fold (λ (u n) (add-const u n (case n ((20) 19) ((22) 21) (else n)))) F (iota 13 1 23)))
		(theorem F lrnAt4Octets ((Y T P G N S A H O I W class) (c w x k y set))
			(str "((" (token-is 4 "P" "G N S w") " /\\ pr w " (number 23) #" e. Y) /\ lrn_owns Y) /\ (pNat c /\ lrn_class c u2) -> "
				(goes-to 0 "A" "H O I W" "x" "(pr (lr_open lt_c8 lm_nil) k)"))
			(open `(Lsyl lrnTokenOf4 ,(fst (fst 'anl))) (list '(l m)
				(goes 'xSetS none-set `(xSetP ,(tset '(0 56 0 . 0)) xSetS) (plain-token 0) (is-number 40 (kind 2 (snd (snd given))))
					(taking (fst 'anr) refl `(Lsyl (lhtOctets xSetS) (iand ,(kind 2 (snd (snd given)))
						(Lsyl lrnConst23 (iand ,(snd (fst given)) (iand (iand ,(snd (fst (fst given))) ,(fst (snd 'anr))) ,(snd (snd 'anr))))))))))))
))
