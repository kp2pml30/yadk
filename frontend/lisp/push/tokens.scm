# What is being read is the same for both readers, and an octet between datums starts the same in both. O is the state in which the
# run of the grammar's reader ends
(define-library (frontend lisp push tokens)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(backend object proof eval)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend lisp push letters) mp*)
		(only (frontend lisp push gives) datum-set chars-set give-set)
		(prefix (only (frontend lisp push wholes) F) frontend/lisp/push/wholes:))
	(export F go path held text-set word-set const-set code num-token-set cons-set)
	(begin
		(define F (unit "frontend/lisp/push/tokens"))
		(import-unit F frontend/lisp/push/wholes:F)
		(define nat-set 'sxd_natvSet)
		(define (text-set l) `(xSetP ,(num-set 11) (xSetP ,(num-set 34) ,l)))
		(define (word-set l) `(xSetP ,(num-set 5) ,l))
		(define (const-set l) `(xSetP ,(num-set 19) ,l))
		(define (num-token-set s n) `(xSetP ,(num-set 2) (xSetP ,s ,n)))
		(define cons-set '(ax_mp ws_setSet (ax_mp ws_setSet sx_Cons_set)))

		# -- The characters that a word may have at any place behind the first one
		(def F local lhkIn ((C class)) wff #"(lr_inner C /\ ~ C = lr_point) /\ paLT C u80")
		(theorem F lhkInC ((C D class)) #"C = D -> (lhkIn C <-> lhkIn D)" (proof (by congr)))
		(theorem F lhkPointC ((C D class)) #"C = D -> (sxt_from sxt_minus C lr_point <-> sxt_from sxt_minus D lr_point)" (proof (by congr)))
		(theorem F lhkPoint () #"sxt_from sxt_minus lr_point lr_point" (proof (by ground)))
		(theorem F lhkInWord ((C class)) #"lhcWord C -> lhkIn C"
			`(iand (iand ,(fst 'anl) (mtand ,(snd 'anl) (orrd (orrd (mpbird (Lsyl lhkPointC anr) (La1i lhkPoint)))))) anr))
		(theorem F lhkNoDigit ((C class)) #"lhcWord C -> ~ sxt_decimal C" `(Lsyl (ax_mp orl con3) ,(snd 'anl)))
		(theorem F lhkDigitOut ((C class)) #"pNat C /\ sxt_decimal C -> (paLT sxt_minus (ms C) /\ paLT C (ms lr_colon)) /\ (~ C = lr_point /\ paLT C u80)" (proof (by lia :cert ((((0 1)) ((1 1))) ((gt ((0 1))) ((1 1)))))))
		(theorem F lhkInDigit ((C class)) #"pNat C /\ sxt_decimal C -> lhkIn C"
			`(iand (iand (orld (orld (orrd (orrd ,(fst 'lhkDigitOut))))) ,(fst (snd 'lhkDigitOut))) ,(snd (snd 'lhkDigitOut))))
		(theorem F lhkInPlus () #"lhkIn sxt_plus" (proof (by ground)))
		(theorem F lhkInMinus () #"lhkIn sxt_minus" (proof (by ground)))
		(theorem F lhkInSign ((C class)) #"C = sxt_plus \/ C = sxt_minus -> lhkIn C" (cases* 'Lid '(mpbird (Lsyl lhkInC anr) (La1i lhkInPlus)) '(mpbird (Lsyl lhkInC anr) (La1i lhkInMinus))))
		(theorem F lhkDecimalC ((C D class)) #"C = D -> (~ sxt_decimal C <-> ~ sxt_decimal D)" (proof (by congr)))
		(theorem F lhkPlusOut () #"~ sxt_decimal sxt_plus" (proof (by ground)))
		(theorem F lhkMinusOut () #"~ sxt_decimal sxt_minus" (proof (by ground)))
		(theorem F lhkSignOut ((C class)) #"C = sxt_plus \/ C = sxt_minus -> ~ sxt_decimal C"
			(cases* 'Lid '(mpbird (Lsyl lhkDecimalC anr) (La1i lhkPlusOut)) '(mpbird (Lsyl lhkDecimalC anr) (La1i lhkMinusOut))))
		# what is behind . does not matter
		(theorem F lhkFirst ((C L D M class) (hc #"xSet C") (hl #"xSet L") (hd #"xSet D") (hm #"xSet M")) #"lp_c C L = lp_c D M -> C = D /\ L = M"
			(let* ((one `(xInjD ,(num-set 2) (xSetP (xSetP ,(num-set 8) hc) hl) ,(num-set 2) (xSetP (xSetP ,(num-set 8) hd) hm) Lid))
					(two `(xInjD (xSetP ,(num-set 8) hc) hl (xSetP ,(num-set 8) hd) hm ,(snd one))))
				`(iand ,(snd `(xInjD ,(num-set 8) hc ,(num-set 8) hd ,(fst two))) ,(snd two))))
		(define (code c l) `(xSetP ,(num-set 2) (xSetP (xSetP ,(num-set 8) ,c) ,l)))
		(theorem F lhkPointed ((C L class) (hc #"xSet C") (hl #"xSet L")) #"lr_pointed (lp_c C L) -> C = lr_point"
			(let ((first (λ (p rest) (fst `(Lsyl (lhkFirst hc hl ,(num-set 46) ,rest) ,p)))) (nil (tset '(0 . 0))))
				(open 'Lid
					(list '(s1) (first (fst 'anr) (code 'xSetS nil)))
					(list '(s1 a1 b1 c1) (first (fst 'anr) (code 'xSetS (code 'xSetS (code 'xSetS (code 'xSetS nil)))))))))
		(theorem F lhkNotPointed ((C L class) (hc #"xSet C") (hl #"xSet L")) #"~ C = lr_point -> ~ lr_pointed (lp_c C L)" '(ax_mp (lhkPointed hc hl) con3))

		# -- What is being read: T for the pushing, M for the grammar
		(def F local lhkConst ((T M A class)) wff #"(T = sx_lkConst A /\ M = lr_const (lpd_chars A)) /\ sx_isList sxt_Nat A")
		(def F local lhkSign ((T M A class)) wff #"(T = sx_lkSign A /\ M = lr_sign (natv A)) /\ (sx_isNat A /\ (natv A = sxt_plus \/ natv A = sxt_minus))")
		(def F local lhkNumber ((T M A B L class)) wff #"(T = sx_lkNumber A B /\ M = lr_num L (natv B)) /\ ((sx_isBool A /\ sx_isNat B) /\ lhwSigned A L)")
		(def F local lhkWord ((T M A class)) wff #"(T = sx_lkWord A /\ M = lr_word (lpd_chars A)) /\ (sx_isList sxt_Nat A /\ ~ lr_pointed (lpd_chars A))")
		(def F local lhkText ((T M A class)) wff #"(T = sx_lkText A /\ M = lr_text lr_double (lpd_chars A)) /\ sx_isList lhbAscii A")
		(theorem F lhkConstC ((T M A B class)) #"A = B -> (lhkConst T M A <-> lhkConst T M B)" (proof (by congr)))
		(theorem F lhkSignC ((T M A B class)) #"A = B -> (lhkSign T M A <-> lhkSign T M B)" (proof (by congr)))
		(theorem F lhkNumberC ((T M A B L C D K class)) #"A = C /\ (B = D /\ L = K) -> (lhkNumber T M A B L <-> lhkNumber T M C D K)" (proof (by congr)))
		(theorem F lhkWordC ((T M A B class)) #"A = B -> (lhkWord T M A <-> lhkWord T M B)" (proof (by congr)))
		(theorem F lhkTextC ((T M A B class)) #"A = B -> (lhkText T M A <-> lhkText T M B)" (proof (by congr)))
		(def F local lhkConsts ((T M class) (dummy a set)) wff #"E. a lhkConst T M a")
		(def F local lhkSigns ((T M class) (dummy a set)) wff #"E. a lhkSign T M a")
		(def F local lhkNumbers ((T M class) (dummy a b l set)) wff #"E. a E. b E. l lhkNumber T M a b l")
		(def F local lhkWords ((T M class) (dummy a set)) wff #"E. a lhkWord T M a")
		(def F local lhkTexts ((T M class) (dummy a set)) wff #"E. a lhkText T M a")
		(def F local lhkTok ((T M class)) wff
			(string-append "T = sx_lkNone /\\ M = lr_none \\/ T = sx_lkNote /\\ M = lr_line \\/ T = sx_lkHash /\\ M = lr_hash \\/ "
				"T = sx_lkDot /\\ M = lr_dot \\/ lhkConsts T M \\/ lhkSigns T M \\/ lhkNumbers T M \\/ lhkWords T M \\/ lhkTexts T M"))
		# the I-th of the 9
		(define (tok i p) (let loop ((n 9)) (cond ((= n 1) p) ((= i n) `(orrd ,p)) (else `(orld ,(loop (- n 1)))))))
		(theorem F lhkTokNone () #"lhkTok sx_lkNone lr_none" `(ax_mp tru ,(tok 1 `(iand ,refl ,refl))))
		(theorem F lhkTokNote () #"lhkTok sx_lkNote lr_line" `(ax_mp tru ,(tok 2 `(iand ,refl ,refl))))
		(theorem F lhkTokHash () #"lhkTok sx_lkHash lr_hash" `(ax_mp tru ,(tok 3 `(iand ,refl ,refl))))
		(theorem F lhkTokDot () #"lhkTok sx_lkDot lr_dot" `(ax_mp tru ,(tok 4 `(iand ,refl ,refl))))
		(theorem F lhkTokConst ((A class) (ha #"xSet A")) #"sx_isList sxt_Nat A -> lhkTok (sx_lkConst A) (lr_const (lpd_chars A))"
			(tok 5 `(!! xPut a1 ha (mpbird (Lsyl lhkConstC anr) (iand (iand ,refl ,refl) anl)))))
		(theorem F lhkTokSign ((A class) (ha #"xSet A")) #"sx_isNat A /\ (natv A = sxt_plus \/ natv A = sxt_minus) -> lhkTok (sx_lkSign A) (lr_sign (natv A))"
			(tok 6 `(!! xPut a1 ha (mpbird (Lsyl lhkSignC anr) (iand (iand ,refl ,refl) anl)))))
		(theorem F lhkTokNumber ((A B L class) (ha #"xSet A") (hb #"xSet B") (hl #"xSet L"))
			#"(sx_isBool A /\ sx_isNat B) /\ lhwSigned A L -> lhkTok (sx_lkNumber A B) (lr_num L (natv B))"
			(tok 7 `(!! xPut a1 ha (!! xPut b1 hb (!! xPut l1 hl (mpbird (Lsyl lhkNumberC (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))) (iand (iand ,refl ,refl) ,(up 3))))))))
		(theorem F lhkTokWord ((A class) (ha #"xSet A")) #"sx_isList sxt_Nat A /\ ~ lr_pointed (lpd_chars A) -> lhkTok (sx_lkWord A) (lr_word (lpd_chars A))"
			(tok 8 `(!! xPut a1 ha (mpbird (Lsyl lhkWordC anr) (iand (iand ,refl ,refl) anl)))))
		(theorem F lhkTokText ((A class) (ha #"xSet A")) #"sx_isList lhbAscii A -> lhkTok (sx_lkText A) (lr_text lr_double (lpd_chars A))"
			(tok 9 `(!! xPut a1 ha (mpbird (Lsyl lhkTextC anr) (iand (iand ,refl ,refl) anl)))))

		# -- The state S of the pushing is N and J for the grammar; it may be S behind the character C
		(def F local lhkRelOf ((S N J T D R class) (o set)) wff #"S = sx_lrAt T D R /\ (lhkTok T N /\ lhgAt D R J o)")
		(def F local lhkRel ((S N J class) (o set) (dummy t d r set)) wff #"E. t E. d E. r lhkRelOf S N J t d r o")
		(def F local lhkGoes ((C S M K N J class) (o set)) wff #"lhkRel S N J o /\ lhtPath C M K N J o")
		(def F local lhkGo ((C S M K class) (o set) (dummy n j set)) wff #"S = sx_lrBad \/ E. n E. j lhkGoes C S M K n j o")
		(theorem F lhkRelOfC ((S N J T D R U E Q class) (o set)) #"T = U /\ (D = E /\ R = Q) -> (lhkRelOf S N J T D R o <-> lhkRelOf S N J U E Q o)" (proof (by congr)))
		(theorem F lhkGoesC ((C S M K N J O P class) (o set)) #"N = O /\ J = P -> (lhkGoes C S M K N J o <-> lhkGoes C S M K O P o)" (proof (by congr)))
		(theorem F lhkGoC ((C S T M N K class) (o set)) #"S = T /\ M = N -> (lhkGo C S M K o <-> lhkGo C T N K o)" (proof (by congr)))
		(theorem F lhkRelMake ((S N J T D R class) (o set) (ht #"xSet T") (hd #"xSet D") (hr #"xSet R")) #"lhkRelOf S N J T D R o -> lhkRel S N J o"
			`(!! xPut t1 ht (!! xPut d1 hd (!! xPut r1 hr (mpbird (Lsyl lhkRelOfC (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))) ,(up 3))))))
		(theorem F lhkGoMake ((C S M K N J class) (o set) (hn #"xSet N") (hj #"xSet J")) #"lhkGoes C S M K N J o -> lhkGo C S M K o"
			`(orrd (!! xPut n1 hn (!! xPut j1 hj (mpbird (Lsyl lhkGoesC (iand ,(at 2 1) ,(at 2 2))) ,(up 2))))))
		(theorem F lhkGoBad ((C S M K class) (o set)) #"S = sx_lrBad -> lhkGo C S M K o" (with-dummies (d1 d2) '(orld Lid)))
		(theorem F lhkGoHeld ((C S M K N J class) (o set)) #"lhtHeld C M K N J o /\ lhkGo C S N J o -> lhkGo C S M K o"
			(open 'anr (list '() '(Lsyl lhkGoBad anr))
				(list '(n1 j1) `(Lsyl (lhkGoMake xSetS xSetS) (iand ,(fst 'anr) (Lsyl (!! lhtHeldPath r1) (iand ,(fst 'anl) ,(snd 'anr))))))))
		(theorem F lhkGoGiven ((C S M K V class) (o j set)) #"lhtPath C M K (lr_give V) j o /\ lhgGiven S V j o -> lhkGo C S M K o"
			(open 'anr (list '() '(Lsyl lhkGoBad anr)) (list '(e1 r1 j1)
				`(Lsyl (lhkGoMake ,(num-set 0) xSetS) (iand
					(Lsyl (lhkRelMake sx_lkNone_set xSetS xSetS) (iand ,(fst 'anr) (iand (La1i lhkTokNone) ,(fst (snd 'anr)))))
					(Lsyl (!! lhtPathRun r2) (iand ,(fst 'anl) ,(snd (snd 'anr)))))))))
		# S is `lrAt` by EQ, with TOK for the token, AT for what is open, and PATH; the last ones are sets for the 5 parts
		(define (go eq tok at path t d r n j)
			`(Lsyl (lhkGoMake ,n ,j) (iand (Lsyl (lhkRelMake ,t ,d ,r) (iand ,eq (iand ,tok ,at))) ,path)))
		# the character that ASCII says to be 1 octet is taken by BY
		(define (path ascii by m k n j) `(Lsyl (!! lhtTakes r1 ,nat-set ,m ,k ,n ,j) (iand ,ascii ,by)))
		(define (held ascii by m n) `(Lsyl (!! lhtStays r1 ,nat-set ,m xSetS ,n xSetS) (iand ,ascii ,by)))

		# -- The words that grow
		(theorem F lhkTokC ((T M U N class)) #"T = U /\ M = N -> (lhkTok T M <-> lhkTok U N)" (proof (by congr)))
		(theorem F lhkWordC2 ((L M class)) #"L = M -> lr_word L = lr_word M" (proof (by congr)))
		(theorem F lhkTextC2 ((L M class)) #"L = M -> lr_text lr_double L = lr_text lr_double M" (proof (by congr)))
		(theorem F lhkConstC2 ((L M class)) #"L = M -> lr_const L = lr_const M" (proof (by congr)))
		(theorem F lhkRestC ((C L M class)) #"L = M -> lp_c C L = lp_c C M" (proof (by congr)))
		(define (longer typed) (mp* 'sx_isList_Cons `(Lsyl sx_isNat_el ,(fst typed)) (snd typed)))
		(theorem F lhkTokMore ((c set) (L class) (hl #"xSet L"))
			#"(sx_isNat c /\ sx_isList sxt_Nat L) /\ ~ natv c = lr_point -> lhkTok (sx_lkWord (sx_Cons c L)) (lr_word (lp_c (natv c) (lpd_chars L)))"
			(let ((chars (mp* 'lpd_charsCons (fst 'anl) (snd 'anl))))
				`(mpbid (Lsyl lhkTokC (iand ,refl (Lsyl lhkWordC2 ,chars)))
					(Lsyl (lhkTokWord (ax_mp hl (ax_mp ws_setSet sx_Cons_set))) (iand ,(longer 'anl)
						(mpbird (noteqd (Lsyl lhtPointedC ,chars)) (Lsyl (lhkNotPointed ,nat-set ,chars-set) anr)))))))
		(theorem F lhkTokConstMore ((c set) (L class) (hl #"xSet L"))
			#"sx_isNat c /\ sx_isList sxt_Nat L -> lhkTok (sx_lkConst (sx_Cons c L)) (lr_const (lp_c (natv c) (lpd_chars L)))"
			`(mpbid (Lsyl lhkTokC (iand ,refl (Lsyl lhkConstC2 ,(mp* 'lpd_charsCons 'anl 'anr)))) (Lsyl (lhkTokConst (ax_mp hl (ax_mp ws_setSet sx_Cons_set))) ,(longer 'Lid))))
		(theorem F lhkTokConstOne ((c set)) #"sx_isNat c -> lhkTok (sx_lkConst (sx_Cons c sx_Nil)) (lr_const (lp_c (natv c) lm_nil))"
			'(mpbid (Lsyl lhkTokC (iand (La1i mEqId) (La1i (ax_mp (ax_mp lpd_charsNil lhkRestC) lhkConstC2)))) (Lsyl (lhkTokConstMore sx_Nil_set) (iand Lid (La1i sx_isList_Nil)))))
		(theorem F lhkTokTextMore ((c l set)) #"c e. lhbAscii /\ sx_isList lhbAscii l -> lhkTok (sx_lkText (sx_Cons c l)) (lr_text lr_double (lp_c (natv c) (lpd_chars l)))"
			`(mpbid (Lsyl lhkTokC (iand ,refl (Lsyl lhkTextC2 ,(mp* 'lpd_charsCons (fst '(Lsyl lhbAsciiE anl)) (fst '(Lsyl abs_octSeq (Lsyl lhbBytes anr)))))))
				(Lsyl (lhkTokText ,cons-set) ,(mp* 'sx_isList_Cons 'anl 'anr))))
		(theorem F lhkTokTextNil () #"lhkTok (sx_lkText sx_Nil) (lr_text lr_double lm_nil)"
			`(ax_mp tru (mpbid (Lsyl lhkTokC (iand ,refl (Lsyl lhkTextC2 (La1i lpd_charsNil)))) (La1i (ax_mp sx_isList_Nil (lhkTokText sx_Nil_set))))))
		(theorem F lhkFirstC ((C L M class)) #"L = M -> lr_word (lp_c C L) = lr_word (lp_c C M)" (proof (by congr)))
		(theorem F lhkAlone ((A class)) #"sx_isNat A -> sx_isList sxt_Nat (sx_Cons A sx_Nil)" (mp* 'sx_isList_Cons 'sx_isNat_el '(La1i sx_isList_Nil)))
		(theorem F lhkSym ((A class)) #"sx_isNat A -> lpd_chars (sx_Cons A sx_Nil) = lp_c (natv A) lm_nil"
			(tr (mp* 'lpd_charsCons 'Lid '(La1i sx_isList_Nil)) '(La1i (ax_mp lpd_charsNil lhkRestC))))
		(theorem F lhkTokOne ((c set)) #"sx_isNat c /\ ~ natv c = lr_point -> lhkTok (sx_lkWord (sx_Cons c sx_Nil)) (lr_word (lp_c (natv c) lm_nil))"
			`(mpbid (Lsyl lhkTokC (iand ,refl (La1i (ax_mp lpd_charsNil lhkFirstC)))) (Lsyl (lhkTokMore sx_Nil_set) (iand (iand anl (La1i sx_isList_Nil)) anr))))
		(theorem F lhkTokTwo ((c a set)) #"(sx_isNat c /\ sx_isNat a) /\ ~ natv c = lr_point -> lhkTok (sx_lkWord (sx_Cons c (sx_Cons a sx_Nil))) (lr_word (lp_c2 (natv c) (natv a) lm_nil))"
			`(mpbid (Lsyl lhkTokC (iand ,refl (Lsyl lhkFirstC (Lsyl lhkSym ,(snd 'anl)))))
				(Lsyl (lhkTokMore (ax_mp sx_Nil_set (ax_mp ws_setSet sx_Cons_set))) (iand (iand ,(fst 'anl) (Lsyl lhkAlone ,(snd 'anl))) anr))))))
