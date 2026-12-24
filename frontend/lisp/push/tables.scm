# The words of the syntax and the primitives, which the pushing and the language each have a table of
(define-library (frontend lisp push tables)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(backend object proof eval)
		(frontend sx text terms)
		(only (frontend sx source tac) tset meet clashed)
		(only (frontend lisp source fine) add-theorem)
		(rename (only (frontend lisp push places) F mp* head-ne) (F places))
		(prefix (only (frontend lisp push named) F) frontend/lisp/push/named:)
		(prefix (only (frontend lisp push vars) F) frontend/lisp/push/vars:))
	(export F digits number is-nat value word)
	(begin
		(define F (unit "frontend/lisp/push/tables"))
		(import-unit F frontend/lisp/push/named:F)
		(import-unit F frontend/lisp/push/vars:F)
		(define (cat . xs) (string->symbol (foldr str "" xs)))

		# -- Texts: N is the number that a `Nat` of closed digits has, and L the characters of a closed word
		# that the half of the even number N is not 0
		(define (odd-or-more n) (head-ne (if (even? (quotient n 2)) 'B0 'B1) 'Z))
		(define (digits n) (cond ((= n 0) "sx_Z") ((even? n) (str "(sx_B0 " (digits (quotient n 2)) ")")) (else (str "(sx_B1 " (digits (quotient n 2)) ")"))))
		(define (number n) (cond ((= n 0) "mz") ((= n 1) "u1") ((even? n) (str "(Tb0 " (number (quotient n 2)) ")")) (else (str "(Tb1 " (number (quotient n 2)) ")"))))
		(define (is-nat n)
			(cond
				((= n 0) 'sx_isNat_Z) ((even? n) `(ax_mp ,(odd-or-more n) (ax_mp ,(is-nat (quotient n 2)) sx_isNat_B0))) (else `(ax_mp ,(is-nat (quotient n 2)) sx_isNat_B1))))
		(define (value n)
			(let ((h (quotient n 2)))
				(cond
					((= n 0) 'natv_Z)
					((even? n) `(mEqTr (ax_mp ,(odd-or-more n) (ax_mp ,(is-nat h) natv_B0)) (ax_mp ,(value h) Tb0eq)))
					(else `(mEqTr (ax_mp ,(is-nat h) natv_B1) (ax_mp ,(value h) Tb1eq))))))
		(theorem F lwkWordCons ((C L class)) #"sx_isNat C /\ lwiWord L -> lwiWord (sx_Cons C L)" '(sylc sx_isList_Cons (Lsyl sx_isNat_el anl) anr))
		(theorem F lwkCharC ((C D L K class)) #"C = D /\ L = K -> lp_c C L = lp_c D K" (proof (by congr)))
		(theorem F lwkCharsCons ((C L N K class)) #"(sx_isNat C /\ lwiWord L) /\ (natv C = N /\ lpd_chars L = K) -> lpd_chars (sx_Cons C L) = lp_c N K"
			(tr '(Lsyl (imp lpd_charsCons) anl) '(Lsyl lwkCharC anr)))
		(define (codes s) (string->bytes s))
		(define (word l) (if (null? l) "sx_Nil" (str "(sx_Cons " (digits (car l)) " " (word (cdr l)) ")")))
		(define (chars l) (if (null? l) "lm_nil" (str "(lp_c " (number (car l)) " " (chars (cdr l)) ")")))
		(define (is-word l) (if (null? l) 'sx_isList_Nil `(ax_mp (iani ,(is-nat (car l)) ,(is-word (cdr l))) lwkWordCons)))
		(define (word-chars l)
			(if (null? l) 'lpd_charsNil
				`(ax_mp (iani (iani ,(is-nat (car l)) ,(is-word (cdr l))) (iani ,(value (car l)) ,(word-chars (cdr l)))) lwkCharsCons)))
		(define (name l) (cons 10 (foldr (λ (c r) (ilist 2 (cons 8 c) r)) '(0 . 0) l)))
		(theorem F lwkNameC ((W V class)) #"W = V -> lp_sym W = lp_sym V" (proof (by congr)))
		# G -> Q from the equality P of 2 names, which are different
		(define (differ a b p) (clashed (meet (name a) (name b) p)))

		# -- The words of the syntax: the way that P stands for the datum V
		(def F local lwkAll ((P V class)) wff
			#"(P = sx_lwNone <-> ~ lt_keyword V) /\ (((P = sx_lwQuote <-> V = lr_quote) /\ (P = sx_lwIf <-> V = lt_if)) /\ (((P = sx_lwLambda <-> V = lt_lambda) /\ (P = sx_lwLetrec <-> V = lt_letrec)) /\ ((P = sx_lwDefine <-> V = lt_define) /\ (P = sx_lwRecord <-> V = lt_recordType))))")
		(theorem F lwkAllC ((P Q V U class)) #"P = Q /\ V = U -> (lwkAll P V <-> lwkAll Q U)" (proof (by congr)))
		(define keywords
			(map (λ (k) (list (car k) (cadr k) (codes (caddr k))))
				'((lwQuote lr_quote "quote") (lwIf lt_if "if") (lwLambda lt_lambda "lambda") (lwLetrec lt_letrec "letrec") (lwDefine lt_define "define")
					(lwRecord lt_recordType "define-record-type"))))
		(define (all-of f)
			(let ((g (λ (i) (f (list-ref keywords i)))))
				`((iand ,(g 0) ,(g 1)) (iand ,(g 2) ,(g 3)) (iand ,(g 4) ,(g 5)))))
		(define (parts none f) (let ((p (all-of f))) `(iand ,none (iand ,(car p) (iand ,(cadr p) ,(caddr p))))))
		# that V is a word of the syntax, from the proof P that it is K
		(define (keyword k p)
			(case (car k)
				((lwLambda) `(orld (orld (orld ,p)))) ((lwLetrec) `(orld (orld (orrd ,p)))) ((lwIf) `(orld (orrd (orld ,p)))) ((lwQuote) `(orld (orrd (orrd ,p))))
				((lwDefine) `(orrd (orld ,p))) (else `(orrd (orrd ,p)))))
		(theorem F lwkKeyword ((V class) (G Q wff) (a #"G /\ V = lr_quote -> Q") (b #"G /\ V = lt_if -> Q") (c #"G /\ V = lt_lambda -> Q") (d #"G /\ V = lt_letrec -> Q")
				(e #"G /\ V = lt_define -> Q") (f #"G /\ V = lt_recordType -> Q"))
			#"G /\ lt_keyword V -> Q"
			(let ((by (λ (h d) `(Lsyl ,h (iand ,(downs d 'anl) anr)))))
				(cases* 'anr
					(cases* 'anr (cases* 'anr (by 'c 3) (by 'd 3)) (cases* 'anr (by 'b 3) (by 'a 3)))
					(cases* 'anr (by 'e 2) (by 'f 2)))))
		(define (never p q) `(sylc absurd ,p ,q))
		(define F
			(fold
				(λ (u k)
					(let* ((of (λ (part) (cat part (car k)))) (l (caddr k)) (kind (λ (j) (never `(La1i ,(head-ne (car k) j)) 'anr))))
						(fold (λ (u t) (add-theorem u (car t) (cadr t) (caddr t) (cadddr t))) u
							(list
								(list (of "lwkIs") '() (str "lwiWord " (word l)) (is-word l))
								(list (of "lwkName") '() (str "lp_sym (lpd_chars " (word l) ") = " (cadr k)) `(ax_mp ,(word-chars l) lwkNameC))
								(list (of "lwkOnly") '((W class)) (str "lwiWord W /\\ lp_sym (lpd_chars W) = " (cadr k) " -> W = " (word l))
									`(Lsyl lwiName (iand (iand anl (La1i ,(of "lwkIs"))) ,(tr 'anr (sym `(La1i ,(of "lwkName")))))))
								(list (of "lwkHas") '() (str "lt_keyword " (cadr k)) `(ax_mp tru ,(keyword k refl)))
								(list (of "lwkSay") '()(str "lwkAll sx_" (car k) " " (cadr k))
									`(ax_mp tru ,(parts
										`(ibid (exp ,(kind 'lwNone)) (exp ,(never 'anr `(La1i ,(of "lwkHas")))))
										(λ (j)
											(if (eq? (car j) (car k)) `(ibid (exp ,refl) (exp ,refl))
												`(ibid (exp ,(kind (car j))) (exp ,(differ l (caddr j) 'anr))))))))))))
				F keywords))
		(theorem F lwkSayNone ((V class)) #"~ lt_keyword V -> lwkAll sx_lwNone V"
			(parts `(ibid (exp anl) (exp ,refl))
				(λ (k) `(ibid (exp ,(never `(La1i ,(head-ne 'lwNone (car k))) 'anr)) (exp ,(never 'anl (keyword k 'anr)))))))
		(generate F (λ (env mutation)
			(map (λ (r) (equation env r))
				'((lwkWordE (W) ((ws_isSet W)) (lps_word (sx_ldSym W))) (lwkOtherE (D) ((wn (wceq (sx_head D) (sym_ldSym)))) (lps_word D))))))
		(theorem F lwkSymbol ((W class)) #"lwiWord W -> lwkAll (lps_word (sx_ldSym W)) (lp_sym (lpd_chars W))"
			(let walk ((ks keywords) (d 0) (is '(Lsyl lwkWordE (Lsyl sx_indSet Lid))))
				(if (null? ks)
					`(mpbird (Lsyl lwkAllC (iand ,is ,refl)) (Lsyl lwkSayNone (Lsyl inot (exp (lwkKeyword
						,@(zip (λ (k i) (never (down (at d i)) `(Lsyl ,(cat "lwkOnly" (car k)) (iand ,(up (+ d 1)) anr)))) keywords (iota 1 1 (+ d 1))))))))
					(let ((k (car ks)))
						(cases* '(La1i em)
							`(mpbird (Lsyl lwkAllC (iand ,(tr (down is) '(Lsyl ws_ifT anr)) ,(tr `(Lsyl lwkNameC (Lsyl lwiCharsC anr)) `(La1i ,(cat "lwkName" (car k))))))
								(La1i ,(cat "lwkSay" (car k))))
							(walk (cdr ks) (+ d 1) (tr (down is) '(Lsyl ws_ifF anr))))))))

		# -- What a datum is that is no name, or no pair
		(define (closed p) `(ax_mp tru ,p))
		(theorem F lwkIsSymbol ((L class) (h #"xSet L")) #"lt_isSymbol (lp_sym L)" (closed `(!! xPut l1 h (sylc xPairEq ,refl ,(sym 'anr)))))
		(theorem F lwkKeySymbol ((V class)) #"lt_keyword V -> lt_isSymbol V"
			`(Lsyl (lwkKeyword ,@(map (λ (k) `(mpbird (Lsyl lnSymbolC anr) (La1i (lwkIsSymbol ,(tset (cdr (name (caddr k)))))))) keywords)) (iand Lid Lid)))
		(theorem F lwkDatumC ((D C class)) #"D = C -> lpd_datum D = lpd_datum C" (proof (by congr)))
		(theorem F lwkTagSymbol ((V A B class) (ha #"xSet A") (hb #"xSet B")) #"V = pr A B /\ lt_isSymbol V -> A = Tb0 (Tb1 u2)"
			(open 'anr (list '(l) (fst `(xInjD ha hb ,(tset 10) xSetS ,(tr (sym (down 'anl)) 'anr))))))
		(theorem F lwkTagPair ((V A B class) (ha #"xSet A") (hb #"xSet B")) #"V = pr A B /\ lt_isPair V -> A = u2"
			(open 'anr (list '(a b) (fst `(xInjD ha hb ,(tset 2) (xSetP xSetS xSetS) ,(tr (sym (down 'anl)) 'anr))))))
		(def F local lwkSort ((X class)) wff
			#"(~ sx_head X = sym_ldSym -> ~ lt_isSymbol (lpd_datum X)) /\ (~ sx_head X = sym_ldPair -> ~ lt_isPair (lpd_datum X))")
		(theorem F lwkSortC ((X Y class)) #"X = Y -> (lwkSort X <-> lwkSort Y)" (proof (by congr)))
		# the datum of the constructor NAME has the tag TAG by IS, and the set BODY behind it
		(define (sort name tag is body)
			(let ((no (λ (kind lemma k)
					(if (eq? name kind) `(exp ,(never 'anr '(La1i sx_headNode)))
						`(exp (Lsyl inot (exp ,(never `(La1i ,(ne tag k)) `(Lsyl (,lemma ,(num-set tag) ,body) (iand ,(downs 2 is) anr))))))))))
				`(iand ,(no 'ldSym 'lwkTagSymbol 10) ,(no 'ldPair 'lwkTagPair 2))))
		(define (one-set name) `(ax_mp ws_setSet ,name))
		(theorem F lwkSorts ((D class)) #"sx_isLDatum D -> lwkSort D"
			(let* ((in (λ (set p) `(sylc (!! sx_abI u v lwkSortC) (La1i ,set) ,p)))
					(leaf (λ (name lemma tag body) (in (one-set (cat "sx_" name "_set")) (sort name tag lemma body))))
					(flat (λ (name lemma tag) (closed (in (cat "sx_" name "_set") (sort name tag `(La1i ,lemma) (num-set 0)))))))
				`(Lsyl (!! sx_abE u v lwkSortC)
					(!! sx_isLDatumInd a b
						,(flat 'ldNil 'lpd_datumNil 0) ,(flat 'ldTrue 'lpd_datumTrue 7) ,(flat 'ldFalse 'lpd_datumFalse 1)
						,(leaf 'ldInt 'lpd_datumInt 8 'sxd_natvSet) ,(leaf 'ldNeg 'lpd_datumNeg 9 'sxd_natvSet)
						,(leaf 'ldSym 'lpd_datumSym 10 'sxd_spSet) ,(leaf 'ldStr 'lpd_datumStr 13 'sxd_spSet)
						(exp (exp (exp ,(in '(ax_mp ws_setSet (ax_mp ws_setSet sx_ldPair_set))
							(sort 'ldPair 2 `(Lsyl (imp lpd_datumPair) (iand ,(downs 2 'anl) ,(down 'anr))) '(xSetP sxd_trSet sxd_trSet))))))))))
		(theorem F lwkWords ((D class)) #"sx_isLDatum D -> lwkAll (lps_word D) (lpd_datum D)"
			(cases* '(La1i em)
				(let ((sym-of `(Lmpd anr ,(snd (snd '(Lsyl lwnWholeAll anl))))))
					`(mpbird (Lsyl lwkAllC (iand (Lsyl lps_wordEq ,(fst sym-of)) ,(tr `(Lsyl lwkDatumC ,(fst sym-of)) `(Lsyl lpd_datumSym ,(snd sym-of)))))
						(Lsyl lwkSymbol ,(snd sym-of))))
				`(mpbird (Lsyl lwkAllC (iand (Lsyl lwkOtherE anr) ,refl))
					(Lsyl lwkSayNone (Lsyl (ax_mp lwkKeySymbol con3) (Lmpd anr ,(fst '(Lsyl lwkSorts anl))))))))

		(theorem F lwkFree ((W class)) #"lwiWord W /\ lwnFree W -> ~ lt_keyword (lp_sym (lpd_chars W))"
			(let ((all (snd '(Lsyl lwkSymbol (Lsyl anl anl)))))
				`(Lsyl inot (exp (lwkKeyword ,@(zip
					(λ (k is) (never `(La1i ,(sx-sym-ne 'lwNone (car k))) (tr (sym (snd 'anl)) (tr `(Lsyl sx_headEq (mpbird ,is anr)) '(La1i sx_headNode)))))
					keywords
					(list (fst (fst all)) (snd (fst all)) (fst (fst (snd all))) (snd (fst (snd all))) (fst (snd (snd all))) (snd (snd (snd all))))))))))

		# -- The primitives: the one with the name W has the number J
		(def F local lwkGlobal ((W J class)) wff #"pr (lp_sym (lpd_chars W)) (lm_prim (natv J)) e. lt_globals")
		(theorem F lwkGlobalC ((W V J K class)) #"W = V /\ J = K -> (lwkGlobal W J <-> lwkGlobal V K)" (proof (by congr)))
		(define primitives
			(map codes '("cons" "car" "cdr" "null?" "pair?" "eq?" "eqv?" "+" "-" "*" "quotient" "remainder" "=" "<" "integer?" "symbol?" "boolean?" "procedure?" "error" "exit"
				"write-stdout" "read-stdin")))
		(define globals (append (map codes '("values" "call/cc" "call-with-current-continuation" "call-with-values" "apply")) primitives))
		(theorem F lwkPrimC ((L K M N class)) #"L = K /\ M = N -> pr L (lm_prim M) = pr K (lm_prim N)" (proof (by congr)))
		(theorem F lwkFirst ((G L V class) (hl #"xSet (lp_sym L)") (hv #"xSet V")) #"pr (lp_sym L) V e. lt_has L V G" '(ax_mp (ax_mp (iani mEqId mEqId) orl) (bi2i (smSetAt hl hv))))
		(theorem F lwkBehind ((G L V K W class) (hl #"xSet (lp_sym L)") (hv #"xSet V") (ne #"lp_sym L = lp_sym K -> ~ lp_sym L = lp_sym K") (h #"pr (lp_sym L) V e. G"))
			#"pr (lp_sym L) V e. lt_has K W G"
			'(ax_mp (ax_mp (iani (ax_mp ne inot) h) orr) (bi2i (smSetAt hl hv))))
		# that the name L with the number N is in the table from the names BEFORE on
		(define (found l n before)
			(let ((sets (list (tset (name l)) (tset (cons 6 n)))))
				(if (equal? (car before) l) `(lwkFirst ,@sets)
					`(lwkBehind ,@sets ,(differ l (car before) 'Lid) ,(found l n (cdr before))))))
		(define F
			(fold
				(λ (u p)
					(lets ((l (car p)) (n (cdr p)))
						(add-theorem u (cat "lwkGlobal" n) '() (str "lwkGlobal " (word l) " " (digits n))
							`(ax_mp ,(found l n globals)
								(ax_mp (ax_mp (ax_mp (iani (ax_mp ,(word-chars l) lwkNameC) ,(value n)) lwkPrimC) Teqcom) xElL)))))
				F (zip cons primitives (iota 0 1 (length primitives)))))
		# the names L of the primitives from the number K on
		(def F local lwkFrom ((W J L K class)) wff #"lwiWord W /\ lps_index W L K = sx_Some J -> lwkGlobal W J")
		(theorem F lwkFromNil ((W J K class)) #"sx_isNat K -> lwkFrom W J sx_Nil K"
			`(exp ,(never '(La1i lwiNoSome) (tr (sym `(Lsyl lwiIndexNil (iand ,(fst 'anr) anl))) (snd 'anr)))))
		(theorem F lwkFromCons ((W J X L K N class) (x #"lwiWord X") (l #"lwiFrame L") (k #"sx_isNat K") (n #"nat_inc K = N") (here #"lwkGlobal X K") (more #"lwkFrom W J L N"))
			#"lwkFrom W J (sx_Cons (sx_Some X) L) K"
			(let ((typed `(iand (iand ,(down 'anl) (La1i (ax_mp (iani x l) lwnSomeCons))) (La1i k))))
				(cases* '(La1i em)
					`(mpbid (Lsyl lwkGlobalC (iand (Lsyl sx_Some_inj1 anr) (Lsyl sx_Some_inj1 ,(tr (sym `(Lsyl lwiIndexHit (iand ,typed anr))) (down 'anr))))) (La1i here))
					`(Lsyl more (iand ,(down 'anl)
						,(tr (sym (tr `(Lsyl lwiIndexMiss (iand ,typed anr)) (mp* 'lps_indexEq refl refl '(La1i n)))) (down 'anr)))))))
		(define (next n)
			`(ax_mp (mEqTr (ax_mp ,(is-nat n) sxa_incV) (mEqTr (ax_mp ,(value n) Tsuceq) (mEqTr ,(suc n) (ax_mp ,(value (+ n 1)) Teqcom))))
				(ax_mp ,(is-nat (+ n 1)) (ax_mp (ax_mp ,(is-nat n) nat_incTy) natvInj))))
		(define (frame ls) (if (null? ls) "sx_Nil" (str "(sx_Cons (sx_Some " (word (car ls)) ") " (frame (cdr ls)) ")")))
		(define F
			(let walk ((ls primitives) (n 0))
				(define (add u typed from)
					(add-theorem
						(add-theorem u (cat "lwkFrame" n) '() (str "lwiFrame " (frame ls)) typed)
						(cat "lwkFrom" n) '((W J class)) (str "lwkFrom W J " (frame ls) " " (digits n)) from))
				(if (null? ls) (add F 'sx_isList_Nil `(ax_mp ,(is-nat n) lwkFromNil))
					(let ((of (λ (part) (cat part n))) (after (λ (part) (cat part (+ n 1)))))
						(add
							(add-theorem (walk (cdr ls) (+ n 1)) (of "lwkWord") '() (str "lwiWord " (word (car ls))) (is-word (car ls)))
							`(ax_mp (ax_mp (iani ,(of "lwkWord") ,(after "lwkFrame")) lwnSomeCons) lwiFrameCons)
							`(lwkFromCons ,(of "lwkWord") ,(after "lwkFrame") ,(is-nat n) ,(next n) ,(of "lwkGlobal") ,(after "lwkFrom")))))))
		(theorem F lwkPrimitive ((W J class)) #"lwkFrom W J lps_globals sx_Z" 'lwkFrom0)))
