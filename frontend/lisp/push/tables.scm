# The words of the syntax and the primitives, which the pushing and the language each have a table of
(define-library (frontend lisp push tables)
	(import (owl toplevel)
		(core file)
		(only (core form) def-text)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(backend object proof eval)
		(frontend sx text terms)
		(only (frontend sx source tac) tset meet clashed)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend lisp push letters) mp* head-ne digits number is-nat value word is-word chars word-chars)
		(prefix (only (frontend lisp push named) F) frontend/lisp/push/named:)
		(prefix (only (frontend lisp push vars) F) frontend/lisp/push/vars:)
		(prefix (only (frontend lisp source names) F) frontend/lisp/source/names:))
	(export F digits number is-nat value word)
	(begin
		(define F (unit "frontend/lisp/push/tables"))
		(import-unit F frontend/lisp/push/named:F)
		(import-unit F frontend/lisp/push/vars:F)
		(import-unit F frontend/lisp/source/names:F)
		(define (cat . xs) (string->symbol (foldr str "" xs)))

		(define (codes s) (string->bytes s))
		(define (name l) (cons 10 (foldr (λ (c r) (ilist 2 (cons 8 c) r)) '(0 . 0) l)))
		# G -> Q from the equality P of 2 names, which are different
		(define (differ a b p) (clashed (meet (name a) (name b) p)))
		(define (never p q) `(sylc absurd ,p ,q))
		(define (not-by p) `(Lsyl inot (exp ,p)))
		(define (is-set p) `(Lsyl sx_indSet ,p))
		(define (head-of p) (tr `(Lsyl sx_headEq ,p) '(La1i sx_headNode)))
		(define (closed p) `(ax_mp tru ,p))

		# -- The core forms: the word P for the datum V
		(def F local lwkAll ((P V class)) wff
			#"((P = sx_lwQuote <-> V = lt_quote) /\ (P = sx_lwIf <-> V = lt_if)) /\ (((P = sx_lwLambda <-> V = lt_lambda) /\ (P = sx_lwLetrec <-> V = lt_letrec)) /\ (P = sx_lwSeq <-> V = lt_seq))")
		(theorem F lwkAllC ((P Q V U class)) #"P = Q /\ V = U -> (lwkAll P V <-> lwkAll Q U)" (proof (by congr)))
		(define keywords
			(map (λ (k) (list (car k) (cadr k) (codes (caddr k))))
				'((lwQuote lt_quote "#quote") (lwIf lt_if "#if") (lwLambda lt_lambda "#lambda") (lwLetrec lt_letrec "#letrec") (lwSeq lt_seq "#seq"))))
		(define (parts f)
			(let ((g (λ (i) (f (list-ref keywords i)))))
				`(iand (iand ,(g 0) ,(g 1)) (iand (iand ,(g 2) ,(g 3)) ,(g 4)))))
		# none of them, from G -> ~ P = K and G -> ~ V = K for each form
		(define (no-form p-not v-not) (parts (λ (k) `(ibid (exp ,(never (down (p-not k)) 'anr)) (exp ,(never (down (v-not k)) 'anr))))))
		(define F
			(fold
				(λ (u k)
					(let ((of (λ (part) (cat part (car k)))) (l (caddr k)))
						(fold (λ (u t) (add-theorem u (car t) (cadr t) (caddr t) (cadddr t))) u
							(list
								(list (of "lwkIs") '() (str "lwiWord " (word l)) (is-word l))
								(list (of "lwkName") '() (str "lp_sym (lpd_chars " (word l) ") = " (cadr k)) `(ax_mp ,(word-chars l) lwkNameC))
								(list (of "lwkOnly") '((W class)) (str "lwiWord W /\\ lp_sym (lpd_chars W) = " (cadr k) " -> W = " (word l))
									`(Lsyl lwiName (iand (iand anl (La1i ,(of "lwkIs"))) ,(tr 'anr (sym `(La1i ,(of "lwkName")))))))))))
				F (cons (list 'Define 'lt_define (codes "define")) keywords)))
		(define F
			(fold
				(λ (u k)
					(add-theorem u (cat "lwkSay" (car k)) '() (str "lwkAll sx_" (car k) " " (cadr k))
						(closed (parts
							(λ (j)
								(if (eq? (car j) (car k)) `(ibid (exp ,refl) (exp ,refl))
									`(ibid (exp ,(never `(La1i ,(head-ne (car k) (car j))) 'anr)) (exp ,(differ (caddr k) (caddr j) 'anr)))))))))
				F keywords))

		(define (lit n) (cond ((= n 0) '(sx_Z)) ((even? n) `(sx_B0 ,(lit (quotient n 2)))) (else `(sx_B1 ,(lit (quotient n 2))))))
		(define hash-is `(wceq (nat_eq C ,(lit 35)) (sx_True)))
		(generate F (λ (env mutation)
			(map (λ (r) (equation env r))
				`((lwkHashE (C R) ((ws_isSet C) (ws_isSet R) ,hash-is) (lps_word (sx_ldSym (sx_Cons C R))))
					(lwkPlainE (C R) ((ws_isSet C) (ws_isSet R) (wn ,hash-is)) (lps_word (sx_ldSym (sx_Cons C R))))
					(lwkNilE () () (lps_word (sx_ldSym (sx_Nil))))
					(lwkOtherE (D) ((wn (wceq (sx_head D) (sym_ldSym)))) (lps_word D))))))
		(theorem F lwkHashIs ((C class)) (str #"sx_isNat C -> (nat_eq C " (digits 35) " = sx_True <-> C = " (digits 35) ")") (mp* 'sxa_eqV 'Lid `(La1i ,(is-nat 35))))
		(define (hashed-is w) (str #"(sx_isNat C /\ lwiWord R) /\ " w "nat_eq C " (digits 35) " = sx_True"))
		(define word-of '(Lsyl lwkWordCons anl))
		(define sets (list (is-set '(Lsyl anl anl)) (is-set '(Lsyl anr anl))))
		(define hash-c '(mpbid (Lsyl lwkHashIs (Lsyl anl anl)) anr))
		# over the forms that `#` and R can be: YES for the one it is, with P that the word is that form, and NO for none
		(define (forms-of yes no)
			(let walk ((ks keywords) (d 0) (is (apply mp* (cons 'lwkHashE (append sets '(anr))))))
				(if (null? ks) (no d is)
					(cases* '(La1i em)
						(yes (car ks) (+ d 1) (tr (down is) '(Lsyl ws_ifT anr)))
						(walk (cdr ks) (+ d 1) (tr (down is) '(Lsyl ws_ifF anr)))))))
		(theorem F lwkSayHash ((C R class)) (str (hashed-is "") #" -> lwkAll (lps_word (sx_ldSym (sx_Cons C R))) (lp_sym (lpd_chars (sx_Cons C R)))")
			(forms-of
				(λ (k d is)
					`(mpbird (Lsyl lwkAllC (iand ,is
							,(tr `(Lsyl lwkNameC (Lsyl lwiCharsC ,(mp* 'sx_Cons_eq (downs d hash-c) 'anr))) `(La1i ,(cat "lwkName" (car k))))))
						(La1i ,(cat "lwkSay" (car k)))))
				(λ (d is)
					`(mpbird (Lsyl lwkAllC (iand ,is ,refl))
						,(no-form (λ (k) `(La1i ,(head-ne 'lwBad (car k))))
							(λ (k)
								(let ((i (let loop ((ks keywords) (i 1)) (if (eq? (caar ks) (car k)) i (loop (cdr ks) (+ i 1))))))
									(not-by (never (down (at d i)) `(Lsyl sx_Cons_inj2 (Lsyl ,(cat "lwkOnly" (car k)) (iand ,(downs (+ d 1) word-of) anr))))))))))))
		(theorem F lwkHashNone ((C R class)) (str (hashed-is "") #" -> ~ sx_head (lps_word (sx_ldSym (sx_Cons C R))) = sym_lwNone")
			(let ((other (λ (name is) (not-by (never `(La1i ,(sx-sym-ne name 'lwNone)) (tr (sym (head-of (down is))) 'anr))))))
				(forms-of (λ (k d is) (other (car k) is)) (λ (d is) (other 'lwBad is)))))
		(theorem F lwkSayPlain ((C R class)) (str (hashed-is "~ ") #" -> lwkAll (lps_word (sx_ldSym (sx_Cons C R))) (lp_sym (lpd_chars (sx_Cons C R)))")
			`(mpbird (Lsyl lwkAllC (iand ,(apply mp* (cons 'lwkPlainE (append sets '(anr)))) ,refl))
				,(no-form (λ (k) `(La1i ,(head-ne 'lwNone (car k))))
					(λ (k) (not-by (never (down 'anr)
						`(mpbird (Lsyl lwkHashIs ,(downs 2 'anl)) (Lsyl sx_Cons_inj1 (Lsyl ,(cat "lwkOnly" (car k)) (iand ,(down word-of) anr))))))))))
		(theorem F lwkSayNil () #"lwkAll (lps_word (sx_ldSym sx_Nil)) (lp_sym (lpd_chars sx_Nil))"
			(closed `(mpbird (Lsyl lwkAllC (iand (La1i lwkNilE) (La1i (ax_mp lpd_charsNil lwkNameC))))
				,(no-form (λ (k) `(La1i ,(head-ne 'lwNone (car k)))) (λ (k) (not-by (differ '() (caddr k) 'anr)))))))
		(theorem F lwkSymWord ((W V class)) #"W = V -> lps_word (sx_ldSym W) = lps_word (sx_ldSym V)" '(Lsyl lps_wordEq sx_ldSym_eq))
		(define parts-typed `(iand (Lsyl sx_isNat_elE ,(fst (snd 'anr))) ,(snd (snd 'anr))))
		(theorem F lwkSymbol ((W class)) #"lwiWord W -> lwkAll (lps_word (sx_ldSym W)) (lp_sym (lpd_chars W))"
			(let ((as (λ (is p) `(mpbird (Lsyl lwkAllC (iand (Lsyl lwkSymWord ,is) (Lsyl lwkNameC (Lsyl lwiCharsC ,is)))) ,p))))
				(cases* 'lwiListCases
					(as 'anr '(La1i lwkSayNil))
					(as (fst 'anr) (cases* '(La1i em) `(Lsyl lwkSayHash (iand ,(down parts-typed) anr)) `(Lsyl lwkSayPlain (iand ,(down parts-typed) anr)))))))

		# -- What a datum is that is no name, or no pair
		(def F local lwkIsSym ((V class) (dummy l set)) wff #"E. l V = lp_sym l")
		(def F local lwkIsPair ((V class) (dummy a b set)) wff #"E. a E. b V = lm_pair a b")
		(theorem F lwkIsSymC ((V W class)) #"V = W -> (lwkIsSym V <-> lwkIsSym W)" (proof (by congr)))
		(theorem F lwkIsPairC ((V W class)) #"V = W -> (lwkIsPair V <-> lwkIsPair W)" (proof (by congr)))
		(theorem F lwkIsSymbol ((L class) (h #"xSet L")) #"lwkIsSym (lp_sym L)" (closed `(!! xPut l1 h (sylc xPairEq ,refl ,(sym 'anr)))))
		(theorem F lwkIsPaired ((A B class) (ha #"xSet A") (hb #"xSet B")) #"lwkIsPair (lm_pair A B)"
			(closed `(!! xPut a1 ha (!! xPut b1 hb (sylc xPairEq ,refl (sylc xPairEq ,(sym (at 2 1)) ,(sym (at 2 2))))))))
		(theorem F lwkTagSymbol ((V A B class) (ha #"xSet A") (hb #"xSet B")) #"V = pr A B /\ lwkIsSym V -> A = Tb0 (Tb1 u2)"
			(open 'anr (list '(l) (fst `(xInjD ha hb ,(tset 10) xSetS ,(tr (sym (down 'anl)) 'anr))))))
		(theorem F lwkTagPair ((V A B class) (ha #"xSet A") (hb #"xSet B")) #"V = pr A B /\ lwkIsPair V -> A = u2"
			(open 'anr (list '(a b) (fst `(xInjD ha hb ,(tset 2) (xSetP xSetS xSetS) ,(tr (sym (down 'anl)) 'anr))))))
		(def F local lwkSort ((X class)) wff
			#"(~ sx_head X = sym_ldSym -> ~ lwkIsSym (lpd_datum X)) /\ (~ sx_head X = sym_ldPair -> ~ lwkIsPair (lpd_datum X))")
		(theorem F lwkSortC ((X Y class)) #"X = Y -> (lwkSort X <-> lwkSort Y)" (proof (by congr)))
		# the datum of the constructor NAME has the tag TAG by IS, and the set BODY behind it
		(define (sort name tag is body)
			(let ((no (λ (kind lemma k)
					(if (eq? name kind) `(exp ,(never 'anr '(La1i sx_headNode)))
						`(exp ,(not-by (never `(La1i ,(ne tag k)) `(Lsyl (,lemma ,(num-set tag) ,body) (iand ,(downs 2 is) anr)))))))))
				`(iand ,(no 'ldSym 'lwkTagSymbol 10) ,(no 'ldPair 'lwkTagPair 2))))
		(define (one-set name) `(ax_mp ws_setSet ,name))
		(define (two-set name) `(ax_mp ws_setSet (ax_mp ws_setSet ,name)))
		(theorem F lwkSorts ((D class)) #"sx_isLDatum D -> lwkSort D"
			(let* ((in (λ (set p) `(sylc (!! sx_abI u v lwkSortC) (La1i ,set) ,p)))
					(leaf (λ (name lemma tag body) (in (one-set (cat "sx_" name "_set")) (sort name tag lemma body))))
					(flat (λ (name lemma tag) (closed (in (cat "sx_" name "_set") (sort name tag `(La1i ,lemma) (num-set 0)))))))
				`(Lsyl (!! sx_abE u v lwkSortC)
					(!! sx_isLDatumInd a b
						,(flat 'ldNil 'lpd_datumNil 0) ,(flat 'ldTrue 'lpd_datumTrue 7) ,(flat 'ldFalse 'lpd_datumFalse 1)
						,(leaf 'ldInt 'lpd_datumInt 8 'sxd_natvSet) ,(leaf 'ldNeg 'lpd_datumNeg 9 'sxd_natvSet)
						,(leaf 'ldSym 'lpd_datumSym 10 'sxd_spSet) ,(leaf 'ldBytes 'lpd_datumBytes 4 'sxd_spSet)
						(exp (exp ,(in (two-set 'sx_ldTyped_set) (sort 'ldTyped 11 '(Lsyl (imp lpd_datumTyped) anl) `(xSetP (xSetP ,(num-set 10) sxd_spSet) sxd_trSet)))))
						(exp (exp (exp ,(in (two-set 'sx_ldPair_set) (sort 'ldPair 2 `(Lsyl (imp lpd_datumPair) (iand ,(downs 2 'anl) ,(down 'anr))) '(xSetP sxd_trSet sxd_trSet))))))))))
		(define sym-of `(Lmpd anr ,(snd (snd '(Lsyl lwnWholeAll anl)))))
		(define sym-is (tr `(Lsyl lwkDatumC ,(fst sym-of)) `(Lsyl lpd_datumSym ,(snd sym-of))))
		(define no-sym `(Lmpd anr ,(fst '(Lsyl lwkSorts anl))))
		(theorem F lwkWords ((D class)) #"sx_isLDatum D -> lwkAll (lps_word D) (lpd_datum D)"
			(cases* '(La1i em)
				`(mpbird (Lsyl lwkAllC (iand (Lsyl lps_wordEq ,(fst sym-of)) ,sym-is)) (Lsyl lwkSymbol ,(snd sym-of)))
				`(mpbird (Lsyl lwkAllC (iand (Lsyl lwkOtherE anr) ,refl))
					,(no-form (λ (k) `(La1i ,(head-ne 'lwNone (car k))))
						(λ (k) (not-by (never (down no-sym) `(mpbird (Lsyl lwkIsSymC anr) (La1i (lwkIsSymbol ,(tset (cdr (name (caddr k))))))))))))))
		# the word of a datum by its head
		(define all-words '(lwNone lwQuote lwIf lwLambda lwLetrec lwSeq lwBad))
		(define F
			(fold
				(λ (u row)
					(let* ((k (car row)) (part (cdr row)) (of (λ (part) (cat part (car k)))))
						(add-theorem
							(add-theorem u (of "lwkHead") '((X class)) (str "sx_isLWord X /\\ sx_head X = sym_" (car k) " -> X = sx_" (car k))
								(apply open (cons '(Lsyl sx_isLWordInv anl)
									(map (λ (w) (list '() (if (eq? w (car k)) 'anr (never `(La1i ,(sx-sym-ne w (car k))) (tr (sym (head-of 'anr)) (down 'anr)))))) all-words))))
							(of "lwkForm") '((D class)) (str "sx_isLDatum D /\\ sx_head (lps_word D) = sym_" (car k) " -> lpd_datum D = " (cadr k))
							`(mpbid ,(part '(Lsyl lwkWords anl)) (Lsyl ,(of "lwkHead") (iand (Lsyl lps_wordTy anl) anr))))))
				F
				(zip cons keywords
					(list (λ (p) (fst (fst p))) (λ (p) (snd (fst p))) (λ (p) (fst (fst (snd p)))) (λ (p) (snd (fst (snd p)))) (λ (p) (snd (snd p)))))))

		# -- A name that can be bound
		(def F local lwkHashed ((L class) (dummy k set)) wff #"E. k L = lp_c sxt_hash k")
		(theorem F lwkNoHashC ((L K class)) #"L = K -> (~ lwkHashed L <-> ~ lwkHashed K)" (proof (by congr)))
		(theorem F lwkHashNil () #"lwkHashed lm_nil -> mz = u2"
			(open 'Lid (list '(k1) (fst `(xInjD ,(num-set 0) ,(num-set 0) ,(num-set 2) (xSetP ,(tset '(8 . 35)) xSetS) anr)))))
		(theorem F lwkNoHashNil () #"~ lwkHashed lm_nil" `(mt lwkHashNil ,(ne 0 2)))
		(theorem F lwkHashCode ((C R class)) #"lwkHashed (lp_c (natv C) (lpd_chars R)) -> natv C = sxt_hash"
			(open 'Lid
				(list '(k1)
					(snd `(xInjD ,(num-set 8) sxd_natvSet ,(num-set 8) ,(num-set 35)
						,(fst `(xInjD (xSetP ,(num-set 8) sxd_natvSet) sxd_spSet ,(tset '(8 . 35)) xSetS
							,(snd `(xInjD ,(num-set 2) (xSetP (xSetP ,(num-set 8) sxd_natvSet) sxd_spSet) ,(num-set 2) (xSetP ,(tset '(8 . 35)) xSetS) anr)))))))))
		(theorem F lwkNoHash ((W class)) #"lwiWord W /\ lwnFree W -> ~ lwkHashed (lpd_chars W)"
			(cases* '(Lsyl lwiListCases anl)
				`(mpbird (Lsyl lwkNoHashC ,(tr '(Lsyl lwiCharsC anr) '(La1i lpd_charsNil))) (La1i lwkNoHashNil))
				`(mpbird (Lsyl lwkNoHashC ,(tr `(Lsyl lwiCharsC ,(fst 'anr)) `(Lsyl (imp lpd_charsCons) ,parts-typed)))
					,(not-by
						(let ((typed (down parts-typed)))
							(never
								`(Lsyl lwkHashNone (iand ,typed
									(mpbird (Lsyl lwkHashIs ,(fst typed)) ,(mp* 'natvInj (fst typed) `(La1i ,(is-nat 35)) (tr '(Lsyl lwkHashCode anr) (sym `(La1i ,(value 35))))))))
								(tr (sym `(Lsyl sx_headEq (Lsyl lwkSymWord ,(fst (down 'anr))))) (downs 2 'anr))))))))
		(theorem F lwkFree ((W class)) #"lwiWord W /\ lwnFree W -> lt_free (lp_sym (lpd_chars W))"
			(with-dummies (k1)
				`(!! xPut l1 sxd_spSet (iand (sylc xPairEq ,refl ,(sym 'anr)) (mpbid (Lsyl lwkNoHashC ,(sym 'anr)) (Lsyl lwkNoHash anl))))))

		# -- A definition, and that of a lambda
		(theorem F lwkIfTrue ((P wff)) #"ws_if P sx_True sx_False = sx_True <-> P"
			`(ibii
				,(cases* '(La1i em) 'anr (never `(La1i ,(head-ne 'False 'True)) (tr (sym '(Lsyl ws_ifF anr)) 'anl)))
				ws_ifT))
		(theorem F lwkIfTrueC ((A B class)) #"A = B -> (A = sx_True <-> B = sx_True)" (proof (by congr)))
		(theorem F lwkDefine ((D class)) #"sx_isLDatum D -> (lps_define__p D = sx_True <-> lpd_datum D = lt_define)"
			(cases* '(La1i em)
				`(bitrd (Lsyl lwkIfTrueC (Lsyl ws_ifT anr)) (bitrd (La1i lwkIfTrue)
					(ibid
						(exp ,(tr (down sym-is) (tr '(Lsyl lwkNameC (Lsyl lwiCharsC anr)) '(La1i lwkNameDefine))))
						(exp (Lsyl lwkOnlyDefine (iand ,(down (snd sym-of)) ,(tr (sym (down sym-is)) 'anr)))))))
				`(ibid
					(exp ,(never `(La1i ,(head-ne 'False 'True)) (tr (sym '(Lsyl ws_ifF (Lsyl anr anl))) 'anr)))
					(exp ,(never (down no-sym) `(mpbird (Lsyl lwkIsSymC anr) (La1i (lwkIsSymbol ,(tset (cdr (name (codes "define"))))))))))))

		(def F local lwkIsLambda((V class) (dummy b set)) wff #"E. b V = lm_pair lt_lambda b")
		(theorem F lwkIsLambdaC ((V W class)) #"V = W -> (lwkIsLambda V <-> lwkIsLambda W)" (proof (by congr)))
		(theorem F lwkIsLambdaAt ((A B class) (ha #"xSet A") (hb #"xSet B")) #"lwkIsLambda (lm_pair A B) <-> A = lt_lambda"
			`(ibii
				,(open 'Lid (list '(b1) (fst `(xInjD ha hb ,(tset (name (codes "#lambda"))) xSetS
					,(snd `(xInjD ,(tset 2) (xSetP ha hb) ,(tset 2) (xSetP ,(tset (name (codes "#lambda"))) xSetS) anr))))))
				(!! xPut b1 hb (sylc xPairEq ,refl (sylc xPairEq anl ,(sym 'anr))))))
		(theorem F lwkLambda ((D class)) #"sx_isLDatum D -> (lps_lambda__p D = sx_True <-> lt_isLambda (lpd_datum D))"
			(cases* '(La1i em)
				(let* ((whole `(Lmpd anr ,(fst (snd '(Lsyl lwnWholeAll anl))))) (typed (snd whole)))
					`(bitrd (Lsyl lwkIfTrueC (Lsyl ws_ifT anr)) (bitrd (La1i lwkIfTrue)
						(bitrd
							(ibid
								(exp (Lsyl lwkFormlwLambda (iand ,(down (fst typed)) anr)))
								(exp ,(tr `(Lsyl sx_headEq (mpbird ,(fst (fst (snd `(Lsyl lwkWords ,(down (fst typed)))))) anr)) '(La1i sx_headNode))))
							(bitr4d (La1i (ax_mp (lwkIsLambdaAt sxd_trSet sxd_trSet) bicom))
								(Lsyl lwkIsLambdaC ,(tr `(Lsyl lwkDatumC ,(fst whole)) `(Lsyl (imp lpd_datumPair) ,typed))))))))
				`(ibid
					(exp ,(never `(La1i ,(head-ne 'False 'True)) (tr (sym '(Lsyl ws_ifF (Lsyl anr anl))) 'anr)))
					(exp ,(never `(Lmpd (Lsyl anr anl) ,(snd '(Lsyl lwkSorts (Lsyl anl anl))))
						(open 'anr (list '(b1) `(mpbird (Lsyl lwkIsPairC anr) (La1i (lwkIsPaired ,(tset (name (codes "#lambda"))) xSetS))))))))))

		# -- The primitives: the one with the name W has the number J
		(def F local lwkGlobal ((W J class)) wff #"pr (lp_sym (lpd_chars W)) (lm_prim (natv J)) e. lt_globals")
		(theorem F lwkGlobalC ((W V J K class)) #"W = V /\ J = K -> (lwkGlobal W J <-> lwkGlobal V K)" (proof (by congr)))
		(define primitives
			(map codes '("cons" "car" "cdr" "null?" "pair?" "eq?" "+" "-" "*" "quotient" "remainder" "=" "<" "integer?" "symbol?" "boolean?" "procedure?"
				"bytevector?" "list->bytevector" "bytevector-length" "bytevector-u8-ref" "typed?" "typed" "type-name" "inner" "error" "<<" ">>" "band" "bior" "bxor"
				"symbol->octets" "octets->symbol")))
		(define others (map codes '("values" "call-with-values" "apply")))
		(define eqv (codes "eqv?"))
		(define numbers (zip cons primitives (iota 0 1 (length primitives))))
		# each name of `lt_globals` with its value, in the order there
		(define globals
			(append (zip (λ (l n) (ilist l 5 n)) others '(0 1 2))
				(foldr (λ (p r) (let ((of (λ (l) (ilist l 6 (cdr p))))) (cons (of (car p)) (if (= (cdr p) 5) (cons (of eqv) r) r)))) '() numbers)))
		(theorem F lwkPrimC ((L K M N class)) #"L = K /\ M = N -> pr L (lm_prim M) = pr K (lm_prim N)" (proof (by congr)))
		(theorem F lwkFirst ((G L V class) (hl #"xSet (lp_sym L)") (hv #"xSet V")) #"pr (lp_sym L) V e. lt_has L V G" '(ax_mp (ax_mp (iani mEqId mEqId) orl) (bi2i (smSetAt hl hv))))
		(theorem F lwkBehind ((G L V K W class) (hl #"xSet (lp_sym L)") (hv #"xSet V") (ne #"lp_sym L = lp_sym K -> ~ lp_sym L = lp_sym K") (h #"pr (lp_sym L) V e. G"))
			#"pr (lp_sym L) V e. lt_has K W G"
			'(ax_mp (ax_mp (iani (ax_mp ne inot) h) orr) (bi2i (smSetAt hl hv))))
		# that the name L with the number N is in the table from the names BEFORE on
		(define (found l n before)
			(let ((sets (list (tset (name l)) (tset (cons 6 n)))))
				(if (equal? (caar before) l) `(lwkFirst ,@sets)
					`(lwkBehind ,@sets ,(differ l (caar before) 'Lid) ,(found l n (cdr before))))))
		(define F
			(fold
				(λ (u p)
					(lets ((l (car p)) (n (cdr p)))
						(add-theorem u (cat "lwkGlobal" (if (eq? l eqv) "Eqv" n)) '() (str "lwkGlobal " (word l) " " (digits n))
							`(ax_mp ,(found l n globals)
								(ax_mp (ax_mp (ax_mp (iani (ax_mp ,(word-chars l) lwkNameC) ,(value n)) lwkPrimC) Teqcom) xElL)))))
				F (cons (cons eqv 5) numbers)))
		# the names L of the primitives from the number K on
		(def F local lwkFrom ((W J L K class)) wff #"lwiWord W /\ lps_index W L K = sx_Some J -> lwkGlobal W J")
		(theorem F lwkFromNil ((W J K class)) #"sx_isNat K -> lwkFrom W J sx_Nil K"
			`(exp ,(never '(La1i lwiNoSome) (tr (sym `(Lsyl lwiIndexNil (iand ,(fst 'anr) anl))) (snd 'anr)))))
		(theorem F lwkFromCons ((W J X L K N class) (x #"lwiWord X") (l #"lwiFrame L") (k #"sx_isNat K") (n #"nat_inc K = N") (here #"lwkGlobal X K") (more #"lwkFrom W J L N"))
			#"lwkFrom W J (sx_Cons X L) K"
			(let ((typed `(iand (iand ,(down 'anl) (La1i (ax_mp (iani x l) lwnSomeCons))) (La1i k))))
				(cases* '(La1i em)
					`(mpbid (Lsyl lwkGlobalC (iand anr (Lsyl sx_Some_inj1 ,(tr (sym `(Lsyl lwiIndexHit (iand ,typed anr))) (down 'anr))))) (La1i here))
					`(Lsyl more (iand ,(down 'anl)
						,(tr (sym (tr `(Lsyl lwiIndexMiss (iand ,typed anr)) (mp* 'lps_indexEq refl refl '(La1i n)))) (down 'anr)))))))
		(define (next n)
			`(ax_mp (mEqTr (ax_mp ,(is-nat n) sxa_incV) (mEqTr (ax_mp ,(value n) Tsuceq) (mEqTr ,(suc n) (ax_mp ,(value (+ n 1)) Teqcom))))
				(ax_mp ,(is-nat (+ n 1)) (ax_mp (ax_mp ,(is-nat n) nat_incTy) natvInj))))
		(define (frame ls) (if (null? ls) "sx_Nil" (str "(sx_Cons " (word (car ls)) " " (frame (cdr ls)) ")")))
		# PART and N: the names LS are a frame, each a word
		(define (frame-cons part n) `(ax_mp (iani ,(cat part "Word" n) ,(cat part "Frame" (+ n 1))) lwnSomeCons))
		(define (frames u part ls)
			(let walk ((ls ls) (n 0))
				(define (add u typed) (add-theorem u (cat part "Frame" n) '() (str "lwiFrame " (frame ls)) typed))
				(if (null? ls) (add u 'sx_isList_Nil)
					(add (add-theorem (walk (cdr ls) (+ n 1)) (cat part "Word" n) '() (str "lwiWord " (word (car ls))) (is-word (car ls)))
						`(ax_mp ,(frame-cons part n) lwiFrameCons)))))
		(define F (frames F "lwk" primitives))
		(define F (frames F "lwo" others))
		(define F
			(let walk ((ls primitives) (n 0))
				(define (add u from) (add-theorem u (cat "lwkFrom" n) '((W J class)) (str "lwkFrom W J " (frame ls) " " (digits n)) from))
				(if (null? ls) (add F `(ax_mp ,(is-nat n) lwkFromNil))
					(add (walk (cdr ls) (+ n 1))
						`(lwkFromCons ,(cat "lwkWord" n) ,(cat "lwkFrame" (+ n 1)) ,(is-nat n) ,(next n) ,(cat "lwkGlobal" n) ,(cat "lwkFrom" (+ n 1)))))))
		(theorem F lwkPrimitive ((W J class)) #"lwiWord W /\ lps_global W = sx_Some J -> lwkGlobal W J"
			(cases* '(La1i em)
				`(mpbid (Lsyl lwkGlobalC (iand ,(sym 'anr) (Lsyl sx_Some_inj1 ,(tr (sym '(Lsyl ws_ifT anr)) (down 'anr))))) (La1i lwkGlobalEqv))
				`(Lsyl lwkFrom0 (iand ,(down 'anl) ,(tr (sym '(Lsyl ws_ifF anr)) (down 'anr))))))

		# -- A name that a form can define is none of them
		(def F local lwkNew ((W class)) wff (str #"(lwiWord W /\ ~ W = " (word eqv) #") /\ (lwnOut W lps_globals /\ lwnOut W " (frame others) ")"))
		(theorem F lwkOutOf ((W L class)) #"(lwiWord W /\ lwiFrame L) /\ ~ sx_head (lps_index W L sx_Z) = sym_Some -> lwnOut W L"
			(cases* '(Lsyl lwiIndexCases anl) 'anr (never (snd 'anl) (head-of (fst 'anr)))))
		(theorem F lwkNotTrue ((P wff) (A class)) #"~ ws_if P sx_True A = sx_True -> ~ P /\ ~ A = sx_True"
			`(ax_mp tru ,(cases* '(La1i em)
				`(exp ,(never 'anr '(Lsyl ws_ifT (Lsyl anr anl))))
				`(exp (iand (Lsyl anr anl) ,(not-by (never (down 'anr) (tr `(Lsyl ws_ifF ,(downs 2 'anr)) 'anr))))))))
		(theorem F lwkNewOf ((W class)) #"lwiWord W /\ ~ lps_taken__p W = sx_True -> lwkNew W"
			(let* ((first '(Lsyl lwkNotTrue anr)) (no-prim (fst first))
					(no-eqv (not-by (never (down no-prim) (tr '(Lsyl sx_headEq (Lsyl ws_ifT anr)) '(La1i sx_headNode))))))
				`(iand (iand anl ,no-eqv)
					(iand
						(Lsyl lwkOutOf (iand (iand anl (La1i lps_globalsTy)) (mpbid (Lsyl noteq (Lsyl Teqeq1 (Lsyl sx_headEq (Lsyl ws_ifF ,no-eqv)))) ,no-prim)))
						(Lsyl lwkOutOf (iand (iand anl (La1i lwoFrame0)) ,(fst `(Lsyl lwkNotTrue ,(snd first)))))))))
		# what is not in the frame LS, from START, is none of its names
		(define (none-of u part ls start)
			(let walk ((u (add-theorem u (cat part "Out0") '((W class)) (str "lwkNew W -> lwnOut W " (frame ls)) start)) (ls ls) (n 0))
				(if (null? ls) u
					(let ((step `(mpbid (Lsyl lwnOutCons (iand (Lsyl anl anl) (La1i ,(frame-cons part n)))) ,(cat part "Out" n))))
						(walk
							(add-theorem
								(add-theorem u (cat part "Not" n) '((W class)) (str "lwkNew W -> ~ " (word (car ls)) " = W") (fst step))
								(cat part "Out" (+ n 1)) '((W class)) (str "lwkNew W -> lwnOut W " (frame (cdr ls))) (snd step))
							(cdr ls) (+ n 1))))))
		(define F (none-of F "lwk" primitives '(Lsyl anl anr)))
		(define F (none-of F "lwo" others '(Lsyl anr anr)))
		(theorem F lwkNotNamed ((W V class) (v #"lwiWord V") (h #"lwkNew W -> ~ V = W")) #"lwkNew W -> ~ lp_sym (lpd_chars W) = lp_sym (lpd_chars V)"
			(not-by (never '(Lsyl h anl) (sym '(Lsyl lwiName (iand (iand (Lsyl (Lsyl anl anl) anl) (La1i v)) anr))))))
		(theorem F lwkNameSet ((W class)) #"xSet (lp_sym (lpd_chars W))" `(xSetP ,(num-set 10) sxd_spSet))
		(theorem F lwkNotHas ((G L V X class) (P wff) (hx #"xSet X") (ne #"P -> ~ X = lp_sym L") (h #"P -> ~ X e. lt_names G")) #"P -> ~ X e. lt_names (lt_has L V G)"
			(not-by (open '(Lsyl (bi1i (!! lnNamesAt v1 hx)) anr)
				(list '(v1) (cases* '(Lsyl (bi1i (smSetAt hx xSetS)) anr)
					(never '(Lsyl ne (Lsyl anl (Lsyl anl anl))) (fst 'anr))
					(never '(Lsyl h (Lsyl anl (Lsyl anl anl))) `(Lsyl (bi2i (!! lnNamesAt v1 hx)) ,(ex '(v1) (snd 'anr)))))))))
		(define (add-class u name value) (put u 'decls (cons (list 'def name 'local (def-text name '() 'class value) #f) (get u 'decls '()))))
		# the table from its row N on
		(define (tail n) (if (= n (length globals)) "mz" (cat "lwkTail" n)))
		(define F
			(let walk ((rows globals) (n 0))
				(if (null? rows) F
					(let ((v (cdar rows)))
						(add-class (walk (cdr rows) (+ n 1)) (tail n)
							(str "lt_has " (chars (caar rows)) " " (if (= (car v) 5) (list-ref '("lm_values" "lm_cwv" "lm_apply") (cdr v)) (str "(lm_prim " (number (cdr v)) ")"))
								" " (tail (+ n 1))))))))
		# that a new name W is not the name L
		(define (not-the l)
			(define (at part ls) (let loop ((ls ls) (n 0)) (cond ((null? ls) #false) ((equal? (car ls) l) (cons part n)) (else (loop (cdr ls) (+ n 1))))))
			(let ((where (or (at "lwk" primitives) (at "lwo" others))))
				(if where `(lwkNotNamed ,(cat (car where) "Word" (cdr where)) ,(cat (car where) "Not" (cdr where)))
					`(lwkNotNamed ,(is-word eqv) ,(not-by (never '(Lsyl (Lsyl anr anl) anl) (sym 'anr)))))))
		(define F
			(let walk ((rows globals) (n 0))
				(define (add u proof) (add-theorem u (cat "lwkNone" n) '((W class)) (str "lwkNew W -> ~ lp_sym (lpd_chars W) e. lt_names " (tail n)) proof))
				(if (null? rows) (add F '(La1i (lnNames0 lwkNameSet)))
					(let ((l (caar rows)))
						(add (walk (cdr rows) (+ n 1))
							`(lwkNotHas lwkNameSet (Lsyl (bi1i (noteqi (ax_mp (ax_mp ,(word-chars l) lwkNameC) Teqeq2))) ,(not-the l)) ,(cat "lwkNone" (+ n 1))))))))
		(theorem F lwkUnbound ((W class)) #"lwkNew W -> ~ lp_sym (lpd_chars W) e. lt_names lt_globals" 'lwkNone0)
		(theorem F lwkUntaken ((W class)) #"lwiWord W /\ ~ lps_taken__p W = sx_True -> ~ lp_sym (lpd_chars W) e. lt_names lt_globals" '(Lsyl lwkUnbound lwkNewOf))))
