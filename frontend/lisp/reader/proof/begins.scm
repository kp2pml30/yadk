# The reader's own words, which it reads before the text: they get the numbers from 0 to 57, in their order
(define-library (frontend lisp reader proof begins)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core form) def-text)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend lisp push letters) number)
		(only (frontend lisp source once) grows)
		(only (frontend lisp push ops) use-all)
		(only (frontend lisp push intro) close-0 close-1)
		(only (frontend lisp reader proof owns) letters hash-shape)
		(prefix (only (frontend lisp reader proof owns) F) frontend/lisp/reader/proof/owns:)
		(prefix (only (frontend lisp reader proof names) F) frontend/lisp/reader/proof/names:)
		(prefix (only (frontend lisp source decide) F) frontend/lisp/source/decide:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/begins"))
		(import-unit F frontend/lisp/reader/proof/owns:F)
		(import-unit F frontend/lisp/reader/proof/names:F)
		(import-unit F frontend/lisp/source/decide:F)
		(define (cat . xs) (string->symbol (foldr (λ (x s) (str x s)) "" xs)))
		(define own-words
			'("utf8" "pure" "bind" "op" "write" "read" "fail" "Ok" "Err" "io" "main" "define" "quote"
				"#quote" "#lambda" "#if" "#letrec" "#seq" "#let" "#t" "#true" "#f" "#false" "#u8"
				"cons" "car" "cdr" "null?" "pair?" "eq?" "+" "-" "*" "quotient" "remainder" "=" "<" "integer?" "symbol?" "boolean?" "procedure?" "bytevector?"
				"list->bytevector" "bytevector-length" "bytevector-u8-ref" "typed?" "typed" "type-name" "inner" "error"
				"eqv?" "values" "call-with-values" "apply" "+i" "-i" "+I" "-I"))
		(define many (length own-words))
		(define (add-def u name access sort binders body) (put u 'decls (cons (list 'def name access (def-text name binders sort body) #false) (get u 'decls '()))))
		(define (text l) (if (null? l) "lm_nil" (str "(lp_c " (number (car l)) " " (text (cdr l)) ")")))
		(define (letters-set l) (tset (letters l)))
		# a disjunction with a case for each of XS: its text, its tree, and the way to the case K
		(define (halves xs) (let ((n (quotient (length xs) 2))) (cons (take xs n) (drop xs n))))
		(define (either xs) (if (null? (cdr xs)) (car xs) (let ((h (halves xs))) (str "(" (either (car h)) #" \/ " (either (cdr h)) ")"))))
		(define (tree xs) (if (null? (cdr xs)) (car xs) (let ((h (halves xs))) (cons (tree (car h)) (tree (cdr h))))))
		(define (cases-of xs p k) (split (tree (iota 0 1 (length xs))) p (λ (i p d) (k (list-ref xs i) p d))))
		(define (side k n p) (if (= n 1) p (let ((h (quotient n 2))) (if (< k h) `(orld ,(side k h p)) `(orrd ,(side (- k h) (- n h) p))))))

		# -- The words, each as its characters, the last first
		(define words (zip (λ (w k) (cons k (reverse (string->list w)))) own-words (iota 0 1 many)))
		(define F (add-def F 'lrnWordPair 'local 'wff '((X class)) (either (map (λ (w) (str "X = pr " (number (car w)) " " (text (cdr w)))) words))))
		(def F local lrn_first ((N L class) (dummy x set)) wff #"E. x (x = pr N L /\ lrnWordPair x)")
		(theorem F lrnFirstSame ((N L M K class)) #"N = M /\ L = K -> (lrn_first N L <-> lrn_first M K)" (proof (by congr)))
		(define F
			(fold
				(λ (u w)
					(add-theorem u (cat "lrnFirst" (car w)) '() (str "lrn_first " (number (car w)) " " (text (cdr w)))
						`(ax_mp tru (!! xPut x1 ,(tset (cons (car w) (letters (cdr w)))) (iand anr ,(side (car w) many 'anr))))))
				F words))
		(define F (add-def F 'lrnFirstIs 'local 'wff '((N L class)) (either (map (λ (w) (str "(N = " (number (car w)) " /\\ L = " (text (cdr w)) ")")) words))))
		(theorem F lrnWordPairOf ((n l set)) #"lrn_first n l -> lrnFirstIs n l"
			(open 'Lid (list '(x)
				(cases-of words (snd 'anr) (λ (w p d)
					(side (car w) many `(Lsyl (xInjD xSetS xSetS ,(num-set (car w)) ,(letters-set (cdr w)) Lid) ,(tr (sym (downs d (fst 'anr))) p))))))))
		(define (word-cases p k) (cases-of words (list 'Lsyl 'lrnWordPairOf p) k))
		# the word K without its first I characters is a set
		(define (tail-set k i) (cat "lrnTailSet" k "x" i))
		(define F
			(fold
				(λ (u w)
					(let loop ((u u) (cs (reverse (cdr w))) (l '()) (i (length (cdr w))) (p (letters-set '())))
						(let ((u (add-theorem u (tail-set (car w) i) '() (str "xSet " (text l)) p)))
							(if (null? cs) u
								(loop u (cdr cs) (cons (car cs) l) (- i 1)
									`(xSetP ,(num-set 2) (xSetP ,(tset (cons 8 (car cs))) ,(tail-set (car w) i))))))))
				F words))
		(define cells `(xInjD ,(num-set 2) (xSetP (xSetP ,(num-set 8) hc) hr) ,(num-set 2) (xSetP (xSetP ,(num-set 8) hd) hs) Lid))
		(define insides `(xInjD (xSetP ,(num-set 8) hc) hr (xSetP ,(num-set 8) hd) hs (Lsyl anr ,cells)))
		(theorem F lrnCharRest ((C D R S class) (hc #"xSet C") (hd #"xSet D") (hr #"xSet R") (hs #"xSet S")) #"lp_c C R = lp_c D S -> R = S" `(Lsyl anr ,insides))
		(theorem F lrnCharApart ((Q wff) (C D R S class) (ne #"~ C = D") (hc #"xSet C") (hd #"xSet D") (hr #"xSet R") (hs #"xSet S")) #"lp_c C R = lp_c D S -> Q"
			`(sylc absurd (La1i ne) (Lsyl anr (xInjD ,(num-set 8) hc ,(num-set 8) hd (Lsyl anl ,insides)))))
		(theorem F lrnNilApart ((Q wff) (C R class) (hc #"xSet C") (hr #"xSet R")) #"lp_c C R = lm_nil -> Q"
			`(sylc absurd (La1i ,(ne 2 0)) (Lsyl anl (xInjD ,(num-set 2) (xSetP (xSetP ,(num-set 8) hc) hr) ,(num-set 0) ,(num-set 0) Lid))))
		# anything, from P: G -> A = B of 2 words that differ
		(define (apart a b p)
			(let loop ((as (cdr a)) (bs (cdr b)) (i 1) (p p))
				(define (sets) (list (num-set (car as)) (num-set (car bs)) (tail-set (car a) i) (tail-set (car b) i)))
				(cond
					((null? as) `(Lsyl (lrnNilApart ,(num-set (car bs)) ,(tail-set (car b) i)) ,(sym p)))
					((null? bs) `(Lsyl (lrnNilApart ,(num-set (car as)) ,(tail-set (car a) i)) ,p))
					((= (car as) (car bs)) (loop (cdr as) (cdr bs) (+ i 1) `(Lsyl (lrnCharRest ,@(sets)) ,p)))
					(else `(Lsyl (lrnCharApart ,(ne (car as) (car bs)) ,@(sets)) ,p)))))
		# 1 number has 1 word, and that word only this number
		(define F
			(fold
				(λ (u w)
					(let ((k (car w)) (cs (cdr w)))
						(add-theorem
							(add-theorem u (cat "lrnFirstWord" k) '((n l set)) (str "n = " (number k) #" /\ lrn_first n l -> l = " (text cs))
								(word-cases 'anr (λ (v p d) (if (= (car v) k) (snd p) (not= k (car v) (downs d 'anl) (fst p))))))
							(cat "lrnFirstNumber" k) '((n l set)) (str "l = " (text cs) #" /\ lrn_first n l -> n = " (number k))
							(word-cases 'anr
								(λ (v p d) (if (= (car v) k) (fst p) (apart w v (tr (sym (downs d 'anl)) (snd p)))))))))
				F words))
		(theorem F lrnFirstFun ((n l k set)) #"lrn_first n l /\ lrn_first n k -> k = l"
			(word-cases 'anl (λ (v p d) (to `(Lsyl ,(cat "lrnFirstWord" (car v)) (iand ,(fst p) ,(downs d 'anr))) (snd p)))))
		(theorem F lrnFirstOne ((n k l set)) #"lrn_first n l /\ lrn_first k l -> k = n"
			(word-cases 'anl (λ (v p d) (to `(Lsyl ,(cat "lrnFirstNumber" (car v)) (iand ,(snd p) ,(downs d 'anr))) (fst p)))))

		# -- The first N words have their numbers, and no other word has one
		(def F local lrnBegunAs ((K W class) (dummy l set)) wff #"E. l (lrn_spells mz W l /\ lrn_first K l)")
		(def F local lrnBegunIn ((N K W class)) wff #"(pNat K /\ paLT K N) /\ lrnBegunAs K W")
		(theorem F lrnBegunLow ((N K W class)) #"lrnBegunIn N K W -> pNat K /\ paLT K N" 'anl)
		(theorem F lrnBegunHow ((N K W class)) #"lrnBegunIn N K W -> lrnBegunAs K W" 'anr)
		(def F local lrnBegunHas ((Y N class) (dummy w k set)) wff #"A. w A. k (pr w k e. Y -> lrnBegunIn N k w)")
		(def F local lrnBegunOwn ((Y N class) (dummy k l set)) wff #"A. k A. l ((pNat k /\ paLT k N) /\ lrn_first k l -> lrn_own Y k l)")
		(def F local lrn_begun ((Y N class)) wff #"lrnBegunHas Y N /\ lrnBegunOwn Y N")
		(theorem F lrnBegunHasC ((Y N W K V J class)) #"W = V /\ K = J -> ((pr W K e. Y -> lrnBegunIn N K W) <-> (pr V J e. Y -> lrnBegunIn N J V))" (proof (by congr)))
		(theorem F lrnBegunOwnC ((Y N K L J M class))
			#"K = J /\ L = M -> (((pNat K /\ paLT K N) /\ lrn_first K L -> lrn_own Y K L) <-> ((pNat J /\ paLT J N) /\ lrn_first J M -> lrn_own Y J M))" (proof (by congr)))
		(theorem F lrnBegunHasAt ((Y N class) (w k set)) #"lrnBegunHas Y N -> pr w k e. Y -> lrnBegunIn N k w" (use-all '(w1 k1) '(w k) 'lrnBegunHasC))
		(theorem F lrnBegunOwnAt ((Y N class) (k l set)) #"lrnBegunOwn Y N -> (pNat k /\ paLT k N) /\ lrn_first k l -> lrn_own Y k l" (use-all '(k1 l1) '(k l) 'lrnBegunOwnC))
		(theorem F lrnBegunIs ((Y N class) (w k set)) #"lrn_begun Y N -> pr w k e. Y -> lrnBegunIn N k w" '(Lsyl lrnBegunHasAt anl))
		(theorem F lrnBegunWord ((Y N class) (k l set)) #"lrn_begun Y N -> (pNat k /\ paLT k N) /\ lrn_first k l -> lrn_own Y k l" '(Lsyl lrnBegunOwnAt anr))
		(theorem F lrn_begunNone () #"lrn_begun mz mz"
			`(iani (!! ax_gen w1 (!! ax_gen k1 (sylc absurd (La1i lnNot0) Lid)))
				(!! ax_gen k1 (!! ax_gen l1 (sylc absurd (Lsyl ordZeroLeast ,(fst 'anl)) ,(snd 'anl))))))
		(theorem F lrnBegunClash0 ((Y class) (n w l k set)) #"((lrn_begun Y n /\ pNat n) /\ (lrn_spells mz w l /\ lrn_first n l)) /\ pr w k e. Y -> ~ n = n"
			(let ((in `(Lmpd anr (Lsyl lrnBegunIs ,(fst (fst 'anl))))))
				(open `(Lsyl lrnBegunHow ,in) (list '(m)
					(let* ((given (fst (up 1))) (l-m `(Lsyl lrn_spellsSame (iand ,(fst (snd given)) ,(fst 'anr))))
							(k-n `(Lsyl lrnFirstOne (iand ,(snd (snd given)) (mpbid (Lsyl lrnFirstSame (iand ,refl ,l-m)) ,(snd 'anr))))))
						`(sylc absurd (Lsyl ordIrrefl ,(snd (fst given))) (mpbid (Lsyl word_ltCongL ,k-n) ,(down (snd `(Lsyl lrnBegunLow ,in))))))))))
		(theorem F lrnBegunHere ((Y class) (n w l set)) #"((lrn_begun Y n /\ pNat n) /\ (lrn_spells mz w l /\ lrn_first n l)) /\ lrt_has Y w -> ~ n = n"
			(open 'anr (list '(q1) `(Lsyl lrnBegunClash0 (iand ,(fst (up 1)) anr)))))
		(theorem F lrn_begunLacks ((Y class) (n w l set)) #"(lrn_begun Y n /\ pNat n) /\ (lrn_spells mz w l /\ lrn_first n l) -> lrt_lacks Y w"
			'(lrnNotOf lrnBegunHere))
		(theorem F lrnUpOr ((K N class)) #"((pNat K /\ pNat N) /\ paLT K (ms N)) /\ ~ paLT K N -> K = N"
			(let ((k (fst (fst 'anl))) (n (snd (fst 'anl))))
				(cases* `(sylc ordSuccBound ,k ,(snd 'anl))
					`(mpbid (sylc pPeano2 ,(down k) ,(down n)) anr)
					`(sylc absurd ,(down 'anr) (mpbid (sylc ordSucc ,(down k) ,(down n)) anr)))))
		(theorem F lrnUpLt ((K N class)) #"(pNat K /\ pNat N) /\ paLT K N -> paLT K (ms N)" (proof (by lia :cert ((0 1)))))
		(theorem F lrnUpSelf ((N class)) #"pNat N -> paLT N (ms N)" (proof (by lia)))
		(define given #"(lrn_begun Y n /\ pNat n) /\ (lrn_spells mz w l /\ lrn_first n l)")
		(define more "(lt_add Y (pr w n))")
		(define set2 '(La1i (xSetP xSetS xSetS)))
		(theorem F lrnInC ((W K V J Y class)) #"W = V /\ K = J -> (pr W K e. Y <-> pr V J e. Y)" (proof (by congr)))
		(theorem F lrnBegunInC ((N K W J V class)) #"K = J /\ W = V -> (lrnBegunIn N K W <-> lrnBegunIn N J V)" (proof (by congr)))
		(theorem F lrnBegunInMore ((Y class) (n w l v k set)) (str "(" given #") /\ pr v k e. " more " -> lrnBegunIn (ms n) k v")
			(let ((nat-n (snd (fst (up 2)))))
				(cases* `(Lsyl lrtAddOut (iand anr ,set2))
					(let* ((in `(Lmpd anr (Lsyl lrnBegunIs ,(fst (fst (up 2)))))) (k `(Lsyl lrnBegunLow ,in)))
						`(iand (iand ,(fst k) (Lsyl lrnUpLt (iand (iand ,(fst k) ,nat-n) ,(snd k)))) (Lsyl lrnBegunHow ,in)))
					(let ((is '(Lsyl (xInjD xSetS xSetS xSetS xSetS Lid) anr)))
						`(mpbird (Lsyl lrnBegunInC (iand ,(snd is) ,(fst is))) (iand (iand ,nat-n (Lsyl lrnUpSelf ,nat-n)) (!! xPut l1 xSetS
							(iand (mpbird (Lsyl lrnSpellsC (iand ,refl anr)) ,(fst (snd (up 3)))) (mpbird (Lsyl lrnFirstSame (iand ,refl anr)) ,(snd (snd (up 3))))))))))))
		(theorem F lrnBegunOwnMore ((Y class) (n w l k m set)) (str "(" given #") /\ ((pNat k /\ paLT k (ms n)) /\ lrn_first k m) -> lrn_own " more " k m")
			(let ((nat-n (snd (fst (up 2)))) (k (fst (snd (up 1)))) (is (snd (snd (up 1)))))
				(cases* '(La1i em)
					(open `(Lmpd (iand (iand ,(fst k) anr) ,is) (Lsyl lrnBegunWord ,(fst (fst (up 2))))) (list '(v)
						(ex '(v) `(iand (Lsyl lrtAddIn (iand ,set2 (orld ,(fst 'anr)))) ,(snd 'anr)))))
					(let* ((k-n `(Lsyl lrnUpOr (iand (iand (iand ,(fst k) ,nat-n) ,(snd k)) anr)))
							(m-l `(Lsyl lrnFirstFun (iand ,(snd (snd (up 2))) (mpbid (Lsyl lrnFirstSame (iand ,k-n ,refl)) ,is)))))
						`(!! xPut v1 xSetS (iand
							(Lsyl lrtAddIn (iand (La1i (xSetP xSetS xSetS)) (orrd (sylc xPairEq anr ,(down k-n)))))
							(mpbird (Lsyl lrnSpellsC (iand anr ,(down m-l))) ,(fst (snd (up 3))))))))))
		(theorem F lrn_begunMore ((Y class) (n w l set)) (str given #" -> lrn_begun " more " (ms n)")
			`(iand (!! iald w1 (!! iald k1 (exp lrnBegunInMore))) (!! iald k1 (!! iald l1 (exp lrnBegunOwnMore)))))

		# -- All of them
		(theorem F lrn_begunOwn ((Y class) (k l set)) (str "lrn_begun Y " (number many) #" /\ lrn_first k l -> lrn_own Y k l")
			`(Lmpd (iand ,(word-cases 'anr (λ (v p d) `(iand (mpbird (Lsyl lgNatC ,(fst p)) (La1i ,(nat (car v)))) (mpbird (Lsyl word_ltCongL ,(fst p)) (La1i ,(lt (car v) many))))))
					anr) (Lsyl lrnBegunWord anl)))
		(theorem F lrnOwnC ((Y N L M K class)) #"N = M /\ L = K -> (lrn_own Y N L <-> lrn_own Y M K)" (proof (by congr)))
		(define F
			(fold
				(λ (u w)
					(let ((k (car w)) (l (text (cdr w))))
						(add-theorem u (cat "lrnBegunOwn" k) '((Y class)) (str "lrn_begun Y " (number many) " -> lrn_own Y " (number k) " " l)
							`(!! opsUse k1 (La1i ,(num-set k)) (!! opsUse l1 (La1i ,(letters-set (cdr w)))
								(mpbid (Lsyl lrnOwnC (iand ,(at 2 1) ,(at 2 2))) (Lsyl lrn_begunOwn (iand ,(up 2)
									(mpbird (Lsyl lrnFirstSame (iand ,(at 2 1) ,(at 2 2))) (La1i ,(cat "lrnFirst" k)))))))))))
				F words))
		(define (own k) (cat "lrnBegunOwn" k))
		(define (owns-of t k)
			(if (pair? t) (lets ((a k (owns-of (car t) k)) (b k (owns-of (cdr t) k))) (values `(iand ,a ,b) k)) (values (own k) (+ k 1))))
		(theorem F lrn_begunOwns ((Y class)) (str #"(lrt_once Y /\ lrt_sole Y) /\ lrn_begun Y " (number many) " -> lrn_owns Y")
			(lets ((hashes k (owns-of hash-shape 13)))
				`(iand anl (Lsyl (iand ,hashes (iand ,(own 12) (iand (iand ,(own 54) ,(own 55)) (iand ,(own 56) ,(own 57))))) anr))))
		(theorem F lrc_begunKnows ((Y class)) (str "lrn_begun Y " (number many) " -> lrc_knows Y")
			(lets ((names k (owns-of '((((#t . #t) . (#t . #t)) . ((#t . #t) . #t)) . ((#t . #t) . #t)) 0))) names))

		# -- Their octets, each word with a space behind it: the word N has begun with the characters P, the last first, and R is what is left
		(def F local lrnLeftEdge ((i y set) (dummy n c p r set)) wff
			(str "y = pr " (number many) #" (pr lm_nil lm_nil) \/ (E. n E. c E. p E. r ((~ c = sxt_space /\ pr n (pr (lp_c c p) r) e. i) /\ y = pr n (pr p (lp_c c r))) \/ "
				#"E. n E. p E. r ((lrn_first n p /\ pr (ms n) (pr lm_nil r) e. i) /\ y = pr n (pr p (lp_c sxt_space r))))"))
		(def F local lrnLeftRule ((dummy i y set)) class #"relationClass i y (lrnLeftEdge i y)")
		(def F local lrn_left ((N P R class)) wff #"sx_ind lrnLeftRule (pr N (pr P R))")
		(theorem F lrnLeftC ((N P R M Q S class)) #"N = M /\ (P = Q /\ R = S) -> (lrn_left N P R <-> lrn_left M Q S)" (proof (by congr)))
		(theorem F lrnLeftEdgeC ((i y j x set)) #"i = j /\ y = x -> (lrnLeftEdge i y <-> lrnLeftEdge j x)" (proof (by congr)))
		(theorem F lrnLeftAt ((i y set)) #"iterEdge i y lrnLeftRule <-> lrnLeftEdge i y" `(!! relationAt i1 y1 @ exp @ Lsyl lrnLeftEdgeC (iand ,(eqs 'anl) ,(eqs 'anr))))
		(define (decided . more) `(:steps (by decide lrn_first lrn_left ,@more (same lrnFirstSame lrnLeftC))))
		(theorem F lrnLeftGrows ((r s y set) (bound z set)) #"A. z (z es. r -> z ec. s) /\ lrnLeftEdge r y -> lrnLeftEdge s y" (decided))
		(theorem F lrnLeftMono () #"sx_mono lrnLeftRule" (grows 'lrnLeftAt 'lrnLeftGrows))
		(define (step-1 facts u y) (str "((((((" facts ") /\\ u = " u ") /\\ z = " u ") /\\ y = " y #") /\ u es. i) /\ z es. i) -> lrnLeftEdge i y"))
		(theorem F lrnLeftEndStep ((y i set)) (str #"mz = mz /\ y = pr " (number many) " (pr lm_nil lm_nil) -> lrnLeftEdge i y") (decided))
		(theorem F lrnLeftCharStep ((n c p r u z y i set)) (step-1 "~ c = sxt_space" "pr n (pr (lp_c c p) r)" "pr n (pr p (lp_c c r))") (decided))
		(theorem F lrnLeftWordStep ((n p r u z y i set)) (step-1 "lrn_first n p" "pr (ms n) (pr lm_nil r)" "pr n (pr p (lp_c sxt_space r))") (decided))
		(theorem F lrnLeftChar ((n c p r set)) #"~ c = sxt_space /\ lrn_left n (lp_c c p) r -> lrn_left n p (lp_c c r)"
			(close-1 'lrnLeftAt 'lrnLeftCharStep '(n p 2 (8 . c) . r) 'anl 'anr))
		(theorem F lrnLeftWord ((n p r set)) #"lrn_first n p /\ lrn_left (ms n) lm_nil r -> lrn_left n p (lp_c sxt_space r)"
			(close-1 'lrnLeftAt 'lrnLeftWordStep '(n p 2 (8 . 32) . r) 'anl 'anr))
		# the same for sets
		(theorem F lrnLeftCharC ((N C P R M D Q S class)) #"N = M /\ (C = D /\ (P = Q /\ R = S)) -> (lrn_left N (lp_c C P) R <-> lrn_left M (lp_c D Q) S)" (proof (by congr)))
		(theorem F lrnLeftBehindC ((N C P R M D Q S class)) #"N = M /\ (C = D /\ (P = Q /\ R = S)) -> (lrn_left N P (lp_c C R) <-> lrn_left M Q (lp_c D S))" (proof (by congr)))
		(theorem F lrnLeftWordC ((N R M S class)) #"N = M /\ R = S -> (lrn_left (ms N) lm_nil R <-> lrn_left (ms M) lm_nil S)" (proof (by congr)))
		(theorem F lrnLeftNumberC ((N M R class)) #"N = M -> (lrn_left N lm_nil R <-> lrn_left M lm_nil R)" (proof (by congr)))
		(define four `(iand ,(at 4 1) (iand ,(at 4 2) (iand ,(at 4 3) ,(at 4 4)))))
		(theorem F lrnLeftChars ((N C P R class) (hn #"xSet N") (hc #"xSet C") (hp #"xSet P") (hr #"xSet R") (ne #"~ C = sxt_space") (h #"lrn_left N (lp_c C P) R"))
			#"lrn_left N P (lp_c C R)"
			`(ax_mp tru (!! opsUse n1 (La1i hn) (!! opsUse c1 (La1i hc) (!! opsUse p1 (La1i hp) (!! opsUse r1 (La1i hr)
				(mpbid (Lsyl lrnLeftBehindC ,four) (Lsyl lrnLeftChar (iand (mtand (La1i ne) ,(tr (sym (down (at 4 2))) 'anr)) (mpbird (Lsyl lrnLeftCharC ,four) (La1i h)))))))))))
		(theorem F lrnLeftWords ((N M P R class) (hn #"xSet N") (hp #"xSet P") (hr #"xSet R") (hm #"ms N = M") (hf #"lrn_first N P") (h #"lrn_left M lm_nil R"))
			#"lrn_left N P (lp_c sxt_space R)"
			`(ax_mp tru (!! opsUse n1 (La1i hn) (!! opsUse p1 (La1i hp) (!! opsUse r1 (La1i hr)
				(mpbid (Lsyl lrnLeftBehindC (iand ,(at 3 1) (iand ,refl (iand ,(at 3 2) ,(at 3 3))))) (Lsyl lrnLeftWord (iand
					(mpbird (Lsyl lrnFirstSame (iand ,(at 3 1) ,(at 3 2))) (La1i hf))
					(mpbird (Lsyl lrnLeftWordC (iand ,(at 3 1) ,(at 3 3))) (La1i (ax_mp h (bi2i (ax_mp hm lrnLeftNumberC)))))))))))))

		# the text from each word on, and that it is what is left before that word
		(define (rest-of k) (cat "lrnText" k))
		(define (rest-set k) (cat "lrnTextSet" k))
		(define (behind-set c r) `(xSetP ,(num-set 2) (xSetP ,(tset (cons 8 c)) ,r)))
		(define F (add-def F (rest-of many) 'local 'class '() "lm_nil"))
		(define F (add-theorem F (rest-set many) '() (str "xSet " (rest-of many)) (letters-set '())))
		(theorem F lrnLeftEnd () (str #"mz = mz -> lrn_left " (number many) " lm_nil lm_nil") (close-0 'lrnLeftAt 'lrnLeftEndStep (ilist many '(0 . 0) '(0 . 0))))
		(define F (add-theorem F (cat "lrnLeft" many) '() (str "lrn_left " (number many) " lm_nil " (rest-of many)) '(ax_mp mEqId lrnLeftEnd)))
		(define F
			(fold
				(λ (u w)
					(lets
						((k (car w)) (cs (cdr w)) (next (+ k 1))
							(u (add-def u (rest-of k) 'local 'class '() (fold (λ (t c) (str "(lp_c " (number c) " " t ")")) (str "(lp_c sxt_space " (rest-of next) ")") cs)))
							(behind (behind-set 32 (rest-set next)))
							(u (add-theorem u (rest-set k) '() (str "xSet " (rest-of k)) (fold (λ (p c) (behind-set c p)) behind cs))))
						(add-theorem u (cat "lrnLeft" k) '() (str "lrn_left " (number k) " lm_nil " (rest-of k))
							(let loop ((cs cs) (r behind)
									(p `(lrnLeftWords ,(num-set k) ,(letters-set cs) ,(rest-set next) ,(suc k) ,(cat "lrnFirst" k) ,(cat "lrnLeft" next))))
								(if (null? cs) p
									(loop (cdr cs) (behind-set (car cs) r)
										`(lrnLeftChars ,(num-set k) ,(num-set (car cs)) ,(letters-set (cdr cs)) ,r ,(ne (car cs) 32) ,p)))))))
				F (reverse words)))

		# the next octet: a character of the word, or the space behind the whole word
		(theorem F lrnLeftOut ((n p r set)) #"pr n (pr p r) e. sxuOf lrnLeftRule -> lrn_left n p r" 'sxuOfAt)
		(define next #"(~ c = sxt_space /\ lrn_left n (lp_c c p) r) \/ (c = sxt_space /\ (lrn_first n p /\ lrn_left (ms n) lm_nil r))")
		(define hyp #"(A. u (u es. i -> u ec. sxuOf lrnLeftRule) /\ lrnLeftEdge i z) /\ z = ")
		(define (inverted step) `(!! sxuInv z i u lrnLeftMono (Lsyl (!! ,step u) (anim1 (anim2 (bi1i lrnLeftAt))))))
		(theorem F lrnLeftNextStep ((n c p r i z set) (bound u set)) (str hyp "pr n (pr p (lp_c c r)) -> " next) (decided '(through lrnLeftOut)))
		(theorem F lrn_leftNext ((n c p r set)) (str "lrn_left n p (lp_c c r) -> " next) (inverted 'lrnLeftNextStep))
		(theorem F lrnLeftDoneStep ((n p i z set) (bound u set)) (str hyp "pr n (pr p lm_nil) -> n = " (number many)) (decided))
		(theorem F lrn_leftDone ((n p set)) (str "lrn_left n p lm_nil -> n = " (number many)) (inverted 'lrnLeftDoneStep))
		(define last-octet (fold (λ (n w) (+ n (length w))) 0 words))
		# each octet makes 4 steps at most, and the root is 1
		(theorem F pub lrn_startSteps ((I A class))
			(str #"((pNat I /\ pNat A) /\ ~ paLT " (number last-octet) #" I) /\ ~ paLT (pAdd (pMul u4 I) u1) A -> ~ paLT " (number (+ 1 (* 4 last-octet))) " A") (proof (by lia :cert ((1 1) (0 4)))))
))
