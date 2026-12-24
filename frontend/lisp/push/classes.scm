# What the classes of the pushing's reader say of an octet
(define-library (frontend lisp push classes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(backend object proof eval)
		(frontend sx text terms)
		(only (frontend lisp source fine) add-theorem)
		(rename (only (frontend lisp push letters) F mp* digits number is-nat value) (F letters))
		(prefix (only (frontend lisp push takes) F) frontend/lisp/push/takes:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/classes"))
		(import-unit F frontend/lisp/push/takes:F)
		(import-unit F letters)
		(define (cat . xs) (string->symbol (foldr str "" xs)))

		# -- The tests, for an octet C and a closed number N with the value V
		(define no-false '(La1i obq_neFT))
		(theorem F lhcThen ((p wff) (A class)) #"ws_if p A sx_False = sx_True -> p /\ A = sx_True"
			(cases* '(La1i em)
				`(iand anr ,(tr (sym '(Lsyl ws_ifT anr)) 'anl))
				`(sylc absurd ,no-false ,(tr (sym '(Lsyl ws_ifF anr)) 'anl))))
		(theorem F lhcEither ((p wff) (A class)) #"ws_if p sx_True A = sx_True -> p \/ A = sx_True"
			(cases* '(La1i em) '(orld anr) `(orrd ,(tr (sym '(Lsyl ws_ifF anr)) 'anl))))
		(theorem F lhcTrueNe () #"~ sx_head sx_False = sym_True" `(mt ,(tr (sym '(La1i sx_headNode)) 'Lid) (mt Teqcom sym_True_ne_False)))
		(theorem F lhcAnd ((X Y class)) #"sx_isBool X /\ bool_and X Y = sx_True -> X = sx_True /\ Y = sx_True"
			`(Lmpd (Lsyl lhcThen anr) (exp (iand
				,(cases* '(Lsyl sx_isBoolInv (Lsyl anl anl)) 'anr
					`(sylc absurd (La1i lhcTrueNe) ,(tr (sym '(Lsyl sx_headEq anr)) '(Lsyl anl (Lsyl anr anl)))))
				,(snd 'anr)))))
		(theorem F lhcBetween ((A B C V W class)) #"(pNat C /\ (pNat A /\ pNat B)) /\ ((A = V /\ B = W) /\ (~ paLT C A /\ ~ paLT B C)) -> paLT V (ms C) /\ paLT C (ms W)"
			(proof (by lia :cert (((0 -1) (2 1)) ((3 1) (1 1))))))
		(theorem F lhcFrom ((C A B V W class) (a #"sx_isNat A") (b #"sx_isNat B") (v #"natv A = V") (w #"natv B = W"))
			#"sx_isNat C /\ lps_within C A B = sx_True -> sxt_from V (natv C) W"
			`(Lmpd (Lsyl lhcAnd (iand ,(mp* 'nat_leTy '(La1i a) 'anl) anr))
				(exp (Lsyl lhcBetween (iand (iand (Lsyl natvNat (Lsyl anl anl)) (La1i (iani (ax_mp a natvNat) (ax_mp b natvNat))))
					(iand (La1i (iani v w)) (iand
						(mpbid ,(mp* 'sxa_leV '(La1i a) '(Lsyl anl anl)) ,(fst 'anr))
						(mpbid ,(mp* 'sxa_leV '(Lsyl anl anl) '(La1i b)) ,(snd 'anr)))))))))
		(theorem F lhcIs ((C N V class) (n #"sx_isNat N") (v #"natv N = V")) #"sx_isNat C /\ nat_eq C N = sx_True -> natv C = V"
			(tr `(Lsyl natvEq (mpbid ,(mp* 'sxa_eqV 'anl '(La1i n)) anr)) '(La1i v)))
		(generate F (λ (env mutation)
			(map (λ (r) (equation env r))
				'((lhcAmongE (C N L) ((sx_isNat C) (sx_isList (sxt_Nat) (sx_Cons N L))) (lps_among C (sx_Cons N L)))
					(lhcAmongNilE (C) ((sx_isNat C) (sx_isList (sxt_Nat) (sx_Nil))) (lps_among C (sx_Nil)))))))
		(theorem F lhcAmong ((C N L V class) (n #"sx_isNat N") (v #"natv N = V") (l #"sx_isList sxt_Nat (sx_Cons N L)"))
			#"sx_isNat C /\ lps_among C (sx_Cons N L) = sx_True -> natv C = V \/ lps_among C L = sx_True"
			`(Lmpd (Lsyl lhcEither ,(tr (sym (mp* 'lhcAmongE 'anl '(La1i l))) 'anr))
				(orim1d (exp (Lsyl (lhcIs n v) (iand (Lsyl anl anl) anr))))))
		(theorem F lhcAmongNone ((C class) (P wff)) #"sx_isNat C /\ lps_among C sx_Nil = sx_True -> P"
			`(sylc absurd ,no-false ,(tr (sym (mp* 'lhcAmongNilE 'anl '(La1i sx_isList_Nil))) 'anr)))

		# -- The characters of a word
		(def F local lhcWord ((C class)) wff #"lhtLetter C /\ paLT C u80")
		(theorem F lhcWordC ((C D class)) #"C = D -> (lhcWord C <-> lhcWord D)" (proof (by congr)))
		# the ranges of `lps-inner?`: the first and the last, the place in `lr_inner`, whether it is above the digits
		(define ranges
			'((97 122 (orld (orrd (orrd (orld (orld (orld Lid)))))) #true)
				(60 90 (orld (orrd (orld (orld Lid)))) #true)
				(94 95 (orld (orrd (orld (orrd Lid)))) #true)
				(36 38 (orld (orld (orld (orrd Lid)))) #false)))
		(define (add-range u a b place above)
			(lets
				((from (str "pNat C /\\ sxt_from " (number a) " C " (number b) " -> ")) (out (cat "lhcOut" a)) (outside (list 'Lsyl out 'Lid))
					(no (λ (low high) (if above (str "~ paLT C (ms " high ")") (str "~ paLT " low " (ms C)"))))
					(not-from (λ (p) `(Lsyl (ax_mp ,(if above 'anr 'anl) con3) ,p))))
				(add-theorem
					(add-theorem u out '((C class))
						(str from "(" (no "sxt_c0" "sxt_c9") " /\\ (~ C = sxt_plus /\\ " (no "sxt_minus" "lr_point") ")) /\\ paLT C u80")
						(if above '(:steps (by lia :cert ((((0 1)) ((gt ((0 1))) ((0 1)))) ((1 1))))) '(:steps (by lia :cert ((((1 1)) ((lt ((1 1))) ((1 1)))) ((1 1)))))))
					(cat "lhcRange" a) '((C class)) (str from "lhcWord C")
					`(iand
						(iand (Lsyl ,place anr) (sylc obq_norI ,(not-from (fst (fst outside)))
							(sylc obq_norI ,(fst (snd (fst outside))) ,(not-from (snd (snd (fst outside)))))))
						,(snd outside)))))
		(define F (fold (λ (u r) (apply add-range (cons u r))) F ranges))
		(define others '(33 42 47 58 126))
		(define (facts u name says ns) (fold (λ (u n) (add-theorem u (cat name n) '() (str says " " (number n)) '(:steps (by ground)))) u ns))
		(define F (facts F "lhcOne" "lhcWord" others))
		(define (is-list ns) (if (null? ns) 'sx_isList_Nil `(ax_mp ,(is-list (cdr ns)) (ax_mp (ax_mp ,(is-nat (car ns)) sx_isNat_el) sx_isList_Cons))))
		# G -> Q from `lps_among C NS = sx_True` by P, where TYPED says that C is a `Nat`; ONE proves it from the equality with a number, 1 deeper
		(define (among ns typed p one)
			(if (null? ns) `(Lsyl lhcAmongNone (iand ,typed ,p))
				(cases* `(Lsyl (lhcAmong ,(is-nat (car ns)) ,(value (car ns)) ,(is-list ns)) (iand ,typed ,p))
					(one (car ns))
					(among (cdr ns) (down typed) 'anr one))))
		(theorem F lhcInner ((C class)) #"sx_isNat C /\ lps_inner__p C = sx_True -> lhcWord (natv C)"
			(let walk ((rs ranges) (typed 'anl) (p 'anr))
				(if (null? rs) (among others typed p (λ (n) `(mpbird (Lsyl lhcWordC anr) (La1i ,(cat "lhcOne" n)))))
					(lets ((a (car (car rs))) (b (cadr (car rs))) (typed-in (down typed)))
						(cases* (list 'Lsyl 'lhcEither p)
							`(Lsyl ,(cat "lhcRange" a) (iand (Lsyl natvNat ,typed-in) (Lsyl (lhcFrom ,(is-nat a) ,(is-nat b) ,(value a) ,(value b)) (iand ,typed-in anr))))
							(walk (cdr rs) typed-in 'anr))))))

		# -- The other classes
		(def F local lhcEnds ((C class)) wff #"~ lr_inner C /\ paLT C u80")
		(def F local lhcBlank ((C class)) wff #"lr_white C /\ lhcEnds C")
		(theorem F lhcBlankC ((C D class)) #"C = D -> (lhcBlank C <-> lhcBlank D)" (proof (by congr)))
		(def F local lhcGap ((C class)) wff #"~ sxt_lineEnd C /\ lhcBlank C")
		(theorem F lhcGapC ((C D class)) #"C = D -> (lhcGap C <-> lhcGap D)" (proof (by congr)))
		(define lines '(10 13))
		(define spaces '(9 11 12 32))
		(define F (facts F "lhcBlank" "lhcBlank" lines))
		(define F (facts F "lhcGap" "lhcGap" spaces))
		(theorem F lhcMakes ((C N V class) (n #"sx_isNat N") (v #"natv N = V")) #"sx_isNat C /\ natv C = V -> nat_eq C N = sx_True"
			`(mpbird ,(mp* 'sxa_eqV 'anl '(La1i n)) ,(mp* 'natvInj 'anl '(La1i n) (tr 'anr '(La1i (ax_mp v Teqcom))))))
		(theorem F lhcOr ((p wff) (A class)) #"p \/ A = sx_True -> ws_if p sx_True A = sx_True"
			(cases* '(La1i em) '(Lsyl ws_ifT anr)
				(tr '(Lsyl ws_ifF anr) (cases* 'anl '(sylc absurd (Lsyl anr anl) anr) 'anr))))
		(theorem F lhcAmongMakes ((C N L V class) (n #"sx_isNat N") (v #"natv N = V") (l #"sx_isList sxt_Nat (sx_Cons N L)"))
			#"sx_isNat C /\ (natv C = V \/ lps_among C L = sx_True) -> lps_among C (sx_Cons N L) = sx_True"
			(tr (mp* 'lhcAmongE 'anl '(La1i l)) `(Lsyl lhcOr ,(cases* 'anr '(orld (Lsyl (lhcMakes n v) (iand (Lsyl anl anl) anr))) '(orrd anr)))))
		(theorem F lhcLines ((C class)) #"sx_isNat C /\ sxt_lineEnd (natv C) -> lps_among C (sx_Cons (sx_B0 (sx_B1 (sx_B0 (sx_B1 sx_Z)))) (sx_Cons (sx_B1 (sx_B0 (sx_B1 (sx_B1 sx_Z)))) sx_Nil)) = sx_True"
			(let ((makes (λ (ns p) `(Lsyl (lhcAmongMakes ,(is-nat (car ns)) ,(value (car ns)) ,(is-list ns)) (iand (Lsyl anl anl) ,p)))))
				(cases* 'anr (makes lines '(orld anr)) (makes lines `(orrd ,(makes (cdr lines) '(orld anr)))))))
		(theorem F lhcClass ((G P wff) (C class)
				(inner #"G /\ (lps_class C = sx_lhInner /\ lhcWord (natv C)) -> P")
				(line #"G /\ (lps_class C = sx_lhLine /\ (sxt_lineEnd (natv C) /\ lhcBlank (natv C))) -> P")
				(space #"G /\ (lps_class C = sx_lhSpace /\ lhcGap (natv C)) -> P")
				(opens #"G /\ (lps_class C = sx_lhOpen /\ natv C = sxt_open) -> P")
				(close #"G /\ (lps_class C = sx_lhClose /\ natv C = sxt_close) -> P")
				(digit #"G /\ (lps_class C = sx_lhDigit /\ sxt_decimal (natv C)) -> P")
				(sign #"G /\ (lps_class C = sx_lhSign /\ (natv C = sxt_plus \/ natv C = sxt_minus)) -> P")
				(hash #"G /\ (lps_class C = sx_lhHash /\ natv C = sxt_hash) -> P")
				(tick #"G /\ (lps_class C = sx_lhQuote /\ natv C = sxt_tick) -> P")
				(dot #"G /\ (lps_class C = sx_lhDot /\ natv C = lr_point) -> P")
				(double #"G /\ (lps_class C = sx_lhDouble /\ natv C = lr_double) -> P")
				(bad #"G /\ (lps_class C = sx_lhBad /\ (~ sxt_lineEnd (natv C) /\ ~ natv C = lr_double)) -> P"))
			#"G /\ sx_isNat C -> P"
			(lets
				((is (λ (n) (λ (typed) `(Lsyl (lhcIs ,(is-nat n) ,(value n)) (iand ,typed anr)))))
					(blank (λ (name ns) (λ (typed) (among ns typed 'anr (λ (n) `(mpbird (Lsyl ,(cat name "C") anr) (La1i ,(cat name n)))))))))
				(let walk
					((ks
							`((inner . ,(λ (typed) `(Lsyl lhcInner (iand ,typed anr))))
								(line . ,(λ (typed) `(iand ,(among lines typed 'anr (λ (n) (if (= n 10) '(orld anr) '(orrd anr)))) ,((blank "lhcBlank" lines) typed))))
								(space . ,(blank "lhcGap" spaces)) (opens . ,(is 40)) (close . ,(is 41))
								(digit . ,(λ (typed) `(Lsyl (lhcFrom ,(is-nat 48) ,(is-nat 57) ,(value 48) ,(value 57)) (iand ,typed anr))))
								(sign . ,(λ (typed) (among '(43 45) typed 'anr (λ (n) (if (= n 43) '(orld anr) '(orrd anr))))))
								(hash . ,(is 35)) (tick . ,(is 39)) (dot . ,(is 46)) (double . ,(is 34))))
						(d 0) (rest #false))
					(let ((then (λ (p) (if rest (tr (down rest) p) p))))
						(if (null? ks)
							(let ((typed (down (downs d 'anr))))
								`(Lsyl bad (iand ,(downs d 'anl) (iand ,rest (iand
									(mtand ,(downs 9 'anr) (Lsyl lhcLines (iand ,typed anr)))
									(mtand anr (Lsyl (lhcMakes ,(is-nat 34) ,(value 34)) (iand ,typed anr))))))))
							(cases* '(La1i em)
								`(Lsyl ,(caar ks) (iand ,(downs (+ d 1) 'anl) (iand ,(then '(Lsyl ws_ifT anr)) ,((cdar ks) (downs (+ d 1) 'anr)))))
								(walk (cdr ks) (+ d 1) (then '(Lsyl ws_ifF anr)))))))))
		(theorem F lhcEndsC ((C D class)) #"C = D -> (lhcEnds C <-> lhcEnds D)" (proof (by congr)))
		(define F (facts F "lhcEnds" "lhcEnds" '(40 41)))

		# -- Which class is that of the ends of lines, and which that of "
		(define kinds
			'(("lhInner" "lhcWord C") ("lhLine" "sxt_lineEnd C /\\ lhcBlank C") ("lhSpace" "lhcGap C") ("lhOpen" "C = sxt_open") ("lhClose" "C = sxt_close")
				("lhDigit" "sxt_decimal C") ("lhSign" "C = sxt_plus \\/ C = sxt_minus") ("lhHash" "C = sxt_hash") ("lhQuote" "C = sxt_tick")
				("lhDot" "C = lr_point") ("lhDouble" "C = lr_double") ("lhBad" "~ sxt_lineEnd C /\\ ~ C = lr_double")))
		(define (says k) (str "(" (cadr k) ")"))
		(define F
			(fold (λ (u k) (add-theorem u (cat (car k) "KindC") '((C D class)) (str "C = D -> (" (says k) " <-> " (list->string (map (λ (c) (if (eq? c #\C) #\D c)) (string->list (says k)))) ")") '(:steps (by congr))))
				F kinds))
		# natv C = N -> `lps_class` of C is KIND
		(define (add-only u n kind)
			(let ((not-it (λ (k) (cat (car k) "Not" n))))
				(add-theorem
					(fold (λ (u k) (if (equal? (car k) kind) u
							(add-theorem u (not-it k) '((C class)) (str "C = " (number n) " -> ~ " (says k)) `(mpbird (noteqd ,(cat (car k) "KindC")) (La1i ,(cat (car k) "No" n))))))
						(fold (λ (u k) (if (equal? (car k) kind) u
								(add-theorem u (cat (car k) "No" n) '() (str "~ " (list->string (foldr (λ (c r) (if (eq? c #\C) (append (string->list (number n)) r) (cons c r))) '() (string->list (says k))))) '(:steps (by ground)))))
							u kinds) kinds)
					(cat "lhcOnly" n) '((C class)) (str "sx_isNat C /\\ natv C = " (number n) " -> lps_class C = sx_" kind)
					`(Lmpd anl (exp (lhcClass ,@(map (λ (k) (if (equal? (car k) kind) '(Lsyl anl anr) `(sylc absurd (Lsyl ,(not-it k) (Lsyl anr anl)) (Lsyl anr anr)))) kinds)))))))
		(define F (add-only (add-only (add-only F 10 "lhLine") 13 "lhLine") 34 "lhDouble"))
		(theorem F lhcLineHead ((C class)) #"sx_isNat C /\ sxt_lineEnd (natv C) -> lps_class C = sx_lhLine"
			(cases* 'anr '(Lsyl lhcOnly10 (iand (Lsyl anl anl) anr)) '(Lsyl lhcOnly13 (iand (Lsyl anl anl) anr))))
		# the other way, of the class by its head
		(define (from-head kind fact)
			`(Lmpd anl (exp (lhcClass ,@(map (λ (k)
				(if (equal? (car k) kind) fact
					`(sylc absurd (La1i ,(sx-sym-ne (string->symbol (car k)) (string->symbol kind)))
						,(tr (sym (tr '(Lsyl sx_headEq (Lsyl anl anr)) '(La1i sx_headNode))) '(Lsyl anr anl))))) kinds)))))
		(theorem F lhcLineOf ((C class)) #"sx_isNat C /\ sx_head (lps_class C) = sym_lhLine -> sxt_lineEnd (natv C)" (from-head "lhLine" '(Lsyl anl (Lsyl anr anr))))
		(theorem F lhcOpenOf ((C class)) #"sx_isNat C /\ sx_head (lps_class C) = sym_lhOpen -> natv C = sxt_open" (from-head "lhOpen" '(Lsyl anr anr)))
		(theorem F lhcDoubleOf ((C class)) #"sx_isNat C /\ sx_head (lps_class C) = sym_lhDouble -> natv C = lr_double" (from-head "lhDouble" '(Lsyl anr anr)))))
