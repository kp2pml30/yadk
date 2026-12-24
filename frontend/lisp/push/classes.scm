# What the classes of the pushing's reader say of an octet
(define-library (frontend lisp push classes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(backend object proof eval)
		(frontend sx text terms)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend lisp push places) mp*)
		(only (frontend lisp push tables) digits number is-nat value)
		(prefix (only (logic word lia) F) logic/word/lia:)
		(prefix (only (frontend lisp push eqs) F) frontend/lisp/push/eqs:)
		(prefix (only (frontend lisp push takes) F) frontend/lisp/push/takes:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/classes"))
		(import-unit F frontend/lisp/push/takes:F)
		(import-unit F frontend/lisp/push/eqs:F)
		(import-unit F logic/word/lia:F)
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
		(define lines '(10 13))
		(define spaces '(9 11 12 32))
		(define F (facts F "lhcBlank" "lhcBlank" (append lines spaces)))
		(theorem F lhcClass ((G P wff) (C class)
				(inner #"G /\ (lps_class C = sx_lhInner /\ lhcWord (natv C)) -> P")
				(line #"G /\ (lps_class C = sx_lhLine /\ (sxt_lineEnd (natv C) /\ lhcBlank (natv C))) -> P")
				(space #"G /\ (lps_class C = sx_lhSpace /\ lhcBlank (natv C)) -> P")
				(opens #"G /\ (lps_class C = sx_lhOpen /\ natv C = sxt_open) -> P")
				(close #"G /\ (lps_class C = sx_lhClose /\ natv C = sxt_close) -> P")
				(digit #"G /\ (lps_class C = sx_lhDigit /\ sxt_decimal (natv C)) -> P")
				(sign #"G /\ (lps_class C = sx_lhSign /\ (natv C = sxt_plus \/ natv C = sxt_minus)) -> P")
				(hash #"G /\ (lps_class C = sx_lhHash /\ natv C = sxt_hash) -> P")
				(quote #"G /\ (lps_class C = sx_lhQuote /\ natv C = sxt_tick) -> P")
				(double #"G /\ (lps_class C = sx_lhDouble /\ natv C = lr_double) -> P")
				(bad #"G /\ lps_class C = sx_lhBad -> P"))
			#"G /\ sx_isNat C -> P"
			(lets
				((is (λ (n) (λ (typed) `(Lsyl (lhcIs ,(is-nat n) ,(value n)) (iand ,typed anr)))))
					(blank (λ (ns) (λ (typed) (among ns typed 'anr (λ (n) `(mpbird (Lsyl lhcBlankC anr) (La1i ,(cat "lhcBlank" n)))))))))
				(let walk
					((ks
							`((inner . ,(λ (typed) `(Lsyl lhcInner (iand ,typed anr))))
								(line . ,(λ (typed) `(iand ,(among lines typed 'anr (λ (n) (if (= n 10) '(orld anr) '(orrd anr)))) ,((blank lines) typed))))
								(space . ,(blank spaces)) (opens . ,(is 40)) (close . ,(is 41))
								(digit . ,(λ (typed) `(Lsyl (lhcFrom ,(is-nat 48) ,(is-nat 57) ,(value 48) ,(value 57)) (iand ,typed anr))))
								(sign . ,(λ (typed) (among '(43 45) typed 'anr (λ (n) (if (= n 43) '(orld anr) '(orrd anr))))))
								(hash . ,(is 35)) (quote . ,(is 39)) (double . ,(is 34))))
						(d 0) (rest #false))
					(let ((then (λ (p) (if rest (tr (down rest) p) p))))
						(if (null? ks) `(Lsyl bad (iand ,(downs d 'anl) ,rest))
							(cases* '(La1i em)
								`(Lsyl ,(caar ks) (iand ,(downs (+ d 1) 'anl) (iand ,(then '(Lsyl ws_ifT anr)) ,((cdar ks) (downs (+ d 1) 'anr)))))
								(walk (cdr ks) (+ d 1) (then '(Lsyl ws_ifF anr)))))))))
		(theorem F lhcEndsC ((C D class)) #"C = D -> (lhcEnds C <-> lhcEnds D)" (proof (by congr)))
		(define F (facts F "lhcEnds" "lhcEnds" '(40 41)))))
