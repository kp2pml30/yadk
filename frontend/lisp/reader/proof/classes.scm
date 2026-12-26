# What the class of an octet says of it to the machine of ../../source/read.mm0
(define-library (frontend lisp reader proof classes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend lisp push letters) number)
		(prefix (only (frontend lisp push classes) F) frontend/lisp/push/classes:))
	(export F kinds kind-text)
	(begin
		(define F (unit "frontend/lisp/reader/proof/classes"))
		(import-unit F frontend/lisp/push/classes:F)
		(define (cat . xs) (string->symbol (foldr str "" xs)))
		(define (lines . xs) (foldr string-append "" xs))
		(def F lrn_space ((C class)) wff #"(C = sxt_tab \/ C = sxt_space) \/ (C = Tb1 (Tb1 u2) \/ C = Tb0 (Tb0 (Tb1 u1)))")
		(def F lrn_letter ((C class)) wff
			(lines "((sxt_from sxt_a C sxt_z \\/ sxt_from lr_less C sxt_cZ) \\/ (sxt_from lr_hat C sxt_under \\/ sxt_from lr_dollar C lr_and)) \\/ "
				"(((C = lr_bang \\/ C = sxt_star) \\/ (C = Tb1 (Tb1 (Tb1 (Tb1 u2))) \\/ C = lr_colon)) \\/ C = lr_tilde)"))
		(def F lrn_other ((C class)) wff #"~ sxt_lineEnd C /\ ~ C = lr_double")
		(def F lrn_class ((C K class)) wff
			(lines "(((K = mz /\\ sxt_lineEnd C \\/ K = u1 /\\ lrn_space C) \\/ (K = u2 /\\ C = sxt_open \\/ K = Tb1 u1 /\\ C = sxt_close)) \\/ "
				"((K = u4 /\\ sxt_decimal C \\/ K = Tb1 u2 /\\ (C = sxt_plus \\/ C = sxt_minus)) \\/ (K = Tb0 (Tb1 u1) /\\ lrn_letter C \\/ K = Tb1 (Tb1 u1) /\\ C = sxt_hash))) \\/ "
				"((K = u8 /\\ C = sxt_tick \\/ K = Tb1 u4 /\\ C = lr_point) \\/ (K = Tb0 (Tb1 u2) /\\ C = lr_double \\/ K = Tb1 (Tb1 u2) /\\ lrn_other C))"))

		# -- What each class says
		(define kinds
			'("sxt_lineEnd C" "lrn_space C" "C = sxt_open" "C = sxt_close" "sxt_decimal C" #"C = sxt_plus \/ C = sxt_minus" "lrn_letter C" "C = sxt_hash" "C = sxt_tick"
				"C = lr_point" "C = lr_double" "lrn_other C"))
		(define (kind-text n) (string-append "(" (list-ref kinds n) ")"))
		# G -> Q from `lrn_class C K` by P: ONE proves it for the N-th class, D deeper, from K = N /\ what it says
		(define (by-class p one)
			(let walk ((lo 0) (hi 12) (p p) (d 0))
				(if (= (- hi lo) 1) (one lo d)
					(let ((mid (if (= (- hi lo) 12) 8 (+ lo (quotient (- hi lo) 2)))))
						(cases* p (walk lo mid 'anr (+ d 1)) (walk mid hi 'anr (+ d 1)))))))
		(def F local lrnEnds ((C class)) wff #"~ lr_inner C /\ paLT C u80")
		(def F local lrnWord ((C class)) wff #"(lr_inner C /\ ~ C = lr_point) /\ paLT C u80")
		(def F local lrnBlank ((C class)) wff #"lr_white C /\ lrnEnds C")
		(define (congruence u name says) (add-theorem u (cat name "C") '((C D class)) (str "C = D -> (" says " C <-> " says " D)") '(:steps (by congr))))
		(define F (fold (λ (u n) (congruence u n n)) F '("lrnEnds" "lrnWord" "lrnBlank")))
		(theorem F lrnLineC ((C D class)) #"C = D -> (sxt_lineEnd C <-> sxt_lineEnd D)" (proof (by congr)))
		(theorem F lrnDecimalC ((C D class)) #"C = D -> (sxt_decimal C <-> sxt_decimal D)" (proof (by congr)))
		(define (facts u says name ns) (fold (λ (u n) (add-theorem u (cat name n) '() (str says (number n)) '(:steps (by ground)))) u ns))
		(define F (facts F "lrnBlank " "lrnBlank" '(9 10 11 12 13 32)))
		(define F (facts F "lrnEnds " "lrnEnds" '(40 41)))
		(define F (facts F "lrnWord " "lrnWord" '(33 42 43 45 47 58 126)))
		(define F (facts F "~ sxt_decimal " "lrnPlain" '(33 42 43 45 47 58 126)))
		(define F (facts F "~ sxt_lineEnd " "lrnInLine" '(9 32 11 12 33 34 35 39 40 41 42 43 45 46 47 58 126)))
		(define (of-value name congr) (λ (n) `(mpbird (Lsyl ,congr anr) (La1i ,(cat name n)))))
		(define (not-of-value name congr) (λ (n) `(mpbird (noteqd (Lsyl ,congr anr)) (La1i ,(cat name n)))))
		# ONE for each value of nested alternatives TREE
		(define (among p tree one) (if (pair? tree) (cases* p (among 'anr (car tree) one) (among 'anr (cdr tree) one)) (one tree)))
		(define spaces '((9 . 32) . (11 . 12)))
		(define signs '(43 . 45))
		(define others '(((33 . 42) . (47 . 58)) . 126))
		(theorem F lrnBlankLine ((C class)) #"sxt_lineEnd C -> lrnBlank C" (among 'Lid '(10 . 13) (of-value "lrnBlank" 'lrnBlankC)))
		(theorem F lrnBlankSpace ((C class)) #"lrn_space C -> lrnBlank C" (among 'Lid spaces (of-value "lrnBlank" 'lrnBlankC)))
		(theorem F lrnLineSpace ((C class)) #"lrn_space C -> ~ sxt_lineEnd C" (among 'Lid spaces (not-of-value "lrnInLine" 'lrnLineC)))
		(theorem F lrnLineSign ((C class)) #"C = sxt_plus \/ C = sxt_minus -> ~ sxt_lineEnd C" (among 'Lid signs (not-of-value "lrnInLine" 'lrnLineC)))
		(theorem F lrnWordSign ((C class)) #"C = sxt_plus \/ C = sxt_minus -> lrnWord C" (among 'Lid signs (of-value "lrnWord" 'lrnWordC)))
		(theorem F lrnPlainSign ((C class)) #"C = sxt_plus \/ C = sxt_minus -> ~ sxt_decimal C" (among 'Lid signs (not-of-value "lrnPlain" 'lrnDecimalC)))
		(theorem F lrnDigitOut ((C class)) #"pNat C /\ sxt_decimal C -> ((paLT sxt_minus (ms C) /\ paLT C (ms lr_colon)) /\ ~ C = lr_point) /\ paLT C u80"
			(proof (by lia :cert (((((0 1)) ((1 1))) (gt ((0 1)))) ((1 1))))))
		(theorem F lrnWordDigit ((C class)) #"pNat C /\ sxt_decimal C -> lrnWord C"
			`(iand (iand (orld (orld (orrd (orrd ,(fst (fst 'lrnDigitOut)))))) ,(snd (fst 'lrnDigitOut))) ,(snd 'lrnDigitOut)))
		(theorem F lrnLetterFine ((C class)) #"pNat C /\ lrn_letter C -> lhcWord C"
			(let ((range (λ (a) `(Lsyl ,(cat "lhcRange" a) (iand ,(downs 3 'anl) anr)))) (one (λ (n) `(mpbird (Lsyl lhcWordC anr) (La1i ,(cat "lhcOne" n))))))
				(cases* 'anr
					(cases* 'anr (cases* 'anr (range 97) (range 60)) (cases* 'anr (range 94) (range 36)))
					(among 'anr others one))))
		(theorem F lrnPointC ((C D class)) #"C = D -> (sxt_from sxt_minus C lr_point <-> sxt_from sxt_minus D lr_point)" (proof (by congr)))
		(theorem F lrnPoint () #"sxt_from sxt_minus lr_point lr_point" (proof (by ground)))
		(theorem F lrnWordLetter ((C class)) #"pNat C /\ lrn_letter C -> lrnWord C"
			`(Lsyl (iand (iand ,(fst 'anl) (mtand ,(snd 'anl) (orrd (orrd (mpbird (Lsyl lrnPointC anr) (La1i lrnPoint)))))) anr) lrnLetterFine))
		(theorem F lrnPlainLetter ((C class)) #"pNat C /\ lrn_letter C -> ~ sxt_decimal C" `(Lsyl (Lsyl (ax_mp orl con3) ,(snd 'anl)) lrnLetterFine))
		# what a word is of ends no line, and no string
		(define F (facts F "lrnEnds " "lrnEnds" '(34)))
		(theorem F lrnLineWord ((C class)) #"lrnWord C -> ~ sxt_lineEnd C" '(Lsyl (ax_mp (Lsyl anl (Lsyl anr lrnBlankLine)) con2) (Lsyl anl anl)))
		(theorem F lrnDoubleWord ((C class)) #"lrnWord C -> ~ C = lr_double" '(Lsyl (ax_mp (Lsyl anl (mpbird lrnEndsC (La1i lrnEnds34))) con2) (Lsyl anl anl)))
		(theorem F lrnDoubleC ((C D class)) #"C = D -> (C = lr_double <-> D = lr_double)" (proof (by congr)))
		(define F (fold (λ (u n) (add-theorem u (cat "lrnNoDouble" n) '() (str "~ " (number n) " = lr_double") '(:steps (by ground)))) F '(9 32 11 12 10 13 40 41 35 39 46)))

		# -- By the number of the class
		# K = N by P, so that K is on 1 side of M
		(define (outside m) (string-append "lrnFrom" (number->string m) "At"))
		(define F
			(fold (λ (u m) (fold (λ (u n) (add-theorem u (cat (outside m) n) '() (str "~ paLT " (number n) " " (number m)) '(:steps (by ground)))) u (iota m 1 12))) F '(2 4 7)))
		(define (from n m p) `(mpbird (noteqd (Lsyl word_ltCongL ,p)) (La1i ,(cat (outside m) n))))
		(define (to-below n m p) `(mpbird (Lsyl word_ltCongL ,p) (La1i ,(lt n m))))
		(define is '(Lsyl anl anr))
		(define says '(Lsyl anr anr))
		(define (blank p) `(iand (Lsyl anl ,p) (Lsyl anr (Lsyl anr ,p))))
		(theorem F pub lrn_ends((C K class)) #"(pNat C /\ pNat K) /\ (lrn_class C K /\ paLT K u4) -> ~ lr_inner C /\ paLT C u80"
			(by-class (fst '(Lsyl anr Lid)) (λ (n d)
				(case n
					((0) `(Lsyl anr (Lsyl lrnBlankLine ,says)))
					((1) `(Lsyl anr (Lsyl lrnBlankSpace ,says)))
					((2) `(mpbird (Lsyl lrnEndsC ,says) (La1i lrnEnds40)))
					((3) `(mpbird (Lsyl lrnEndsC ,says) (La1i lrnEnds41)))
					(else `(sylc absurd ,(from n 4 is) ,(downs d '(Lsyl anr anr))))))))
		(theorem F pub lrn_white((C K class)) #"(pNat C /\ pNat K) /\ (lrn_class C K /\ paLT K u2) -> lr_white C /\ paLT C u80"
			(by-class (fst '(Lsyl anr Lid)) (λ (n d)
				(case n
					((0) (blank `(Lsyl lrnBlankLine ,says)))
					((1) (blank `(Lsyl lrnBlankSpace ,says)))
					(else `(sylc absurd ,(from n 2 is) ,(downs d '(Lsyl anr anr))))))))
		(theorem F pub lrn_goesOn((C K class)) #"(pNat C /\ pNat K) /\ (lrn_class C K /\ (~ paLT K u4 /\ paLT K (Tb1 (Tb1 u1)))) -> (lr_inner C /\ ~ C = lr_point) /\ (paLT C u80 /\ (~ K = u4 -> ~ sxt_decimal C))"
			(by-class (fst '(Lsyl anr Lid)) (λ (n d)
				(let* ((nat-c (downs d '(Lsyl anl anl))) (word (λ (p last) `(iand (Lsyl anl ,p) (iand (Lsyl anr ,p) ,last)))))
					(case n
						((4) (word `(Lsyl lrnWordDigit (iand ,nat-c ,says)) `(exp (sylc absurd anr ,(down is)))))
						((5) (word `(Lsyl lrnWordSign ,says) `(Lsyl ax_1 (Lsyl lrnPlainSign ,says))))
						((6) (word `(Lsyl lrnWordLetter (iand ,nat-c ,says)) `(Lsyl ax_1 (Lsyl lrnPlainLetter (iand ,nat-c ,says)))))
						(else (if (< n 4)
							`(sylc absurd ,(downs d '(Lsyl anl (Lsyl anr anr))) ,(to-below n 4 is))
							`(sylc absurd ,(from n 7 is) ,(downs d '(Lsyl anr (Lsyl anr anr)))))))))))
		(theorem F pub lrn_notLine((C K class)) #"(pNat C /\ lrn_class C K) /\ ~ K = mz -> ~ sxt_lineEnd C"
			(by-class (snd 'anl) (λ (n d)
				(let* ((nat-c (downs d '(Lsyl anl anl))))
					(case n
						((0) `(sylc absurd ,(downs d 'anr) ,is))
						((1) `(Lsyl lrnLineSpace ,says))
						((4) `(Lsyl lrnLineWord (Lsyl lrnWordDigit (iand ,nat-c ,says))))
						((5) `(Lsyl lrnLineSign ,says))
						((6) `(Lsyl lrnLineWord (Lsyl lrnWordLetter (iand ,nat-c ,says))))
						((11) `(Lsyl anl ,says))
						(else `(mpbird (noteqd (Lsyl lrnLineC ,says)) (La1i ,(cat "lrnInLine" (cdr (assq n '((2 . 40) (3 . 41) (7 . 35) (8 . 39) (9 . 46) (10 . 34)))))))))))))
		(theorem F pub lrn_notDouble((C K class)) #"(pNat C /\ lrn_class C K) /\ ~ K = Tb0 (Tb1 u2) -> ~ C = lr_double"
			(by-class (snd 'anl) (λ (n d)
				(let ((nat-c (downs d '(Lsyl anl anl))) (value (λ (m) `(mpbird (noteqd (Lsyl lrnDoubleC anr)) (La1i ,(cat "lrnNoDouble" m))))))
					(case n
						((10) `(sylc absurd ,(downs d 'anr) ,is))
						((0) (among says '(10 . 13) value))
						((1) (among says spaces value))
						((4) `(Lsyl lrnDoubleWord (Lsyl lrnWordDigit (iand ,nat-c ,says))))
						((5) `(Lsyl lrnDoubleWord (Lsyl lrnWordSign ,says)))
						((6) `(Lsyl lrnDoubleWord (Lsyl lrnWordLetter (iand ,nat-c ,says))))
						((11) `(Lsyl anr ,says))
						(else `(mpbird (noteqd (Lsyl lrnDoubleC ,says)) (La1i ,(cat "lrnNoDouble" (cdr (assq n '((2 . 40) (3 . 41) (7 . 35) (8 . 39) (9 . 46)))))))))))))
))
