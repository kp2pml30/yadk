# The reader's own words, which have the first numbers: what is behind # is 1 of them, and what R7RS has as a number is none that a name may have
(define-library (frontend lisp reader proof owns)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend lisp push letters) number)
		(prefix (only (frontend lisp reader proof ends) F) frontend/lisp/reader/proof/ends:))
	(export F letters turned hash-shape)
	(begin
		(define F (unit "frontend/lisp/reader/proof/owns"))
		(import-unit F frontend/lisp/reader/proof/ends:F)
		(define (pair p q) `(sylc xPairEq ,p ,q))
		(define (cat . xs) (string->symbol (foldr (λ (x s) (str x s)) "" xs)))
		(define (num-set-of c) (tset (cons 8 c)))
		# the tree of a list of octets, for `tset`
		(define (letters l) (if (null? l) '(0 . 0) (cons 2 (cons (cons 8 (car l)) (letters (cdr l))))))
		(define (letters-set l) (tset (letters l)))
		(define (backwards s) (reverse (string->list s)))

		(def F lrn_own ((Y N L class) (dummy w set)) wff #"E. w (pr w N e. Y /\ lrn_spells mz w L)")
		(def F lrn_hashes ((Y class)) wff
			(flat #"(((lrn_own Y (Tb1 (Tb0 (Tb1 u1))) (lp_c3 sxt_e sxt_t sxt_o (lp_c3 sxt_u sxt_q sxt_hash lm_nil)) /\
					lrn_own Y (Tb0 (Tb1 (Tb1 u1))) (lp_c3 sxt_a lt_d lt_b (lp_c3 lt_m sxt_a lt_l (lp_c sxt_hash lm_nil)))) /\
					(lrn_own Y (Tb1 (Tb1 (Tb1 u1))) (lp_c3 sxt_f sxt_i sxt_hash lm_nil) /\
					lrn_own Y u10 (lp_c3 lt_c sxt_e lt_r (lp_c3 sxt_t sxt_e lt_l (lp_c sxt_hash lm_nil))))) /\
				((lrn_own Y (Tb1 u8) (lp_c3 sxt_q sxt_e sxt_s (lp_c sxt_hash lm_nil)) /\
					lrn_own Y (Tb0 (Tb1 u4)) (lp_c3 sxt_t sxt_e lt_l (lp_c sxt_hash lm_nil))) /\
					(lrn_own Y (Tb1 (Tb1 u4)) lrn_true /\ lrn_own Y (Tb0 (Tb0 (Tb1 u2))) (lp_c2 sxt_e sxt_u (lp_c3 lt_r sxt_t sxt_hash lm_nil))))) /\
				((lrn_own Y (Tb1 (Tb0 (Tb1 u2))) lrn_false /\ lrn_own Y (Tb0 (Tb1 (Tb1 u2))) (lp_c3 sxt_e sxt_s lt_l (lp_c3 sxt_a sxt_f sxt_hash lm_nil))) /\
					lrn_own Y (Tb1 (Tb1 (Tb1 u2))) (lp_c3 lt_c8 sxt_u sxt_hash lm_nil))"))
		(def F lrn_ownQuote ((Y class)) wff #"lrn_own Y (Tb0 (Tb0 (Tb1 u1))) (lp_c3 sxt_e sxt_t sxt_o (lp_c2 sxt_u sxt_q lm_nil))")
		(def F lrn_cI () class #"Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 u1)))))")
		(def F lrn_units ((Y class)) wff
			(flat #"(lrn_own Y (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 u1))))) (lp_c2 sxt_i sxt_plus lm_nil) /\ lrn_own Y (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 u1))))) (lp_c2 sxt_i sxt_minus lm_nil)) /\
				(lrn_own Y (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u1))))) (lp_c2 lrn_cI sxt_plus lm_nil) /\ lrn_own Y (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 u1))))) (lp_c2 lrn_cI sxt_minus lm_nil))"))
		(def F lrn_owns ((Y class)) wff #"(lrt_once Y /\ lrt_sole Y) /\ (lrn_hashes Y /\ (lrn_ownQuote Y /\ lrn_units Y))")

		(theorem F pub lrn_ownGrows ((Y Z N L class)) #"lrn_less Y Z /\ lrn_own Y N L -> lrn_own Z N L"
			(open 'anr (list '(w) (ex '(w) `(iand (Lsyl (!! lrnLessIn z1 y1) (iand ,(fst (up 1)) ,(fst 'anr))) ,(snd 'anr))))))
		# each part of P, a conjunction nested as the pairs of T
		(define (each t p k) (if (pair? t) `(iand ,(each (car t) (fst p) k) ,(each (cdr t) (snd p) k)) (k p)))
		(define hash-shape '((((1 . 1) . (1 . 1)) . ((1 . 1) . (1 . 1))) . ((1 . 1) . 1)))
		(theorem F pub lrn_ownsGrow ((Y Z class)) #"(lrn_less Y Z /\ (lrt_once Z /\ lrt_sole Z)) /\ lrn_owns Y -> lrn_owns Z"
			`(iand ,(snd 'anl) ,(each `(,hash-shape 1 (1 . 1) 1 . 1) (snd 'anr) (λ (p) `(Lsyl lrn_ownGrows (iand ,(fst 'anl) ,p))))))

		# -- The word of an own number
		(theorem F lrnNumberC ((Y W N M class)) #"N = M -> (pr W N e. Y <-> pr W M e. Y)" (proof (by congr)))
		(def F local lrnOwnAt ((Y N L W class)) wff #"pr W N e. Y /\ lrn_spells mz W L")
		(theorem F lrnOwnAtC ((Y N L W M K class)) #"N = M /\ L = K -> (lrnOwnAt Y N L W <-> lrnOwnAt Y M K W)" (proof (by congr)))
		(theorem F lrnOwnSame ((Y N L class) (v w l set) (hn #"xSet N") (hl #"xSet L"))
			#"(lrt_sole Y /\ lrnOwnAt Y N L v) /\ (pr w N e. Y /\ lrn_spells mz w l) -> l = L"
			(let* ((own `(mpbird (Lsyl lrnOwnAtC (iand ,(at 2 1) ,(at 2 2))) ,(snd (fst (up 2)))))
					(at-n `(mpbird (Lsyl lrnNumberC ,(at 2 1)) ,(fst (snd (up 2)))))
					(v-w `(Lsyl lrtSole (iand ,(fst (fst (up 2))) (iand ,(fst own) ,at-n)))))
				`(!! opsUse n (La1i hn) (!! opsUse k (La1i hl) ,(tr `(Lsyl lrn_spellsSame (iand (mpbid (Lsyl lrnSpellsC (iand ,v-w ,refl)) ,(snd own)) ,(snd (snd (up 2))))) (at 2 2))))))
		(theorem F pub lrn_ownIs ((Y class) (N L class) (w l set) (hn #"xSet N") (hl #"xSet L"))
			#"(lrt_sole Y /\ lrn_own Y N L) /\ (pr w N e. Y /\ lrn_spells mz w l) -> l = L"
			(open (snd 'anl) (list '(v) `(Lsyl (lrnOwnSame hn hl) (iand (iand ,(fst (fst (up 1))) anr) ,(snd (up 1)))))))

		# -- Its symbol
		(theorem F lrnOwnSymbol ((Y N L D class) (hl #"xSet L")) #"lrn_own Y N L /\ lrn_named L D -> lrn_symbol Y N D"
			(open 'anl (list '(w) `(Lsyl (lrnSymbolPut xSetS hl) (iand anr ,(snd (up 1)))))))
		(theorem F lrnOntoNilOf ((D class) (hd #"xSet D")) #"lrn_onto lm_nil D D"
			`(ax_mp tru (!! opsUse d (La1i hd) (mpbid (Lsyl lrnOntoC (iand ,refl (iand anr anr))) (La1i lrn_ontoNil)))))
		(theorem F lrnOntoMoreOf ((X A D T class) (hx #"xSet X") (ha #"xSet A") (hd #"xSet D") (ht #"xSet T") (h #"lrn_onto A (lm_pair X D) T")) #"lrn_onto (lm_pair X A) D T"
			`(ax_mp tru (!! opsUse x (La1i hx) (!! opsUse a (La1i ha) (!! opsUse d (La1i hd) (!! opsUse t (La1i ht)
				(mpbid (Lsyl lrnOntoC (iand ,(pair refl (pair (at 4 1) (at 4 2))) (iand ,(at 4 3) ,(at 4 4)))) (Lsyl lrn_ontoMore
					(mpbird (Lsyl lrnOntoC (iand ,(at 4 2) (iand ,(pair refl (pair (at 4 1) (at 4 3))) ,(at 4 4)))) (La1i h))))))))))
		# a proof that the list A, turned round, is before D
		(define (turned a d)
			(if (null? a) `(lrnOntoNilOf ,(letters-set d))
				`(lrnOntoMoreOf ,(num-set-of (car a)) ,(letters-set (cdr a)) ,(letters-set d) ,(letters-set (append (reverse a) d)) ,(turned (cdr a) (cons (car a) d)))))
		(theorem F lrnQuoteNot () #"~ lp_c3 sxt_e sxt_t sxt_o (lp_c2 sxt_u sxt_q lm_nil) = lrn_true /\ ~ lp_c3 sxt_e sxt_t sxt_o (lp_c2 sxt_u sxt_q lm_nil) = lrn_false"
			(proof (by ground)))
		(theorem F pub lrn_quoteLeaf ((Y class)) #"lrn_owns Y -> lrn_symbol Y (Tb0 (Tb0 (Tb1 u1))) lr_quote"
			`(Lsyl (lrnOwnSymbol ,(letters-set (backwards "quote"))) (iand ,(fst (snd 'anr))
				(Lsyl (lrnNamedPut ,(letters-set (string->list "quote"))) (La1i (iani lrnQuoteNot (iani ,(turned (backwards "quote") '()) mEqId)))))))

		# -- The words that are numbers in R7RS
		(theorem F lrnOwnNumber ((Y N L class) (v w l n set) (hn #"xSet N") (hl #"xSet L"))
			#"((lrt_once Y /\ lrnOwnAt Y N L v) /\ (pr w n e. Y /\ lrn_spells mz w l)) /\ l = L -> n = N"
			(let* ((own `(mpbird (Lsyl lrnOwnAtC (iand anr ,(snd (up 1)))) ,(snd (fst (fst (up 1)))))) (given (snd (fst (up 1))))
					(v-w `(Lsyl lrn_spellsApart (iand ,(snd given) ,(snd own)))))
				`(!! opsUse m (La1i hn) ,(tr `(Lmpd (iand ,(fst given) (mpbid (Lsyl lrnWordInC ,v-w) ,(fst own))) (Lsyl lrtOnceSet ,(fst (fst (fst (up 1)))))) 'anr))))
		(define first #"Tb0 (Tb1 (Tb1 (Tb0 (Tb1 u1))))")
		(define last #"Tb1 (Tb0 (Tb0 (Tb1 (Tb1 u1))))")
		(define outside (λ (n) (str "(paLT " n " (" first ") \\/ paLT (" last ") " n ")")))
		(theorem F lrnUnderC ((A B C class)) #"A = B -> (paLT A C <-> paLT B C)" (proof (by congr)))
		(theorem F lrnOverC ((A B C class)) #"A = B -> (paLT C A <-> paLT C B)" (proof (by congr)))
		(theorem F lrnOutside ((N J class) (h #"~ paLT J (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 u1))))) /\ ~ paLT (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 u1))))) J")) (str (outside "N") " /\\ N = J -> ~ N = N")
			(cases* 'anl
				'(sylc absurd (La1i (ax_mp h anl)) (mpbid (Lsyl lrnUnderC (Lsyl anr anl)) anr))
				'(sylc absurd (La1i (ax_mp h anr)) (mpbid (Lsyl lrnOverC (Lsyl anr anl)) anr))))
		(define units-list '(("+i" . 54) ("-i" . 55) ("+I" . 56) ("-I" . 57)))
		(define F
			(fold (λ (F u) (add-theorem F (cat "lrnIn" (cdr u)) '() (str "~ paLT " (number (cdr u)) " (" first ") /\\ ~ paLT (" last ") " (number (cdr u))) '(:steps (by ground))))
				F units-list))
		(theorem F lrnOctetNat ((c set)) #"lrn_octet (lp_nat c) -> pNat c" (proof (by decide)))
		(theorem F lrnEachFirst ((l c s set)) #"lrn_each l /\ l = lp_c2 c s lm_nil -> pNat c"
			`(!! opsUse x (La1i ,(tset '(8 . c))) (!! opsUse a (La1i ,(tset '(2 (8 . s) 0 . 0)))
				(Lsyl lrnOctetNat (mpbid (Lsyl lrnOctetC ,(at 2 1)) (Lsyl anl (Lsyl lrnEachInv (mpbid (Lsyl lrnEachListC ,(tr (snd (up 2)) (pair refl (pair (sym (at 2 1)) (sym (at 2 2)))))) ,(fst (up 2))))))))))
		(theorem F lrnCapital ((C class)) #"pNat C /\ pAdd C u20 = sxt_i -> C = lrn_cI" (proof (by lia :cert ((0 1)))))
		(theorem F lrnTwoC ((A B C D class)) #"A = C /\ B = D -> lp_c2 A B lm_nil = lp_c2 C D lm_nil" (proof (by congr)))
		(theorem F lrnUnitClash ((Y class) (w n l set))
			(str "(lrn_owns Y /\\ " (outside "n") #") /\ (pr w n e. Y /\ lrn_spells mz w l) /\ lr_unit l -> ~ n = n")
			(open 'anr (list '(s c)
				(let* ((owned (fst (fst (fst (up 1))))) (given (snd (fst (up 1)))) (units (snd (snd (snd owned)))) (is (fst 'anr)) (signs (fst (snd 'anr))) (like (snd (snd 'anr)))
						(nat-c `(Lsyl lrnEachFirst (iand (Lsyl lrnRootOctets ,(snd given)) ,is)))
						(clash (λ (n own letter sign)
							`(Lsyl (lrnOutside ,(cat "lrnIn" n)) (iand ,(downs 2 (snd (fst (fst (up 1)))))
								,(open (downs 2 (own units)) (list '(v)
									`(Lsyl (lrnOwnNumber ,(num-set n) ,(letters-set (backwards (cdr (assv n (map (λ (u) (cons (cdr u) (car u))) units-list)))))) (iand
										(iand (iand ,(downs 3 (fst (fst owned))) anr) ,(downs 3 given))
										,(tr (downs 3 is) `(Lsyl lrnTwoC (iand ,(down letter) ,(down sign))))))))))))
						(sign (at 2 1)))
					(cases* signs
						(cases* (down like) (clash 54 (λ (p) (fst (fst p))) 'anr sign)
							(clash 56 (λ (p) (fst (snd p))) `(Lsyl lrnCapital (iand ,(downs 2 nat-c) anr)) sign))
						(cases* (down like) (clash 55 (λ (p) (snd (fst p))) 'anr sign)
							(clash 57 (λ (p) (snd (snd p))) `(Lsyl lrnCapital (iand ,(downs 2 nat-c) anr)) sign)))))))
		(theorem F pub lrn_noUnit ((Y class) (w n l set))
			(str "(lrn_owns Y /\\ " (outside "n") #") /\ (pr w n e. Y /\ lrn_spells mz w l) -> ~ lr_unit l")
			'(lrnNotOf lrnUnitClash))
))
