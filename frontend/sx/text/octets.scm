# The reader's classes of octets and values of digits (read.scm) are those of the grammar
(define-library (frontend sx text octets)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(frontend sx text terms)
		(only (frontend sx text literal) num name)
		(prefix (only (bootstrap sx-compiler decode nat arith) F) bootstrap/sx-compiler/decode/nat/arith:)
		(prefix (only (frontend sx text unique) F) frontend/sx/text/unique:)
		(prefix (only (frontend sx text literal) F) frontend/sx/text/literal:)
		(prefix (only (frontend sx text steps) F) frontend/sx/text/steps:))
	(export F)
	(begin
		(define F (unit "frontend/sx/text/octets"))
		(import-unit F bootstrap/sx-compiler/decode/nat/arith:F)
		(import-unit F frontend/sx/text/unique:F)
		(import-unit F frontend/sx/text/literal:F)
		(import-unit F frontend/sx/text/steps:F)

		# from X = a constructor: its head, and that this is not another one
		(define (hd p) `(mEqTrd (Lsyl sx_headEq ,p) (La1i sx_headNode)))
		(define (hd-ne p a b) `(mtbird (Lsyl Teqeq1 ,(hd p)) (La1i ,(sx-sym-ne a b))))

		# -- Tests

		(theorem F sxoNotTrue ((Q wff)) #"sx_False = sx_True -> Q" `(sylc absurd ,(hd-ne refl 'False 'True) ,(hd 'Lid)))
		(theorem F sxoEq ((C K N class) (h #"sx_isNat K /\ natv K = N")) #"sx_isNat C -> (nat_eq C K = sx_True <-> natv C = N)"
			(let ((k '(La1i (ax_mp h anl))) (n '(La1i (ax_mp h anr))))
				`(bitrd (sylc sxa_eqV Lid ,k)
					(ibid (exp ,(tr '(Lsyl natvEq anr) n)) (exp (sxn_syl3 natvInj anl ,k ,(to 'anr n)))))))
		(theorem F sxoAnd ((A B class)) #"sx_isBool A -> bool_and A B = sx_True -> A = sx_True /\ B = sx_True"
			`(Lsyl (eori
					(exp (iand anl ,(tr2 `(Lsyl ws_ifT ,(hd 'anl)) 'anr)))
					(exp (Lsyl sxoNotTrue ,(tr2 `(Lsyl ws_ifF ,(hd-ne 'anl 'False 'True)) 'anr))))
				sx_isBoolInv))
		(theorem F sxoLe ((A C class)) #"pNat A -> pNat C -> ~ paLT C A -> paLT A (ms C)" (proof (by lia :cert ((0 1)))))
		(theorem F sxoFrom ((A B C X Y class) (h #"sx_isNat A /\ natv A = X") (k #"sx_isNat B /\ natv B = Y"))
			#"sx_isNat C -> rd_within C A B = sx_True -> sxt_from X (natv C) Y"
			(lets ((a '(La1i (ax_mp h anl))) (b '(La1i (ax_mp k anl))) (x '(La1i (ax_mp h anr))) (y '(La1i (ax_mp k anr)))
					(both `(sylc sxoAnd (sylc nat_leTy ,a anl) anr)) (nat (λ (p) `(Lsyl natvNat ,p)))
					(le (λ (p q t) `(Lmpd (mpbid (sylc sxa_leV ,p ,q) ,t) (sylc sxoLe ,(nat p) ,(nat q))))))
				`(exp (iand
					(mpbid (Lsyl word_ltCongL ,x) ,(le a 'anl (fst both)))
					(mpbid (Lsyl ordLtCongR (Lsyl Tsuceq ,y)) ,(le 'anl b (snd both)))))))
		(theorem F sxoIf ((G p q wff) (A B class) (h #"G -> (p <-> q)") (e #"G -> A = B"))
			#"G -> (ws_if p sx_True A = sx_True <-> q \/ B = sx_True)"
			(let ((else (λ (d) `(Lsyl ws_ifF ,d))))
				`(ibid
					(casesda (exp (orld (mpbid (Lsyl h ,(up 2)) ,(at 2 1)))) (exp (orrd ,(tr (sym `(Lsyl e ,(up 2))) (tr2 (else (at 2 1)) 'anr)))))
					(eord (exp (Lsyl ws_ifT (mpbird (Lsyl h anl) anr)))
						(casesda (exp (Lsyl ws_ifT ,(at 2 1))) (exp ,(tr (else (at 2 1)) (tr `(Lsyl e ,(up 2)) 'anr))))))))
		(define nat-sized '(ax_mp sxt_NatSized sx_isListSized))
		(theorem F sxoAmongNil ((C class)) #"sx_isNat C -> ~ rd_among C sx_Nil = sx_True"
			`(Lsyl inot (exp (Lsyl sxoNotTrue ,(tr2 (tr
				`(Lsyl sxsAmong (iand (La1i (ax_mp sx_isList_Nil ,nat-sized)) (iand (Lsyl sx_indSet anl) (La1i sx_Nil_set))))
				'(Lsyl ws_ifT (La1i sx_headNode))) 'anr)))))
		(theorem F sxoAmong ((C K N R class) (h #"sx_isNat K /\ natv K = N") (r #"sx_isList sxt_Nat R"))
			#"sx_isNat C -> (rd_among C (sx_Cons K R) = sx_True <-> natv C = N \/ rd_among C R = sx_True)"
			(let ((of '(ax_mp (ax_mp r (ax_mp (ax_mp (ax_mp h anl) sx_isNat_el) sx_isList_Cons)))))
				`(bitrd
					(Lsyl Teqeq1 ,(tr `(Lsyl sxsAmong (iand (La1i (,@of ,nat-sized)) (iand sx_indSet (La1i (,@of sx_indSet)))))
						`(Lsyl ws_ifF ,(hd-ne refl 'Cons 'Nil))))
					(sxoIf (bitrd (Lsyl Teqeq1 (sylc nat_eqEq ,refl (La1i sx_arg1Node))) (sxoEq h)) (sylc rd_amongEq ,refl (La1i sx_arg2Node))))))

		# -- The class of an octet

		(def F local sxoPlain ((C Q class)) wff
			#"~ sxt_lineEnd C /\ (sx_head Q = sym_cSpace /\ (C = sxt_tab \/ C = sxt_space) \/ sx_head Q = sym_cHash /\ C = sxt_hash \/ sx_head Q = sym_cOpen /\ C = sxt_open \/ sx_head Q = sym_cClose /\ C = sxt_close \/ sx_head Q = sym_cMark /\ (sx_isNat (sx_arg1 Q) /\ sxt_mark C (sx_dName (sx_arg1 Q))) \/ sx_head Q = sym_cLetter /\ sxt_letter C \/ sx_head Q = sym_cDigit /\ sxt_decimal C \/ sx_head Q = sym_cInner /\ sxt_inner C \/ sx_head Q = sym_cBad)")
		(define line '(or (= 10) (= 13)))
		(define letter '(or (or (in 97 122) (in 65 90)) (= 95)))
		(define extra '(or (or (= 42) (= 43)) (or (= 45) (or (= 62) (= 63)))))
		(define (list-nat ks) (foldr (λ (k r) `(ax_mp ,r (ax_mp (ax_mp (ax_mp ,(num k) anl) sx_isNat_el) sx_isList_Cons))) 'sx_isList_Nil ks))
		# `sx_isNat C` is the context, with D facts behind it
		(define (is-one ks d) `(Lsyl (sxoAmong ,(num (car ks)) ,(list-nat (cdr ks))) ,(up d)))
		# G -> Q from P : C is among KS, by K of each N of KS, of the proof of natv C = N and of the facts behind the context
		(define (among ks p d k)
			(if (null? ks) `(sylc absurd (Lsyl sxoAmongNil ,(up d)) ,p)
				(cases* `(mpbid ,(is-one ks d) ,p) (k (car ks) 'anr (+ d 1)) (among (cdr ks) 'anr (+ d 1) k))))
		# from P : natv C = N, that the tree T has it
		(define (has? t n) (if (eq? (car t) 'or) (or (has? (cadr t) n) (has? (caddr t) n)) (= (cadr t) n)))
		(define (place t n p) (if (eq? (car t) 'or) (if (has? (cadr t) n) `(orld ,(place (cadr t) n p)) `(orrd ,(place (caddr t) n p))) p))
		(theorem F sxoLetter ((C class)) #"sx_isNat C -> rd_letter__p C = sx_True -> sxt_letter (natv C)"
			`(exp (casesda (orld (orld (sylc (sxoFrom ,(num 97) ,(num 122)) ,(fst 'anl) anr)))
					(casesda (orld (orrd (sylc (sxoFrom ,(num 65) ,(num 90)) ,(fst (up 2)) anr)))
						(orrd (mpbid (Lsyl (sxoEq ,(num 95)) ,(fst (up 2)))
							,(tr2 (tr `(Lsyl ws_ifF ,(at 2 1)) '(Lsyl ws_ifF anr)) (snd (up 2)))))))))
		# the tests of rd_class in their order: the class, its place in sxoPlain, the octets, and a mark's name
		(define blank '(or (= 9) (= 32)))
		(define tests
			`((cLetter 5 ,letter) (cSpace 0 ,blank 9 32) (cOpen 2 (= 40)) (cClose 3 (= 41)) (cDigit 6 (in 48 57)) (cLine #false ,line 10 13)
				(cInner 7 ,extra 42 43 45 62 63) (cHash 1 (= 35)) (cMark 4 (= 39) 113 117 111 116 101)
				(cMark 4 (= 44) 117 110 113 117 111 116 101) (cMark 4 (= 96) 113 117 97 115 105 113 117 111 116 101)))
		# rd_class C = the class of the test S by E, which holds; D facts behind the context
		(define (leaf-of s d e)
			(lets ((class (car s)) (tree (caddr s)) (ks (cdddr s))
					(end (λ (fact d e)
						(let ((head (λ (p) `(iand (mEqTrd (Lsyl sx_headEq ,e) (La1i sx_headNode)) ,p))))
							(if (eq? class 'cLine) `(orld ,(head fact))
								`(orrd (iand (Lsyl inot (exp ,(clash tree line (down fact) 'anr `(Lsyl natvNat ,(up (+ d 1))))))
									,(nth-or (cadr s) 9 (head
										(case class
											((cInner) `(orrd ,fact))
											((cMark)
												(let ((is-name `(mEqTrd (Lsyl sx_arg1Eq ,e) (La1i sx_arg1Node))))
													`(iand
														(mpbird (Lsyl sxrNatC ,is-name) (La1i (ax_mp ,(num (fold (λ (n c) (+ (* 256 n) c)) 0 ks)) anl)))
														(mpbird (Lsyl sxrMarkC (iand ,refl (Lsyl sx_dName_eq ,is-name)))
															,(place '(or (= 39) (or (= 44) (= 96))) (cadr tree) `(iand ,fact (La1i (ax_mp tru ,(name ks '())))))))))
											(else fact)))))))))))
				(cond
					((eq? class 'cLetter) (end `(sylc sxoLetter ,(up d) anr) d e))
					((eq? (car tree) 'or) (among ks 'anr d (λ (n p b) (end (place tree n p) b (downs (- b d) e)))))
					((eq? (car tree) 'in) (end `(sylc (sxoFrom ,(num (cadr tree)) ,(num (caddr tree))) ,(up d) anr) d e))
					(else (end `(mpbid (Lsyl (sxoEq ,(num (cadr tree))) ,(up d)) anr) d e)))))
		(theorem F sxoClass ((C class))
			#"sx_isNat C -> (sx_head (rd_class C) = sym_cLine /\ sxt_lineEnd (natv C)) \/ sxoPlain (natv C) (rd_class C)"
			(let loop ((ts tests) (d 0) (e #false))
				(if (null? ts)
					# the test for the end of a line, the 6th, has failed
					`(orrd (iand
						(Lsyl inot (exp (sylc absurd ,(at (+ d 1) 6) (mpbird ,(is-one '(10 13) (+ d 1))
							,(cases* 'anr '(orld anr) `(orrd (mpbird ,(is-one '(13) (+ d 2)) (orld anr))))))))
						,(nth-or 8 9 `(mEqTrd (Lsyl sx_headEq ,e) (La1i sx_headNode)))))
					(let ((next (λ (rule) (let ((q `(Lsyl ,rule anr))) (if e (tr (down e) q) q)))))
						`(casesda ,(leaf-of (car ts) (+ d 1) (next 'ws_ifT)) ,(loop (cdr ts) (+ d 1) (next 'ws_ifF)))))))
))
