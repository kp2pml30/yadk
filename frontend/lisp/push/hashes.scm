# The words behind # that the pushing's reader takes: the grammar has the same datum for each of them
(define-library (frontend lisp push hashes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(backend object proof eval)
		(frontend sx text terms)
		(only (frontend lisp source fine) add-theorem)
		(rename (only (frontend lisp push letters) F mp* in-class is-nat word is-word chars word-chars) (F letters))
		(prefix (only (frontend lisp source ground) F) frontend/lisp/source/ground:)
		(prefix (only (frontend lisp push export read) F) frontend/lisp/push/export/read:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/hashes"))
		(import-unit F letters)
		(import-unit F frontend/lisp/source/ground:F)
		(import-unit F frontend/lisp/push/export/read:F)
		(define (cat . xs) (string->symbol (foldr str "" xs)))
		(define word-sized '(ax_mp sxt_NatSized sx_isListSized))
		(generate F (λ (env mutation)
			(map (λ (r) (equation env r))
				'((lhpShortE (C K) ((ws_isSet C) (ws_isSet K) (sx_sized (sx_Nil))) (lps_same (sx_Nil) (sx_Cons C K)))
					(lhpLongE (X R) ((ws_isSet X) (ws_isSet R) (sx_sized (sx_Cons X R))) (lps_same (sx_Cons X R) (sx_Nil)))
					(lhpSameE (X R C K) ((ws_isSet X) (ws_isSet R) (ws_isSet C) (ws_isSet K) (sx_sized (sx_Cons X R)) (wceq (nat_eq X C) (sx_True)))
						(lps_same (sx_Cons X R) (sx_Cons C K)))
					(lhpOtherE (X R C K) ((ws_isSet X) (ws_isSet R) (ws_isSet C) (ws_isSet K) (sx_sized (sx_Cons X R)) (wn (wceq (nat_eq X C) (sx_True))))
						(lps_same (sx_Cons X R) (sx_Cons C K)))
					(lhgRevNilE (E) ((ws_isSet E) (sx_sized (sx_Nil))) (lps_reverse (sx_Nil) E))
					(lhgRevConsE (X R E) ((ws_isSet X) (ws_isSet R) (ws_isSet E) (sx_sized (sx_Cons X R))) (lps_reverse (sx_Cons X R) E))))))

		# -- What `lps_same` says is the same
		(define (is-set p) `(Lsyl sx_indSet ,p))
		# 1 deeper than the premises: what L is, and P that the 2 are not the same
		(define elem (fst (snd 'anr)))
		(define rest (snd (snd 'anr)))
		(define cons-sized `(Lsyl ,word-sized ,(mp* 'sx_isList_Cons elem rest)))
		(define (parts d) (map (λ (p) (downs d p)) (list `(Lsyl lwiElSet ,elem) (is-set rest))))
		(define (not-same d eq) `(sylc absurd (La1i obq_neFT) ,(tr (sym eq) (downs d 'anr))))
		(theorem F lhpEnd ((L class)) #"sx_isList sxt_Nat L /\ lps_same L sx_Nil = sx_True -> L = sx_Nil"
			(cases* '(Lsyl lwiListCases anl) 'anr
				(not-same 1 (tr (mp* 'lps_sameEq (fst 'anr) refl) (apply mp* (cons 'lhpLongE (append (parts 0) (list cons-sized))))))))
		(theorem F lhpNext ((L C K class) (c #"sx_isNat C") (k #"sx_isList sxt_Nat K")
				(more #"sx_isList sxt_Nat (sx_arg2 L) /\ lps_same (sx_arg2 L) K = sx_True -> sx_arg2 L = K"))
			#"sx_isList sxt_Nat L /\ lps_same L (sx_Cons C K) = sx_True -> L = sx_Cons C K"
			(let*
				((closed '((La1i (ax_mp c sx_indSet)) (La1i (ax_mp k sx_indSet))))
					(by (λ (lemma) (tr (mp* 'lps_sameEq (down (fst 'anr)) refl) (apply mp* (cons lemma (append (parts 1) closed (list (down cons-sized) 'anr))))))))
				(cases* '(Lsyl lwiListCases anl)
					(not-same 1 (tr (mp* 'lps_sameEq 'anr refl) (apply mp* (cons 'lhpShortE (append closed `((La1i (ax_mp sx_isList_Nil ,word-sized))))))))
					(cases* '(La1i em)
						(tr (down (fst 'anr))
							(mp* 'sx_Cons_eq `(mpbid ,(mp* 'sxa_eqV `(Lsyl sx_isNat_elE ,(down elem)) '(La1i c)) anr)
								`(Lsyl more (iand ,(down rest) ,(tr (sym (by 'lhpSameE)) (downs 2 'anr))))))
						(not-same 2 (by 'lhpOtherE))))))
		(define (same ks) (if (null? ks) 'lhpEnd `(lhpNext ,(is-nat (car ks)) ,(is-word (cdr ks)) ,(same (cdr ks)))))

		# -- Each of the words, by its octets, its datum and that it is one
		(def F local lhpOpens ((L class)) wff #"L = lp_c2 lt_c8 sxt_u lm_nil")
		(def F local lhpSays ((L D class)) wff
			#"sx_isLDatum D /\ (lr_hashed (lpd_chars (lps_reverse L sx_Nil)) (lpd_datum D) /\ ~ lhpOpens (lpd_chars L))")
		(theorem F lhpSaysC ((L K D E class)) #"L = K /\ D = E -> (lhpSays L D <-> lhpSays K E)" (proof (by congr)))
		(theorem F lhpHashedC ((L K V W class)) #"L = K /\ V = W -> (lr_hashed L V <-> lr_hashed K W)" (proof (by congr)))
		(theorem F lhpOpensC ((L K class)) #"L = K -> (~ lhpOpens L <-> ~ lhpOpens K)" (proof (by congr)))
		(define true-in (λ (p) `(orld (orld (orld (iand ,p ,refl))))))
		(define false-in (λ (p) `(orld (orld (orrd (iand ,p ,refl))))))
		(define (form-in p) `(orld (orrd (iand ,refl ,p))))
		(define symbols
			`(("quote" (orld (orld (orld ,refl)))) ("lambda" (orld (orld (orrd ,refl)))) ("if" (orld (orrd (orld ,refl)))) ("letrec" (orld (orrd (orrd ,refl))))
				("seq" (orrd (orld ,refl)))))
		(define words
			(append
				`(("t" "sx_ldTrue" sx_isLDatum_ldTrue lpd_datumTrue "lp_true" ,(true-in `(orld ,refl))) ("true" "sx_ldTrue" sx_isLDatum_ldTrue lpd_datumTrue "lp_true" ,(true-in `(orrd ,refl)))
					("f" "sx_ldFalse" sx_isLDatum_ldFalse lpd_datumFalse "lm_false" ,(false-in `(orld ,refl)))
					("false" "sx_ldFalse" sx_isLDatum_ldFalse lpd_datumFalse "lm_false" ,(false-in `(orrd ,refl))))
				(map
					(λ (s)
						(let ((l (cons 35 (string->bytes (car s)))))
							(list (car s) (str "(sx_ldSym " (word l) ")") `(ax_mp ,(is-word l) sx_isLDatum_ldSym) `(mEqTr (ax_mp ,(is-word l) lpd_datumSym) (ax_mp ,(word-chars l) lwkNameC))
								(str "lp_sym " (chars l)) (form-in (cadr s)))))
					symbols)))
		# K turned round onto E
		(define (turned k e)
			(let ((set (λ (l) (if (null? l) 'sx_Nil_set `(ax_mp ,(is-word l) sx_indSet)))) (sized (λ (l) `(ax_mp ,(is-word l) ,word-sized))))
				(if (null? k) `(ax_mp ,(sized '()) (ax_mp ,(set e) lhgRevNilE))
					`(mEqTr (ax_mp ,(sized k) (ax_mp ,(set e) (ax_mp ,(set (cdr k)) (ax_mp (ax_mp ,(is-nat (car k)) sx_indSet) lhgRevConsE)))) ,(turned (cdr k) (cons (car k) e))))))
		(define F
			(fold
				(λ (u w) (apply (λ (s datum typed value-of value in)
					(lets ((l (string->bytes s)) (k (reverse l)) (of (λ (part) (cat part s))))
						(fold (λ (u t) (add-theorem u (car t) '() (cadr t) (caddr t))) u
							(list
								(list (of "lhpHas_") (str "lr_hashed " (chars l) " (" value ")") (with-dummies (n1 n2 n3 n4 n5 n6) `(ax_mp tru ,in)))
								(list (of "lhpNot_") (str "~ lhpOpens " (chars k)) '(:steps (by ground)))
								(list (of "lhpIs_") (str "lhpSays " (word k) " " datum)
									`(iani ,typed
										(iani
											(ax_mp ,(of "lhpHas_") (bi2i (ax_mp (iani (mEqTr (ax_mp ,(turned k '()) lwiCharsC) ,(word-chars l)) ,value-of) lhpHashedC)))
											(ax_mp ,(of "lhpNot_") (bi2i (ax_mp ,(word-chars k) lhpOpensC))))))))))
					w))
				F words))
		(theorem F lhpHashed ((L D class)) #"sx_isList sxt_Nat L /\ lps_hashed L = sx_Some D -> lhpSays L D"
			(let walk ((ws words) (d 0) (is #false))
				(if (null? ws) `(sylc absurd (La1i lwiNoSome) ,(tr (sym is) (downs d 'anr)))
					(let ((then (λ (p) (if is (tr (down is) p) p))))
						(cases* '(La1i em)
							`(mpbid (Lsyl lhpSaysC (iand
									,(sym `(Lsyl ,(same (reverse (string->bytes (caar ws)))) (iand ,(downs (+ d 1) 'anl) anr)))
									(Lsyl sx_Some_inj1 ,(tr (sym (then '(Lsyl ws_ifT anr))) (downs (+ d 1) 'anr)))))
								(La1i ,(cat "lhpIs_" (caar ws))))
							(walk (cdr ws) (+ d 1) (then '(Lsyl ws_ifF anr))))))))
		(def F local lhpMaybe ((X class)) wff #"X = sx_None \/ X = sx_Some (sx_arg1 X)")
		(theorem F lhpMaybeC ((X Y class)) #"X = Y -> (lhpMaybe X <-> lhpMaybe Y)" (proof (by congr)))
		(theorem F lhpOption ((T X class)) #"sx_isOption T X -> lhpMaybe X"
			`(Lsyl (!! sx_abE u v lhpMaybeC)
				(!! sx_isOptionInd a
					,(in-class 'lhpMaybeC 'sx_None_set '(ax_mp mEqId orl))
					(sylc (!! sx_abI u v lhpMaybeC) (La1i (ax_mp ws_setSet sx_Some_set)) (orrd ,(sym '(Lsyl sx_Some_eq (La1i sx_arg1Node))))))))
		# `#u8` as the pushing has it
		(define c8 '(56 117))
		(theorem F lhpOctets ((C L class)) (str #"(sx_isList sxt_Nat L /\ lps_same L " (word c8) #" = sx_True) /\ C = sxt_open -> lr_opensOctets C (lpd_chars L)")
			`(iand anr ,(tr `(Lsyl lwiCharsC (Lsyl ,(same c8) anl)) `(La1i ,(word-chars c8)))))))
