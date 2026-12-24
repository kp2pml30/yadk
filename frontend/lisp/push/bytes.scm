# What is made of a mark by the grammar: the octets of a string and of `#u8(...)`, a word and a list
(define-library (frontend lisp push bytes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(backend object proof eval)
		(frontend sx text terms)
		(only (frontend lisp push letters) mp* is-nat value word is-word word-chars)
		(prefix (only (frontend lisp push hashes) F) frontend/lisp/push/hashes:)
		(prefix (only (frontend lisp push ascii) F) frontend/lisp/push/ascii:))
	(export F text-name)
	(begin
		(define F (unit "frontend/lisp/push/bytes"))
		(import-unit F frontend/lisp/push/hashes:F)
		(import-unit F frontend/lisp/push/ascii:F)
		(define (cat . xs) (string->symbol (foldr str "" xs)))
		(generate F (λ (env mutation)
			(define below '(nat_lt N (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B1 (sx_Z))))))))))))
			(define pair '(sx_ldPair (sx_ldInt N) R))
			(define (more name vars . hyps)
				(list name (append '(N R) vars) (ilist '(ws_isSet N) '(ws_isSet R) (list 'sx_sized pair) hyps) (list 'lps_octets pair)))
			(map (λ (r) (equation env r))
				(list
					'(lhdNilE () ((sx_sized (sx_ldNil))) (lps_octets (sx_ldNil)))
					(more 'lhdPairE '(M) `(wceq ,below (sx_True)) '(wceq (lps_octets R) (sx_Some M)))
					(more 'lhdEndE '() `(wceq ,below (sx_True)) '(wceq (lps_octets R) (sx_None)))
					(more 'lhdBigE '() `(wn (wceq ,below (sx_True))))
					'(lhdItemE (X R) ((ws_isSet X) (ws_isSet R) (sx_sized (sx_ldPair X R)) (wn (wceq (sx_head X) (sym_ldInt)))) (lps_octets (sx_ldPair X R)))))))

		# -- A datum that is a number
		(define (not-node a b) `(mpbird (noteqd (Lsyl Teqeq1 (La1i sx_headNode))) (La1i ,(sx-sym-ne a b))))
		(define (one-set name) `(ax_mp ws_setSet ,name))
		(define pair-set '(ax_mp ws_setSet (ax_mp ws_setSet sx_ldPair_set)))
		(define typed-set '(ax_mp ws_setSet (ax_mp ws_setSet sx_ldTyped_set)))
		# sx_isLDatum X -> P X, from the congruence CONG of P and its proof by CASE of each kind, that of a pair 4 deep
		(define (datum-ind cong case)
			(let* ((in (λ (set p) `(sylc (!! sx_abI u v ,cong) (La1i ,set) ,p)))
					(flat (λ (kind) `(ax_mp tru ,(in (string->symbol (str "sx_" kind "_set")) (case kind)))))
					(leaf (λ (kind) (in (one-set (string->symbol (str "sx_" kind "_set"))) (case kind)))))
				`(Lsyl (!! sx_abE u v ,cong)
					(!! sx_isLDatumInd a b ,(flat 'ldNil) ,(flat 'ldTrue) ,(flat 'ldFalse) ,(leaf 'ldInt) ,(leaf 'ldNeg) ,(leaf 'ldSym) ,(leaf 'ldBytes)
						(exp (exp ,(in typed-set (case 'ldTyped)))) (exp (exp (exp ,(in pair-set (case 'ldPair)))))))))
		(def F local lhdInt ((X class)) wff #"sx_head X = sym_ldInt -> X = sx_ldInt (sx_arg1 X) /\ sx_isNat (sx_arg1 X)")
		(theorem F lhdIntC ((X Y class)) #"X = Y -> (lhdInt X <-> lhdInt Y)" (proof (by congr)))
		(theorem F lhdIntAll ((X class)) #"sx_isLDatum X -> lhdInt X"
			(datum-ind 'lhdIntC
				(λ (kind)
					(if (eq? kind 'ldInt)
						`(exp (iand (La1i (ax_mp tru ,(sym '(Lsyl sx_ldInt_eq (La1i sx_arg1Node))))) (mpbird (Lsyl sx_indCong (La1i sx_arg1Node)) anl)))
						`(exp (sylc absurd (La1i ,(sx-sym-ne kind 'ldInt)) ,(tr (sym '(La1i sx_headNode)) 'anr)))))))
		(def F local lhdWhole ((X class)) wff #"sx_head X = sym_ldPair -> X = sx_ldPair (sx_arg1 X) (sx_arg2 X) /\ (sx_isLDatum (sx_arg1 X) /\ sx_isLDatum (sx_arg2 X))")
		(theorem F lhdWholeC ((X Y class)) #"X = Y -> (lhdWhole X <-> lhdWhole Y)" (proof (by congr)))
		(theorem F lhdWholeAll ((X class)) #"sx_isLDatum X -> lhdWhole X"
			(datum-ind 'lhdWholeC
				(λ (kind)
					(if (eq? kind 'ldPair)
						`(exp (iand (La1i (ax_mp tru ,(sym '(sylc sx_ldPair_eq (La1i sx_arg1Node) (La1i sx_arg2Node)))))
							(iand (mpbird (Lsyl sx_indCong (La1i sx_arg1Node)) ,(up 4)) (mpbird (Lsyl sx_indCong (La1i sx_arg2Node)) ,(at 4 2)))))
						`(exp (sylc absurd (La1i ,(sx-sym-ne kind 'ldPair)) ,(tr (sym '(La1i sx_headNode)) 'anr)))))))

		# -- The octets of `#u8(...)`
		(def F local lhdSome ((D M class)) wff #"lps_octets D = sx_Some M /\ (sx_isList abs_byte M /\ lpd_datum D = lpd_chars M)")
		(def F local lhdAll ((D class)) wff #"lps_octets D = sx_None \/ lhdSome D (sx_arg1 (lps_octets D))")
		(theorem F lhdSomeC ((D M N class)) #"M = N -> (lhdSome D M <-> lhdSome D N)" (proof (by congr)))
		(theorem F lhdAllC ((D E class)) #"D = E -> (lhdAll D <-> lhdAll E)" (proof (by congr)))
		(theorem F lhdFirstC ((X Y class)) #"X = Y -> sx_arg1 X = sx_arg1 Y" (proof (by congr)))
		(theorem F lhdMake ((D M class)) #"lhdSome D M -> lhdAll D"
			`(orrd (mpbird (Lsyl lhdSomeC ,(tr '(Lsyl lhdFirstC anl) '(La1i sx_arg1Node))) Lid)))
		(theorem F lhdNone ((D class)) #"sx_isLDatum D /\ (~ sx_head D = sym_ldNil /\ ~ sx_head D = sym_ldPair) -> lhdAll D"
			`(orld ,(tr '(Lsyl lps_octets_eq (Lsyl sx_indSet anl)) (tr '(Lsyl ws_ifT (Lsyl sx_isLDatumSized anl))
				(tr `(Lsyl ws_ifF ,(fst 'anr)) `(Lsyl ws_ifF (Lsyl (ax_mp anl con3) ,(snd 'anr))))))))
		(theorem F lhdNil () #"lhdAll sx_ldNil"
			'(ax_mp (iani (ax_mp (ax_mp sx_isLDatum_ldNil sx_isLDatumSized) lhdNilE) (iani sx_isList_Nil (mEqTr lpd_datumNil (ax_mp lpd_charsNil Teqcom)))) lhdMake))
		(theorem F lhdOctetC ((C A B class)) #"A = B -> (paLT C A <-> paLT C B)" (proof (by congr)))
		(theorem F lhdPair ((N R class)) #"(sx_isNat N /\ sx_isLDatum R) /\ lhdAll R -> lhdAll (sx_ldPair (sx_ldInt N) R)"
			(let*
				((tn (λ (d) (downs d (fst 'anl)))) (tr-of (λ (d) (downs d (snd 'anl)))) (int (λ (d) `(Lsyl sx_isLDatum_ldInt ,(tn d)))) (c256 (is-nat 256))
					(facts (λ (d) (list `(Lsyl sx_indSet ,(tn d)) `(Lsyl sx_indSet ,(tr-of d)) `(Lsyl sx_isLDatumSized ,(mp* 'sx_isLDatum_ldPair (int d) (tr-of d))))))
					(by (λ (name d . more) (apply mp* (cons name (append (facts d) more))))))
				(cases* '(La1i em)
					(cases* (down 'anr)
						`(orld ,(by 'lhdEndE 2 (down 'anr) 'anr))
						(let* ((m (snd 'anr)) (nats (fst `(Lsyl abs_octSeq ,(fst m)))))
							`(Lsyl lhdMake (iand ,(by 'lhdPairE 2 (down 'anr) (fst 'anr))
								(iand
									,(mp* 'sx_isList_Cons
										(mp* 'abs_byteI (tn 2) `(mpbid (La1i (ax_mp ,(value 256) lhdOctetC)) (mpbid ,(mp* 'sxa_ltV (tn 2) `(La1i ,c256)) ,(down 'anr))))
										(fst m))
									,(tr (mp* 'lpd_datumPair (int 2) (tr-of 2))
										(tr `(sylc xPairEq ,refl (sylc xPairEq (Lsyl lpd_datumInt ,(tn 2)) ,(snd m))) (sym (mp* 'lpd_charsCons (tn 2) nats)))))))))
					`(orld ,(by 'lhdBigE 1 'anr)))))
		(theorem F lhdPairC ((X Y R class)) #"X = Y -> (lhdAll (sx_ldPair X R) <-> lhdAll (sx_ldPair Y R))" (proof (by congr)))
		(theorem F lhdPairs ((X R class)) #"(sx_isLDatum X /\ sx_isLDatum R) /\ lhdAll R -> lhdAll (sx_ldPair X R)"
			(let ((whole `(Lmpd anr (Lsyl lhdIntAll ,(down (fst 'anl))))))
				(cases* '(La1i em)
					`(mpbird (Lsyl lhdPairC ,(fst whole)) (Lsyl lhdPair (iand (iand ,(snd whole) ,(down (snd 'anl))) ,(down 'anr))))
					`(orld ,(mp* 'lhdItemE `(Lsyl sx_indSet ,(down (fst 'anl))) `(Lsyl sx_indSet ,(down (snd 'anl)))
						`(Lsyl sx_isLDatumSized ,(mp* 'sx_isLDatum_ldPair (down (fst 'anl)) (down (snd 'anl)))) 'anr)))))
		(theorem F lhdEach ((D class)) #"sx_isLDatum D -> lhdAll D"
			(datum-ind 'lhdAllC
				(λ (kind)
					(let ((none (λ (typed) `(Lsyl lhdNone (iand ,typed (iand ,(not-node kind 'ldNil) ,(not-node kind 'ldPair)))))))
						(case kind
							((ldNil) '(La1i lhdNil))
							((ldTrue ldFalse) (none (list 'La1i (cat "sx_isLDatum_" kind))))
							((ldTyped) (none (mp* 'sx_isLDatum_ldTyped (fst 'anl) (snd 'anl))))
							((ldPair)
								`(Lsyl lhdPairs (iand (iand ,(fst (fst 'anl)) ,(snd 'anl)) (Lsyl (!! sx_abE u v lhdAllC) (Lsyl sx_elOf anr)))))
							(else (none (list 'Lsyl (cat "sx_isLDatum_" kind) 'Lid))))))))
		(theorem F lhdOctets ((D L class)) #"sx_isLDatum D /\ lps_octets D = sx_Some L -> sx_isList abs_byte L /\ lpd_datum D = lpd_chars L"
			(cases* '(Lsyl lhdEach anl)
				`(sylc absurd (La1i lwiNoSome) ,(tr (sym 'anr) (snd 'anl)))
				(snd `(mpbid (Lsyl lhdSomeC ,(tr `(Lsyl lhdFirstC ,(snd 'anl)) '(La1i sx_arg1Node))) anr))))

		# -- What is made
		(define datum-set 'sxd_trSet)
		(define chars-set 'sxd_spSet)
		(define text-name (string->bytes "utf8"))
		(define (unused p) (with-dummies (n1 n2) p))
		(theorem F lhgMadeList ((V class)) #"lr_made mz V V" (unused '(ax_mp (ax_mp (iani mEqId mEqId) orl) orl)))
		(theorem F lhgMadeWord ((V class)) #"lr_made lr_bar V (lp_sym V)" (unused '(ax_mp (ax_mp (iani mEqId mEqId) orr) orl)))
		(theorem F lhgMadeHash ((L D class)) #"lhpSays L D -> lr_made sxt_hash (lpd_chars (lps_reverse L sx_Nil)) (lpd_datum D)"
			(unused `(orrd (orld (iand ,refl ,(fst 'anr))))))
		(theorem F lhdBytesC ((S T class)) #"S = T -> lp_bytes S = lp_bytes T" (proof (by congr)))
		(theorem F lhdTypedC ((N M V W class)) #"N = M /\ V = W -> lp_typed N V = lp_typed M W" (proof (by congr)))
		(theorem F lhdDecodesC ((L K M class)) #"L = K -> (lp_decodes L M <-> lp_decodes K M)" (proof (by congr)))
		# the value of the bytes L, for `s1`
		(define (bytes nats) (tr `(Lsyl lpd_datumBytes ,nats) `(Lsyl lhdBytesC ,(sym (at 2 2)))))
		(theorem F lhgMadeBytes ((D L class)) #"sx_isLDatum D /\ lps_octets D = sx_Some L -> lr_made lt_c8 (lpd_datum D) (lpd_datum (sx_ldBytes L))"
			`(Lmpd lhdOctets (exp
				(orrd (orrd (!! xPut o1 ,datum-set (!! xPut s1 ,chars-set (iand
					(mpbird (Lsyl lhoOctetsC (iand ,(tr (at 2 1) (snd (downs 2 'anr))) ,(at 2 2))) (Lsyl lhbSpellsAll ,(fst (downs 2 'anr))))
					(orrd (iand ,refl (iand ,(at 2 1) ,(bytes (fst `(Lsyl abs_octSeq ,(fst (downs 2 'anr))))))))))))))))
		(theorem F lhdUtf8 () (str "lp_sym (lpd_chars " (word text-name) ") = ln_utf8") `(ax_mp ,(word-chars text-name) lwkNameC))
		(theorem F lhgMadeText ((L class)) (str #"sx_isList lhbAscii L -> lr_made lr_double (lpd_chars L) (lpd_datum (sx_ldTyped " (word text-name) " (sx_ldBytes L)))")
			(let* ((octets '(Lsyl lhbBytes Lid)) (nats (fst `(Lsyl abs_octSeq ,octets))))
				`(orrd (orrd (!! xPut o1 ,chars-set (!! xPut s1 ,chars-set (iand
					(mpbird (Lsyl lhoOctetsC (iand ,(at 2 1) ,(at 2 2))) (Lsyl lhbSpellsAll ,(downs 2 octets)))
					(orld (iand ,refl (iand (mpbird (Lsyl lhdDecodesC ,(at 2 1)) (Lsyl lhbEchoes ,(downs 2 'Lid)))
						,(tr (mp* 'lpd_datumTyped `(La1i ,(is-word text-name)) `(Lsyl sx_isLDatum_ldBytes ,(downs 2 nats)))
							`(Lsyl lhdTypedC (iand (La1i lhdUtf8) ,(bytes (downs 2 nats)))))))))))))))))
