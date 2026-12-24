# The blocks of the program in the output do what they do in the dialect, if the terms do
(define-library (frontend lisp lower proof blocked)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (frontend sx baseline proof tac) put-as map-ex)
		(only (frontend sx baseline proof queue-lists) by-list equal-of step-in all-in)
		(only (frontend lisp push letters) mp* is-nat value)
		(prefix (only (frontend lisp lower proof sited) F) frontend/lisp/lower/proof/sited:)
		(prefix (only (frontend lisp lower proof shapes) F) frontend/lisp/lower/proof/shapes:)
		(prefix (only (frontend lisp lower proof numbered) F) frontend/lisp/lower/proof/numbered:)
		(prefix (only (frontend lisp lower proof bodied) F) frontend/lisp/lower/proof/bodied:)
		(prefix (only (frontend lisp lower proof returns) F) frontend/lisp/lower/proof/returns:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/blocked"))
		(import-unit F frontend/lisp/lower/proof/sited:F)
		(import-unit F frontend/lisp/lower/proof/shapes:F)
		(import-unit F frontend/lisp/lower/proof/numbered:F)
		(import-unit F frontend/lisp/lower/proof/bodied:F)
		(import-unit F frontend/lisp/lower/proof/returns:F)
		(define (set-of p) `(Lsyl sx_indSet ,p))
		# in G /\ ... the part of G at PATH, outermost first
		(define (path . ps) (foldr (λ (p q) (if q (list 'Lsyl q p) p)) #false ps))
		(define text string-append)

		# -- The terms

		(define (run-one x n s k)
			(text "((sx_isLTerm " x #" /\ sx_isNat " n #") /\ ((sx_isList sxt_OTy " s #" /\ natv (list_len " s ") = natv " n #") /\ sx_isNat " k ")) -> lz_codeRuns U I T P Y C L "
				x " " n " " s " " k " (s_lz_term " x " " n " " s " " k " S D)"))
		(def F lz_termsRun ((U I T P Y C L S D class) (dummy x n s k set)) wff (text "A. x A. n A. s A. k (" (run-one "x" "n" "s" "k") ")"))
		(theorem F lzBkRunE ((U I T P Y C L S D class) (bound x n s k set)) (text "lz_termsRun U I T P Y C L S D -> (" (run-one "x" "n" "s" "k") ")")
			'(Lsyl (!! eal k) (Lsyl (!! eal s) (Lsyl (!! eal n) (!! eal x)))))
		(theorem F lzBkRunC ((U I T P Y C L X N S K Z X2 N2 S2 K2 Z2 class))
			(text #"((X = X2 /\ N = N2) /\ (S = S2 /\ K = K2)) /\ Z = Z2 -> ("
				#"(((sx_isLTerm X /\ sx_isNat N) /\ ((sx_isList sxt_OTy S /\ natv (list_len S) = natv N) /\ sx_isNat K)) -> lz_codeRuns U I T P Y C L X N S K Z) <-> "
				#"(((sx_isLTerm X2 /\ sx_isNat N2) /\ ((sx_isList sxt_OTy S2 /\ natv (list_len S2) = natv N2) /\ sx_isNat K2)) -> lz_codeRuns U I T P Y C L X2 N2 S2 K2 Z2))")
			(proof (by congr)))
		(theorem F lzBkRunAt ((U I T P Y C L S D X N V K class))
			(text #"lz_termsRun U I T P Y C L S D /\ ((sx_isLTerm X /\ sx_isNat N) /\ ((sx_isList sxt_OTy V /\ natv (list_len V) = natv N) /\ sx_isNat K)) -> "
				"lz_codeRuns U I T P Y C L X N V K (s_lz_term X N V K S D)")
			`(Lmpd anr ,(gets 0 (list (list 'x (set-of (path 'anr 'anl 'anl))) (list 'n (set-of (path 'anr 'anl 'anr))) (list 's (set-of (path 'anr 'anr 'anl 'anl))) (list 'k (set-of (path 'anr 'anr 'anr))))
				`(mpbid (Lsyl lzBkRunC (iand (iand (iand ,(at 4 1) ,(at 4 2)) (iand ,(at 4 3) ,(at 4 4))) ,(mp* 's_lz_termEq (at 4 1) (at 4 2) (at 4 3) (at 4 4) refl refl)))
					(Lsyl (!! lzBkRunE x n s k) ,(downs 4 'anl))))))
		(theorem F lzBkRunsC ((U I T P Y C L N M S K J class)) #"N = M -> (lz_runs U I T P (lz_sim U P Y C L) Y C L N S K J <-> lz_runs U I T P (lz_sim U P Y C L) Y C L M S K J)" (proof (by congr)))
		(theorem F lzBkAnyC ((S V W class)) #"V = W -> (lz_allAny S V <-> lz_allAny S W)" (proof (by congr)))

		# -- The entry of a block

		(define N "(sx_arg3 (s_lz_entry B))")
		(define T "(sx_arg2 (s_lz_entry B))")
		(define M "(sx_arg1 (s_lz_entry B))")
		(theorem F lzBkArg1C ((X Y class)) #"X = Y -> sx_arg1 X = sx_arg1 Y" '(Lsyl ws_fstEq ws_sndEq))
		(theorem F lzBkArgs ((V A B C class)) #"V = sx_zEntry A B C -> (sx_arg1 V = A /\ sx_arg2 V = B) /\ sx_arg3 V = C"
			`(iand (iand ,(tr 'lzBkArg1C '(La1i sx_arg1Node)) ,(tr 'lzyArg2C '(La1i sx_arg2Node))) ,(tr '(Lsyl ws_fstEq (Lsyl ws_sndEq (Lsyl ws_sndEq ws_sndEq))) '(La1i sx_arg3Node))))
		(theorem F lzBkNotBody ((B class)) #"sx_head B = sym_lbRest -> ~ sx_head B = sym_lbBody" `(mtbird (Lsyl Teqeq1 Lid) (La1i ,(sx-sym-ne 'lbRest 'lbBody))))
		(theorem F lzBkBlockC ((A B V X Y class)) #"A = B /\ X = Y -> pr (natv A) (pr V (lpd_term X)) = pr (natv B) (pr V (lpd_term Y))" (proof (by congr)))
		(theorem F lzBkBody ((B class)) (text #"sx_head B = sym_lbBody -> natv " N #" = u2 /\ lpd_block B = pr (natv " M ") (pr lpd_body (lpd_term " T "))")
			(let ((args '(Lsyl lzBkArgs ws_ifT)))
				`(iand ,(tr `(Lsyl natvEq ,(snd args)) `(La1i ,(value 2))) ,(tr 'lzSiteIsBody `(Lsyl lzBkBlockC (iand ,(sym (fst (fst args))) ,(sym (snd (fst args)))))))))
		(define tail "(sx_arg2 B)")
		(theorem F lzBkLenThree ((L class)) #"pNat L -> pAdd (Tb1 u1) L = ms (ms (ms L))" (proof (by lia)))
		(theorem F lzBkAddC ((A B L class)) #"A = B -> pAdd A L = pAdd B L" (proof (by congr)))
		(theorem F lzBkRest ((B class)) (text #"sx_head B = sym_lbRest /\ sx_isList sxt_Nat " tail " -> natv " N " = ms (ms (ms (natv (list_len " tail #")))) /\ lpd_block B = pr (natv " M ") (pr (lpd_rest " tail ") (lpd_term " T "))")
			(let ((args '(Lsyl lzBkArgs (Lsyl ws_ifF (Lsyl lzBkNotBody anl)))) (len '(Lsyl lzkLenTy anr)))
				`(iand ,(tr `(Lsyl natvEq ,(snd args)) (tr (mp* 'sxa_addV `(La1i ,(is-nat 3)) len) (tr `(Lsyl lzBkAddC (La1i ,(value 3))) `(Lsyl lzBkLenThree (Lsyl natvNat ,len)))))
					,(tr '(Lsyl lzSiteIsRest anl) `(Lsyl lzBkBlockC (iand ,(sym (fst (fst args))) ,(sym (snd (fst args)))))))))

		# -- The code of a block

		(theorem F lzBkCodeBody ((B N Z class)) #"sx_head Z = sym_zCode /\ sx_head B = sym_lbBody -> sx_arg1 (s_lz_block B N Z) = sx_oLet (sx_B0 (sx_B0 (sx_B1 sx_Z))) (sx_oToAny (sx_B1 sx_Z)) (sx_arg1 Z)"
			(tr '(Lsyl lzBkArg1C (Lsyl ws_ifT anl)) (tr '(La1i sx_arg1Node) '(Lsyl ws_ifT anr))))
		(theorem F lzBkCodeRest ((B N Z class)) #"sx_head Z = sym_zCode /\ sx_head B = sym_lbRest -> sx_arg1 (s_lz_block B N Z) = s_lz_load (nat_pred N) (sx_B1 sx_Z) (s_lz_to N) (sx_arg1 Z)"
			(tr '(Lsyl lzBkArg1C (Lsyl ws_ifT anl)) (tr '(La1i sx_arg1Node) '(Lsyl ws_ifF (Lsyl lzBkNotBody anr)))))
		(theorem F lzBkTermBody ((E class)) #"sx_isOTerm E -> yod_term (sx_oLet (sx_B0 (sx_B0 (sx_B1 sx_Z))) (sx_oToAny (sx_B1 sx_Z)) E) = yb_let u4 (yo_toAny u1) (yod_term E)"
			(tr (mp* 'yod_termLet `(La1i ,(is-nat 4)) `(Lsyl sx_isOOp_oToAny (La1i ,(is-nat 1))) 'Lid)
				`(Lsyl lzhLetC (iand (La1i ,(value 4)) (iand ,(tr '(La1i yod_opToAny) `(Lsyl lzkAnyC (La1i ,(value 1)))) ,refl)))))
		(define Z "(lz_codeOf B R S D)")
		(define block-of (text "(sx_arg1 (s_lz_block B " N " " Z "))"))
		(define lying #"(lz_liesAt P S D B R /\ (sx_isList sxt_s_LzPlace S /\ sx_isList sxt_LConst D))")
		(define typed (text #"((sx_isLBlock B /\ sx_isNat R) /\ (sx_isNat " N #" /\ s_lz_small " N #" = sx_True)) /\ (sx_head " Z #" = sym_zCode /\ sx_isOTerm (sx_arg1 " Z "))"))
		(theorem F lzBkHeadOf ((V A B class)) #"V = sx_zCode A B -> sx_head V = sym_zCode" (tr 'sx_headEq '(La1i sx_headNode)))
		(theorem F lzBkTyped ((P S D B R class)) (text lying " -> " typed)
			(let* ((b (path 'anl 'anl 'anl 'anl)) (r (path 'anl 'anl 'anl 'anr)) (e `(Lsyl lzyEntryTy ,b)) (n (snd e)) (z `(Lsyl lzBkHeadOf ,(path 'anl 'anr 'anl))))
				`(iand (iand (iand ,b ,r) (iand ,n ,(path 'anl 'anl 'anr)))
					(iand ,z (Lsyl lzyTermOf (iand ,(mp* 's_lz_termTy (snd (fst e)) n `(Lsyl s_lz_anysTy ,n) `(Lsyl nat_incTy ,r) '(Lsyl anl anr) '(Lsyl anr anr)) ,z))))))
		(theorem F lzBkRuns ((U I T P Y C L S D B R class))
			(text lying #" /\ lz_termsRun U I T P Y C L S D -> lz_runs U I T P (lz_sim U P Y C L) Y C L (natv " N ") (yod_ty (s_lz_anys " N ")) (lpd_term " T ") (yod_term (sx_arg1 " Z "))")
			(let* ((ty '(Lsyl lzBkTyped anl)) (r (snd (fst (fst ty)))) (e `(Lsyl lzyEntryTy ,(fst (fst (fst ty))))) (n (snd e)))
				`(Lmpd (iand ,(fst (snd ty)) (mpbird (Lsyl lzyLieC (iand (Lsyl sxa_incV ,r) ,refl)) ,(path 'anl 'anl 'anr 'anr 'anr)))
					(Lsyl lzBkRunAt (iand anr (iand (iand ,(snd (fst e)) ,n) (iand (iand (Lsyl s_lz_anysTy ,n) (Lsyl anr (Lsyl lz_anysAll ,n))) (Lsyl nat_incTy ,r))))))))
		(theorem F lzBkTermC ((X Y V W class)) #"X = Y /\ yod_term Y = W -> pr V (yod_term X) = pr V W" `(sylc xPairEq ,refl ,(tr '(Lsyl sxb_trEq anl) 'anr)))
		(theorem F lzBkIs ((P S D B R Q W class)) (text "(" lying #" /\ natv R = Q) /\ yod_term " block-of " = W -> skv_is P Q (pr lz_types3 W)")
			`(mpbid (Lsyl lzyIsC (iand (Lsyl anr anl) (sylc xPairEq ,refl anr))) (Lsyl anr (Lsyl lzSiteLies (Lsyl anl (Lsyl anl anl))))))

		# -- A block has 1 meaning

		(theorem F lzBkOnlyE ((W class) (bound b x y set)) #"lpg_only W -> (pr b x e. W /\ pr b y e. W -> x = y)" '(Lsyl (!! eal y) (Lsyl (!! eal x) (!! eal b))))
		(theorem F lzBkOnlyC ((W B X Y B2 X2 Y2 class)) #"(B = B2 /\ X = X2) /\ Y = Y2 -> ((pr B X e. W /\ pr B Y e. W -> X = Y) <-> (pr B2 X2 e. W /\ pr B2 Y2 e. W -> X2 = Y2))" (proof (by congr)))
		(theorem F lzBkOnly ((W B X Y class) (hB #"xSet B") (hX #"xSet X") (hY #"xSet Y")) #"lpg_only W /\ (pr B X e. W /\ pr B Y e. W) -> X = Y"
			`(Lmpd anr ,(gets 0 '((b (La1i hB)) (x (La1i hX)) (y (La1i hY)))
				`(mpbid (Lsyl lzBkOnlyC (iand (iand ,(at 3 1) ,(at 3 2)) ,(at 3 3))) (Lsyl (!! lzBkOnlyE b x y) ,(downs 3 'anl))))))
		(theorem F lzBkSame ((W B S K V I class) (hB #"xSet B") (hS #"xSet S") (hK #"xSet K") (hV #"xSet V") (hI #"xSet I"))
			#"lpg_only W /\ (pr B (pr S K) e. W /\ pr B (pr V I) e. W) -> S = V /\ K = I" '(Lsyl (xInjD hS hK hV hI Lid) (lzBkOnly hB (xSetP hS hK) (xSetP hV hI))))

		# -- Which types have a value at 0

		(theorem F lzBkHeadE ((H S class) (i x set) (bound j set)) #"i = mz /\ pr i x e. sxd_cons H S -> x = H"
			(open '(Lsyl (bi1i (!! sxd_consAt j)) anr) (list '() '(Lsyl anr anr))
				(list '(j) (let ((zero (tr (sym '(Lsyl anl anr)) '(Lsyl anl anl))))
					`(sylc absurd (Lsyl pPeano1 (Lsyl lzPredNat (mpbird (Lsyl bNatCong ,zero) (La1i pZeroNat)))) ,zero)))))
		(theorem F lzBkMemC ((A B X Y S class)) #"A = B /\ X = Y -> (pr A X e. S <-> pr B Y e. S)" (proof (by congr)))
		(theorem F lzBkHead ((H S V class) (hV #"xSet V")) #"pr mz V e. sxd_cons H S -> V = H"
			(gets 0 `((i (La1i ,(num-set 0))) (x (La1i hV)))
				(tr (sym (at 2 2)) `(Lsyl (!! lzBkHeadE j) (iand ,(at 2 1) (mpbird (Lsyl lzBkMemC (iand ,(at 2 1) ,(at 2 2))) ,(up 2)))))))
		(theorem F lzBkFirstIn ((H S class) (hH #"xSet H")) #"pr mz H e. sxd_cons H S"
			(list 'ax_mp 'tru (gets 0 `((i (La1i ,(num-set 0))) (x (La1i hH)))
				`(mpbid (Lsyl lzBkMemC (iand ,(at 2 1) ,(at 2 2))) (Lsyl (bi2i (!! sxd_consAt j)) (orld (iand ,(at 2 1) ,(at 2 2))))))))
		(define (tag k) `(xSetP ,(num-set k) ,(num-set 0)))
		(theorem F lzBkBodyNone ((Q wff)) #"pr mz ll_value e. lpd_body -> Q"
			`(sylc absurd (La1i (mt (lzSiteFirst ,(num-set 3) ,(num-set 0) ,(num-set 4) ,(num-set 0)) ,(ne 3 4))) (lzBkHead ,(tag 3))))
		(theorem F lzBkRestValue ((X class)) #"pr mz ll_value e. lpd_rest X" `(lzBkFirstIn ,(tag 3)))
		(theorem F lzBkTypeC ((A B V class)) #"A = B -> (pr mz V e. A <-> pr mz V e. B)" (proof (by congr)))

		# -- What a block is, from the way in which it is entered

		(theorem F lzBkBodyE ((W B class) (bound k set)) #"lz_hasBody W B -> E. k ll_enters W B (ll_entry mz mz) k" 'Lid)
		(define zero-set (num-set 0))
		(theorem F lzBkEnters ((W B G E K class) (hG #"xSet G") (hE #"xSet E")) #"ll_enters W B (ll_entry G E) K -> pr B (pr lpd_body K) e. W"
			`(sylc xElL (sylc xPairEq ,refl (sylc xPairEq (La1i (lpoEntryTypes hG hE)) ,refl)) anr))
		(define this (text #"((sx_isLBlock B /\ lpg_only W) /\ (lpd_block B e. W /\ natv " M " = Q))"))
		(define (member is) `(sylc xElL ,(tr is `(sylc xPairEq ,(path 'anl 'anr 'anr) ,refl)) ,(path 'anl 'anr 'anl)))
		(define inv `(Lsyl sx_isLBlockInv ,(path 'anl 'anl 'anl)))
		(theorem F lzBkBodyIs ((W B Q class)) (text this #" /\ sx_head B = sym_lbBody -> pr Q (pr lpd_body (lpd_term " T ")) e. W") (member '(Lsyl anr (Lsyl lzBkBody anr))))
		(theorem F lzBkRestIs ((W B Q class)) (text this #" /\ (sx_head B = sym_lbRest /\ sx_isList sxt_Nat " tail ") -> pr Q (pr (lpd_rest " tail ") (lpd_term " T ")) e. W") (member '(Lsyl anr (Lsyl lzBkRest anr))))
		(theorem F lzBkIsBody ((W B Q class) (hQ #"xSet Q")) (text this #" /\ lz_hasBody W Q -> sx_head B = sym_lbBody")
			(cases* inv '(Lsyl anl anr)
				(open '(Lsyl (!! lzBkBodyE k) (Lsyl anr anl)) (list '(k)
					`(Lsyl lzBkBodyNone (mpbid (Lsyl lzBkTypeC (Lsyl anl (Lsyl (lzBkSame hQ lzSiteRestSet sxd_trSet lzSiteBodySet xSetS)
						(iand ,(downs 2 (path 'anl 'anl 'anr)) (iand (Lsyl lzBkRestIs (iand ,(downs 2 'anl) (iand ,(path 'anl 'anr 'anl) ,(path 'anl 'anr 'anr 'anr 'anl))))
							(Lsyl (lzBkEnters ,zero-set ,zero-set) anr))))))
						(La1i lzBkRestValue)))))))
		(theorem F lzBkRestE ((W B V class) (bound k set)) #"lz_hasRest W B V -> E. k pr B (pr V k) e. W" 'anr)
		(theorem F lzBkIsRest ((W B Q V class) (hQ #"xSet Q") (hV #"xSet V"))
			(text this #" /\ (lz_hasRest W Q V /\ pr mz ll_value e. V) -> (sx_head B = sym_lbRest /\ sx_isList sxt_Nat " tail #") /\ V = lpd_rest " tail)
			(open '(Lsyl (!! lzBkRestE k) (Lsyl anl anr)) (list '(k)
				(let ((same (λ (is set) `(Lsyl anl (Lsyl (lzBkSame hQ hV xSetS ,set sxd_trSet) (iand ,(downs 2 (path 'anl 'anl 'anr)) (iand (Lsyl anr anl) ,is)))))))
					(cases* `(Lsyl sx_isLBlockInv ,(down (path 'anl 'anl 'anl)))
						`(Lsyl lzBkBodyNone (mpbid (Lsyl lzBkTypeC ,(same `(Lsyl lzBkBodyIs (iand ,(downs 2 'anl) (Lsyl anl anr))) 'lzSiteBodySet)) ,(downs 2 '(Lsyl anr anr))))
						(let ((rest `(iand ,(path 'anr 'anl) ,(path 'anr 'anr 'anr 'anl))))
							`(iand ,rest ,(same `(Lsyl lzBkRestIs (iand ,(downs 2 'anl) ,rest)) 'lzSiteRestSet))))))))

		# -- The names of a block

		(define (p-count x) (text "lzkCount (lpd_values " x ") (natv (list_len " x "))"))
		(theorem F lzBkCountC ((X Y class)) (equal-of p-count) (proof (by congr)))
		(theorem F lzBkCountZ () (p-count "sx_Nil") '(mpbir (ax_mp (iani lpd_valuesNil lcsLenZero) lzkCountC) lzkCountNone))
		(theorem F lzBkCountS ((X L class)) (step-in "sxt_Nat" p-count)
			(let ((x '(Lsyl sx_isNat_elE (Lsyl anl anl))) (l '(Lsyl anr anl)))
				`(mpbird (Lsyl lzkCountC (iand (sylc lpd_valuesCons ,x ,l) (Lsyl lcsLen (iand ,x ,l))))
					(Lsyl (lzkCountMore ,(tag 3)) (iand (Lsyl natvNat (Lsyl lzkLenTy ,l)) anr)))))
		(theorem F lzBkCountAll ((X class)) (all-in "sxt_Nat" p-count) (by-list 'lzBkCountC 'lzBkCountZ 'lzBkCountS))
		(theorem F lzBkCount ((L class)) #"sx_isList sxt_Nat L -> lzkCount (lpd_rest L) (ms (ms (ms (natv (list_len L)))))"
			(let ((nat '(Lsyl natvNat lzkLenTy)))
				`(Lsyl (lzkCountMore ,(tag 3)) (iand (Lsyl pSuccNat (Lsyl pSuccNat ,nat)) (Lsyl (lzkCountMore ,(tag 4)) (iand (Lsyl pSuccNat ,nat)
					(Lsyl (lzkCountMore ,(tag 5)) (iand ,nat lzBkCountAll))))))))
		(theorem F lzBkBelow ((V N class) (bound x u set)) #"pNat N /\ lzkCount V N -> A. x (paLT x N <-> E. u pr x u e. V)"
			(let ((row '(Lsyl (!! lzkCountAt x u) (Lsyl anr anl))))
				`(!! iald x (ibid (exp (mpbird ,row (iand (Lsyl lzkUnderNat (iand (Lsyl anl anl) anr)) anr))) (exp (Lsyl anr (mpbid ,row anr)))))))

		# -- The entries of the table

		(define (found b q) (text "E. n E. r ((sx_isNat n /\\ s_lz_place n S = sx_Some r) /\\ (" b " = natv n /\\ " q " = natv r))"))
		(define row '(:steps (by decide lz_hasBody lz_hasRest sx_isNat s_lz_place natv (same lzcBodyC lzcRestC))))
		(define (not-fixed m) (text m #" = lz_atEnd /\ q = lz_finishBlock \/ (" m #" = lz_atRun /\ q = lz_runBlock \/ " m #" = lz_atThen /\ q = lz_thenBlock) -> Q"))
		(define (placing m case) (text #"((sx_isNat n /\ s_lz_place n S = sx_Some r) /\ (b1 = natv n /\ q = natv r)) /\ (" m " = " case #") -> (sx_isNat n /\ s_lz_place n S = sx_Some r) /\ (b = natv n /\ q = natv r)"))
		(theorem F lzBkBodyFixed ((b q set) (Q wff)) (not-fixed "lz_ofBody b") '(:steps (by decide)))
		(theorem F lzBkRestFixed ((b t q set) (Q wff)) (not-fixed "lz_ofBlock b t") '(:steps (by decide)))
		(theorem F lzBkBodyPlace ((W S class) (b q n r b1 set)) (placing "lz_ofBody b" #"lz_ofBody b1 /\ lz_hasBody W b1") row)
		(theorem F lzBkRestPlace ((W S class) (b t q n r b1 t1 set)) (placing "lz_ofBlock b t" #"lz_ofBlock b1 t1 /\ lz_hasRest W b1 t1") row)
		(theorem F lzBkBodyNot ((W class) (b b1 t1 set) (Q wff)) #"lz_ofBody b = lz_ofBlock b1 t1 /\ lz_hasRest W b1 t1 -> Q" row)
		(theorem F lzBkRestNot ((W class) (b t b1 set) (Q wff)) #"lz_ofBlock b t = lz_ofBody b1 /\ lz_hasBody W b1 -> Q" row)
		(define (row-by fixed l r) `(eori ,fixed (!! eximi n (!! eximi r (!! eex b1 (imp (eord (exp ,l) (Lcom12 ,r))))))))
		(theorem F lzBkBodyRow ((W S class) (b q set) (bound n r b1 t1 set)) (text "lz_codeAt W S (lz_ofBody b) q -> " (found "b" "q"))
			(row-by 'lzBkBodyFixed 'lzBkBodyPlace '(!! eex t1 lzBkBodyNot)))
		(theorem F lzBkRestRow ((W S class) (b t q set) (bound n r b1 t1 set)) (text "lz_codeAt W S (lz_ofBlock b t) q -> " (found "b" "q"))
			(row-by 'lzBkRestFixed '(Lsyl lzBkRestNot anr) '(!! eex t1 (exp (Lsyl lzBkRestPlace (iand anr anl))))))
		(define (told row m) `(Lsyl ,row (bi1i (lzcAtIn ,m xSetS))))
		(define body-set `(xSetP ,(num-set 2) xSetS))
		(define rest-set `(xSetP ,(num-set 0) (xSetP xSetS xSetS)))
		(theorem F lzBkBodyAt ((W S class) (b q set) (bound n r b1 t1 set)) (text "pr (lz_ofBody b) q e. lz_codes W S -> " (found "b" "q") #" /\ lz_hasBody W b")
			`(iand ,(told '(!! lzBkBodyRow n r b1 t1) body-set) ,(told 'lzcBodyRow body-set)))
		(theorem F lzBkRestAt ((W S class) (b t q set) (bound n r b1 t1 set)) (text "pr (lz_ofBlock b t) q e. lz_codes W S -> " (found "b" "q") #" /\ lz_hasRest W b t")
			`(iand ,(told '(!! lzBkRestRow n r b1 t1) rest-set) ,(told 'lzcRestRow rest-set)))

		# -- What the pass makes of a block

		(define (given has) (text "(((" lying #" /\ lz_termsRun U I T P Y C L S D) /\ lpg_only W) /\ natv R = O) /\ ((lpd_block B e. W /\ natv " M #" = Q) /\ " has ")"))
		(define lies (path 'anl 'anl 'anl 'anl))
		(define ty `(Lsyl lzBkTyped ,lies))
		(define n-nat (fst (snd (fst ty))))
		(define this-in `(iand (iand ,(fst (fst (fst ty))) ,(path 'anl 'anl 'anr)) (Lsyl anl anr)))
		(define runs `(Lsyl lzBkRuns ,(path 'anl 'anl 'anl)))
		(define (code-is made) `(Lsyl lzBkIs (iand (iand ,lies ,(path 'anl 'anr)) ,made)))
		(define all-any `(Lsyl anl (Lsyl lz_anysAll ,n-nat)))
		(define types (text "(yod_ty (s_lz_anys " N "))"))
		(define term (text "(lpd_term " T ")"))
		(define end-code (text "(yod_term (sx_arg1 " Z "))"))

		(define (body-made b s j k)
			(text "(lz_allAny " s #" u2 /\ lz_runs U I T P (lz_sim U P Y C L) Y C L u2 " s " " k " " j #") /\ (skv_is P " b #" (pr lz_types3 (yb_let u4 (yo_toAny u1) " j #")) /\ A. g A. c A. i (ll_enters W Q (ll_entry g c) i -> i = " k "))"))
		(theorem F lzBkBodyHas ((U I T P Y C L W S D B R Q O class) (bound g c i set) (hQ #"xSet Q")) (text (given "lz_hasBody W Q") " -> " (body-made "O" types end-code term))
			(let* ((is `(Lsyl (lzBkIsBody hQ) (iand ,this-in (Lsyl anr anr)))) (two `(Lsyl anl (Lsyl lzBkBody ,is))))
				`(iand (iand (mpbid (Lsyl lzBkAnyC ,two) ,all-any) (mpbid (Lsyl lzBkRunsC ,two) ,runs))
					(iand ,(code-is (tr `(Lsyl sxb_trEq (Lsyl lzBkCodeBody (iand ,(fst (snd ty)) ,is))) `(Lsyl lzBkTermBody ,(snd (snd ty)))))
						(!! iald g (!! iald c (!! iald i (exp ,(sym `(Lsyl anr (Lsyl (lzBkSame hQ lzSiteBodySet sxd_trSet lzSiteBodySet xSetS)
							(iand ,(down (path 'anl 'anl 'anr)) (iand (Lsyl lzBkBodyIs (iand ,(down this-in) ,(down is))) (Lsyl (lzBkEnters xSetS xSetS) anr))))))))))))))
		(theorem F lzBkBodyC ((U I T P Y C L W Q O S J K S2 J2 K2 class) (bound g c i set))
			(text #"(S = S2 /\ J = J2) /\ K = K2 -> (" (body-made "O" "S" "J" "K") " <-> " (body-made "O" "S2" "J2" "K2") ")") (proof (by congr)))
		(define (given-at has) (text "(((" lying #" /\ lz_termsRun U I T P Y C L S D) /\ lpg_only W) /\ natv R = q) /\ ((lpd_block B e. W /\ natv " M #" = Q) /\ " has ")"))
		(theorem F lzBkBodySome ((U I T P Y C L W S D B R Q class) (q set) (bound s j k g c i set) (hQ #"xSet Q"))
			(text (given-at "lz_hasBody W Q") " -> E. s E. j E. k (" (body-made "q" "s" "j" "k") ")")
			(put-as 's 'sxd_trSet (put-as 'j 'sxd_trSet (put-as 'k 'sxd_trSet
				`(mpbird (Lsyl (!! lzBkBodyC g c i) (iand (iand ,(at 3 1) ,(at 3 2)) ,(at 3 3))) (Lsyl (!! lzBkBodyHas g c i hQ) ,(up 3)))))))

		# the block C of the program with the number of the code found, and where it lies
		(define W0 "(lpd_prog X)")
		(define S0 "(s_lz_places X A)")
		(define runs0 (text "lz_termsRun U I T P Y (lz_codes " W0 " " S0 ") L " S0 " D"))
		(define all0 (text #"((lz_sits P X A D O /\ lpg_only " W0 #") /\ " runs0 ")"))
		(define the-block (text "((((lz_liesAt P " S0 #" D c r /\ (sx_isList sxt_s_LzPlace " S0 #" /\ sx_isList sxt_LConst D)) /\ " runs0 #") /\ lpg_only " W0
			#") /\ natv r = q) /\ (lpd_block c e. " W0 #" /\ natv (sx_arg1 (s_lz_entry c)) = b)"))
		(theorem F lzBkFound ((U I T P Y L X A D O class) (b q set) (bound n r c set))
			(text all0 #" /\ ((sx_isNat n /\ s_lz_place n " S0 #" = sx_Some r) /\ (b = natv n /\ q = natv r)) -> E. c (" the-block ")")
			(let* ((sits (path 'anl 'anl 'anl)) (typed (down `(Lsyl anl ,sits))))
				(map-ex '(c) `(Lmpd (Lsyl anl anr) (Lsyl (!! lz_siteAt n r c) ,sits))
					`(iand
						(iand (iand (iand (iand (Lsyl anr anr) (iand ,(mp* 's_lz_placesTy (fst (fst typed)) (snd (fst typed))) ,(snd typed)))
							,(down '(Lsyl anr anl))) ,(down (path 'anl 'anl 'anr)))
							,(sym (down '(Lsyl anr (Lsyl anr anr)))))
						(iand (Lsyl anl (Lsyl anl anr)) ,(tr '(Lsyl natvEq (Lsyl anr (Lsyl anl anr))) (sym (down '(Lsyl anl (Lsyl anr anr))))))))))
		(theorem F lzBkBodyI ((U I T P Y C L W class) (bound b q s j k g c i set))
			(text "A. b A. q (pr (lz_ofBody b) q e. C -> E. s E. j E. k ((lz_allAny s u2 /\\ lz_runs U I T P (lz_sim U P Y C L) Y C L u2 s k j) /\\ "
				"(skv_is P q (pr lz_types3 (yb_let u4 (yo_toAny u1) j)) /\\ A. g A. c A. i (ll_enters W b (ll_entry g c) i -> i = k)))) -> lz_bodyCodes U I T P Y C L W") 'Lid)
		(theorem F lzBkBodyAll ((U I T P Y L X A D O class) (bound b q s j k g c i n r c1 b1 t1 set))
			(text all0 " -> lz_bodyCodes U I T P Y (lz_codes " W0 " " S0 ") L " W0)
			(let ((at '(Lsyl (!! lzBkBodyAt n r b1 t1) anr)))
				`(Lsyl (!! lzBkBodyI b q s j k g c i) (!! iald b (!! iald q (exp ,(open `(Lsyl anl ,at) (list '(n r)
					(open '(Lsyl (!! lzBkFound n r c1) (iand (Lsyl anl anl) anr)) (list '(c1)
						`(Lsyl (!! lzBkBodySome s j k g c i xSetS) (iand (Lsyl anl anr) (iand (Lsyl anr anr) (Lsyl anr ,(downs 2 at)))))))))))))))
		(theorem F pub lz_bodyCodesOf ((U I T P Y L X A D O class))
			(text all0 " -> lz_bodyCodes U I T P Y (lz_codes " W0 " " S0 ") L " W0)
			'(!! lzBkBodyAll b q s j k g c i n r c1 b1 t1))

		# -- The rest behind a continuation

		(theorem F lzBkLoadAdd ((A B N class)) #"B = u1 /\ (pNat A /\ ms A = N) -> pAdd A B = N" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F lzBkLoadsC ((V E I J K class)) #"I = J -> (lz_loads V E I K <-> lz_loads V E J K)" (proof (by congr)))
		(define load-code (text "(yod_term (s_lz_load (nat_pred " N ") (sx_B1 sx_Z) (s_lz_to " N ") (sx_arg1 " Z ")))"))
		(define (rest-made b v s f j k)
			(text "((lz_allAny " s " " v #" /\ lz_runs U I T P (lz_sim U P Y C L) Y C L " v " " s " " k " " f #") /\ (lz_loads " v " " f " u1 " j #" /\ ((pNat " v #" /\ ~ " v #" = mz) /\ paLT " v #" word_mod64))) /\ "
				"((skv_is P " b " (pr lz_types3 " j #") /\ lz_onlyBlock C (lz_ofBlock Q V) " b #") /\ (A. x (paLT x " v #" <-> E. u pr x u e. V) /\ A. i (pr Q (pr V i) e. W -> i = " k ")))"))
		(define (rest-has b) (text #"((lz_hasRest W Q V /\ pr mz ll_value e. V) /\ lz_onlyBlock C (lz_ofBlock Q V) " b ")"))
		(theorem F lzBkRestHas ((U I T P Y C L W S D B R Q V O class) (bound x u i set) (hQ #"xSet Q") (hV #"xSet V"))
			(text (given (rest-has "O")) " -> " (rest-made "O" (text "(natv " N ")") types end-code load-code term))
			(let* ((is `(Lsyl (lzBkIsRest hQ hV) (iand ,this-in ,(path 'anr 'anr 'anl)))) (rest (fst is)) (two `(Lsyl lzBkRest ,rest))
					(more-nat `(Lsyl pSuccNat (Lsyl pSuccNat (Lsyl natvNat (Lsyl lzkLenTy ,(snd rest))))))
					(pred `(Lsyl nat_predTy ,n-nat)) (one-is `(La1i ,(value 1))) (fits `(Lsyl lz_smallFits ,(snd (fst ty))))
					(add `(Lsyl lzBkLoadAdd (iand ,one-is (iand (Lsyl natvNat ,pred) ,(mp* 'sxa_predV n-nat `(Lsyl lzkNotZ (iand (iand ,n-nat ,more-nat) ,(fst two)))))))))
				`(iand (iand (iand ,all-any ,runs)
						(iand (mpbid (Lsyl lzBkLoadsC ,one-is) (Lsyl lz_loadsOf (iand (iand (iand ,pred (La1i ,(is-nat 1))) (iand ,n-nat ,(snd (snd ty)))) ,add)))
							(iand (iand ,(fst fits) (mtbird (Lsyl Teqeq1 ,(fst two)) (Lsyl pPeano1 ,more-nat))) ,(snd fits))))
					(iand (iand ,(code-is `(Lsyl sxb_trEq (Lsyl lzBkCodeRest (iand ,(fst (snd ty)) ,(fst rest))))) ,(path 'anr 'anr 'anr))
						(iand (Lsyl (!! lzBkBelow x u) (iand ,(fst fits) (mpbird (Lsyl lzkCountC (iand ,(snd is) ,(fst two))) (Lsyl lzBkCount ,(snd rest)))))
							(!! iald i (exp ,(sym `(Lsyl anr (Lsyl (lzBkSame hQ hV sxd_trSet hV xSetS) (iand ,(down (path 'anl 'anl 'anr))
								(iand ,(down `(sylc xElL (sylc xPairEq ,refl (sylc xPairEq ,(sym (snd is)) ,refl)) (Lsyl lzBkRestIs (iand ,this-in ,rest)))) anr))))))))))))
		(theorem F lzBkRestC ((U I T P Y C L W Q V O N S F J K N2 S2 F2 J2 K2 class) (bound x u i set))
			(text #"((N = N2 /\ S = S2) /\ (F = F2 /\ J = J2)) /\ K = K2 -> (" (rest-made "O" "N" "S" "F" "J" "K") " <-> " (rest-made "O" "N2" "S2" "F2" "J2" "K2") ")") (proof (by congr)))
		(theorem F lzBkRestSome ((U I T P Y C L W S D B R Q V class) (q set) (bound v s f j k x u i set) (hQ #"xSet Q") (hV #"xSet V"))
			(text (given-at (rest-has "q")) " -> E. v E. s E. f E. j E. k (" (rest-made "q" "v" "s" "f" "j" "k") ")")
			(put-as 'v 'sxd_natvSet (put-as 's 'sxd_trSet (put-as 'f 'sxd_trSet (put-as 'j 'sxd_trSet (put-as 'k 'sxd_trSet
				`(mpbird (Lsyl (!! lzBkRestC x u i) (iand (iand (iand ,(at 5 1) ,(at 5 2)) (iand ,(at 5 3) ,(at 5 4))) ,(at 5 5))) (Lsyl (!! lzBkRestHas x u i hQ hV) ,(up 5)))))))))

		# a block of the program is at 1 place
		(theorem F lzBkOnlyI ((C Q N class) (bound q1 set)) #"A. q1 (pr Q q1 e. C -> q1 = N) -> lz_onlyBlock C Q N" 'Lid)
		(theorem F lzBkPlaceC ((M N S class)) #"M = N -> s_lz_place M S = s_lz_place N S" (proof (by congr)))
		(theorem F lzBkOnePlace ((S class) (b q q1 n r n1 r1 set))
			#"((sx_isNat n /\ s_lz_place n S = sx_Some r) /\ (b = natv n /\ q = natv r)) /\ ((sx_isNat n1 /\ s_lz_place n1 S = sx_Some r1) /\ (b = natv n1 /\ q1 = natv r1)) -> q1 = q"
			(let ((same (mp* 'natvInj (path 'anr 'anl 'anl) (path 'anl 'anl 'anl) (tr (sym (path 'anr 'anr 'anl)) (path 'anl 'anr 'anl)))))
				(tr (path 'anr 'anr 'anr) (tr `(Lsyl natvEq (Lsyl sx_Some_inj1 ,(tr (sym (path 'anr 'anl 'anr)) (tr `(Lsyl lzBkPlaceC ,same) (path 'anl 'anl 'anr))))) (sym (path 'anl 'anr 'anr))))))
		(theorem F lzBkOnlyOne ((W S class) (b t q n r set) (bound q1 n1 r1 b1 t1 set))
			#"(sx_isNat n /\ s_lz_place n S = sx_Some r) /\ (b = natv n /\ q = natv r) -> lz_onlyBlock (lz_codes W S) (lz_ofBlock b t) q"
			`(Lsyl (!! lzBkOnlyI q1) (!! iald q1 (exp ,(open '(Lsyl anl (Lsyl (!! lzBkRestAt n1 r1 b1 t1) anr)) (list '(n1 r1) '(Lsyl lzBkOnePlace (iand (Lsyl anl anl) anr))))))))
		(theorem F lzBkRestI ((U I T P Y C L W class) (bound b t q v s f j k x u i set))
			(text #"A. b A. t A. q (pr (lz_ofBlock b t) q e. C /\ pr mz ll_value e. t -> E. v E. s E. f E. j E. k (((lz_allAny s v /\ lz_runs U I T P (lz_sim U P Y C L) Y C L v s k f) /\ (lz_loads v f u1 j /\ ((pNat v /\ ~ v = mz) /\ paLT v word_mod64))) /\ "
				#"((skv_is P q (pr lz_types3 j) /\ lz_onlyBlock C (lz_ofBlock b t) q) /\ (A. x (paLT x v <-> E. u pr x u e. t) /\ A. i (pr b (pr t i) e. W -> i = k))))) -> lz_restCodes U I T P Y C L W") 'Lid)
		(theorem F lzBkRestAll ((U I T P Y L X A D O class) (bound b t q v s f j k x u i n r c1 q1 n1 r1 b1 t1 set))
			(text all0 " -> lz_restCodes U I T P Y (lz_codes " W0 " " S0 ") L " W0)
			(let ((at '(Lsyl (!! lzBkRestAt n r b1 t1) (Lsyl anl anr))))
				`(Lsyl (!! lzBkRestI b t q v s f j k x u i) (!! iald b (!! iald t (!! iald q (exp ,(open `(Lsyl anl ,at) (list '(n r)
					(open '(Lsyl (!! lzBkFound n r c1) (iand (Lsyl anl anl) anr)) (list '(c1)
						`(Lsyl (!! lzBkRestSome v s f j k x u i xSetS xSetS) (iand (Lsyl anl anr) (iand (Lsyl anr anr)
							(iand (iand (Lsyl anr ,(downs 2 at)) ,(downs 2 '(Lsyl anr anr))) ,(down '(Lsyl (!! lzBkOnlyOne q1 n1 r1 b1 t1) anr)))))))))))))))))
		(theorem F pub lz_restCodesOf ((U I T P Y L X A D O class))
			(text all0 " -> lz_restCodes U I T P Y (lz_codes " W0 " " S0 ") L " W0)
			'(!! lzBkRestAll b t q v s f j k x u i n r c1 q1 n1 r1 b1 t1))
))
