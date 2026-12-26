# The rows of a body, of a rest, of the program and of its entry, both halves. The first 3 start blocks: what their items are is said of the items, without the record
(define-library (backend baseline proof open-wholes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (bootstrap sx lib context) tr)
		(only (frontend sx baseline proof blocks) number-text)
		(only (frontend lisp push letters) is-nat value digits)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof walk) add-theorem)
		(only (backend baseline proof common) offset)
		(only (backend baseline proof items) wits)
		(only (backend baseline proof terms) add-public)
		(only (backend baseline proof wholes) named-in item-of record-of lifts made opens-not)
		(prefix (only (backend baseline proof joins) F) backend/baseline/proof/joins:)
		(prefix (only (backend baseline proof keeps) F) backend/baseline/proof/keeps:)
		(prefix (only (backend baseline proof fresh-lifts) F) backend/baseline/proof/fresh-lifts:)
		(prefix (only (backend baseline proof openwords) F) backend/baseline/proof/openwords:)
		(prefix (only (backend baseline proof body-row) F) backend/baseline/proof/body-row:)
		(prefix (only (backend baseline proof rest-row) F) backend/baseline/proof/rest-row:)
		(prefix (only (backend baseline proof program-row) F) backend/baseline/proof/program-row:)
		(prefix (only (backend baseline proof enter-row) F) backend/baseline/proof/enter-row:)
		(prefix (only (backend baseline proof programmed) F) backend/baseline/proof/programmed:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/open-wholes"))
		(import-unit F backend/baseline/proof/joins:F)
		(import-unit F backend/baseline/proof/keeps:F)
		(import-unit F backend/baseline/proof/fresh-lifts:F)
		(import-unit F backend/baseline/proof/openwords:F)
		(import-unit F backend/baseline/proof/body-row:F)
		(import-unit F backend/baseline/proof/rest-row:F)
		(import-unit F backend/baseline/proof/program-row:F)
		(import-unit F backend/baseline/proof/enter-row:F)
		(import-unit F backend/baseline/proof/programmed:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (sym p) `(opsSym ,p))
		(define same '(La1i mEqId))
		(define (always p) `(La1i (ax_mp tru ,p)))
		(define all-classes
			'(J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K Zs Lo Ew X Is Y Un Rn P L R N Fn An Qn Cv Dv Vv Cn Vn Mn Bc Sh Be Sl Rr En Ui Ii Ti Ai Oi Wi Yi Ci Li Hk Dk Dn Ef Bi Ns Va Ki Uc Re))
		(define all-sets '(M A B C O G Z Ew X Is Y Fn An Cv Dv Vv Bc Hk Dk Dn Uc Re))
		(define (hyp v) (string->symbol (str "h" (symbol->string v))))
		(define (binders text bound) `((,@(named-in text all-classes) class) ,@bound ,@(map (λ (v) (list (hyp v) (str "xSet " (symbol->string v)))) (named-in text all-sets))))
		(define ends '(hB hC hO hG hZ))

		# --The names that a body starts with, all of any type
		(define (anys n) (str "(blr_anyTypes (ms (ms " n ")))"))
		(define (lows x) (str "(pr mz blc_any_type e. " x #" /\ pr u1 blc_any_type e. " x ")"))
		(define (room n) (str "~ paLT blc_names (ms (ms " n "))"))
		(define most (- (offset "blc_names") 13))
		(theorem F blz_front0 ((N class)) "pNat N -> paLT mz (ms (ms N))" (proof (by lia)))
		(theorem F blz_front1 ((N class)) "pNat N -> paLT u1 (ms (ms N))" (proof (by lia)))
		(theorem F blz_lowsAny ((N class)) (str "pNat N -> " (lows (anys "N")))
			(let ((at (λ (k low) `(mpbird (Lsyl blr_anyTypesIs (La1i (iani ,(num k) ,(num (offset "blc_any-type"))))) (iand (iand (La1i ,(bkM-nat k)) ,low) ,same))))) `(iand ,(at 0 'blz_front0) ,(at 1 'blz_front1))))
		(theorem F blz_roomFew ((N class)) (str #"pNat N /\ paLT N " (number-text 3) " -> " (room "N")) (proof (by lia :cert ((0 1)))))
		(theorem F blz_roomRest ((N E class)) (str #"(pNat N /\ pNat E) /\ (paLT E " (number-text most) #" /\ N = pAdd E " (number-text 3) ") -> " (room "N")) (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F blz_freeRest ((N E class)) (str #"(pNat N /\ pNat E) /\ (paLT E " (number-text most) #" /\ N = pAdd E " (number-text 3) ") -> paLT (pAdd N " (number-text 3) ") " (number-text 4093))
			(proof (by lia :cert ((0 1) (1 1)))))
		(theorem F blz_freeSome ((N class)) (str "pNat N -> ~ pAdd N " (number-text 3) " = mz") (proof (by lia)))
		(theorem F blz_restSwap ((N class)) "pNat N -> pAdd (Tb1 u1) N = pAdd N (Tb1 u1)" (proof (by lia)))
		(theorem F blz_restNext ((N class)) "pNat N -> pAdd N u1 = ms N" (proof (by lia)))
		(theorem F blz_freeC ((A B class)) "A = B -> lz_free A = lz_free B" (proof (by congr)))
		(theorem F blz_nameC2 ((A B class)) "A = B -> (blz_isName A <-> blz_isName B)" (proof (by congr)))
		(theorem F blz_anysC ((M S A B class)) (str "A = B -> (blz_named M S " (anys "A") " <-> blz_named M S " (anys "B") ")") (proof (by congr)))

		# --What a row makes for each of the names that the memory may have, in the context (what the row wants /\ (the names /\ (there is room /\ they start with 2 of any type)))
		(define (begins n-set nat-n room-n machine)
			`(Lsyl (blr_liftBegins hM hY ,n-set blr_anySet) (iand
				(Lsyl (!! blr_freshEachOf n x) (!! iald n (!! iald x (exp ,machine))))
				(iand ,room-n (Lsyl blz_lowsAny ,nat-n)))))
		(define any-now (on 'anr 'anr 'anr))

		# --The texts
		(define world " Ui Ii Ti Ai Oi Wi Yi Ci Li ")
		(define q "(natv Qn)")
		(define (block b count types) (str "(blt_with (blt_put blc_any_block mz mz " b " mz mz mz) " count " " types ")"))
		(define (wants op count) (str "(pr M (pr Un (pr " (record-of (item-of op op-fields) count) " Is)) e. Lo -> "))
		(define op-fields (list '("Fn" . hFn) '("An" . hAn) (cons q 'sxd_natvSet) '("Cv" . hCv) '("Dv" . hDv) '("Vv" . hVv)))
		(define (tells h r v z) (str "blz_tells Rr En" world h " " r " Re " v " " z))
		(define (does d n s) (str "blz_does Rr En" world "Hk " d " " n " (yod_ty " s ") Is Ki Re"))
		(define (sets h d n e v r) (str "blz_sets Rr En" world h " " d " Ns " n " " e " " v " " r " Re"))
		(define three (number-text 3))
		(define code-block (block q three (str "(blr_anyTypes " three ")")))
		(define in-block (str "pr (pr Hk " code-block ") Dn e. En"))
		(define code-is (always 'blz_codeKinds))

		# --`row-body`
		(define two (digits 2))
		(define two-anys (str "(s_lz_anys " two ")"))
		(define body-items (str "(pr " code-block " (pr (blt_with (blt_put blc_any_to_any mz u4 u1 mz mz mz) mz mz) Is))"))
		(define body-then (made (str "(pr u2 " (anys "u2") ")")))
		(define body-lift ((lifts "op-body" (item-of "op-body" op-fields) "Ew" body-items (number-text 81)) "blr_lispRanked" "blr_later" "Y" body-then))
		(define body-given (str #"(sx_isNat Qn /\ " (wants "op-body" "Ew") "blr_namesOn Lo M A Un " body-items " u2 " (anys "u2") #" Bc)) /\ " in-block))
		(define body-means (str (does "Dn" "u2" two-anys) " -> " (tells "Hk" body-items "(blz_hasCode Qn)" "(blz_bodyRuns Ui Ii Ti Yi Ci Li Qn Ki)")))
		(define F
			(let ((text (str body-given " -> blz_named " two " " two-anys " " (anys "u2") #" /\ (" body-lift #" /\ (" body-means "))")))
				(add-public F 'blz_bodyRow (binders text '((b set))) text
					(named `(iand
						(mpbid (La1i (ax_mp ,(value 2) blz_anysC)) (La1i (ax_mp ,(is-nat 2) blz_anyNamed)))
						(iand
							,(begins (num 2) `(La1i ,(bkM-nat 2)) `(Lsyl blz_roomFew (La1i (iani ,(bkM-nat 2) ,(bkM-lt 2 3))))
								`(Lsyl (blr_bodyStarts hM hA hIs xSetS xSetS sxd_natvSet hBc hFn hAn hCv hDv hVv ,@ends) (iand ,any-now ,(on 'anl 'anl 'anr))))
							(exp (Lsyl (blz_bodyTells hHk hDn blr_anySet hIs hRe) (iand (iand (iand ,(on 'anl 'anl 'anl) ,code-is) ,(on 'anl 'anr)) anr)))))))))

		# --`row-rest`, for a frame of `Ew` words, which are 0
		(define c "(natv Cn)")
		(define next "(natv (nat_inc Cn))")
		(define (rest-items free) (str "(pr " code-block " (pr (blt_with (blt_put blc_op_load_names mz mz mz mz " free " u1) " c " (blr_namesFrom " c " mz)) Is))"))
		(define items-of-rest (rest-items (str "(pAdd " three " " next ")")))
		(define rest-then (made (str "(pr " next " " (anys next) ")")))
		(define rest-steps (str "(pAdd " (number-text 10) " (pAdd (pMul " (number-text 41) " Ew) (pAdd " (number-text 15) " (pAdd (pMul u10 " next ") " (number-text 85) "))))"))
		(define rest-lift ((lifts "op-rest" (item-of "op-rest" op-fields) "Ew" items-of-rest rest-steps) "blr_lispRanked" "blr_later" "Y" rest-then))
		(define rest-given
			(str #"(((sx_isNat Qn /\ sx_isNat Cn) /\ ((pNat Ew /\ (paLT Ew " (number-text most) #" /\ " next " = pAdd Ew " three #")) /\ blr_zeros X)) /\ (blz_loadTurns Rr /\ "
				(wants "op-rest" "Ew") "blr_namesOn Lo M A Un " items-of-rest " " next " " (anys next) #" Bc))) /\ " in-block))
		(define rest-means (str (does "Dn" next "(s_lz_anys (nat_inc Cn))") " -> " (tells "Hk" items-of-rest "(blz_hasCode Qn)" "(blz_restRuns Ui Ii Ti Yi Ci Li Qn Cn Ki)")))
		(theorem F blz_restItemsC ((Rr En Ui Ii Ti Ai Oi Wi Yi Ci Li Hk Qn Cn Is Re Ki Va I J class))
			(let ((at (λ (i) (tells "Hk" (rest-items i) "Va" "Ki")))) (str "I = J -> (" (at "I") " <-> " (at "J") ")")) (proof (by congr)))
		# the parts of what it wants, behind K more premises
		(define (rest-at k . steps) (apply pth (cons (up k) (cons 'anl steps))))
		(define (c-is k) (rest-at k 'anl 'anl 'anr))
		(define (nat-c k) `(Lsyl natvNat ,(c-is k)))
		(define (inc k) `(Lsyl sxa_incV ,(c-is k)))
		(define (nat-next k) `(Lsyl natvNat (Lsyl nat_incTy ,(c-is k))))
		(define (sizes k) (rest-at k 'anl 'anr 'anl))
		(define (sized k) `(iand (iand ,(nat-next k) ,(fst (sizes k))) ,(snd (sizes k))))
		(define F
			(let ((text (str rest-given " -> blz_named (nat_inc Cn) (s_lz_anys (nat_inc Cn)) " (anys next) #" /\ (" rest-lift #" /\ (" rest-means "))")) (numbers-set '(!! blr_restsNumbers t a c i v o p q s)))
				(add-public F 'blz_restRow (binders text '((b set))) text
					(named `(iand
						(Lsyl blz_anyNamed (Lsyl nat_incTy ,(c-is 0)))
						(iand
							,(begins 'sxd_natvSet (nat-next 0) `(Lsyl blz_roomRest ,(sized 0))
								`(Lsyl (blr_restStarts hM hA hIs xSetS xSetS sxd_natvSet sxd_natvSet sxd_natvSet hBc hEw hX hFn hAn hCv hDv hVv ,@ends) (iand
									(iand (iand ,any-now (iand ,(fst (snd (sizes 1))) (iand ,(snd (snd (sizes 1))) (iand ,(nat-c 1) ,(tr `(Lsyl blz_restNext ,(nat-c 1)) (sym (inc 1)))))))
										,(rest-at 1 'anl 'anr 'anr))
									,(rest-at 1 'anr 'anr))))
							(exp (mpbird (Lsyl blz_restItemsC ,(tr `(Lsyl blz_restSwap ,(nat-next 1)) `(Lsyl blz_freeC ,(inc 1))))
								(Lsyl (blz_restTells hHk hDn sxd_natvSet ,numbers-set blr_anySet hIs hRe) (iand
									(iand (iand (iand
											(iand (iand ,(rest-at 1 'anl 'anl 'anl) ,(c-is 1)) (mpbid (Lsyl blz_nameC2 (Lsyl blz_freeC ,(inc 1)))
												(iand (sylc pAddNat ,(nat-next 1) (La1i ,(bkM-nat 3))) (iand (Lsyl blz_freeSome ,(nat-next 1)) (Lsyl blz_freeRest ,(sized 1))))))
											,(rest-at 1 'anr 'anl)) ,code-is) ,(on 'anl 'anr))
									(mpbid (Lsyl blz_doesNamesC (iand ,(inc 1) ,same)) anr)))))))))))

		# --`row-program`
		(define word (number-text 64))
		(define word-types (str "(blr_lispTyped mz mz " word ")"))
		(define rt-types (str "(blr_lispTyped (blr_lispTyped mz mz blc_any_type) u1 " word ")"))
		(define word-set `(blz_typedSet ,(num 0) ,(num 0) ,(num 64)))
		(define rt-set `(blz_typedSet (blz_typedSet ,(num 0) ,(num 0) ,(num (offset "blc_any-type"))) ,(num 1) ,(num 64)))
		(define v "(natv Vn)")
		(define m "(natv Mn)")
		(define program-fields (append (take op-fields 5) (list (cons v 'sxd_natvSet))))
		(define program-record (record-of (item-of "op-program" program-fields) "Ew"))
		(define program-items (str "(blr_programItems " q " " v " " m " Is)"))
		(define program-lift
			((lifts "op-program" (item-of "op-program" program-fields) "Ew" program-items (number-text 277)) "blr_lispRanked" "blr_later" "Y" (made (str "(pr mz " (anys "mz") ")"))))
		(define program-given
			(str #"((sx_isNat Qn /\ (sx_isNat Vn /\ sx_isNat Mn)) /\ ((paLT " v #" u8000000 /\ ~ paLT " v " " (number-text 10) #") /\ (pr M (pr Un (pr " program-record " Is)) e. Lo -> "
				"blr_splitsRun Lo M A Un " program-items " Bc Sh Be " m " " v #"))) /\ (pr (pr Hk " (block q "u1" word-types) #") Dk e. En /\ pr (pr Hk " (block m "u2" rt-types) ") Dn e. En)"))
		(define program-means
			(str "(" (str "blz_sets Rr En" world "Hk Dn " v " Ef Bi mz Is Re") #" /\ A. p p e. Va) -> " (tells "Hk" program-items "Va" "(blz_programRuns Ui Ii Ti Yi Ci Li Ef Bi Qn Vn Mn)")))
		(theorem F blz_rtNamesSet ((bound t a c i v o p q s set)) "xSet (blr_namesFrom u1 u1)" `(ax_mp (ax_mp ,(bkM-nat 1) (!! blr_fromPairs t a c i v)) (!! blr_pairsSet t i v o p q s)))
		(define F
			(let ((text (str program-given " -> " program-lift #" /\ (" program-means ")")) (rt-names '(!! blz_rtNamesSet t a c i v o p q s)))
				(add-public F 'blz_programRow (binders text '((b set) (bound p set))) text
					(named `(iand
						,(begins (num 0) `(La1i ,(bkM-nat 0)) `(Lsyl blz_roomFew (La1i (iani ,(bkM-nat 0) ,(bkM-lt 0 3))))
							`(Lsyl (blr_programStarts hM hA hIs xSetS xSetS sxd_natvSet sxd_natvSet sxd_natvSet hFn hAn hCv hDv ,@ends) (iand
								(iand ,any-now (iand (iand (Lsyl natvNat ,(on 'anl 'anl 'anl 'anr 'anl)) ,(on 'anl 'anl 'anr 'anl 'anl)) ,(on 'anl 'anl 'anr 'anl 'anr)))
								,(on 'anl 'anl 'anr 'anr))))
						(exp (Lsyl (!! blz_programTells p hHk hDk hDn sxd_natvSet sxd_natvSet ,word-set ,rt-names ,rt-set hIs hRe) (iand
							(iand (iand ,(on 'anl 'anl 'anl) (iand ,(always 'blz_startKinds) (iand ,(always 'blz_rtNames) ,(always 'blz_rtKinds)))) ,(on 'anl 'anr))
							anr))))))))

		# --`row-enter`: what it wants of `Lo` for whatever names the memory has
		(define stays #"E. n E. x (blr_lispBook M A n x /\ blr_lispBook m A n x)")
		(define (counts-at m) (str "mem_raw_loadRel " m " (pAdd A blf_block_count) u8 Bc"))
		(define (slots-at m) (str "(mem_raw_loadRel " m #" (pAdd A blf_slot) u8 Sl /\ mem_raw_loadRel " m " (pAdd A blf_slots) u8 Sl)"))
		(define enters-text
			(str "(" (counts-at "M") #" /\ " (slots-at "M") #") /\ A. m ((blm_same (blr_recording A) M m /\ (" (counts-at "m") #" /\ ((mem_raw_loadRel m (pAdd A blf_stage) u8 u2 /\ "
				(slots-at "m") #") /\ " stays "))) -> pr m (pr Un Js) e. Lo)"))
		(def F pub blr_entersAny ((Lo M A Un Js Bc Sl class) (dummy m n x set)) wff enters-text)
		(theorem F blr_entersAnyAll ((Lo M A Un Js Bc Sl class) (bound m n x set)) (str "blr_entersAny Lo M A Un Js Bc Sl -> " enters-text) (named 'Lid))
		(theorem F blr_entersGoes ((Lo M A Un Js Bc Sl class) (n x set) (bound m k z set)) #"blr_entersAny Lo M A Un Js Bc Sl /\ blr_lispBook M A n x -> blr_entersOn Lo M A Un Js n x Bc Sl"
			(let ((all '(Lsyl (!! blr_entersAnyAll m k z) anl)))
				(named `(iand ,(fst all) (!! iald m (exp (Lmpd
					(iand ,(on 'anr 'anl) (iand ,(on 'anr 'anr 'anl) (iand ,(on 'anr 'anr 'anr 'anl) (Lsyl (!! blr_sameNames k z xSetS xSetS) (iand ,(on 'anl 'anr) ,(on 'anr 'anr 'anr 'anr))))))
					(Lsyl (!! eal m) (Lsyl ,(snd all) anl)))))))))
		(define enter-items (str "(blr_enterItems " q " Is)"))
		(define enter-record (record-of (item-of "op-enter" op-fields) "Ew"))
		(define enter-lift ((lifts "op-enter" (item-of "op-enter" op-fields) "Ew" enter-items (number-text 87)) "blr_lispRanked" "blr_later" "Y" "Y"))
		(define enter-given
			(str #"((sx_isNat Qn /\ A. i A. v (pr i v e. Li -> paLT i Ns)) /\ " (wants "op-enter" "Ew") "blr_entersAny Lo M A Un " enter-items #" Bc Sl)) /\ pr (pr Y (pr " enter-record " Is)) (pr Y " enter-items ") e. Rr"))
		(define enter-means (str "blz_shows Rr En (blz_is u1 Hk Is Uc Re) -> " (sets "Hk" "Y" q "Bi" "Ns" (str "(pr " enter-record " Is)"))))
		(define F
			(let* ((text (str enter-given " -> " enter-lift #" /\ (" enter-means ")"))
					(fields-set (apply pS (map cdr op-fields))) (op-set `(xSetP ,(num (offset "blc_op-enter")) ,fields-set)) (top-set '(xSetP hEw hX))
					(zero (num 0)) (names-set `(blz_typedSet (blz_typedSet ,zero ,zero ,(num 2)) ,(num 1) ,(num 3)))
					(item-set (λ (op fields count words) `(xSetP (xSetP ,(num (offset op)) ,(apply pS fields)) (xSetP ,count ,words))))
					(items-set `(xSetP ,(item-set "blc_any-addr" (list zero (num 3) 'sxd_natvSet zero zero zero) zero zero)
						(xSetP ,(item-set "blc_any-jump" (list zero zero (num 2) zero zero zero) (num 2) names-set) hIs)))
					(rest (on 'anr 'anr)))
				(add-public F 'blz_enterRow (binders text '((b set) (bound i v set))) text
					(named `(iand
						(Lsyl (blr_liftStays hM hY) (Lsyl (!! blr_liftEachOf n x) (!! iald n (!! iald x (exp
							(Lsyl (blr_enterStarts hM hA hIs xSetS xSetS sxd_natvSet hBc hFn hAn hCv hDv hVv ,@ends) (iand
								(iand (Lsyl (Lsyl anl (Lsyl anr (Lsyl blm_loadBits anl))) ,(on 'anr 'anl)) ,(fst rest))
								(exp (Lsyl (!! blr_entersGoes m k z) (iand (Lmpd anr ,(on 'anl 'anl 'anl 'anr)) ,(on 'anl 'anr 'anl)))))))))))
						(exp (Lsyl (blz_setsLift hY hY (xSetP ,op-set ,top-set) hIs ,items-set) (iand
							(Lsyl (!! blz_enterSets i v hHk hY sxd_natvSet ,names-set hIs hUc hRe) (iand (iand (iand ,(on 'anl 'anl 'anl 'anl) ,(always 'blz_enterNames)) ,(on 'anl 'anl 'anl 'anr)) anr))
							(iand ,(on 'anl 'anr) ,(opens-not "op-enter" fields-set top-set))))))))))
	))
