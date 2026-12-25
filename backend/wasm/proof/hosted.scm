# A call of an import: the state that waits for the host, and the ended run
(define-library (backend wasm proof hosted)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (backend object proof tac) up at pth pS dis named)
		(only (model wasm wasm32 example hi_program) hi-name hi-writeName hi-exitName)
		(only (model wasm wasm32 example body) w32ex-nset)
		(only (backend wasm proof imports) read-name)
		(backend wasm proof tac)
		(prefix (only (backend wasm proof facts) F) backend/wasm/proof/facts:)
		(prefix (only (backend wasm proof does) F) backend/wasm/proof/does:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/hosted"))
		(import-unit F backend/wasm/proof/facts:F)
		(import-unit F backend/wasm/proof/does:F)
		(define N1 (set-of 'u1))

		(def F bwd_from ((M I A N J P W class) (dummy f y set)) wff
			(string-append #"(ws_isSet I /\ w32_funcAt M I (w32_import A N J) (w32_sig P W)) /\ "
				#"A. f A. y (w32_funcAt M I f y -> f = w32_import A N J /\ y = w32_sig P W)"))
		(def F bwd_host ((M I A N P W class) (dummy a n j p w set)) wff
			#"E. a E. n E. j E. p E. w (bwd_from M I a n j p w /\ (A = a /\ (N = n /\ (P = p /\ W = w))))")
		(def F bwd_meets ((X T class) (dummy c set)) wff #"A. c (c = T \/ c = mz -> c ec. X)")
		(def F local bwd_into ((M S T X class) (dummy e t set)) wff
			#"(ws_isSet T /\ w32_step M wp1_host S mz T) /\ A. e A. t (w32_step M wp1_host S e t -> e = mz /\ t ec. X)")

		# -- Into the host

		(define from "bwd_from M I a n j p w")
		(define waits "(w32_pending (w32_importId I a n) (w32_sig p w) z mz G R)")
		(define waits-back "(w32_pending (w32_importId I a n) (w32_sig p w) z mz G (w32_toCaller K (seq_drop V (w32_len p)) L B R))")
		(theorem F bwd_fromIs ((M I class) (a n j p w set)) (string-append from #" -> ws_isSet I /\ w32_funcAt M I (w32_import a n j) (w32_sig p w)") (named 'anl))
		(theorem F bwd_fromOne ((M I class) (a n j p w q v set) (bound f y set))
			(string-append from #" -> w32_funcAt M I f (w32_sig q v) -> f = w32_import a n j /\ (q = p /\ v = w)")
			(let ((is `(Lmpd (mpbird (Lsyl congr_w32_funcAt ,(eqs same same same 'anr)) (Lsyl anr anl)) (Lsyl (Lsyl (!! eal y) (!! eal f)) ,(pth 'anl 'anl 'anr)))))
				(named `(exp (!! opsUse y (La1i ,(pS V V)) (iand (Lsyl anl ,is) (xInjD ,V ,V ,V ,V (mEqTrd (opsSym anr) (Lsyl anr ,is)))))))))
		(theorem F bwd_waitsEq ((I Z G R class) (m a n k p q w v set))
			#"m = a /\ (n = k /\ (p = q /\ w = v)) -> w32_pending (w32_importId I m n) (w32_sig p w) Z mz G R = w32_pending (w32_importId I a k) (w32_sig q v) Z mz G R"
			(proof (by congr)))
		(theorem F bwd_hostEnterIs ((M I G R T class) (a n j p w z set)) (string-append from #" -> w32_enterFunc M I z G R T -> T = " waits)
			(let ((parts (parts-eq `(mEqTrd (opsSym ,first) ,(pth 'anl 'anr 'anl)) (list Z V V V) (list Z V V V))))
				(named `(exp ,(ex '(f1 p1 w1 j1) `(Lsyl
					,(alts
						(ex '(l1 c1) `(xTag ,Z ,N1 ,(tag-ne 'mz 'u1) ,(pth 'anl 'anr 'anl) ,first))
						(ex '(m1 n1) `(mEqTrd ,rest (Lsyl bwd_waitsEq ,(eqs (nth parts 2) (nth parts 3) (pth 'anl 'anr 'anr 'anl) (pth 'anl 'anr 'anr 'anr))))))
					(iand (iand anl (sylc bwd_fromOne anl ,(item 'anr 0 3))) ,rest)))))))
		(theorem F bwd_hostEnterI ((M I G R class) (a n j p w z set)) (string-append from #" /\ w32_typed z p -> w32_enterFunc M I z G R " waits)
			(named `(!! xPut f1 ,(pS Z V V V) (!! xPut p1 ,V (!! xPut w1 ,V (!! xPut j1 ,V (iand
				(iand (mpbird (Lsyl congr_w32_funcAt ,(eqs same same (at 4 1) `(sylc xPairEq ,(at 4 2) ,(at 4 3)))) (Lsyl (Lsyl anr (Lsyl bwd_fromIs anl)) ,(up 4)))
					(mpbird (Lsyl congr_w32_typed (iand ,same ,(at 4 2))) (Lsyl anr ,(up 4))))
				(orrd (!! xPut m1 ,V (!! xPut n1 ,V (iand
					(mEqTrd ,(at 6 1) ,(tuple-eq same `(opsSym ,(at 6 4)) `(opsSym ,(at 6 5)) `(opsSym ,(at 6 6))))
					(opsSym (Lsyl bwd_waitsEq ,(eqs (at 6 5) (at 6 6) (at 6 2) (at 6 3)))))))))))))))
		(theorem F bwd_hostInvokeIs ((M I G R H T class) (a n j p w z set)) (string-append from #" -> w32_invoke M I z G R H T -> T = " waits #" \/ T = mz")
			(named `(exp ,(into rest (ex '(s1) `(Lsyl
				,(alts `(orld (mEqTrd anr ,(pth 'anl 'anr))) '(orrd (Lsyl anl anr)))
				(iand (iand anl (sylc bwd_hostEnterIs anl ,first)) ,rest)))))))
		(theorem F bwd_hostInvokeI ((M I G R class) (a n j p w z set)) (string-append "(" from #" /\ w32_typed z p) /\ ws_isSet " waits " -> w32_invoke M I z G R u1 " waits)
			(named `(iand (La1i (orr mEqId)) (!! bwd_putD s1 anr (iand
				(mpbird (Lsyl congr_w32_enterFunc ,(eqs same same same same same 'anr)) (Lsyl (Lsyl bwd_hostEnterI anl) anl)) (orld (opsSym anr)))))))

		# -- The call with its operands

		(theorem F bwd_backBy ((K V P Q L B R class)) "P = Q -> w32_toCaller K (seq_drop V (w32_len P)) L B R = w32_toCaller K (seq_drop V (w32_len Q)) L B R" (proof (by congr)))
		(define taken (string-append "(" from #" /\ w32_takeTyped V p z)"))
		(theorem F bwd_hostApplyIs ((M I G K V L B R T class) (a n j p w z set)) (string-append taken #" -> w32_callApply M I G K V L B R u1 T -> T = " waits-back #" \/ T = mz")
			(let ((same-params `(Lsyl anl (Lsyl anr (sylc bwd_fromOne ,(pth 'anl 'anl) ,(item 'anr 0 3))))))
				(named `(exp ,(ex '(f1 p1 w1 a1) `(Lsyl
					,(alts
						`(sylc bwd_hostInvokeIs ,(pth 'anl 'anl 'anl) (mpbid
							(Lsyl congr_w32_invoke ,(eqs same same (pth 'anl 'anr 'anl) same `(Lsyl bwd_backBy ,(pth 'anl 'anr 'anr)) same same)) ,rest))
						`(sylc absurd (La1i ,(tag-ne 'u1 'mz)) ,first))
					(iand (iand anl (iand (Lmpd ,(item 'anr 1 3) (Lmpd ,(pth 'anl 'anr) (Lsyl bwd_takenEq ,same-params))) ,same-params)) ,rest)))))))
		(theorem F bwd_hostApplyI ((M I G K V L B R class) (a n j p w z set)) (string-append taken #" /\ ws_isSet " waits-back " -> w32_callApply M I G K V L B R u1 " waits-back)
			(named `(!! xPut f1 ,(pS Z V V V) (!! xPut p1 ,V (!! xPut w1 ,V (!! xPut a1 ,V (iand
				(iand (mpbird (Lsyl congr_w32_funcAt ,(eqs same same (at 4 1) `(sylc xPairEq ,(at 4 2) ,(at 4 3)))) (Lsyl (Lsyl anr (Lsyl bwd_fromIs ,(pth 'anl 'anl))) ,(up 4)))
					(mpbird (Lsyl congr_w32_takeTyped ,(eqs same (at 4 2) (at 4 4))) (Lsyl ,(pth 'anl 'anr) ,(up 4))))
				(orld (iand ,same (mpbird (Lsyl congr_w32_invoke ,(eqs same same (at 4 4) same `(Lsyl bwd_backBy ,(at 4 2)) same same))
					(Lsyl (Lsyl bwd_hostInvokeI (iand (iand ,(pth 'anl 'anl) ,(pth 'anl 'anr 'anr)) anr)) ,(up 4))))))))))))

		# -- The step

		(define on #"bwd_on S (w32_call I) K G V L B R")
		(theorem F bwd_hostGoes ((M S I K G V L B R class) (a n j p w z set)) (string-append on #" /\ (" taken #" /\ ws_isSet " waits-back ") -> w32_callStep M S mz " waits-back)
			(named (fetched 'anl (λ (fetch) `(!! xPut h ,N1 (iand (Lsyl ,fetch anl)
				(orld (!! bwd_putD i1 (Lsyl (Lsyl anl (Lsyl bwd_fromIs ,(pth 'anr 'anl 'anl))) ,(up 8)) (iand
					(iand (orld (iand (mEqTrd ,(at 9 1) ,(tuple-eq same same '(opsSym anr))) ,(at 9 8))) ,same)
					(mpbird (Lsyl congr_w32_callApply ,(eqs same 'anr (at 9 2) (at 9 3) (at 9 4) (at 9 5) (at 9 6) (at 9 7) (at 9 8) same))
						(Lsyl (Lsyl bwd_hostApplyI anr) ,(up 9))))))))))))
		(theorem F bwd_hostBack ((M S I K G V L B R class) (a n j p w z e t set))
			(string-append on #" /\ " taken #" -> w32_callStep M S e t -> e = mz /\ (t = " waits-back #" \/ t = mz)")
			(lets ((own `(mEqTrd ,(pth 'anr 'anl 'anl) (Lsyl ,(tuple-eq same same '(opsSym anr)) anl)))
					(was (λ (steps) (apply pth (cons (pth (up 2) 'anr) steps))))
					(same-func `(mEqTrd (opsSym ,(tag-payload 'u4 `(Lsyl ,own ,(up 2)) 'mz V first V)) (Lsyl ,(pth 'anl 'anr) ,(up 2)))))
				(named `(!! opsUse i (Lsyl anl (Lsyl bwd_fromIs ,(pth 'anr 'anl))) (exp ,(ex '(o1 g1 k1 v1 l1 b1 r1 h1) `(Lsyl
					,(alts
						(ex '(i1) `(iand ,(item 'anr 1 3) (Lsyl
							,(alts
								`(Lmpd (mpbid (Lsyl congr_w32_callApply ,(eqs same same-func (was '(anr anl anl anl)) (was '(anl anr)) (was '(anr anl anl anr))
										(was '(anr anl anr anl)) (was '(anr anl anr anr)) (was '(anr anr)) rest same)) ,(pth 'anl 'anr))
									(Lsyl (Lsyl bwd_hostApplyIs ,(pth 'anl 'anr)) ,(up 3)))
								(tag-clash 'u4 `(Lsyl ,own ,(up 2)) 'mz V first 'u2 V))
							(iand (iand anl ,rest) ,(item 'anr 0 3)))))
						(ex '(j1 x1 z1) (into (item 'anr 0 4) (alts
							(tag-clash 'u4 `(Lsyl ,own anl) 'mz V first 'u1 V) (tag-clash 'u4 `(Lsyl ,own anl) 'mz V first '(ms u2) V)))))
					(iand (iand anl (sylc bwd_onFetch ,(pth 'anl 'anl 'anl) ,first)) ,rest))))))))

		(theorem F bwd_pairSet ((A B class)) #"ws_isSet A /\ ws_isSet B -> ws_isSet (pr A B)"
			`(!! opsUse a anl (!! opsUse b (Lsyl anr anl) (!! opsUse s (La1i ,(pS V V)) (Lsyl (!! iex s) (mEqTrd anr (sylc xPairEq ,(at 3 1) ,(at 3 2))))))))
		(define (pair-of a b) `(Lsyl bwd_pairSet (iand ,a ,b)))
		(define (pairs-of . xs) (let ((r (reverse xs))) (fold (λ (t x) (pair-of x t)) (car r) (cdr r))))
		(define any '(La1i xSetS))
		(define zero `(La1i ,Z))
		(theorem F bwd_waitsSet ((M S I K G V L B R class) (a n j p w z set))
			(string-append on #" /\ (" taken #" /\ w32_vec (seq_drop V (w32_len p))) -> ws_isSet " waits-back)
			(let ((of (λ (part) (part 'anl))))
				(pairs-of `(La1i ,N1) (pairs-of `(Lsyl anl (Lsyl bwd_fromIs ,(pth 'anr 'anl 'anl))) any any) (pair-of any any) any zero (of on-store)
					zero (of on-code) `(Lsyl ws_seqSet ,(pth 'anr 'anr)) (of on-locals) (of on-labels) (of on-calls))))
		(theorem F bwd_meetsAt ((X T class) (bound c set)) #"bwd_meets X T /\ (c = T \/ c = mz) -> c ec. X" '(Lmpd anr (Lsyl (!! eal c) anl)))
		(theorem F bwd_hostInto ((M S X I K G V L B R class) (a n j p w z set))
			(string-append "(" on #" /\ (" taken #" /\ w32_vec (seq_drop V (w32_len p)))) /\ bwd_meets X " waits-back " -> bwd_into M S " waits-back " X")
			(lets ((fam `(Lsyl (bwd_callFam ,Z) (Lsyl anl (Lsyl bwd_fromIs ,(pth 'anl 'anr 'anl 'anl)))))
					(back `(sylc bwd_hostBack (Lsyl (iand anl ,(pth 'anr 'anl)) ,(pth 'anl 'anl)) (Lmpd anr (Lsyl bwd_onCall (iand ,(pth 'anl 'anl 'anl) (Lsyl ,fam anl)))))))
				(named `(iand (iand (Lsyl bwd_waitsSet anl) (iand (mpbird (Lsyl (noteqd bwd_eqNe) ,(pth 'anl 'anl 'anl)) (La1i bwd_runNe))
						,(dis 4 9 `(Lsyl bwd_hostGoes (Lsyl (iand anl (iand ,(pth 'anr 'anl) bwd_waitsSet)) anl)))))
					(!! iald e (!! iald t (exp (iand (Lsyl anl ,back) (Lsyl (!! bwd_meetsAt t) (iand ,(pth 'anl 'anr) (Lsyl anr ,back)))))))))))
		(theorem F bwd_okInto ((M F X S T class)) "bwd_into (bwd_module M F) S T X -> bwd_ok M F X S"
			(lets ((here (λ (s e t) `(Lsyl congr_w32_step ,(eqs same same s e t))))
					(is `(Lmpd (mpbid ,(here '(Lsyl anr anl) same same) (Lsyl bwd_stepsE anr))
						(Lsyl (Lsyl (!! eal d) (!! eal e)) ,(pth 'anl 'anl 'anr)))))
				(named `(!! iald a (exp (!! abl_sureStep p e d
					(!! opsUse t ,(pth 'anl 'anl 'anl) (!! xPut p (xSetP ,Z xSetS) (sylc xElL (Lsyl xEq2 (opsSym anr))
						(Lsyl (Lsyl (bwd_stepsI ,Z) (mpbird ,(here '(Lsyl anr anl) same 'anr) ,(pth 'anl 'anl 'anl 'anr))) anl))))
					(iand (Lsyl anl ,is) (Lsyl abl_sureNow (Lsyl anr ,is)))))))))

		# -- The instruction in front of code

		(theorem F bwd_onThen ((M F B J O K V L R class))
			#"((sx_isWIns J /\ bwd_ins J = O) /\ ws_isSet V) /\ (sx_isWCode (sx_wThen J K) /\ bwd_good M F B L R) -> bwd_on (bwd_run F B (bwd_code (sx_wThen J K)) V L R) O (bwd_code K) (w32_store B (bwd_table F) mz) V L R w32_afterRequest"
			(lets ((good rest) (code `(Lsyl anr (Lsyl bwd_thenIs ,first))) (ins (pth 'anl 'anl)) (small (pth good 'anl 'anl)))
				`(iand (Lsyl congr_w32_run ,(eqs same `(mEqTrd (sylc bwd_codeThen (Lsyl anl ,ins) ,code) (Lsyl seq_consCongX (Lsyl anr ,ins))) same same same same))
					(iand (iand (iand (mpbid (Lsyl ws_isSetCong (Lsyl anr ,ins)) (La1i bwd_insSet)) (Lsyl bwd_codeVec ,code))
							(iand (Lsyl bwd_storeSet (iand (Lsyl ws_seqSet (Lsyl (bi1i seq_bytes) ,(pth good 'anl 'anr)))
								(iand (Lsyl ws_seqSet (Lsyl bwd_tableSeq (Lsyl seq_nat (Lsyl bwd_funcsVec (Lsyl ,(pth 'anl 'anr) ,small))))) ,zero))) ,(pth 'anl 'anr)))
						(iand (iand (Lsyl ws_seqSet ,(pth good 'anr 'anl)) (Lsyl ws_seqSet ,(pth good 'anr 'anr))) (La1i ,(pS (set-of 'u2) Z)))))))
		(theorem F bwd_typedSet ((A W class)) "w32_typed A W -> ws_isSet A" (named `(!! eex n (Lsyl ws_seqSet ,(pth 'anl 'anl)))))
		(define all "(w32_pending (w32_importId I A N) (w32_sig P W) Z mz G (w32_toCaller K (seq_drop V (w32_len P)) L B R))")
		(theorem F bwd_meetsBy ((X I A N P W Z G K V L B R class) (a n p w z set))
			(string-append #"A = a /\ (N = n /\ (P = p /\ (W = w /\ Z = z))) -> (bwd_meets X " all " <-> bwd_meets X " waits-back ")") (proof (by congr)))
		(theorem F bwd_takeBy ((V P Z class) (p z set))
			#"P = p /\ Z = z -> (w32_takeTyped V P Z /\ w32_vec (seq_drop V (w32_len P)) <-> w32_takeTyped V p z /\ w32_vec (seq_drop V (w32_len p)))" (proof (by congr)))
		(define state "(w32_store B (bwd_table F) mz)")
		(theorem F pub bwd_doesHost ((M F X B J I A N P W K V L R Z class))
			(string-append #"(((sx_isWIns J /\ bwd_ins J = w32_call I) /\ bwd_host (bwd_module M F) I A N P W) /\ (w32_takeTyped V P Z /\ (w32_vec V /\ w32_vec (seq_drop V (w32_len P))))) /\ "
				"bwd_meets X (w32_pending (w32_importId I A N) (w32_sig P W) Z mz " state " (w32_toCaller (bwd_code K) (seq_drop V (w32_len P)) L R w32_afterRequest)) -> bwd_does M F X B (sx_wThen J K) V L R")
			(lets ((args (pth 'anl 'anl 'anr))
					# in the context (((premises /\ the code and the state) /\ z) /\ _) /\ the import with its parts
					(old (pth 'anl 'anl)) (z `(opsSym ,(pth 'anl 'anr))) (is rest) (a (pth is 'anl)) (n (pth is 'anr 'anl)) (p (pth is 'anr 'anr 'anl)) (w (pth is 'anr 'anr 'anr))
					(typed `(mpbid (Lsyl bwd_takeBy (iand ,p ,z)) (Lsyl (iand (Lsyl anl ,args) (Lsyl ,(pth 'anr 'anr) ,args)) ,old))))
				(named `(Lsyl (bi2i bwd_doesIs) (exp (!! opsUse z (Lsyl bwd_typedSet (Lsyl ,(pth 'anl 'anr) ,args))
					(Lsyl ,(ex '(a n j p w) `(Lsyl bwd_okInto (Lsyl bwd_hostInto (iand
						(iand (Lsyl bwd_onThen (Lsyl (iand (iand ,(pth 'anl 'anl 'anl 'anl) (Lsyl ws_seqSet (Lsyl ,(pth 'anr 'anl) ,args))) anr) ,old))
							(iand (iand ,first (Lsyl anl ,typed)) (Lsyl anr ,typed)))
						(mpbid (Lsyl bwd_meetsBy ,(eqs a n p w z)) (Lsyl ,(pth 'anl 'anr) ,old))))))
						(iand Lid ,(pth 'anl 'anl 'anl 'anl 'anr)))))))))

		# -- The imports of the module

		(define kinds #"((ws_isSet A /\ ws_isSet N) /\ (ws_isSet J /\ (ws_isSet P /\ ws_isSet W)))")
		(define with-sets (λ (k) `(!! opsUse a ,(pth 'anl 'anl) (!! opsUse n (Lsyl ,(pth 'anl 'anr) anl) (!! opsUse j (Lsyl ,(pth 'anr 'anl) ,(up 2)) ,k)))))
		(theorem F bwd_importNumberS ((a n j k set)) "w32_funcType (w32_import a n j) k -> k = j"
			(named (alone (alts
				(ex '(m2 n2) `(opsSym ,(nth (parts-eq 'anr (list Z V V V) (list Z V V V)) 1)))
				(ex '(l2 c2) `(xTag ,Z ,N1 ,(tag-ne 'mz 'u1) ,same anr))))))
		(theorem F bwd_importBy ((A N J K class) (a n j set)) #"a = A /\ (n = N /\ j = J) -> (w32_funcType (w32_import a n j) K <-> w32_funcType (w32_import A N J) K)" (proof (by congr)))
		(define names #"((ws_isSet A /\ ws_isSet N) /\ (ws_isSet J /\ Q))")
		(define import-by `(Lsyl bwd_importBy ,(eqs (at 3 1) (at 3 2) (at 3 3))))
		(theorem F bwd_importNumber ((A N J class) (Q wff) (k set)) (string-append names #" -> w32_funcType (w32_import A N J) k -> k = J")
			(with-sets `(exp (mEqTrd (Lsyl bwd_importNumberS (mpbird (Lsyl ,import-by anl) anr)) (Lsyl ,(at 3 3) anl)))))
		(theorem F bwd_importNumberI ((A N J class) (Q wff)) (string-append names #" -> w32_funcType (w32_import A N J) J")
			(named `(orld (!! bwd_putD m2 ,(pth 'anl 'anl) (!! bwd_putD n2 (Lsyl ,(pth 'anl 'anr) anl) ,(tuple-eq same same `(opsSym ,(at 2 1)) `(opsSym ,(at 2 2))))))))
		(define of-import #"(bwv_small M F /\ (w32_hasAt (bwv_fs (bwd_funcs F)) I (w32_import A N J) /\ w32_hasAt (bwd_types (natv M)) J (w32_sig P W)))")
		(theorem F bwd_importOne ((M F I A N J P W class) (f y set) (bound j set))
			(string-append "(" of-import #" /\ " kinds #") /\ w32_funcAt (bwd_module M F) I f y -> f = w32_import A N J /\ y = w32_sig P W")
			(lets ((small (pth 'anl 'anl 'anl 'anl)) (old (λ steps (apply pth (append '(anl anl anl anr) steps))))
					(one `(Lsyl bwd_hasOne (iand (Lsyl w32ex_vecOf (Lsyl bwv_fsSeq (Lsyl bwd_funcsVec (Lsyl ,(pth 'anl 'anr) ,small)))) (iand ,(pth 'anr 'anl 'anl) ,(old 'anl)))))
					(number `(sylc bwd_importNumber ,(pth 'anl 'anl 'anr) (mpbid (Lsyl congr_w32_funcType ,(eqs one same)) ,(pth 'anr 'anl 'anr)))))
				`(Lsyl ,(ex '(j) `(iand ,one (Lsyl bwd_hasOne (iand (Lsyl w32ex_vecOf (Lsyl bwv_typesSeq (Lsyl natvNat (Lsyl ,(pth 'anl 'anl) ,small))))
						(iand (mpbid (Lsyl congr_w32_hasAt ,(eqs same number same)) ,rest) ,(old 'anr))))))
					(iand Lid (Lsyl (!! bwd_funcIs j) (iand ,(pth 'anl 'anl 'anl) anr))))))
		(theorem F bwd_importFrom ((M F I A N J P W class) (bound j set)) (string-append of-import #" /\ " kinds " -> bwd_from (bwd_module M F) I A N J P W")
			(named `(iand
				(iand (Lsyl bwd_indexSet ,(pth 'anl 'anr 'anl)) (mpbird (Lsyl congr_w32_funcAt ,(eqs `(Lsyl bwd_moduleIs ,(pth 'anl 'anl)) same same same))
					(Lsyl bwv_modFunc (iand (iand (Lsyl bwv_wholeSets ,(pth 'anl 'anl)) ,(pth 'anr 'anr 'anl))
						(iand (iand ,(pth 'anl 'anr 'anl) (Lsyl bwd_importNumberI anr)) ,(pth 'anl 'anr 'anr))))))
				(!! iald f (!! iald y (exp (!! bwd_importOne j)))))))
		(theorem F bwd_fromBy ((M I A N J P W class) (a n j p w set)) #"A = a /\ (N = n /\ (J = j /\ (P = p /\ W = w))) -> (bwd_from M I A N J P W <-> bwd_from M I a n j p w)" (proof (by congr)))
		(theorem F bwd_importHost ((M F I A N J P W class)) (string-append of-import #" /\ " kinds " -> bwd_host (bwd_module M F) I A N P W")
			(let ((put (λ (x i path k) `(!! bwd_putD ,x (Lsyl ,(apply pth (cons 'anr path)) ,(up i)) ,k))))
				(named (put 'a 0 '(anl anl) (put 'n 1 '(anl anr) (put 'j 2 '(anr anl) (put 'p 3 '(anr anr anl) (put 'w 4 '(anr anr anr) `(iand
					(mpbid (Lsyl bwd_fromBy ,(eqs `(opsSym ,(at 5 1)) `(opsSym ,(at 5 2)) `(opsSym ,(at 5 3)) `(opsSym ,(at 5 4)) `(opsSym ,(at 5 5)))) (Lsyl bwd_importFrom ,(up 5)))
					,(eqs `(opsSym ,(at 5 1)) `(opsSym ,(at 5 2)) `(opsSym ,(at 5 4)) `(opsSym ,(at 5 5))))))))))))
		(define (import-of name has type number params results)
			`(Lsyl bwd_importHost (iand (iand Lid (iand (Lsyl ,has (Lsyl w32ex_vecOf (Lsyl bwd_funcsVec ,(pth 'anl 'anr)))) (Lsyl ,type (Lsyl natvNat ,(pth 'anl 'anl)))))
				(La1i (iani (iani ,hi-name ,name) (iani ,number (iani ,params ,results)))))))
		(define four '(ws_seqSet hi_paramSeq))
		(define one `(xOneSet ,(w32ex-nset 32)))
		(theorem F pub bwd_hostRead ((M F class)) "bwv_small M F -> bwd_host (bwd_module M F) mz wp1_module wp1_read (seq_rep u20 u4) (bytes_one u20)"
			(import-of read-name 'bwv_fsRead 'bwv_typesIo Z four one))
		(theorem F pub bwd_hostWrite ((M F class)) "bwv_small M F -> bwd_host (bwd_module M F) u1 wp1_module wp1_write (seq_rep u20 u4) (bytes_one u20)"
			(import-of hi-writeName 'bwv_fsWrite 'bwv_typesIo Z four one))
		(theorem F pub bwd_hostExit ((M F class)) "bwv_small M F -> bwd_host (bwd_module M F) u2 wp1_module wp1_exit (bytes_one u20) mz"
			(import-of hi-exitName 'bwv_fsExit 'bwv_typesExit N1 one Z))
	))
