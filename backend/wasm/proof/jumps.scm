# The induction over a body at a jump: its arguments come onto the operands and a tail call ends the code
(define-library (backend wasm proof jumps)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic word lia) lia-nat)
		(only (model wasm wasm32 example hi_program) hi-lt)
		(only (backend object proof tac) at up pth named same)
		(only (backend object proof eval) equation)
		(only (backend amd64-baseline proof every) at-form)
		(only (bootstrap sx lib context) tr sym mp*)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(prefix (only (backend wasm proof argued) F) backend/wasm/proof/argued:)
		(prefix (only (backend wasm proof counted) F) backend/wasm/proof/counted:)
		(prefix (only (backend wasm proof related) F) backend/wasm/proof/related:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/jumps"))
		(import-unit F backend/wasm/proof/argued:F)
		(import-unit F backend/wasm/proof/counted:F)
		(import-unit F backend/wasm/proof/related:F)
		(define (s . xs) (string-concatenate xs))
		(define (old p) `(Lsyl ,p anl))
		(define (elims names p) (foldr (λ (x p) `(!! opsElim ,x ,p)) p names))
		(define base "(seq_cons (w32_val u40 (natv sx_Z)) mz)")
		(define args "(sxd_from1 (sxd_nats Y))")
		(define five "(sx_B1 (sx_B0 (sx_B1 sx_Z)))")
		(define direct "(sx_bJump C Y)")
		(define indirect "(sx_bJumpInd C Y)")
		(generate F (λ (env mutation)
			(let ((sets (λ (t) `((sx_sized ,t) (ws_isSet ,t)))))
				(list
					(equation env `(bwd_bodyJump (C Y) ,(sets '(sx_bJump C Y)) (bw_body (sx_bJump C Y))) 'bw_args 'nat_add)
					(equation env `(bwd_bodyJumpInd (C Y) ,(sets '(sx_bJumpInd C Y)) (bw_body (sx_bJumpInd C Y))) 'bw_args 'bw_low 'nat_inc 'list_len)
					(equation env `(bwd_fitsJumpIs (C Y N D) (,@(sets '(sx_bJump C Y)) (ws_isSet N) (ws_isSet D)) (bw_fits (sx_bJump C Y) N D)) 'ab_args 'bool_and 'nat_lt)
					(equation env `(bwd_fitsJumpIndIs (C Y N D) (,@(sets '(sx_bJumpInd C Y)) (ws_isSet N) (ws_isSet D)) (bw_fits (sx_bJumpInd C Y) N D)) 'ab_args 'bool_and 'ab_name)))))

		# -- The typing and the test of the 2 forms

		(define (parts c) (let ((typed (at-form c 'Lid '(La1i sx_headNode))))
			`(iand (mpbid (Lsyl sx_indCong (La1i sx_arg1Node)) (Lsyl anl ,typed)) (mpbid (Lsyl abl_natsOf (La1i sx_arg2Node)) (Lsyl anr ,typed)))))
		(define names #"sx_isNat C /\ sx_isList sxt_Nat Y")
		(theorem F bwd_jumpTy ((C Y class)) (s "sx_isBTerm " direct " -> " names) (parts 'bJump))
		(theorem F bwd_jumpIndTy ((C Y class)) (s "sx_isBTerm " indirect " -> " names) (parts 'bJumpInd))
		(define (test-of j) (s "(sx_isBTerm " j #" /\ (sx_isNat N /\ sx_isList sxt_Bind D)) /\ bw_fits " j " N D = sx_True -> "))
		(define (both ty is bool)
			`(sylc abs_boolT ,(bool `(Lsyl ,ty ,(pth 'anl 'anl)))
				,(tr (sym (mp* is `(Lsyl sx_isBTermSized ,(pth 'anl 'anl)) `(Lsyl sx_indSet ,(pth 'anl 'anl)) `(Lsyl sx_indSet ,(pth 'anl 'anr 'anl)) `(Lsyl sx_indSet ,(pth 'anl 'anr 'anr)))) 'anr)))
		(define (named-args ty yes) `(iand ,(pth 'anl 'anl ty 'anr) (Lsyl anl (sylc abs_boolT (Lsyl ab_namesTy ,(pth 'anl 'anl ty 'anr)) (Lsyl anr ,yes)))))
		(define good-args #"sx_isList sxt_Nat Y /\ ab_names Y = sx_True")
		(theorem F bwd_fitsJump ((C Y N D class)) (s (test-of direct) #"sx_isNat C /\ (" good-args ")")
			`(iand ,(pth 'anl 'anl 'bwd_jumpTy 'anl) ,(named-args 'bwd_jumpTy (both 'bwd_jumpTy 'bwd_fitsJumpIs (λ (t) `(sylc nat_ltTy (Lsyl anl ,t) ,(pth 'anl 'anr 'anl)))))))
		(theorem F bwd_fitsJumpInd ((C Y N D class)) (s (test-of indirect) #"(sx_isNat C /\ paLT (natv C) u1000) /\ (" good-args ")")
			(lets ((yes (both 'bwd_jumpIndTy 'bwd_fitsJumpIndIs (λ (t) `(Lsyl ab_nameTy (Lsyl anl ,t))))) (num (pth 'anl 'anl 'bwd_jumpIndTy 'anl)))
				`(iand (iand ,num (Lsyl bwd_nameLt (iand ,num (Lsyl anl ,yes)))) ,(named-args 'bwd_jumpIndTy yes))))

		# -- The arguments, then the code K

		(theorem F bwd_argsDoes ((M F Q B K L R G Y class) (bound w set))
			(s #"((sx_isWCode K /\ bwd_locals L G) /\ (" good-args #")) /\ A. w (bwd_pushed L " base " Y w -> bwd_does M F Q B K w L R) -> bwd_does M F Q B (bw_args Y K) mz L R")
			`(Lsyl bwd_doesConst (iand (La1i (iani ,(sxb-isnat 0) bwd_zeroOperand)) (iand (La1i bwd_vecNil)
				(Lsyl (!! bwd_doesGets w) (iand anl (iand (La1i bwd_startTyped) anr)))))))

		# -- The states at a jump

		(define run "bwd_run F k (seq_cons x mz) v l r")
		(define only #"(yb_at g c (yb_code s) w /\ A. t A. y (yb_at g c t y -> y = w))")
		(define arm1 #"(j = yb_jump w e /\ (x = w32_returnCall (pAdd wb_5 w) /\ v = u))")
		(define arm2 (s #"(E. c E. s (j = yb_jumpInd c e /\ " only #") /\ (x = w32_returnCallIndirect (pAdd u2 (w32_len u)) /\ E. c (paRem w u100000000 c /\ v = seq_cons (w32_val u20 c) u)))"))
		(theorem F bwd_jumpAt ((F class) (a b set) (bound m g j e w k v u l r x c s t y set))
			(s "((b = yb_state m g j /\\ a = " run #") /\ ((bwd_mem k m /\ bwd_labels r) /\ bwd_args u g e)) /\ (" arm1 #" \/ " arm2 ") -> bwd_atJump F a b")
			(foldr (λ (x p) `(Lsyl (!! iex ,x) ,p)) '(!! iex x) '(m g j e w k v u l r)))
		(theorem F bwd_oneCode ((I class)) "sx_isWIns I -> bwd_code (sx_wThen I sx_wEnd) = seq_cons (bwd_ins I) mz"
			'(mEqTrd (sylc bwd_codeThen Lid (La1i sx_isWCode_wEnd)) (La1i (ax_mp bwd_codeEnd seq_consCong))))
		(theorem F bwd_lastC ((F B C D V W L R class)) #"C = D /\ V = W -> bwd_run F B C V L R = bwd_run F B D W L R" (proof (by congr)))
		(theorem F bwd_sameArgsC ((V G A B class)) "A = B -> (bwd_args V G A <-> bwd_args V G B)" (proof (by congr)))
		(theorem F bwd_lastRuns ((G wff) (M F Q B I V L R class) (bound a set) (hi #"G -> sx_isWIns I") (h #"G /\ a = bwd_run F B (seq_cons (bwd_ins I) mz) V L R -> a ec. Q"))
			"G -> bwd_does M F Q B (sx_wThen I sx_wEnd) V L R"
			`(Lsyl (bi2i bwd_doesIs) (exp (Lsyl (!! bwd_okNow a) (!! iald a (exp (Lsyl h (iand ,(pth 'anl 'anl)
				(mEqTrd anr (Lsyl bwd_lastC (iand (Lsyl bwd_oneCode (Lsyl hi ,(pth 'anl 'anl))) ,same)))))))))))
		(define (bottom j) (s #"((" names #") /\ (b = yb_state m g (sxd_term " j #") /\ ((bwd_mem k m /\ bwd_labels r) /\ bwd_args u g " args ")))"))
		(define (goes ins v) (s "bwd_does M F (abp_simTo (bwd_rel P F) b) k (sx_wThen " ins " sx_wEnd) " v " l r"))
		(define tr-set '(La1i (ax_mp sxd_trSet Lid)))
		# behind G and the equations of a, j, e, w, x and v; WORLD is the way from G to `bottom`
		(define (g6 . path) `(Lsyl ,(apply pth path) ,(up 6)))
		(define (meets w-set v-set arm . world)
			(let ((of (λ path (apply g6 (append world path)))))
				`(Lsyl bwd_toJump (!! opsUse j ,tr-set (!! opsUse e (Lsyl abl_argsSet (Lsyl ,(apply pth (append world '(anl anr))) ,(up 2))) (!! opsUse w (La1i ,w-set)
					(!! opsUse x (La1i bwd_insSet) (!! opsUse v ,v-set (Lsyl (!! bwd_jumpAt m g j e w k v u l r x c s t y) (iand (iand
						(iand (Lsyl abl_stateCg (iand ,(of 'anr 'anl) ,(sym (at 6 2)))) ,(tr (at 6 1) `(Lsyl bwd_lastC (iand (Lsyl seq_consCongX ,(sym (at 6 5))) ,(sym (at 6 6))))))
						(iand ,(of 'anr 'anr 'anl) (mpbird (Lsyl bwd_sameArgsC ,(at 6 3)) ,(of 'anr 'anr 'anr))))
						,arm))))))))))
		(theorem F bwd_fifth ((C class)) (s "sx_isNat C -> natv (nat_add " five " C) = pAdd wb_5 (natv C)")
			(tr `(sylc sxa_addV (La1i ,(sxb-isnat 5)) Lid) `(Lsyl bwv_addEq (iand (La1i (ax_mp tru ,(sxb-natv 5))) ,same))))
		(theorem F bwd_insTail ((N class)) "bwd_ins (sx_wTail N) = w32_returnCall (natv N)" '(mEqTr bwv_iwTail (ax_mp (ax_mp sx_arg1Node natvEq) congr_w32_returnCall)))
		(theorem F bwd_insTailInd ((N class)) "bwd_ins (sx_wTailInd N) = w32_returnCallIndirect (pAdd u2 (natv N))"
			'(mEqTr bwv_iwTailInd (ax_mp (ax_mp (ax_mp sx_arg1Node natvEq) bwv_addTwo) congr_w32_returnCallIndirect)))
		(theorem F bwd_argsVec ((V G A class)) "bwd_args V G A -> w32_vec V" (named `(Lsyl bwd_typedVec ,(pth 'anl 'anl 'anl))))
		(theorem F bwd_toDirect ((M P F C Y class) (b set) (bound a m g j e w k v u l r x c s d t y set))
			(s (bottom direct) " -> " (goes (s "(sx_wTail (nat_add " five " C))") "u"))
			`(!! bwd_lastRuns a (Lsyl sx_isWIns_wTail (sylc nat_addTy (La1i ,(sxb-isnat 5)) ,(pth 'anl 'anl)))
				,(meets 'sxd_natvSet '(La1i xSetS) `(orld (iand
					,(tr (at 6 2) `(sylc sxd_termJump ,(g6 'anl 'anl) ,(g6 'anl 'anr)) `(Lsyl abl_jumpSame (iand ,(sym (at 6 4)) ,(sym (at 6 3)))))
					(iand ,(tr (at 6 5) '(La1i bwd_insTail) `(Lsyl congr_w32_returnCall ,(tr `(Lsyl bwd_fifth ,(g6 'anl 'anl)) `(Lsyl bwv_addEq (iand ,same ,(sym (at 6 4))))))) anr))))))
		(define (only-at c w) (s "(yb_at g " c " (yb_code s) " w #" /\ A. t A. y (yb_at g " c " t y -> y = " w "))"))
		(theorem F bwd_onlyC ((A B C D class) (g s set) (bound t y set)) (s #"A = B /\ C = D -> (" (only-at "A" "C") " <-> " (only-at "B" "D") ")") (proof (by congr)))
		(define (cut a c) (s "(paRem " a " u100000000 " c #" /\ V = seq_cons (w32_val u20 " c ") U)"))
		(theorem F bwd_cutC ((A B C D V U class)) (s #"A = B /\ C = D -> (" (cut "A" "C") " <-> " (cut "B" "D") ")") (proof (by congr)))
		(theorem F bwd_toIndirect ((M P F C Y N class) (b h set) (bound a m g j e w k v u l r x c s d t y set))
			(s (bottom indirect) #" /\ ((w32_len u = natv N /\ sx_isNat N) /\ (" (only-at "(natv C)" "h") #" /\ (paRem h u100000000 d /\ yb_bits u20 d))) -> " (goes "(sx_wTailInd N)" "(seq_cons (w32_val u20 d) u)"))
			`(!! bwd_lastRuns a (Lsyl sx_isWIns_wTailInd ,(pth 'anr 'anl 'anr))
				,(meets 'xSetS `(Lsyl ws_seqSet (Lsyl bwv_consVec (iand (Lsyl bwd_valSet (Lsyl ,(pth 'anr 'anr 'anr 'anr) ,(up 5))) (Lsyl bwd_argsVec (Lsyl ,(pth 'anl 'anr 'anr 'anr) ,(up 5))))))
					`(orrd (iand
						(!! xPut c sxd_natvSet (Lsyl (!! iex s) (iand
							,(tr (at 7 2) (old `(sylc sxd_termJumpInd ,(g6 'anl 'anl 'anl) ,(g6 'anl 'anl 'anr))) `(Lsyl abl_jumpIndOf (iand ,(sym 'anr) ,(sym (at 7 3)))))
							(mpbird (Lsyl (!! bwd_onlyC t y) (iand anr ,(at 7 4))) ,(old (g6 'anr 'anr 'anl))))))
						(iand ,(tr (at 6 5) '(La1i bwd_insTailInd) `(Lsyl congr_w32_returnCallIndirect (Lsyl bwv_addTwo ,(sym (g6 'anr 'anl 'anl)))))
							(!! xPut c xSetS (mpbird (Lsyl bwd_cutC (iand ,(at 7 4) anr)) (iand ,(old (g6 'anr 'anr 'anr 'anl)) anlr))))))
					'anl)))

		# -- The 2 forms

		(define (site j)
			(s "(a = bwd_run F k (bwd_code (bw_body " j #")) mz l r /\ (sx_isBTerm " j #" /\ (sx_isList sxt_Bind d /\ (bw_fits " j #" (list_len P) d = sx_True /\ bwd_widths d g)))) /\ "
				#"((bwd_mem k m /\ bwd_locals l g) /\ bwd_labels r)"))
		(define (there j) (s #"(bwd_ofImage M P F /\ b = yb_state m g (sxd_term " j #")) /\ (" (site j) ")"))
		(define ahead "abp_simAhead (bwd_steps M F) (bwd_bottom P) (bwd_rel P F) a b")
		(define of-site '(anr anl anr))
		(define (way . path) (apply pth (append of-site path)))
		(define (tests lemma) `(Lsyl ,lemma (iand (iand ,(way 'anl) (iand ,(pth 'anl 'anl 'bwd_imageLen 'anr 'anl) ,(way 'anr 'anl))) ,(way 'anr 'anr 'anl))))
		(define locals (pth 'anr 'anr 'anl 'anr))
		(define labels (pth 'anr 'anr 'anr))
		(define mem (pth 'anr 'anr 'anl 'anl))
		(theorem F bwd_widthsTyped ((E G class)) "bwd_widths E G -> abl_typed G" (named 'anl))
		# the body's code gets the arguments Y and goes on with K
		(theorem F bwd_bodyArgs ((M P F J K Y class) (b set) (bound a m g k l r d w set))
			(s "((" (there "J") #") /\ ((sx_isWCode K /\ bw_body J = bw_args Y K) /\ (" good-args #"))) /\ "
				"A. w (bwd_pushed l " base " Y w -> bwd_does M F (abp_simTo (bwd_rel P F) b) k K w l r) -> " ahead)
			(lets ((of (λ (p) `(Lsyl ,p ,(pth 'anl 'anl)))) (k-ty (pth 'anl 'anr 'anl 'anl)))
				`(Lsyl abl_aheadHere (Lsyl bwd_okE (iand
					(Lsyl bwd_doesOk (iand (iand (iand (sylc bw_argsTy ,(pth 'anl 'anr 'anr 'anl) ,k-ty) (Lsyl bwd_goodOf (iand ,(of (pth 'anl 'anl)) ,(of (pth 'anr 'anr))))) ,(pth 'anl 'anr 'anl 'anr))
						(Lsyl (!! bwd_argsDoes w) (iand (iand (iand ,k-ty ,(of locals)) ,(pth 'anl 'anr 'anr)) anr))))
					,(of (pth 'anr 'anl 'anl)))))))
		# in a context with the site behind UP
		(define (body-is equation up) `(Lsyl ,(mp* equation `(Lsyl sx_isBTermSized ,(way 'anl)) `(Lsyl sx_indSet ,(way 'anl))) ,up))
		(define (last-ty ins) `(sylc sx_isWCode_wThen ,ins (La1i sx_isWCode_wEnd)))
		# in the context CTX /\ the operands u are pushed, D layers over the site
		(define (args-at d tests) `(Lsyl bwd_argsOf (iand (iand (iand (Lsyl ,(pth tests 'anr 'anl) ,(up d)) anr) (Lsyl ,locals ,(up d))) (Lsyl bwd_widthsTyped (Lsyl ,(way 'anr 'anr 'anr) ,(up d))))))
		(define (state-at d num tests) `(iand (iand (Lsyl ,num ,(up d)) (Lsyl ,(pth tests 'anr 'anl) ,(up d)))
			(iand (Lsyl ,(pth 'anl 'anr) ,(up d)) (iand (Lsyl (iand ,mem ,labels) ,(up d)) ,(args-at d tests)))))
		(define jump-tests (tests 'bwd_fitsJump))
		(theorem F bwd_jumpRuns ((M P F C Y class) (b set) (bound a m g k l r d u j e w v x c s n t y set)) (s (there direct) " -> " ahead)
			(let ((num `(Lsyl anl ,jump-tests)))
				`(Lsyl (!! bwd_bodyArgs a m g k l r d u) (iand
					(iand Lid (iand (iand ,(last-ty `(Lsyl sx_isWIns_wTail (sylc nat_addTy (La1i ,(sxb-isnat 5)) ,num))) ,(body-is 'bwd_bodyJump 'Lid)) (Lsyl anr ,jump-tests)))
					(!! ialda u (Lsyl (!! bwd_toDirect a m g j e w k v u l r x c s n t y) ,(state-at 1 num jump-tests)))))))
		(define (by-site more)
			`(!! bwd_bodyBy a b m g p (Lmpd (Lsyl (!! bwd_siteOf k l r d) ,(pth 'anl 'anr 'anr)) ,(elims '(k l r d) `(exp
				,(more `(iand (iand ,(old (pth 'anl 'anl)) ,(old (pth 'anl 'anr 'anl))) anr)))))))
		(theorem F pub bwd_jump ((M P F L A class)) "bwd_ofImage M P F -> bwd_bodyOk M P F (sx_bJump L A)"
			(named (by-site (λ (here) `(Lsyl (!! bwd_jumpRuns a m g k l r d u j e w v x c s n t y) ,here)))))

		(theorem F bwd_valOne ((x y set)) "w32_val u40 x = w32_val u40 y -> x = y" '(Lsyl anr (xInjD (xSetN bwd_nat40) xSetS (xSetN bwd_nat40) xSetS Lid)))
		(theorem F bwd_nameNum ((L G C T class) (y set) (ht "xSet T")) #"bwd_locals L G /\ yb_at G (natv C) T y -> w32_numAt L (natv C) u40 y"
			'(Lsyl bwd_localAt (iand (iand anl (La1i (iani sxd_natvSet (iani ht xSetS)))) anr)))
		(define code-num `(bwd_nameNum (xSetP (xSetN ,(lia-nat 1)) xSetS)))
		(theorem F bwd_onlyValue ((L C class) (h s set) (bound g t y set)) (s #"bwd_locals L g /\ yb_at g (natv C) (yb_code s) h -> " (only-at "(natv C)" "h"))
			`(iand anr (!! iald t (!! ialda y (Lsyl bwd_valOne (Lsyl bwd_hasOne (iand (Lsyl bwd_slotsVec ,(pth 'anl 'anl)) (iand
				(Lsyl anr (Lsyl (bwd_nameNum xSetS) (iand ,(pth 'anl 'anl) anr))) (Lsyl anr (Lsyl ,code-num anl))))))))))
		(define ind-tests (tests 'bwd_fitsJumpInd))
		(define two32 (expt 2 32))
		(define named-block #"(yb_at g (natv C) (yb_code s) h /\ (finiteNat n /\ paRem h u100000000 n))")
		(theorem F bwd_lenNum ((L Y W class)) (s "sx_isList sxt_Nat Y /\\ bwd_pushed L " base " Y W -> w32_len W = natv (nat_inc (list_len Y))")
			(tr 'bwd_argsLen (sym '(Lsyl sxa_incV (sylc list_lenTy anl (La1i sxt_NatSized))))))
		(theorem F bwd_jumpIndRuns ((M P F C Y class) (b set) (bound a m g k l r d u j e w v x c s n t y h set)) (s "(" (there indirect) #") /\ " named-block " -> " ahead)
			(lets ((of (λ (p) `(Lsyl ,p ,(up 2)))) (at-name (pth 'anl 'anr 'anl)) (rem (pth 'anl 'anr 'anr 'anr)) (num (pth ind-tests 'anl 'anl)) (list-y (pth ind-tests 'anr 'anl))
					(count `(sylc list_lenTy ,list-y (La1i sxt_NatSized))) (state (state-at 2 num ind-tests))
					(bits `(sylc w32ex_bits32 (Lsyl indNatCv ,(pth 'anl 'anr 'anr 'anl)) (Lsyl anl ,rem))))
				`(Lsyl (!! bwd_bodyArgs a m g k l r d u) (iand
					(iand anl (iand (iand (Lsyl (sylc bw_lowTy ,num ,(last-ty `(Lsyl sx_isWIns_wTailInd (Lsyl nat_incTy ,count)))) anl) ,(body-is 'bwd_bodyJumpInd 'anl)) ,(old `(Lsyl anr ,ind-tests))))
					(!! ialda u (Lsyl bwd_doesLow (iand
						(iand (iand ,(of num) (Lsyl ,code-num (iand ,(of locals) ,at-name)))
							(iand ,bits (mpbird (La1i (ax_mp (iani mEqId (iani w32ex_pow32 mEqId)) bwd_remEq)) ,rem)))
						(iand (Lsyl bwd_argsVec ,(args-at 2 ind-tests))
							(Lsyl (!! bwd_toIndirect a m g j e w k v u l r x c s n t y) (iand ,state (iand
								(iand (Lsyl bwd_lenNum (iand ,(of list-y) anr)) ,(of `(Lsyl nat_incTy ,count)))
								(iand (Lsyl (!! bwd_onlyValue g t y) (iand ,(of locals) ,at-name)) (iand ,rem ,bits)))))))))))))
		(theorem F pub bwd_jumpInd ((M P F X A class)) "bwd_ofImage M P F -> bwd_bodyOk M P F (sx_bJumpInd X A)"
			(named (by-site (λ (here)
				`(Lmpd (Lsyl anr (sylc (!! abl_jumpIndAsks s p h) (iand (Lsyl bwd_jumpIndTy (Lsyl ,(way 'anl) ,here)) ,(old (pth 'anl 'anr 'anl))) ,(old 'anr)))
					,(elims '(s h) `(exp (Lmpd
						(sxn_syl3 (!! word_remTotal n) (La1i ,(lia-nat two32)) (La1i ,(hi-lt 0 two32)) (Lsyl ,(pth 'anr 'anl) (Lsyl ,(pth 'anl 'anr) (Lsyl ,code-num
							(iand (Lsyl ,locals (Lsyl ,here anl)) anr)))))
						(!! opsElim n (exp (Lsyl (!! bwd_jumpIndRuns a m g k l r d u j e w v x c s n t y h) (iand (Lsyl ,here ,(up 2)) (iand anlr anr)))))))))))))
	))
