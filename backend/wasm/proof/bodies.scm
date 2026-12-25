# The functions of a program are valid
(define-library (backend wasm proof bodies)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic word lia) lia-nat)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (backend object proof tac) at up pth)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(backend wasm proof valtac)
		(prefix (only (backend wasm proof arities) F) backend/wasm/proof/arities:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/bodies"))
		(import-unit F backend/wasm/proof/arities:F)
		(define (tr a b) `(mEqTrd ,a ,b))

		# -- A function that is valid

		(def F bwv_funcOk ((M Y G class) (dummy j p r l c set)) wff
			#"E. j E. p E. r E. l E. c (G = w32_defined j l c /\ yb_bits u20 j /\ w32_hasAt Y j (w32_sig p r) /\ w32_bodyOk M p r l c)")
		(def F bwv_funcsOk ((M Y S class) (dummy i g set)) wff #"A. i A. g (bytes_at S i g -> bwv_funcOk M Y g)")
		(theorem F bwv_funcsIs ((M Y S class) (bound i g set)) #"bwv_funcsOk M Y S <-> A. i A. g (bytes_at S i g -> bwv_funcOk M Y g)" 'biid)
		(define F (congr-lemmas F '((bwv_funcOk 3 #t) (bwv_funcsOk 3 #t))))
		(theorem F pub bwv_funcsGet ((M Y S class) (i g set)) #"bwv_funcsOk M Y S /\ bytes_at S i g -> bwv_funcOk M Y g"
			`(Lmpd anr (sylc (!! bwv_spec h (imeqd (Lsyl bwv_edge (iand ,same (iand ,same Lid))) ,(rw '((h . Lid)) '(bwv_funcOk V V h) #f))) (La1i xSetS)
				(sylc (!! bwv_spec j (!! aleqd h (imeq1d (Lsyl bwv_edge (iand ,same (iand Lid ,same)))))) (La1i xSetS) (Lsyl (bi1i (!! bwv_funcsIs j h)) anl)))))
		(theorem F bwv_funcsNo ((M Y class)) "bwv_funcsOk M Y mz" '(mpbir (!! bwv_funcsIs i g) (!! ax_gen i (!! ax_gen g (ax_mp bytes_emptyAt absurd)))))
		(theorem F bwv_funcsOne ((M Y X S class)) #"((xSet X /\ w32_vec S) /\ bwv_funcOk M Y X) /\ bwv_funcsOk M Y S -> bwv_funcsOk M Y (seq_cons X S)"
			`(Lsyl (bi2i (!! bwv_funcsIs i g)) (!! iald i (!! iald g (exp (Lmpd (Lsyl (!! bwv_consBack j) (iand ,(pth 'anl 'anl 'anl) anr)) (eord
				(exp (mpbird ,(rw '((g . (Lsyl anr anr))) '(bwv_funcOk V V g) #f) ,(pth 'anl 'anl 'anl 'anr)))
				(exp (Lmpd anr (Lsyl (!! opsElim j (exp (Lsyl bwv_funcsGet (iand anl (Lsyl anr anr))))) ,(pth 'anl 'anl 'anr)))))))))))

		# -- The types of the functions

		(define have #"A. j ((pNat j /\ ~ paLT (natv N) j) -> w32_hasAt Y (pAdd u2 j) (w32_sig (seq_rep u40 j) mz))")
		(def F bwv_typesHave ((Y N class) (dummy j set)) wff have)
		(theorem F bwv_haveIs ((Y N class) (bound j set)) (string-append "bwv_typesHave Y N <-> " have) 'biid)
		(theorem F pub bwv_typeGet ((Y N K class)) #"bwv_typesHave Y N /\ (pNat K /\ ~ paLT (natv N) K) -> w32_hasAt Y (pAdd u2 K) (w32_sig (seq_rep u40 K) mz)"
			`(Lmpd anr (sylc (!! bwv_spec j ,(rw '((j . Lid)) '(imp (and (pNat j) (not (paLT V j))) (w32_hasAt V (pAdd V j) (w32_sig (seq_rep V j) Z))) #f))
				(Lsyl ws_natSet (Lsyl anl anr)) (Lsyl (bi1i (!! bwv_haveIs j)) anl))))

		# -- The body of a function

		(define c4096 (fold (λ (t _) (string-append "sx_B0 (" t ")")) "sx_B1 sx_Z" (iota 1 1 13)))
		(define rest (string-append "seq_rep u40 (natv (nat_sub (" c4096 ") P))"))
		(define nat4096 `(La1i ,(sxb-isnat 4096)))
		(theorem F bwv_4096 () (string-append "natv (" c4096 ") = u1000") `(ax_mp tru ,(sxb-natv 4096)))
		(theorem F bwv_under ((K N class)) #"(pNat K /\ pNat N) /\ (~ paLT N K /\ paLT N u1000) -> ~ paLT u1000 K" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F bwv_part1 ((K N class)) #"(pNat K /\ pNat N) /\ pAdd K N = u1000 -> paLT K u10000" (proof (by lia :cert ((0 1)))))
		(theorem F bwv_part2 ((K N class)) #"(pNat K /\ pNat N) /\ pAdd K N = u1000 -> paLT N u10000" (proof (by lia :cert ((0 1)))))
		(theorem F bwv_parts ((P class)) (string-append #"sx_isNat P /\ ~ paLT u1000 (natv P) -> (pNat (natv P) /\ pNat (natv (nat_sub (" c4096 #") P))) /\ pAdd (natv P) (natv (nat_sub (" c4096 ") P)) = u1000")
			`(iand (iand (Lsyl natvNat anl) (Lsyl natvNat (sylc nat_subTy ,nat4096 anl)))
				,(tr `(sxn_syl3 sxa_subV ,nat4096 anl (mpbird ,(rw '((v . (La1i bwv_4096))) '(not (paLT v V)) #f) anr)) '(La1i bwv_4096))))
		(theorem F bwv_repLen ((N class)) "pNat N -> w32_len (seq_rep u40 N) = N" '(Lsyl w32ex_lenOf (ax_mp (!! bwv_width64In t) bwv_repOf)))
		(theorem F bwv_lenCat ((A N B class)) "w32_len A = N -> w32_cat A B = bytes_cat A N B" `(sxn_syl3 ws_catEq ,same Lid ,same))
		(theorem F bwv_locals((P class)) (string-append #"sx_isNat P /\ ~ paLT u1000 (natv P) -> w32_cat (seq_rep u40 (natv P)) (" rest ") = seq_rep u40 u1000")
			(let* ((parts 'bwv_parts) (p `(Lsyl ,(pth 'anl 'anl) ,parts)) (q `(Lsyl ,(pth 'anl 'anr) ,parts)))
				(tr `(Lsyl bwv_lenCat (Lsyl bwv_repLen ,p)) (tr `(sxn_syl3 sxb_repAdd ,p ,q (La1i (xSetN ,(lia-nat 64)))) `(Lsyl bwv_repN (Lsyl anr ,parts))))))
		(define body-ty #"(bwv_codeEnv M (seq_rep u40 u1000) T N /\ sx_isWFunc H) /\ (nat_le (sx_arg1 H) N = sx_True /\ bw_ok (sx_arg2 H) (sx_wIs sx_Nil) T N = sx_True) -> ")
		(define env (pth 'anl 'anl))
		(define fields `(Lsyl anr (Lsyl sx_isWFuncInv ,(pth 'anl 'anr))))
		(define p-ty `(Lsyl anl ,fields))
		(define n-ty `(Lsyl ,(pth 'anr 'anl) ,env))
		(define few `(mpbid (sylc sxa_leV ,p-ty ,n-ty) ,(pth 'anr 'anl)))
		(define under `(Lsyl bwv_under (iand (iand (Lsyl natvNat ,p-ty) (Lsyl natvNat ,n-ty)) (iand ,few (Lsyl bwv_tailMost (Lsyl ,(pth 'anl 'anr) ,env))))))
		(theorem F bwv_funcBody ((M T N H class)) (string-append body-ty "w32_bodyOk M (seq_rep u40 (natv (sx_arg1 H))) mz (seq_rep u40 (natv (nat_sub (" c4096 ") (sx_arg1 H)))) (bwd_code (sx_arg2 H))")
			(let ((parts `(Lsyl bwv_parts (iand ,p-ty ,under)))
					(code `(Lsyl bwv_codeRuns (iand (iand ,env (Lsyl anr ,fields)) (iand (La1i (iani (w32ex_vecOf (w32ex_oneSeq (xSetN pZeroNat))) (iani (ax_mp sx_isList_Nil sx_isWStack_wIs) bwv_lowNil))) ,(pth 'anr 'anr))))))
				`(Lsyl bwv_body (iand
					(iand (Lsyl bwv_repWidths (iand (Lsyl ,(pth 'anl 'anl) ,parts) (Lsyl bwv_part1 ,parts))) (Lsyl bwv_repWidths (iand (Lsyl ,(pth 'anl 'anr) ,parts) (Lsyl bwv_part2 ,parts))))
					(mpbird ,(rw `((l . (Lsyl bwv_locals (iand ,p-ty ,under)))) '(bwv_has M l Z V) #f)
						(mpbid ,(rw '((s . (La1i bwv_vsNil))) '(bwv_has M V Z (w32_jdg V V s Z)) #f) (Lsyl anr ,code)))))))
		(theorem F bwv_typeFew ((K class)) #"pNat K /\ ~ paLT u1000 K -> paLT (pAdd u2 K) u100000000" (proof (by lia :cert ((0 1)))))
		(theorem F bwv_funcHead ((M Y T N H class))
			#"((bwv_codeEnv M (seq_rep u40 u1000) T N /\ bwv_typesHave Y N) /\ sx_isWFunc H) /\ (nat_le (sx_arg1 H) N = sx_True /\ bw_ok (sx_arg2 H) (sx_wIs sx_Nil) T N = sx_True) -> bwv_funcOk M Y (bwd_func H)"
			(let* ((from '(iand (iand (Lsyl anl (Lsyl anl anl)) (Lsyl anr anl)) anr)) (p `(Lsyl natvNat (Lsyl ,p-ty ,from))))
				(puts `((j (La1i bwd_addSet)) (p (Lsyl bwd_repSet ,p)) (r (La1i (xSetN pZeroNat))) (l (Lsyl bwd_repSet (Lsyl natvNat (sylc nat_subTy ,nat4096 (Lsyl ,p-ty ,from)))))
						(c (La1i (! sxd_trSet bwd_codeR1 bwd_codeR2 bwd_codeC sym_wEnd mz (sx_arg2 H)))))
					(λ (lf eqs) (lf '(and (and (and (= V (w32_defined j l c)) (yb_bits V j)) (w32_hasAt V j (w32_sig p r))) (w32_bodyOk V p r l c))
						`(iand (iand (iand ,same (sylc w32ex_bits32 (sylc pAddNat (La1i tu2) ,p) (Lsyl bwv_typeFew (iand ,p (Lsyl ,under ,from)))))
							(Lsyl bwv_typeGet (iand ,(pth 'anl 'anl 'anr) (iand ,p (Lsyl ,few ,from))))) (Lsyl bwv_funcBody ,from)))))))

		# -- All functions

		(def F local bwv_fnsAt ((M Y T N X class)) wff #"bwv_codeEnv M (seq_rep u40 u1000) T N /\ bwv_typesHave Y N -> bw_all_ok X T N = sx_True -> bwv_funcsOk M Y (bwd_funcs X)")
		(theorem F congr_bwd_funcs ((A B class)) "A = B -> bwd_funcs A = bwd_funcs B" 'sxb_spEq)
		(theorem F bwv_fnsAtEq ((M Y T N X Z class)) "X = Z -> (bwv_fnsAt M Y T N X <-> bwv_fnsAt M Y T N Z)"
			(rw '((x . Lid)) '(imp V (imp (= (bw_all_ok x V V) V) (bwv_funcsOk V V (bwd_funcs x)))) #f))
		(theorem F bwv_fnsStep ((M Y T N H R class))
			#"((sx_isWFunc H /\ sx_isList sxt_WFunc R) /\ bwv_fnsAt M Y T N R) /\ (bwv_codeEnv M (seq_rep u40 u1000) T N /\ bwv_typesHave Y N) -> bw_all_ok (sx_Cons H R) T N = sx_True -> bwv_funcsOk M Y (bwd_funcs (sx_Cons H R))"
			(let* ((hr (pth 'anl 'anl 'anl)) (h `(Lsyl anl ,hr)) (r `(Lsyl anr ,hr)) (e (pth 'anl 'anr)) (tn `(Lsyl ,(pth 'anl 'anr) ,e))
					(ok `(Lsyl bwv_allOkCons (iand (iand ,hr (iand (Lsyl anr ,tn) (Lsyl anl ,tn))) anr))))
				`(exp (mpbird ,(rw `((f . (sylc bwd_funcsCons ,h ,r))) '(bwv_funcsOk V V f) #f) (Lsyl bwv_funcsOne (iand
					(iand (iand (Lsyl bwd_funcSet ,h) (Lsyl bwv_funcsVec ,r)) (Lsyl bwv_funcHead (iand (iand ,e ,h) (iand (Lsyl anl ,ok) (Lsyl ,(pth 'anr 'anl) ,ok)))))
					(Lmpd (Lsyl ,(pth 'anr 'anr) ,ok) (Lmpd ,e ,(pth 'anl 'anl 'anr)))))))))
		(theorem F bwv_fnsEvery ((M Y T N X class)) "sx_isList sxt_WFunc X -> bwv_fnsAt M Y T N X"
			`(Lsyl (!! sx_abE w v bwv_fnsAtEq) (!! sx_isListInd p q
				(ax_mp (a1i (a1i (mpbir (ax_mp bwd_funcsNil (ax_mp (! mEqId Y) (ax_mp (! mEqId M) (exp (exp (Lsyl congr_bwv_funcsOk (iand anll (iand anlr anr)))))))) bwv_funcsNo)))
					(ax_mp sx_Nil_set (!! sx_abI w v bwv_fnsAtEq)))
				(exp (exp (sylc (!! sx_abI w v bwv_fnsAtEq) (sylc sx_Cons_set (La1i ws_setSet) (Lsyl sx_indSet anlr))
					(exp (Lsyl bwv_fnsStep (iand (Lsyl (iand (iand (Lsyl sx_isWFunc_elE (Lsyl sx_elOf ,(pth 'anl 'anl))) ,(pth 'anl 'anr))
						(Lsyl (!! sx_abE w v bwv_fnsAtEq) (Lsyl sx_elOf anr))) anl) anr)))))))))
		(theorem F pub bwv_funcsRun ((M Y T N X class))
			#"((bwv_codeEnv M (seq_rep u40 u1000) T N /\ bwv_typesHave Y N) /\ sx_isList sxt_WFunc X) /\ bw_all_ok X T N = sx_True -> bwv_funcsOk M Y (bwd_funcs X)"
			`(Lmpd anr (Lmpd ,(pth 'anl 'anl) (Lsyl bwv_fnsEvery ,(pth 'anl 'anr)))))
))
