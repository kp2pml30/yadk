# What `bw-valid` says of a module: its bounds, that calls are of functions in it, and that the checker takes each code
(define-library (backend wasm proof file facts)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx-compiler decode bridge) sxb-lit sxb-isnat sxb-natv)
		(only (backend object proof tac) up at same pth)
		(only (backend amd64-baseline proof tac) by-list ih)
		(prefix (only (logic word lia) F) logic/word/lia:)
		(prefix (only (backend wasm proof arities) F) backend/wasm/proof/arities:)
		(prefix (only (backend wasm proof file code) F) backend/wasm/proof/file/code:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/file/facts"))
		(import-unit F backend/wasm/proof/file/code:F)
		(import-unit F backend/wasm/proof/arities:F)
		(import-unit F logic/word/lia:F)
		(define (nn k) `(La1i ,(sxb-isnat k)))
		(define (s . xs) (apply string-append xs))
		(def F bwz_fn ((T M class) (dummy x set)) class #"{x | sx_isWFunc x /\ (~ paLT (natv M) (natv (sx_arg1 x)) /\ bwk_on (sx_arg2 x) T M)}")
		(theorem F bwz_fnC ((X Y T M class))
			#"X = Y -> (sx_isWFunc X /\ (~ paLT (natv M) (natv (sx_arg1 X)) /\ bwk_on (sx_arg2 X) T M) <-> sx_isWFunc Y /\ (~ paLT (natv M) (natv (sx_arg1 Y)) /\ bwk_on (sx_arg2 Y) T M))"
			`(aneqd sx_indCong (aneqd (noteqd (Lsyl congr_paLT (iand ,same (Lsyl natvEq congr_sx_arg1)))) (Lsyl bwm_onC (Lsyl ws_fstEq (Lsyl ws_sndEq sx_argsEq))))))
		(theorem F bwz_fnI ((X T M class)) #"sx_isWFunc X /\ (~ paLT (natv M) (natv (sx_arg1 X)) /\ bwk_on (sx_arg2 X) T M) -> X e. bwz_fn T M" '(sylc (!! sx_abI w u bwz_fnC) (Lsyl sx_indSet anl) Lid))
		(theorem F bwz_fnE ((X T M class)) #"X e. bwz_fn T M -> sx_isWFunc X /\ (~ paLT (natv M) (natv (sx_arg1 X)) /\ bwk_on (sx_arg2 X) T M)" '(!! sx_abE w u bwz_fnC))
		(theorem F bwz_allC ((X Y T M class)) #"X = Y -> ((bw_all_ok X T M = sx_True -> sx_isList (bwz_fn T M) X) <-> (bw_all_ok Y T M = sx_True -> sx_isList (bwz_fn T M) Y))"
			`(imeqd (Lsyl Teqeq1 (sxn_syl3 bw_all_okEq Lid ,same ,same)) sx_indCong))
		(theorem F bwz_all ((X T M class)) #"sx_isArities T /\ sx_isNat M -> sx_isList sxt_WFunc X -> bw_all_ok X T M = sx_True -> sx_isList (bwz_fn T M) X"
			(lets ((f `(Lsyl sx_isWFunc_elE (Lsyl sx_elOf ,(at 4 1)))) (ok `(Lsyl bwv_allOkCons (iand (iand (iand ,f ,(at 4 2)) ,(up 4)) anr))) (m `(Lsyl anr ,(up 4))) (n `(Lsyl anl (Lsyl anr (Lsyl sx_isWFuncInv ,f)))))
				(by-list 'bwz_allC '(exp (La1i sx_isList_Nil))
					`(exp (sylc sx_isList_Cons
						(Lsyl bwz_fnI (iand ,f (iand (mpbid (sylc sxa_leV ,n ,m) (Lsyl anl ,ok)) (Lsyl bwk_onI (iand (La1i (ax_mp (ax_mp sx_isList_Nil sx_isWStack_wIs) sx_indSet)) (Lsyl anl (Lsyl anr ,ok)))))))
						(Lmpd (Lsyl anr (Lsyl anr ,ok)) (Lsyl ,(ih 'bwz_allC 3) anl)))))))

		# -- Calls are of functions in the module
		(define (under-ex x lemma) `(Lmpd anl (Lsyl (!! eex ,x (exp (Lsyl ,lemma (iand anr anl)))) anr)))
		(theorem F bwz_belowAt ((S N K X class) (i x set)) #"seq_of S N seq_univ /\ ((i = K /\ x = X) /\ bytes_at S i x) -> paLT K N"
			`(mpbid (Lsyl word_ltCongL ,(pth 'anr 'anl 'anl)) (Lsyl anr (Lsyl anl (sylc seq_bound anl (Lsyl anr anr))))))
		(theorem F bwz_belowX ((S N K X class) (i set) (bound x set)) #"seq_of S N seq_univ /\ E. x ((i = K /\ x = X) /\ bytes_at S i x) -> paLT K N" (under-ex 'x 'bwz_belowAt))
		(theorem F bwz_below ((S N K X class)) #"seq_of S N seq_univ /\ w32_hasAt S K X -> paLT K N" (with-dummies (x) (under-ex 'i 'bwz_belowX)))
		(theorem F bwz_defBelowL ((S N K P class) (l set) (bound c set)) #"seq_of S N seq_univ /\ E. c w32_hasAt S K (w32_defined (pAdd u2 P) l c) -> paLT K N" (under-ex 'c 'bwz_below))
		(theorem F bwz_defBelow ((S N K P class)) #"seq_of S N seq_univ /\ bwv_defAt S K P -> paLT K N" (with-dummies (c) (under-ex 'l 'bwz_defBelowL)))
		(theorem F bwz_far ((A N K class)) #"((pNat K /\ pNat N) /\ A = pAdd wb_3 K) /\ (paLT K N /\ paLT N u100000) -> paLT A u100000000" (proof (by lia :cert ((0 1) (1 1) (2 1)))))
		(define three "(sx_B1 (sx_B1 sx_Z))")
		(define tree (s "(bw_arities X " three " sx_noArity)"))
		(define ctx (s "((sx_isNat M /\\ sx_isList sxt_WFunc X) /\\ (bw_all_ok X " tree " M = sx_True /\\ paLT (natv (list_len X)) u100000))"))
		(define (len-ty x) `(sylc list_lenTy ,x (La1i sxt_WFuncSized)))
		(define (tree-ty x)`(sxn_syl3 bw_aritiesTy ,x ,(nn 3) (La1i sx_isArities_noArity)))
		(theorem F bwz_num ((M X K class)) (s ctx " -> sx_isNat K /\\ ~ sx_head (bw_arity " tree " K) = sym_Z -> paLT (natv K) u100000000")
			(lets ((x (pth 'anl 'anl 'anr)) (from `(Lsyl bwv_arityOf (iand (iand (iand (Lsyl anl anr) ,(pth 'anl 'anl 'anl)) (iand ,(tree-ty x) ,x)) (iand (iand ,(nn 3) ,(pth 'anl 'anr 'anl)) (Lsyl anr anr)))))
					(len `(Lsyl bwd_funcsVec (Lsyl ,x anl))))
				`(exp (Lmpd (Lsyl (bi1i (!! bwv_fromIs k)) ,from) (!! opsElim k (exp (Lsyl bwz_far (iand
					(iand (iand ,(pth 'anr 'anl 'anl) (Lsyl natvNat ,(len-ty `(Lsyl ,x anl)))) (mEqTrd ,(pth 'anr 'anl 'anr) (sylc pAddEq ,(sxb-natv 3) ,same)))
					(iand (Lsyl bwz_defBelow (iand ,len ,(pth 'anr 'anr 'anr))) (Lsyl ,(pth 'anl 'anr 'anr) anl))))))))))
		(theorem F bwz_env ((M X class)) (s ctx " /\\ paLT (natv M) u1000 -> bwk_env " tree " M")
			`(iand (iand (Lsyl sx_indSet ,(tree-ty (pth 'anl 'anl 'anr))) ,(pth 'anl 'anl 'anl)) (iand (!! iald f (Lsyl bwz_num anl)) anr)))

		# -- The whole
		(theorem F bwz_lt1000 ((A class)) (s "pNat A /\\ paLT A (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 u1))))))))) -> paLT A u1000") (proof (by lia :cert ((0 1)))))
		(theorem F bwz_lt20 ((A class))
			(s "pNat A /\\ paLT A (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1))))))))))))))))))) -> paLT A u100000") (proof (by lia :cert ((0 1)))))
		(define (below lemma x k h) `(Lsyl ,lemma (iand (Lsyl natvNat ,x) (mpbid (Lsyl congr_paLT (iand ,same ,(sxb-natv k))) (Lsyl bwk_lt (iand (iand ,x ,(nn k)) ,h))))))
		(theorem F bwz_tests ((M F class)) (s "bw_valid M F = sx_True -> sx_head (nat_lt M (" (sxb-lit 1000) ")) = sym_True /\\ (sx_head (nat_lt (list_len F) (" (sxb-lit #xFFFFF) ")) = sym_True /\\ "
				"bw_all_ok F (bw_arities F " three " sx_noArity) M = sx_True)")
			(lets ((one '(Lsyl bwk_ifTrue (Lsyl anr (Lsyl bwk_ifTrue (Lsyl anr bwk_ifFalse)))))) `(iand (Lsyl anl ,one) (Lsyl bwk_ifTrue (Lsyl anr ,one)))))
		(theorem F pub bwz_valid ((M F class))
			(s "(sx_isNat M /\\ sx_isList sxt_WFunc F) /\\ bw_valid M F = sx_True -> (paLT (natv M) u1000 /\\ paLT (natv (list_len F)) u100000) /\\ (bwk_env (bw_arities F " three " sx_noArity) M /\\ sx_isList (bwz_fn (bw_arities F " three " sx_noArity) M) F)")
			(lets ((t '(Lsyl bwz_tests anr)) (m '(Lsyl anl anl)) (f '(Lsyl anr anl)) (lm (below 'bwz_lt1000 m 1000 `(Lsyl anl ,t))) (lf (below 'bwz_lt20 (len-ty f) #xFFFFF `(Lsyl anl (Lsyl anr ,t)))) (ok `(Lsyl anr (Lsyl anr ,t))))
				`(iand (iand ,lm ,lf) (iand (Lsyl bwz_env (iand (iand anl (iand ,ok ,lf)) ,lm)) (Lmpd ,ok (Lmpd ,f (Lsyl bwz_all (iand ,(tree-ty f) ,m))))))))))
