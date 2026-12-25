# Lines of instructions
(define-library (backend wasm proof lines)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up pth num)
		(only (backend object proof eval) equation)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend wasm proof valtac)
		(only (backend wasm proof steps) stack-of)
		(prefix (only (backend wasm proof effects) F) backend/wasm/proof/effects:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/lines"))
		(import-unit F backend/wasm/proof/effects:F)
		(define F (congr-lemmas F '((bwv_has 4 #t))))
		(def F bwv_runs ((M L R B C S class)) wff #"bwv_on S /\ bwv_has M L R (w32_jdg B C (bwv_vs S) mz)")
		(define (in-of c) `(!! sx_abI w v ,c))

		(theorem F pub bwv_notF ((X class) (P wff)) "X = sx_False -> X = sx_True -> P" '(exp (sylc absurd (La1i obq_neFT) (mEqTrd (opsSym anl) anr))))
		(theorem F pub bwv_spec ((bound y set) (A class) (P (wff y)) (q wff) (h #"y = A -> (P <-> q)")) #"xSet A -> A. y P -> q"
			'(exp (Lsyl (!! eex y (mpbid (Lsyl h anl) anr)) (Lsyl exanal (iand anl anr)))))

		# -- The empty stack

		(generate F (λ (env mutation) (list
			(equation env '(bwv_empNo () () (bw_empty (sx_wNo))))
			(equation env '(bwv_empCons (H L) ((sx_isList (sxt_WTy) (sx_Cons H L))) (bw_empty (sx_wIs (sx_Cons H L)))))
			(equation env '(bwv_lineNil0 (S) ((sx_isList (sxt_WIns) (sx_Nil)) (ws_isSet S)) (bw_line (sx_Nil) S)) 'bw_empty)
			(equation env '(bwv_lineCons0 (H L S) ((sx_isList (sxt_WIns) (sx_Cons H L)) (ws_isSet S)) (bw_line (sx_Cons H L) S)) 'bw_effect))))
		(def F local bwv_empOk ((S class)) wff #"bw_empty S = sx_True -> bwv_on S /\ bwv_vs S = mz")
		(theorem F bwv_empOkEq ((X Y class)) "X = Y -> (bwv_empOk X <-> bwv_empOk Y)" '(imeqd (Lsyl Teqeq1 bw_emptyEq) (aneqd congr_bwv_on (Lsyl Teqeq1 congr_bwv_vs))))
		(theorem F bwv_empIsEq ((X Y class)) "X = Y -> (bwv_empOk (sx_wIs X) <-> bwv_empOk (sx_wIs Y))" '(Lsyl bwv_empOkEq sx_wIs_eq))
		(theorem F pub bwv_emptyOk ((S class)) #"sx_isWStack S -> bw_empty S = sx_True -> bwv_on S /\ bwv_vs S = mz"
			`(Lsyl (!! sx_abE w v bwv_empOkEq) (!! sx_isWStackInd a
				(ax_mp (ax_mp bwv_empNo bwv_notF) (ax_mp sx_wNo_set ,(in-of 'bwv_empOkEq)))
				(sylc ,(in-of 'bwv_empOkEq) (Lsyl sx_wIs_set sx_indSet)
					(Lsyl (!! sx_abE w v bwv_empIsEq) (!! sx_isListInd h r
						(ax_mp (a1i (iani bwv_onIs bwv_vsNil)) (ax_mp sx_Nil_set ,(in-of 'bwv_empIsEq)))
						(exp (a1d (sylc ,(in-of 'bwv_empIsEq) (sylc sx_Cons_set (La1i ws_setSet) (Lsyl sx_indSet anr))
							(Lsyl bwv_notF (Lsyl bwv_empCons (sylc sx_isList_Cons (Lsyl sx_elOf anl) anr))))))))))))

		# -- What runs

		(theorem F bwv_runsEq ((M L R B C D S T class)) #"C = D /\ S = T -> (bwv_runs M L R B C S <-> bwv_runs M L R B D T)"
			`(aneqd (Lsyl congr_bwv_on anr) ,(rw '((c . anl) (s . (Lsyl congr_bwv_vs anr))) '(bwv_has M L R (w32_jdg B c s Z)) #f)))
		(theorem F pub bwv_runsEnd ((M L R B S class)) #"(w32_vec B /\ sx_isWStack S) /\ bw_empty S = sx_True -> bwv_runs M L R B mz S"
			(let ((e `(sylc bwv_emptyOk ,(pth 'anl 'anr) anr)))
				`(iand (Lsyl anl ,e) (mpbird ,(rw `((s . (Lsyl anr ,e))) '(bwv_has M L R (w32_jdg B C s Z)) #f)
					(Lsyl bwv_end (iand ,(pth 'anl 'anl) (La1i ,(stack-of '()))))))))
		(theorem F pub bwv_runsThen ((M L R B X C S class))
			#"(((bwv_env M L /\ w32_vec B) /\ (sx_isWStack S /\ bwv_low S)) /\ (sx_isWIns X /\ w32_vec C)) /\ (sx_isWStack (bw_effect X S) /\ bwv_low (bw_effect X S) -> bwv_runs M L R B C (bw_effect X S)) -> bwv_runs M L R B (seq_cons (bwd_ins X) C) S"
			(let* ((env (pth 'anl 'anl 'anl 'anl)) (vb (pth 'anl 'anl 'anl 'anr)) (st (pth 'anl 'anl 'anr)) (ins (pth 'anl 'anr 'anl)) (vc (pth 'anl 'anr 'anr))
					(low `(Lsyl anr ,st)) (go `(Lsyl (! bwv_insGo M L B X S) (iand (iand ,env (Lsyl anl ,st)) ,ins)))
					(got `(Lmpd (iand (sylc bw_effectTy ,ins (Lsyl anl ,st)) (Lmpd ,low (Lsyl anl ,go))) anr))
					(step `(Lmpd (iand ,low (Lsyl anl ,got)) (Lsyl anr ,go))))
				`(iand (Lsyl anl ,step) (Lsyl bwv_goOn (iand (iand (iand (iand (La1i bwd_insSet) ,vc) ,vb) (iand (Lsyl bwv_vsStack (iand ,st (Lsyl anl ,step))) (La1i ,(stack-of '()))))
					(iand (Lsyl anr ,step) (Lsyl anr ,got)))))))

		# -- Lines

		(theorem F bwv_elSet ((X T class)) "X e. T -> xSet X" '(!! eximi x anl))
		(theorem F bwv_stackSetOf ((S class)) "sx_isWStack S -> xSet S" '(Lsyl bwv_elSet sx_isWStack_el))
		(def F local bwv_lineAt ((M L R B X S class)) wff #"(sx_isWStack S /\ bwv_low S) /\ bw_line X S = sx_True -> bwv_runs M L R B (bwd_line X) S")
		(def F local bwv_lineOk ((M L R B X class) (dummy s set)) wff "A. s bwv_lineAt M L R B X s")
		(theorem F congr_bw_line ((A B C D class)) #"A = B /\ C = D -> bw_line A C = bw_line B D" '(sylc bw_lineEq anl anr))
		(theorem F congr_bwd_line ((A B class)) "A = B -> bwd_line A = bwd_line B" 'sxb_spEq)
		(define F (congr-lemmas F '((sx_isWStack 1 #t))))
		(theorem F bwv_lineAtEq ((M L R B X Y S T class)) #"X = Y /\ S = T -> (bwv_lineAt M L R B X S <-> bwv_lineAt M L R B Y T)"
			`(imeqd ,(rw '((x . anl) (s . anr)) '(and (and (sx_isWStack s) (bwv_low s)) (= (bw_line x s) Z)) #f) (Lsyl bwv_runsEq (iand (Lsyl congr_bwd_line anl) anr))))
		(theorem F bwv_lineOkEq ((M L R B X Y class)) "X = Y -> (bwv_lineOk M L R B X <-> bwv_lineOk M L R B Y)"
			`(!! aleqd s (Lsyl bwv_lineAtEq (iand Lid ,same))))
		(theorem F bwv_lineGet ((M L R B X S class) (bound s set)) #"A. s bwv_lineAt M L R B X s /\ sx_isWStack S -> bwv_lineAt M L R B X S"
			`(sylc (!! bwv_spec s (Lsyl bwv_lineAtEq (iand ,same Lid))) (Lsyl bwv_stackSetOf anr) anl))
		(theorem F bwv_lineOkNil ((M L R B class)) #"bwv_env M L /\ w32_vec B -> bwv_lineOk M L R B sx_Nil"
			`(!! iald s (exp (mpbird (Lsyl bwv_runsEq (iand (La1i bwd_lineNil) ,same))
				(Lsyl bwv_runsEnd (iand (iand ,(pth 'anl 'anr) ,(pth 'anr 'anl 'anl)) (mEqTrd (opsSym (sylc bwv_lineNil0 (La1i sx_isList_Nil) (Lsyl bwv_stackSetOf ,(pth 'anr 'anl 'anl)))) ,(pth 'anr 'anr))))))))
		(theorem F bwv_lineOkCons ((M L R B H K class)) #"((bwv_env M L /\ w32_vec B) /\ (sx_isWIns H /\ sx_isList sxt_WIns K)) /\ bwv_lineOk M L R B K -> bwv_lineOk M L R B (sx_Cons H K)"
			(let* ((h (pth 'anl 'anl 'anr 'anl)) (k (pth 'anl 'anl 'anr 'anr)) (st (pth 'anr 'anl 'anl))
					(eq `(mEqTrd (opsSym (sylc bwv_lineCons0 (sylc sx_isList_Cons (Lsyl sx_isWIns_el ,h) ,k) (Lsyl bwv_stackSetOf ,st))) ,(pth 'anr 'anr))))
				`(!! iald s (exp (mpbird (Lsyl bwv_runsEq (iand (sylc bwd_lineCons ,h ,k) ,same))
					(Lsyl bwv_runsThen (iand (iand (iand ,(pth 'anl 'anl 'anl) ,(pth 'anr 'anl)) (iand ,h (Lsyl bwd_lineVec ,k)))
						(exp (Lmpd (iand anr (Lsyl ,eq anl)) (Lsyl (!! bwv_lineGet t) (iand ,(pth 'anl 'anl 'anr) ,(pth 'anr 'anl))))))))))))
		(def F local bwv_lineAll ((M L R B X class)) wff #"bwv_env M L /\ w32_vec B -> bwv_lineOk M L R B X")
		(theorem F bwv_lineAllEq ((M L R B X Y class)) "X = Y -> (bwv_lineAll M L R B X <-> bwv_lineAll M L R B Y)" '(imeq2d bwv_lineOkEq))
		(theorem F bwv_lineAllOf ((M L R B X class)) "sx_isList sxt_WIns X -> bwv_lineAll M L R B X"
			`(Lsyl (!! sx_abE w v bwv_lineAllEq) (!! sx_isListInd x l
				(ax_mp bwv_lineOkNil (ax_mp sx_Nil_set ,(in-of 'bwv_lineAllEq)))
				(exp (exp (sylc ,(in-of 'bwv_lineAllEq) (sylc sx_Cons_set (La1i ws_setSet) (Lsyl sx_indSet anlr))
					(exp (Lsyl bwv_lineOkCons (iand (iand anr (iand (Lsyl sx_isWIns_elE (Lsyl sx_elOf ,(pth 'anl 'anl 'anl))) ,(pth 'anl 'anl 'anr)))
						(Lmpd anr (Lsyl (!! sx_abE w v bwv_lineAllEq) (Lsyl sx_elOf ,(pth 'anl 'anr)))))))))))))
		(theorem F pub bwv_lineRuns ((M L R B X S class))
			#"(((bwv_env M L /\ w32_vec B) /\ sx_isList sxt_WIns X) /\ (sx_isWStack S /\ bwv_low S)) /\ bw_line X S = sx_True -> bwv_runs M L R B (bwd_line X) S"
			`(Lmpd (iand ,(pth 'anl 'anr) anr) (Lsyl (!! bwv_lineGet s) (iand (Lmpd ,(pth 'anl 'anl 'anl) (Lsyl bwv_lineAllOf ,(pth 'anl 'anl 'anr))) ,(pth 'anl 'anr 'anl)))))
))
