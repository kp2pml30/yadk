# The code of a body
(define-library (backend wasm proof codes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up pth num)
		(only (backend object proof eval) equation)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend wasm proof valtac)
		(only (backend wasm proof steps) stack-of)
		(prefix (only (backend wasm proof leaves) F) backend/wasm/proof/leaves:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/codes"))
		(import-unit F backend/wasm/proof/leaves:F)
		(define (tr a b) `(mEqTrd ,a ,b))
		(define (ap f . ps) (fold (λ (acc p) `(Lmpd ,p ,acc)) `(La1i ,f) ps))
		(define mz-stack `(La1i ,(stack-of '())))

		# -- An `if`, before the code C

		(theorem F bwv_ifSet ((D E class)) #"w32_vec D /\ w32_vec E -> xSet (w32_if (w32_sig mz mz) D E)"
			(uses '((d (Lsyl ws_seqSet anl)) (e (Lsyl ws_seqSet anr))) '(xSet (w32_if S d e)) 'bwv_ifSet0))
		(theorem F bwv_oneOf ((X class) (bound x set)) "xSet X -> seq_cons X mz = bytes_one X"
			(uses '((x Lid)) '(= (seq_cons x Z) (bytes_one x)) '(w32ex_consOne xSetS)))
		(theorem F bwv_runsIf ((M L R B D E C S class))
			#"(((w32_vec D /\ w32_vec E) /\ (w32_vec C /\ w32_vec B)) /\ (sx_isWStack S /\ bwv_low S)) /\ ((bwv_runs M L R (seq_cons mz B) D (sx_wIs sx_Nil) /\ bwv_runs M L R (seq_cons mz B) E (sx_wIs sx_Nil)) /\ bwv_runs M L R B C (bw_pop sx_wI32 S)) -> bwv_runs M L R B (seq_cons (w32_if (w32_sig mz mz) D E) C) S"
			(let* ((st (pth 'anl 'anr)) (rest (pth 'anr 'anr)) (pop `(Lsyl bwv_pop32 (Lsyl anl ,st)))
					(on `(Lmpd (Lsyl anl ,rest) (Lsyl anr ,pop)))
					(low `(Lmpd (Lsyl anr ,st) (Lsyl anl ,pop)))
					(k `(Lsyl bwv_vsStack (iand (iand (sylc bw_popTy (La1i sx_isWTy_wI32) (Lsyl anl ,st)) ,low) (Lsyl anl ,rest))))
					(arm (λ (s) `(mpbid ,(rw '((s . (La1i bwv_vsNil))) '(bwv_has M L R (w32_jdg W D s Z)) #f) (Lsyl anr ,(pth 'anr 'anl s))))))
				`(iand (Lsyl anl ,on) (mpbird ,(rw `((s . (Lsyl anr ,on))) '(bwv_has M L R (w32_jdg B W s Z)) #f)
					(sylc bwv_ifRule (iand (iand (iand ,(pth 'anl 'anl 'anl) ,(pth 'anl 'anl 'anr 'anl)) ,(pth 'anl 'anl 'anr 'anr))
							(iand (iand ,k (mpbid ,(rw `((s . (Lsyl anr ,on))) '(w32_stack s) #f) (Lsyl bwv_vsStack (iand ,st (Lsyl anl ,on))))) ,mz-stack))
						(iand (iand ,(arm 'anl) ,(arm 'anr)) (Lsyl anr ,rest)))))))

		# -- The checker on each form of code

		(define ctx '((ws_isSet S) (ws_isSet As) (ws_isSet N)))
		(define shut '(bw_empty bw_tail bw_leaves bw_effect bw_line bool_and bw_pop))
		(generate F (λ (env mutation)
			(let ((eqn (λ (name vars c) (apply equation (cons env (cons (list name (append vars '(S As N)) `((sx_sized ,c) ,@(map (λ (v) (list 'ws_isSet v)) vars) ,@ctx) (list 'bw_ok c 'S 'As 'N)) shut))))))
				(list (eqn 'bwv_okEnd '() '(sx_wEnd)) (eqn 'bwv_okThen '(I K) '(sx_wThen I K)) (eqn 'bwv_okIf '(D E K) '(sx_wIf D E K)) (eqn 'bwv_okFork '(U V) '(sx_wFork U V))))))
		(def F bwv_codeEnv ((M L As N class)) wff #"(bwv_env M L /\ bwv_tails M As N) /\ (sx_isNat N /\ sx_isArities As)")
		(def F local bwv_codeAt ((M L As N X S B class)) wff
			#"(w32_vec B /\ (sx_isWStack S /\ bwv_low S)) /\ bw_ok X S As N = sx_True -> bwv_runs M L mz B (bwd_code X) S")
		(def F local bwv_codeOk ((M L As N X class) (dummy s b set)) wff "A. s A. b bwv_codeAt M L As N X s b")
		(theorem F congr_bw_ok ((A B S T C D N K class)) #"A = B /\ (S = T /\ (C = D /\ N = K)) -> bw_ok A S C N = bw_ok B T D K"
			'(Lmpd (Lsyl anr (Lsyl anr anr)) (sxn_syl3 bw_okEq anl (Lsyl anl anr) (Lsyl anl (Lsyl anr anr)))))
		(theorem F congr_bwd_code ((A B class)) "A = B -> bwd_code A = bwd_code B" 'sxb_trEq)
		(define F (congr-lemmas F '((bwv_runs 6 #t))))
		(theorem F bwv_codeAtEq ((M L As N X Y S T B C class)) #"X = Y /\ (S = T /\ B = C) -> (bwv_codeAt M L As N X S B <-> bwv_codeAt M L As N Y T C)"
			(rw '((x . anl) (s . (Lsyl anl anr)) (b . (Lsyl anr anr)))
				'(imp (and (and (w32_vec b) (and (sx_isWStack s) (bwv_low s))) (= (bw_ok x s V V) V)) (bwv_runs M L Z b (bwd_code x) s)) #f))
		(theorem F bwv_codeOkEq ((M L As N X Y class)) "X = Y -> (bwv_codeOk M L As N X <-> bwv_codeOk M L As N Y)"
			`(!! aleqd s (!! aleqd b (Lsyl bwv_codeAtEq (iand Lid (iand ,same ,same))))))
		(theorem F bwv_codeGet ((M L As N X S B class)) #"bwv_codeOk M L As N X /\ (sx_isWStack S /\ w32_vec B) -> bwv_codeAt M L As N X S B"
			`(sylc (!! bwv_spec b (Lsyl bwv_codeAtEq (iand ,same (iand ,same Lid)))) (Lsyl ws_seqSet (Lsyl anr anr))
				(sylc (!! bwv_spec s (!! aleqd b (Lsyl bwv_codeAtEq (iand ,same (iand Lid ,same))))) (Lsyl bwv_stackSetOf (Lsyl anl anr)) anl)))

		# the proofs below are in ((ENV /\ TYPES) /\ IH) /\ ((vector B /\ (stack S /\ low)) /\ the checker's answer)
		(define c-env (pth 'anl 'anl 'anl))
		(define (ty . p) (apply pth (append '(anl anl anr) p)))
		(define (ih . p) (apply pth (append '(anl anr) p)))
		(define vb (pth 'anr 'anl 'anl))
		(define st (pth 'anr 'anl 'anr))
		(define is-st `(Lsyl anl ,st))
		(define c-n `(Lsyl ,(pth 'anr 'anl) ,c-env))
		(define c-as `(Lsyl ,(pth 'anr 'anr) ,c-env))
		(define is-set (λ (p) `(Lsyl sx_indSet ,p)))
		(define sets (list `(Lsyl bwv_stackSetOf ,is-st) (is-set c-as) (is-set c-n)))
		# the answer as the equation EQN has it, for code of type TYPE with parts that are sets by PS
		(define (answer eqn type ps) (tr `(opsSym ,(apply ap (append (list eqn `(Lsyl sx_isWCodeSized ,type)) ps sets))) (pth 'anr 'anr)))
		(define (runs eqn p) `(mpbird (Lsyl bwv_runsEq (iand ,eqn ,same)) ,p))
		# code with the hypothesis IH runs on the stack S and labels B, by proofs of (stack, low), of the vector and of the answer
		(define (goes hyp s b ok) `(Lmpd (iand (iand ,b ,s) ,ok) (Lsyl bwv_codeGet (iand ,hyp (iand (Lsyl anl ,s) ,b)))))
		(define nil-stack '(La1i (iani (ax_mp sx_isList_Nil sx_isWStack_wIs) bwv_lowNil)))
		(define labels `(Lsyl bwv_consVec (iand (La1i (xSetN pZeroNat)) ,vb)))
		(define popped `(iand (sylc bw_popTy (La1i sx_isWTy_wI32) ,is-st) (Lmpd (Lsyl anr ,st) (Lsyl anl (Lsyl bwv_pop32 ,is-st)))))

		(theorem F bwv_codeEnd ((M L As N S B class)) #"((bwv_codeEnv M L As N /\ T.) /\ T.) /\ ((w32_vec B /\ (sx_isWStack S /\ bwv_low S)) /\ bw_ok sx_wEnd S As N = sx_True) -> bwv_runs M L mz B (bwd_code sx_wEnd) S"
			(runs '(La1i bwd_codeEnd) `(Lsyl bwv_runsEnd (iand (iand ,vb ,is-st) ,(answer 'bwv_okEnd '(La1i sx_isWCode_wEnd) '())))))
		(theorem F bwv_headEnd ((K class)) #"sx_isWCode K /\ sx_head K = sym_wEnd -> K = sx_wEnd"
			(let ((other (λ (n) `(exp (sylc absurd (La1i ,(sx-sym-ne n 'wEnd)) (mEqTrd (opsSym (Lsyl anl anr)) (Lsyl anr anl)))))))
				`(Lmpd (Lsyl sx_isWCodeInv anl) (eord (eord (eord (exp anr) ,(other 'wThen)) ,(other 'wIf)) ,(other 'wFork)))))
		(theorem F bwv_codeLeaf ((M L As N I K S B class))
			#"((bwv_codeEnv M L As N /\ (sx_isWIns I /\ sx_isWCode K)) /\ (w32_vec B /\ (sx_isWStack S /\ bwv_low S))) /\ ws_if (sx_head K = sym_wEnd) (bw_leaves I S As N) sx_False = sx_True -> bwv_runs M L mz B (seq_cons (bwd_ins I) (bwd_code K)) S"
			(let* ((env (pth 'anl 'anl 'anl)) (i (pth 'anl 'anl 'anr 'anl)) (k (pth 'anl 'anl 'anr 'anr)) (st (pth 'anl 'anr 'anr)) (vb (pth 'anl 'anr 'anl))
					(test '(Lsyl bwv_ifYes anr))
					(leaf `(Lsyl (! bwv_leaves M S As N I B) (iand (iand (iand (Lsyl ,(pth 'anl 'anr) ,env) (Lsyl anr ,env)) ,st) (iand ,i (Lsyl anr ,test)))))
					(end (tr `(Lsyl congr_bwd_code (Lsyl bwv_headEnd (iand ,k (Lsyl anl ,test)))) '(La1i bwd_codeEnd))))
				`(iand (Lsyl anl ,leaf) (Lsyl bwv_leave (iand
					(iand (iand (iand (La1i bwd_insSet) (Lsyl bwd_codeVec ,k)) ,vb) (iand (Lsyl bwv_vsStack (iand ,st (Lsyl anl ,leaf))) ,mz-stack))
					(iand (iand (Lsyl anr ,leaf) ,mz-stack) (mpbird ,(rw `((c . ,end)) '(bwv_has M L Z (w32_jdg B c Z Z)) #f) (Lsyl bwv_end (iand ,vb ,mz-stack)))))))))
		(theorem F bwv_codeThen ((M L As N I K S B class))
			#"((bwv_codeEnv M L As N /\ (sx_isWIns I /\ sx_isWCode K)) /\ bwv_codeOk M L As N K) /\ ((w32_vec B /\ (sx_isWStack S /\ bwv_low S)) /\ bw_ok (sx_wThen I K) S As N = sx_True) -> bwv_runs M L mz B (bwd_code (sx_wThen I K)) S"
			(let ((ok (answer 'bwv_okThen `(sylc sx_isWCode_wThen ,(ty 'anl) ,(ty 'anr)) (list (is-set (ty 'anl)) (is-set (ty 'anr))))))
				(runs `(sylc bwd_codeThen ,(ty 'anl) ,(ty 'anr))
					`(casesd
						(exp (Lsyl bwv_codeLeaf (iand (iand (Lsyl ,(pth 'anl 'anl) anl) (Lsyl ,(pth 'anr 'anl) anl)) (mEqTrd (opsSym (Lsyl ws_ifT anr)) (Lsyl ,ok anl)))))
						(exp (Lsyl bwv_runsThen (iand (iand (iand (iand (Lsyl (Lsyl anl (Lsyl anl ,c-env)) anl) (Lsyl ,vb anl)) (Lsyl ,st anl)) (iand (Lsyl ,(ty 'anl) anl) (Lsyl (Lsyl bwd_codeVec ,(ty 'anr)) anl)))
							(exp ,(goes `(Lsyl ,(ih) ,(pth 'anl 'anl)) 'anr `(Lsyl ,vb ,(pth 'anl 'anl)) `(mEqTrd (opsSym (Lsyl ws_ifF ,(pth 'anl 'anr))) (Lsyl ,ok ,(pth 'anl 'anl))))))))))))
		(theorem F bwv_codeIf ((M L As N D E K S B class))
			#"((bwv_codeEnv M L As N /\ ((sx_isList sxt_WIns D /\ sx_isList sxt_WIns E) /\ sx_isWCode K)) /\ bwv_codeOk M L As N K) /\ ((w32_vec B /\ (sx_isWStack S /\ bwv_low S)) /\ bw_ok (sx_wIf D E K) S As N = sx_True) -> bwv_runs M L mz B (bwd_code (sx_wIf D E K)) S"
			(let* ((d (ty 'anl 'anl)) (e (ty 'anl 'anr)) (k (ty 'anr))
					(ok `(Lsyl bwv_ifYes ,(answer 'bwv_okIf `(sxn_syl3 sx_isWCode_wIf ,d ,e ,k) (list (is-set d) (is-set e) (is-set k)))))
					(lines `(Lsyl bwv_andYes (iand (sylc bw_lineTy ,d (Lsyl anl ,nil-stack)) (Lsyl anl ,ok))))
					(line (λ (x s) `(Lsyl bwv_lineRuns (iand (iand (iand (iand (Lsyl anl (Lsyl anl ,c-env)) ,labels) ,x) ,nil-stack) (Lsyl ,s ,lines))))))
				(runs `(sxn_syl3 bwd_codeIf ,d ,e ,k)
					`(Lsyl bwv_runsIf (iand (iand (iand (iand (Lsyl bwd_lineVec ,d) (Lsyl bwd_lineVec ,e)) (iand (Lsyl bwd_codeVec ,k) ,vb)) ,st)
						(iand (iand ,(line d 'anl) ,(line e 'anr)) ,(goes (ih) popped vb `(Lsyl anr ,ok))))))))
		(theorem F bwv_codeFork ((M L As N U V S B class))
			#"((bwv_codeEnv M L As N /\ (sx_isWCode U /\ sx_isWCode V)) /\ (bwv_codeOk M L As N U /\ bwv_codeOk M L As N V)) /\ ((w32_vec B /\ (sx_isWStack S /\ bwv_low S)) /\ bw_ok (sx_wFork U V) S As N = sx_True) -> bwv_runs M L mz B (bwd_code (sx_wFork U V)) S"
			(let* ((u (ty 'anl)) (v (ty 'anr)) (vecs `(iand (Lsyl bwd_codeVec ,u) (Lsyl bwd_codeVec ,v)))
					(ok `(Lsyl bwv_ifYes ,(answer 'bwv_okFork `(sylc sx_isWCode_wFork ,u ,v) (list (is-set u) (is-set v)))))
					(arms `(Lsyl bwv_ifYes (Lsyl anr ,ok))))
				(runs (tr `(sylc bwd_codeFork ,u ,v) `(opsSym (Lsyl (!! bwv_oneOf x) (Lsyl bwv_ifSet ,vecs))))
					`(Lsyl bwv_runsIf (iand (iand (iand ,vecs (iand (La1i bwd_vecNil) ,vb)) ,st)
						(iand (iand ,(goes (ih 'anl) nil-stack labels `(Lsyl anl ,arms)) ,(goes (ih 'anr) nil-stack labels `(Lsyl anr ,arms)))
							(Lsyl bwv_runsEnd (iand (iand ,vb (Lsyl anl ,popped)) (Lsyl anl ,ok)))))))))

		# -- All code

		(def F local bwv_codeAll ((M L As N X class)) wff "bwv_codeEnv M L As N -> bwv_codeOk M L As N X")
		(theorem F bwv_codeAllEq ((M L As N X Y class)) "X = Y -> (bwv_codeAll M L As N X <-> bwv_codeAll M L As N Y)" '(imeq2d bwv_codeOkEq))
		(define in-of '(!! sx_abI w v bwv_codeAllEq))
		(define (earlier p) `(Lmpd anr (Lsyl (!! sx_abE w v bwv_codeAllEq) (Lsyl sx_elOf (Lsyl ,p anl)))))
		(define (member set types ih rule)
			`(sylc ,in-of ,set (exp (!! iald s (!! iald b (exp (Lsyl ,rule (iand (Lsyl (iand (iand anr (Lsyl ,types anl)) ,ih) anl) anr))))))))
		(theorem F bwv_codeEvery ((M L As N X class)) "sx_isWCode X -> bwv_codeAll M L As N X"
			`(Lsyl (!! sx_abE w v bwv_codeAllEq) (!! sx_isWCodeInd p q r
				(ax_mp tru ,(member '(La1i sx_wEnd_set) '(La1i tru) '(La1i tru) 'bwv_codeEnd))
				(exp (exp ,(member `(sylc sx_wThen_set (Lsyl sx_indSet ,(pth 'anl 'anl)) (Lsyl sx_indSet ,(pth 'anl 'anr))) 'anl (earlier 'anr) 'bwv_codeThen)))
				(exp (exp (exp ,(member `(sxn_syl3 sx_wIf_set (Lsyl sx_indSet ,(pth 'anl 'anl 'anl)) (Lsyl sx_indSet ,(pth 'anl 'anl 'anr)) (Lsyl sx_indSet ,(pth 'anl 'anr))) 'anl (earlier 'anr) 'bwv_codeIf))))
				(exp (exp (exp ,(member `(sylc sx_wFork_set (Lsyl sx_indSet ,(pth 'anl 'anl 'anl)) (Lsyl sx_indSet ,(pth 'anl 'anr))) `(iand ,(pth 'anl 'anl 'anl) ,(pth 'anl 'anr))
					`(iand ,(earlier (pth 'anl 'anl 'anr)) ,(earlier 'anr)) 'bwv_codeFork)))))))
		(theorem F pub bwv_codeRuns ((M L As N X S B class))
			#"(bwv_codeEnv M L As N /\ sx_isWCode X) /\ ((w32_vec B /\ (sx_isWStack S /\ bwv_low S)) /\ bw_ok X S As N = sx_True) -> bwv_runs M L mz B (bwd_code X) S"
			(goes `(Lmpd ,(pth 'anl 'anl) (Lsyl bwv_codeEvery ,(pth 'anl 'anr))) st vb (pth 'anr 'anr)))
))
