(define-library (model wasm wasm32 example execute)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (model wasm wasm32 example small) w32ex-at w32ex-puts w32ex-ands w32ex-zero-set)
		(only (model wasm wasm32 example body) w32ex-pairs w32ex-pairEq w32ex-refl w32ex-transport w32ex-equal w32ex-nset)
		(only (model wasm wasm32 example program) w32ex-fset)
		(only (model wasm wasm32 example edge) w32ex-bootSet w32ex-elementsSet w32ex-dataSet w32ex-runSet w32ex-step)
		(prefix (only (model wasm wasm32 example boot) F) boot:)
		(prefix (only (model wasm wasm32 example trace) F) trace:))
	(export F w32ex-fetchWits w32ex-fetchEq)
	(begin
		(define F (unit "model/wasm/wasm32/example/execute"))
		(import-unit F boot:F)
		(import-unit F trace:F)
		(def F w32ex_here ((M A class)) wff
			#"w32ex_reach (wasm32_starts M mz w32ex_query) (w32_steps M mz) A")
		(define z w32ex-zero-set)
		(define zero (w32ex-refl 'mz))
		(theorem F pub w32ex_silent ((M A B class) (a #"xSet A") (b #"xSet B")
				(run #"w32ex_here M A") (step #"w32_step M mz A mz B")) #"w32ex_here M B"
			`(w32ex_reachStep a b run (w32ex_edge a ,z b step)))
		(theorem F pub w32ex_finish ((M A E class) (a #"xSet A") (e #"xSet E") (ne #"~ E = mz")
				(run #"w32ex_here M A") (step #"w32_step M mz A E mz"))
			#"pr E mz e. wasm32_traces M mz mz w32ex_query"
			`(w32ex_reachFinish a e ne run (w32ex_edge a e ,z step)))
		(theorem F pub w32ex_ready ((C P B class) (c #"xSet C") (lim #"w32_limitsOk P P")
				(b #"xSet B") (size #"B = seq_rep mz (pMul P u10000)")
				(body #"w32_bodyOk (w32ex_single C P) mz (bytes_one u20) mz C"))
			#"w32ex_here (w32ex_single C P) (w32ex_run (w32_store B mz mz) C mz)"
			(let* ((pn '(ax_mp lim (Lsyl anl anll))) (ps `(xSetN ,pn))
					(s (w32ex-pairs 'b z z)) (es (w32ex-elementsSet s z)) (ds (w32ex-dataSet s)) (init (w32ex-bootSet z))
					(fields `((xOneSet ,(w32ex-fset 'c)) ,z (xSetP ,ps ,ps) ,z ,z)))
				`(w32ex_silent ,ds ,(w32ex-runSet s 'c z)
					(w32ex_silent ,es ,ds
						(w32ex_silent ,init ,es
							(w32ex_reachZero ,init (w32ex_start (w32ex_singleValid c lim body)
								(w32ex_singleLinked c ,pn) (w32ex_singleRequest c ,pn)))
							(w32ex_begin ,@fields ,s (w32ex_alloc c lim b size)))
						(w32ex_advance ,s))
					(w32ex_enter ,@fields ,s c (w32ex_atZero ,(w32ex-fset 'c))))))
		(define F (congr-lemmas F '((w32_fetch 8 #t) (w32_val 2 #f) (w32_numAt 4 #t) (w32_numResult 5 #t))))
		(define F (congr-lemmas F '((w32_fits 3 #t) (w32_takeTyped 3 #t) (w32_loadRun 5 #t))))
		(theorem F w32ex_consEq ((A B C D class)) #"A = B /\ C = D -> seq_cons A C = seq_cons B D" (proof (by congr)))
		(theorem F w32ex_writeEq ((A B C D E G H I class)) #"A = B /\ (C = D /\ (E = G /\ H = I)) -> seq_write A C E H = seq_write B D G I" (proof (by congr)))
		(theorem F w32ex_bytesEq ((A B C D class)) #"A = B /\ C = D -> (bytes_seq A C <-> bytes_seq B D)" (proof (by congr)))
		(theorem F pub w32ex_fetch ((I G K V L B R N class) (ins #"xSet I") (k #"seq_of K N seq_univ"))
			#"w32_fetch (w32_run G (seq_cons I K) V L B R) I G K V L B R"
			`(ax_mp tru @ !! xPut c (ws_seqSet (w32ex_consSeq ins k))
				,(w32ex-ands
					`(opsSym ,(w32ex-equal 'congr_w32_run (w32ex-refl 'G) 'anr (w32ex-refl 'V)
						(w32ex-refl 'L) (w32ex-refl 'B) (w32ex-refl 'R)))
					(w32ex-transport 'congr_w32_hasAt '(w32ex_consHead ins k) 'anr zero (w32ex-refl 'I))
					'(opsSym (mEqTrd (Lsyl congr_seq_drop (iand anr (La1i (! mEqId u1)))) (La1i (w32ex_dropCons k)))))))
		(theorem F w32ex_dropZero ((S N V class) (h #"seq_of S N V")) #"seq_drop S mz = S"
			'(Teqcom @ mEqTr (Teqcom (seq_takeDrop h pZeroNat (seq_nat h) (Tadd01 (seq_nat h)))) @ mEqTr
				(ws_catEq ws_takeZero (Teqcom ws_lenEmpty) mEqId)
				(ws_appEmptyL (seq_dropSeq h pZeroNat (seq_nat h) (Tadd01 (seq_nat h))))))
		(define (w32ex-fetchWits i g k v l b r) (zip (lambda (x y) (list x y)) '(i g k v l b r) (list i g k v l b r)))
		(define (w32ex-fetchEq depth state ins k)
			(apply w32ex-transport (append (list 'congr_w32_fetch `(w32ex_fetch ,ins ,k) (w32ex-refl state))
				(map (lambda (j) (w32ex-at depth j)) (iota 1 1 8)))))
		(theorem F w32ex_literal ((V X class) (bits #"yb_bits u20 X"))
			#"w32_numResult (w32_const u20 X) V mz u20 X"
			(with-dummies (o n x y) '(iani (iani (orl mEqId) bits) (orl (orl (iani mEqId mEqId))))))
		(theorem F pub w32ex_const ((M G K V L B R N U X class)
				(sg #"xSet G") (sk #"seq_of K N seq_univ") (sv #"seq_of V U seq_univ")
				(sl #"xSet L") (sb #"xSet B") (sr #"xSet R") (bits #"yb_bits u20 X"))
			#"w32_step M mz (w32_run G (seq_cons (w32_const u20 X) K) V L B R) mz (w32_run G K (seq_cons (w32_val u20 X) V) L B R)"
			(let* ((t (w32ex-nset 32)) (x '(xSetN (ax_mp bits (Lsyl anl anr)))) (ins (w32ex-pairs z z t x))
					(ws (w32ex-fetchWits ins 'sg '(ws_seqSet sk) '(ws_seqSet sv) 'sl 'sb 'sr))
					(idx (lambda (j) (w32ex-at 10 j))))
				(with-dummies (o x1 y)
					(w32ex-step 1 `(xPairNe ,z)
						`(ax_mp tru ,(w32ex-puts ws
							`(iand ,(w32ex-fetchEq 7 '(w32_run G (seq_cons (w32_const u20 X) K) V L B R) ins 'sk)
								(orld @ !! xPut c ,z @ !! xPut n ,t @ !! xPut x ,x
									,(w32ex-ands
										(w32ex-transport 'congr_w32_numResult '(w32ex_literal bits) (idx 1) (idx 4) (idx 8) 'anlr 'anr)
										zero `(opsSym ,(w32ex-equal 'congr_w32_run (idx 2) (idx 3)
											(w32ex-equal 'w32ex_consEq (w32ex-pairEq 'anlr 'anr)
												`(mEqTrd ,(w32ex-equal 'congr_seq_drop (idx 4) (idx 8)) (La1i (w32ex_dropZero sv))))
											(idx 5) (idx 6) (idx 7))))))))))))))
