(define-library (model wasm wasm32 example ind_admit)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model wasm wasm32 example small) w32ex-at w32ex-puts w32ex-ands w32ex-zero-set w32ex-up w32ex-all)
		(only (model wasm wasm32 example vec) w32ex-vecSeq w32ex-vecAt w32ex-lt w32ex-nat)
		(only (model wasm wasm32 example body) w32ex-pairs w32ex-pairEq w32ex-nset w32ex-refl w32ex-transport w32ex-equal)
		(only (model wasm wasm32 example program) w32ex-resultSet w32ex-programEq w32ex-sigSet)
		(only (model wasm wasm32 example cert) w32ex-rows)
		(only (model wasm wasm32 example loop_cert) loop-target)
		(only (model wasm wasm32 example ind_program) ind-tail ind-code ind-funcs ind-fields ind-args ind-box ind-table ind-segment ind-second)
		(prefix (only (model wasm wasm32 example ind_program) F) program:))
	(export F)
	(begin
		(define F (unit "model/wasm/wasm32/example/ind_admit"))
		(import-unit F program:F)
		(define z w32ex-zero-set)
		(define one (w32ex-nset 1))
		(define t (w32ex-nset 32))
		(define zero (w32ex-refl 'mz))
		(define width (w32ex-refl 'u20))
		(define module (w32ex-refl 'w32ex_indModule))
		(define result (w32ex-refl '(bytes_one u20)))
		(define outer '(bytes_one (bytes_one u20)))
		(define (vs xs) `(ws_seqSet ,(w32ex-vecSeq xs)))
		(theorem F pub w32ex_indEffect ()
			#"w32_callEffect w32ex_indModule (w32_returnCallIndirect mz) mz (bytes_one u20) (bytes_one u20)"
			(let* ((j (w32ex-at 3 1)) (p (w32ex-at 3 2)) (y (w32ex-pairEq p 'anr))
					(rev `(mEqTrd (Lsyl ws_revEq ,p) (La1i w32ex_revNil))))
				(with-dummies (f)
					`(ax_mp tru ,(w32ex-puts `((j ,z) (p ,z) (r ,w32ex-resultSet))
						(w32ex-ands
							(w32ex-transport 'xBits 'w32ex_bitsZero width j)
							(w32ex-transport 'congr_w32_sigOk 'w32ex_signature y)
							`(opsSym (mEqTrd (Lsyl ws_revEq anr) (La1i (w32ex_revOne ,t))))
							`(orrd ,(w32ex-ands
								`(orrd (iand (opsSym ,(w32ex-pairEq (w32ex-refl 'u4) (w32ex-refl '(ms u2)) j)) ,zero))
								`(!! xPut n ,one @ iand
									,(w32ex-transport 'congr_w32_tableSize 'w32ex_indSize module 'anr)
									,(w32ex-transport 'xBits 'w32ex_bitsOne width 'anr))
								(w32ex-transport 'congr_w32_typeAt 'w32ex_indType module j y)
								`(opsSym (mEqTrd ,(w32ex-equal 'congr_seq_cons width rev) (La1i (w32ex_consOne ,t))))))))))))
		(theorem F w32ex_indTransfer ((W H class)
				(p #"w32_prior W H (bytes_one (bytes_one u20)) mz (bytes_one u20) (bytes_one u20)"))
			#"w32_suffixOk w32ex_indModule mz (bytes_one u20) W H (bytes_one (bytes_one u20)) (w32_returnCallIndirect mz) mz (bytes_one u20) (bytes_one u20)"
			(with-dummies (d j pp kk dd)
				`(orl @ orr @ iani
					(orl @ orr @ ax_mp tru @ !! xPut n ,w32ex-resultSet @ !! xPut k ,z @ iand
						,(w32ex-transport 'congr_w32_pop `(w32ex_popAll (w32ex_vecOf (w32ex_oneSeq ,t)) w32ex_i32Stack) result 'anlr 'anr)
						(orld @ orrd ,(w32ex-transport 'congr_w32_callEffect 'w32ex_indEffect module
							(w32ex-refl '(w32_returnCallIndirect mz)) zero 'anlr result)))
					(ax_mp tru @ !! xPut u ,w32ex-resultSet @ iand
						,(w32ex-transport 'w32ex_stackEq 'w32ex_i32Stack 'anr)
						,(w32ex-transport 'congr_w32_prior 'p (w32ex-refl 'W) (w32ex-refl 'H) (w32ex-refl outer) zero 'anr result)))))

		# Row 0 is shared by the target literal (1) and the transfer (2).
		# The caller literal (3) supplies the i32 selector required by row 2.
		(def F local w32ex_indRows () class
			(string-append
			#"(seq_cons (w32_jdg (bytes_one (bytes_one u20)) mz (bytes_one u20) (bytes_one u20)) "
			#"(seq_cons (w32_jdg (bytes_one (bytes_one u20)) w32ex_target mz (bytes_one u20)) "
			#"(seq_cons (w32_jdg (bytes_one (bytes_one u20)) w32ex_indTail (bytes_one u20) (bytes_one u20)) "
			#"(seq_cons (w32_jdg (bytes_one (bytes_one u20)) w32ex_indCode mz (bytes_one u20)) mz))))"))
		(define labels `(w32ex_oneSeq ,w32ex-resultSet))
		(define b `(w32ex_vecOf ,labels))
		(define (row xs a) (w32ex-pairs `(ws_seqSet ,labels) (vs xs) `(w32ex_stackSet ,a) w32ex-resultSet))
		(define rows (list (row '() 'w32ex_i32Stack) (row loop-target 'w32ex_emptyStack)
			(row ind-tail 'w32ex_i32Stack) (row ind-code 'w32ex_emptyStack)))
		(define (rowAt i) (w32ex-vecAt rows i))
		(define table (w32ex-vecSeq rows))
		(define (prior i j) `(w32ex_priorI ,(w32ex-nat j) ,(w32ex-lt j i) ,(rowAt j)))
		(define (literal i xs bits)
			`(w32ex_effectRow ,b (w32ex_vecOf ,(w32ex-vecSeq xs)) w32ex_emptyStack w32ex_i32Stack
				,(car xs) ,(w32ex-vecAt xs 0) (w32ex_constEffect ,bits) ,z ,w32ex-resultSet ,z
				(w32ex_popNone w32ex_emptyStack) (w32ex_next (w32ex_dropCons ,(w32ex-vecSeq (cdr xs)))
					(ws_appEmptyR (w32ex_oneSeq ,t)) ,(prior i (- i 1)))))
		(define transfer
			`(!! w32ex_rowI h ,b (w32ex_vecOf ,(w32ex-vecSeq ind-tail)) w32ex_i32Stack w32ex_i32Stack
				@ orr @ ax_mp tru @ !! xPut h ,(car ind-tail) @ iand
				,(w32ex-transport 'congr_w32_hasAt (w32ex-vecAt ind-tail 0) (w32ex-refl 'w32ex_indTail) zero 'anr)
				,(w32ex-transport 'congr_w32_suffixOk `(w32ex_indTransfer ,(prior 2 0)) module zero result
					(w32ex-refl 'w32ex_indRows) (w32ex-refl '(ms (ms mz))) (w32ex-refl outer) 'anr
					'(La1i (w32ex_dropCons (! seq_emptySeq seq_univ))) result result)))
		(theorem F w32ex_indChecks ((i j set)) #"bytes_at w32ex_indRows i j -> w32_rowOk w32ex_indModule mz (bytes_one u20) w32ex_indRows i j"
			(w32ex-rows table (map rowAt '(0 1 2 3)) (list `(w32ex_endRow ,b w32ex_i32Stack)
				(literal 1 loop-target 'w32ex_bitsOne) transfer (literal 3 ind-code 'w32ex_bitsZero))))
		(define (root i)
			`(w32ex_bodyI w32ex_i32Widths (w32ex_vecOf ,table) ,(w32ex-nat i) ,(rowAt i)
				(!! ax_gen i @ !! ax_gen j w32ex_indChecks)))
		(theorem F pub w32ex_indTargetBody () #"w32_bodyOk w32ex_indModule mz (bytes_one u20) mz w32ex_target" (root 1))
		(theorem F pub w32ex_indBody () #"w32_bodyOk w32ex_indModule mz (bytes_one u20) mz w32ex_indCode" (root 3))

		(define seq (w32ex-vecSeq ind-funcs))
		(define first (w32ex-vecAt ind-funcs 0))
		(define code `(ws_seqSet ,(w32ex-vecSeq ind-code)))
		(define (both prove)
			`(Lmpd (Lsyl anl (seq_bound ,seq))
				,(fold (lambda (rest i)
					(let ((hit `(Lmpd anr (Lsyl (w32ex_atUnique ,seq ,(w32ex-vecAt ind-funcs i)) anl))))
						`(w32ex_caseStep ,(w32ex-nat i) (exp ,(prove i hit)) ,rest)))
					'(La1i (absurd bytes_noZeroIndex)) '(0 1))))
		(define (function-ok i hit)
			(let* ((j (w32ex-at 5 1)) (p (w32ex-at 5 2)) (r (w32ex-at 5 3))
					(c (if (= i 0) code `(ws_seqSet ,(w32ex-vecSeq loop-target))))
					(body (if (= i 0) 'w32ex_indBody 'w32ex_indTargetBody)))
				(w32ex-puts `((j ,z) (p ,z) (r ,w32ex-resultSet) (l ,z) (c ,c))
					(w32ex-ands `(mEqTrd (Lsyl ,hit ,(w32ex-up 5)) (opsSym ,(w32ex-pairEq (w32ex-refl 'u1) j 'anlr 'anr)))
						(w32ex-transport 'xBits 'w32ex_bitsZero (w32ex-refl 'u20) j)
						(w32ex-transport 'congr_w32_hasAt `(w32ex_atZero ,w32ex-sigSet)
							(w32ex-refl '(bytes_one (w32_sig mz (bytes_one u20)))) j (w32ex-pairEq p r))
						(w32ex-transport 'congr_w32_bodyOk body (w32ex-refl 'w32ex_indModule) p r 'anlr 'anr)))))
		(theorem F w32ex_indFunctions () #"w32_funcsOk w32ex_indModule (bytes_one (w32_sig mz (bytes_one u20))) w32ex_indFuncs"
			(with-dummies (m n y)
				`(ax_mp tru @ !! xPut a ,z @ !! xPut b (ws_seqSet ,seq)
					,(w32ex-ands `(opsSym (mEqTrd (sylc ws_appEq anlr anr) (La1i (ws_appEmptyL ,seq))))
						'(Lsyl w32ex_emptyListEq anlr)
						(w32ex-transport 'congr_w32_list `(w32ex_listOf ,seq (mpbir (xBits (iani (! mEqId u20)
							(Teqtr (Tsuceq (Teqcom Tb10)) w32ex_msOne))) w32ex_bitsTwo)) 'anr)
						(w32ex-all '(i f) '(Lsyl w32ex_emptyAt anlr))
						(w32ex-all '(i f) `(exp @ Lsyl ,(both function-ok) (mpbid (Lsyl seq_edgeCong anlr) anr)))))))
		(theorem F w32ex_indElem ((V class)) #"V = w32_some u1 -> w32_elemOk w32ex_indFuncs V"
			`(orrd @ !! xPut i ,one @ !! xPut f ,(cadr ind-funcs)
				,(w32ex-ands `(mEqTrd anll (opsSym ,(w32ex-pairEq zero 'anlr)))
					(w32ex-transport 'xBits 'w32ex_bitsOne width 'anlr)
					(w32ex-transport 'congr_w32_hasAt ind-second (w32ex-refl 'w32ex_indFuncs) 'anlr 'anr))))
		(theorem F w32ex_indElemsOk () #"w32_elemsOk (w32_some u1) w32ex_indFuncs w32ex_indElems"
			`(iani (iani (w32ex_listOf (w32ex_oneSeq ,ind-segment) w32ex_bitsOne) (orr (xPairNe ,z))) @
				!! ax_gen i @ !! ax_gen s @ !! xPut a ,z @ !! xPut p ,ind-table
				,(w32ex-ands
					'(mEqTrd (Lsyl anr (Lsyl (bi1i bytes_oneAt) anll)) (opsSym (sylc xPairEq anlr anr)))
					(w32ex-transport 'xBits 'w32ex_bitsZero width 'anlr)
					(w32ex-transport 'congr_w32_list `(w32ex_listOf (w32ex_oneSeq ,ind-box) w32ex_bitsOne) 'anr)
					(w32ex-all '(j v) '(exp @ Lsyl w32ex_indElem @ Lsyl anr @ Lsyl (bi1i bytes_oneAt)
						(mpbid (Lsyl seq_edgeCong anlr) anr))))))
		(theorem F pub w32ex_indValid () #"wasm32_valid w32ex_indModule"
			(with-dummies (l h)
				`(w32ex_valid ,@ind-args ,(car ind-funcs) ,first w32ex_indFunctions
					(iani (orr @ ax_mp tru @ !! xPut n ,one @ iand (opsSym ,(w32ex-pairEq zero 'anr))
						,(w32ex-transport 'xBits 'w32ex_bitsOne width 'anr)) (orl mEqId))
					(w32ex_emptyGlobals mEqId) w32ex_indElemsOk)))
		(theorem F w32ex_indNoImport ((F I A B J class) (P wff)) #"F = w32ex_indFuncs -> w32_hasAt F I (w32_import A B J) -> P"
			`(Lcom12 @ !! eex k @ !! eex v @ exp @ Lmpd (Lsyl anlr anl) @ Lsyl
				,(both (lambda (i hit) `(exp @ xTag ,z ,one
					(xLtNe pZeroNat (mpbir (ordLtCongR Tb10) (ordLtSuccSelf pZeroNat))) anr (Lsyl ,hit anl))))
				(mpbid (Lsyl seq_edgeCong anr) (Lsyl anr anl))))
		(theorem F pub w32ex_indLinked () #"w32_linked w32ex_indModule mz"
			(with-dummies (v)
				`(ax_mp tru ,(w32ex-puts ind-fields `(iand ,(w32ex-programEq 9)
					,(w32ex-all '(i a b j) `(Lsyl w32ex_indNoImport ,(w32ex-at 9 2))))))))
		(theorem F pub w32ex_indRequest () #"w32_requestOk w32ex_indModule w32ex_query"
			`(w32ex_request ,@ind-args ,code ,first))))
