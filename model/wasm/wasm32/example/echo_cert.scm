(define-library (model wasm wasm32 example echo_cert)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model wasm wasm32 example cert) w32ex-rows)
		(only (model wasm wasm32 example small) w32ex-at w32ex-puts w32ex-ands w32ex-zero-set)
		(only (model wasm wasm32 example vec) w32ex-vecSeq w32ex-vecAt w32ex-lt w32ex-nat)
		(only (model wasm wasm32 example body) w32ex-pairs w32ex-pairEq w32ex-nset w32ex-refl w32ex-transport w32ex-equal)
		(only (model wasm wasm32 example program) w32ex-resultSet)
		(only (model wasm wasm32 example echo_program) echo-code echo-imports echo-else)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (model wasm wasm32 example hi_program) hi-suc hi-bits hi-code)
		(prefix (only (model wasm wasm32 example echo_program) F) echo_program:))
	(export F)
	(begin
		(define F (unit "model/wasm/wasm32/example/echo_cert"))
		(import-unit F echo_program:F)
		(define z w32ex-zero-set)
		(define one (w32ex-nset 1))
		(define zero (w32ex-refl 'mz))
		(define t (w32ex-nset 32))
		(define (seq n)
			(cond ((= n 0) '(! seq_emptySeq seq_univ)) ((= n 1) `(w32ex_oneSeq ,t))
				(else `(mpbi (seq_lenCong ,(hi-suc (- n 1))) (w32ex_consSeq ,t ,(seq (- n 1)))))))
		(define (stack n)
			(cond ((= n 0) 'w32ex_emptyStack) ((= n 1) 'w32ex_i32Stack)
				(else `(hi_grow ,(stack (- n 1)) (ws_lenOf ,(seq (- n 1)))
					(mpbir (xBits (iani (! mEqId u20) ,(hi-suc (- n 1)))) ,(hi-bits n))))))
		(theorem F echo_bodyI ((W K class) (v #"w32_vec W") (k #"pNat K")
				(root #"w32_hasAt W K (w32_jdg (bytes_one mz) echo_code mz mz)") (rows #"w32ex_rows echo_module mz mz W"))
			#"w32_bodyOk echo_module mz mz mz echo_code"
			(let* ((w (w32ex-at 3 1)) (r (w32ex-at 3 2)) (l 'anr) (ri (w32ex-at 4 2)))
				(with-dummies (j) `(iani (iani (iani w32ex_emptyWidths w32ex_emptyWidths) w32ex_emptyWidths) @ ax_mp tru
					,(w32ex-puts `((w (ws_seqSet v)) (r ,z) (l ,z))
						(w32ex-ands
							`(mEqTrd ,r (La1i (Teqcom hi_revNil)))
							`(mEqTrd ,l (La1i (Teqcom (ws_appEmptyR (! seq_emptySeq seq_univ)))))
							(w32ex-transport 'w32ex_vecEq 'v w)
							`(!! xPut i (xSetN k)
								,(w32ex-transport 'congr_w32_hasAt 'root (w32ex-at 4 1) 'anr
									(w32ex-equal 'congr_w32_jdg (w32ex-equal 'congr_bytes_one ri)
										(w32ex-refl 'echo_code) zero ri)))
							(w32ex-transport 'congr_w32ex_rows 'rows (w32ex-refl 'echo_module) l r w)))))))

		(define module (w32ex-refl 'echo_module))
		(define result (w32ex-refl '(bytes_one u20)))
		(define (vs xs) `(ws_seqSet ,(w32ex-vecSeq xs)))
		(theorem F echo_loadEffect ((B class))
			#"w32_effect echo_module mz B (w32_load u20 u4 mz u10 mz) (bytes_one u20) (bytes_one u20)"
			(let* ((at (lambda (i) (w32ex-at 4 i))) (idx (lambda (i) (w32ex-at 5 i))))
				(with-dummies (d)
					`(iani (iani w32ex_i32Stack w32ex_i32Stack) @ orl @ orl @ orl @ orr @ iani
						(ax_mp tru @ !! xPut l ,one @ !! xPut h ,one @ iand
							,(w32ex-transport 'congr_w32_memLimits 'echo_limits module 'anlr 'anr)
							,(w32ex-transport 'congr_w32_limitsOk 'hi_limitOk 'anlr 'anr))
						(orr @ ax_mp tru ,(w32ex-puts `((t ,t) (k ,(w32ex-nset 4)) (o ,(w32ex-nset 16)) (a ,z))
							(w32ex-ands
								(w32ex-transport 'xBits (hi-bits 16) (w32ex-refl 'u20) 'anlr)
								(w32ex-transport 'xBits 'w32ex_bitsZero (w32ex-refl 'u20) 'anr)
								`(mtd (La1i i32_align) (bi1d (bitrd (Lsyl word_ltCongL ,(at 2)) (Lsyl ordLtCongR (Lsyl i32_powEq anr)))))
								`(orld @ iand (iand (!! xPut s ,z @ iand
									(opsSym ,(w32ex-equal 'congr_w32_load (idx 1) (idx 2) 'anr (idx 3) (idx 4)))
									,(w32ex-transport 'congr_w32_loadWidth 'i32_loadWidth (idx 1) (idx 2) 'anr)) ,result)
									(opsSym (Lsyl seq_oneCong ,(at 1)))))))))))
		(define outer '(bytes_one mz))
		(define bs `(w32ex_oneSeq ,z))
		(define ds `(w32ex_consSeq ,z ,bs))
		(theorem F echo_blockEq ((P R class))
			#"P = mz /\ R = mz -> (w32_blockType echo_module P R <-> w32_blockType echo_module mz mz)"
			(proof (by congr)))
		(theorem F echo_ifRow ((W H class)
				(yes #"w32_prior W H (seq_cons mz (bytes_one mz)) hi_code mz mz")
				(no #"w32_prior W H (seq_cons mz (bytes_one mz)) echo_else mz mz")
				(tail #"w32_prior W H (bytes_one mz) mz mz mz"))
			#"w32_suffixOk echo_module mz mz W H (bytes_one mz) echo_if mz (bytes_one u20) mz"
			(let* ((idx (lambda (n) (w32ex-at 8 n))) (p (idx 1)) (r (idx 2)) (n (idx 3)) (u (idx 4)) (k (idx 5)) (q (idx 6))
					(w (w32ex-refl 'W)) (h (w32ex-refl 'H)) (b (w32ex-refl outer)) (hit (lambda (n) (w32ex-at 9 n)))
					(rev (lambda (e) `(mEqTrd (Lsyl ws_revEq ,e) (La1i hi_revNil)))))
				(with-dummies (tt ii nn uu kk)
					`(orr @ ax_mp tru ,(w32ex-puts `((p ,z) (r ,z) (n ,w32ex-resultSet) (u ,z) (k ,z) (q ,z) (c ,(vs hi-code)) (y (xSetP ,z ,z)))
						(w32ex-ands `(mEqTrd anr (opsSym ,(w32ex-pairEq p r)))
							(w32ex-transport 'echo_blockEq '(iani w32ex_emptySig (orl (iani mEqId (orl mEqId)))) p r)
							`(mEqTrd ,u (opsSym ,(rev r)))
							(w32ex-transport 'congr_w32_prior 'yes w h (w32ex-equal 'congr_seq_cons q b) 'anlr (rev p) u)
							(w32ex-transport 'congr_w32_pop `(w32ex_popAll (w32ex_vecOf ,(seq 1)) w32ex_i32Stack) result n k)
							(w32ex-transport 'congr_w32_prior 'tail w h b zero
								`(mEqTrd (sylc ws_appEq ,u ,k) (La1i (ws_appEmptyR (! seq_emptySeq seq_univ)))) zero)
							`(orrd @ !! xPut d ,(vs echo-else)
								,(w32ex-ands
									`(opsSym ,(w32ex-pairEq (w32ex-refl 'u2) (w32ex-refl 'u4) 'anlr (hit 7) 'anr))
									`(mEqTrd ,(hit 6) (opsSym ,(hit 4)))
									`(mEqTrd ,(hit 3) (opsSym (mEqTrd ,(w32ex-equal 'congr_seq_cons (w32ex-refl 'u20) (rev (hit 1)))
										(La1i (w32ex_consOne ,t)))))
									(w32ex-transport 'congr_w32_prior 'no w h (w32ex-equal 'congr_seq_cons (hit 6) b) 'anr (rev (hit 1)) (hit 4))))))))))

		# The arms share the final call row (1). Row 9 uses both arms (6,7)
		# and the empty outer suffix (8); the root is the last row (15).
		(def F local echo_rows () class
			(string-append
			#"(seq_cons (w32_jdg (seq_cons mz (bytes_one mz)) mz mz mz) "
			#"(seq_cons (w32_jdg (seq_cons mz (bytes_one mz)) hi_exitCode (bytes_one u20) mz) "
			#"(seq_cons (w32_jdg (seq_cons mz (bytes_one mz)) hi_calls (seq_cons u20 (seq_cons u20 (seq_cons u20 (bytes_one u20)))) mz) "
			#"(seq_cons (w32_jdg (seq_cons mz (bytes_one mz)) (seq_cons (w32_const u20 u10) hi_calls) (seq_cons u20 (seq_cons u20 (bytes_one u20))) mz) "
			#"(seq_cons (w32_jdg (seq_cons mz (bytes_one mz)) (seq_cons (w32_const u20 u1) (seq_cons (w32_const u20 u10) hi_calls)) (seq_cons u20 (bytes_one u20)) mz) "
			#"(seq_cons (w32_jdg (seq_cons mz (bytes_one mz)) (seq_cons (w32_const u20 mz) (seq_cons (w32_const u20 u1) (seq_cons (w32_const u20 u10) hi_calls))) (bytes_one u20) mz) "
			#"(seq_cons (w32_jdg (seq_cons mz (bytes_one mz)) hi_code mz mz) "
			#"(seq_cons (w32_jdg (seq_cons mz (bytes_one mz)) echo_else mz mz) "
			#"(seq_cons (w32_jdg (bytes_one mz) mz mz mz) "
			#"(seq_cons (w32_jdg (bytes_one mz) (seq_cons echo_if mz) (bytes_one u20) mz) "
			#"(seq_cons (w32_jdg (bytes_one mz) echo_test (bytes_one u20) mz) "
			#"(seq_cons (w32_jdg (bytes_one mz) (seq_cons (w32_call u2) echo_test) (seq_cons u20 (seq_cons u20 (seq_cons u20 (bytes_one u20)))) mz) "
			#"(seq_cons (w32_jdg (bytes_one mz) (seq_cons (w32_const u20 u10) (seq_cons (w32_call u2) echo_test)) (seq_cons u20 (seq_cons u20 (bytes_one u20))) mz) "
			#"(seq_cons (w32_jdg (bytes_one mz) (seq_cons (w32_const u20 u1) (seq_cons (w32_const u20 u10) (seq_cons (w32_call u2) echo_test))) (seq_cons u20 (bytes_one u20)) mz) "
			#"(seq_cons (w32_jdg (bytes_one mz) (seq_cons (w32_const u20 mz) (seq_cons (w32_const u20 u1) (seq_cons (w32_const u20 u10) (seq_cons (w32_call u2) echo_test)))) (bytes_one u20) mz) "
			#"(seq_cons (w32_jdg (bytes_one mz) echo_code mz mz) "
			#"mz))))))))))))))))"))
		(define indices (iota 0 1 16))
		(define depths '(0 1 4 3 2 1 0 0 0 1 1 4 3 2 1 0))
		(define (ins i) (cond ((< i 7) (drop hi-code (- 6 i))) ((= i 7) echo-else) (else (drop echo-code (- 15 i)))))
		(define (ctx i) (if (< i 8) ds bs))
		(define (ss n) `(ws_seqSet ,(seq n)))
		(define rows (map (lambda (i) (w32ex-pairs `(ws_seqSet ,(ctx i)) (vs (ins i)) (ss (list-ref depths i)) z)) indices))
		# Reuse the row sethood certificates across all table lookups.
		(theorem F echo_rowSet0 () #"xSet (w32_jdg (seq_cons mz (bytes_one mz)) mz mz mz)" (list-ref rows 0))
		(theorem F echo_rowSet1 () #"xSet (w32_jdg (seq_cons mz (bytes_one mz)) hi_exitCode (bytes_one u20) mz)" (list-ref rows 1))
		(theorem F echo_rowSet2 () #"xSet (w32_jdg (seq_cons mz (bytes_one mz)) hi_calls (seq_cons u20 (seq_cons u20 (seq_cons u20 (bytes_one u20)))) mz)" (list-ref rows 2))
		(theorem F echo_rowSet3 () #"xSet (w32_jdg (seq_cons mz (bytes_one mz)) (seq_cons (w32_const u20 u10) hi_calls) (seq_cons u20 (seq_cons u20 (bytes_one u20))) mz)" (list-ref rows 3))
		(theorem F echo_rowSet4 () #"xSet (w32_jdg (seq_cons mz (bytes_one mz)) (seq_cons (w32_const u20 u1) (seq_cons (w32_const u20 u10) hi_calls)) (seq_cons u20 (bytes_one u20)) mz)" (list-ref rows 4))
		(theorem F echo_rowSet5 () #"xSet (w32_jdg (seq_cons mz (bytes_one mz)) (seq_cons (w32_const u20 mz) (seq_cons (w32_const u20 u1) (seq_cons (w32_const u20 u10) hi_calls))) (bytes_one u20) mz)" (list-ref rows 5))
		(theorem F echo_rowSet6 () #"xSet (w32_jdg (seq_cons mz (bytes_one mz)) hi_code mz mz)" (list-ref rows 6))
		(theorem F echo_rowSet7 () #"xSet (w32_jdg (seq_cons mz (bytes_one mz)) echo_else mz mz)" (list-ref rows 7))
		(theorem F echo_rowSet8 () #"xSet (w32_jdg (bytes_one mz) mz mz mz)" (list-ref rows 8))
		(theorem F echo_rowSet9 () #"xSet (w32_jdg (bytes_one mz) (seq_cons echo_if mz) (bytes_one u20) mz)" (list-ref rows 9))
		(theorem F echo_rowSet10 () #"xSet (w32_jdg (bytes_one mz) echo_test (bytes_one u20) mz)" (list-ref rows 10))
		(theorem F echo_rowSet11 () #"xSet (w32_jdg (bytes_one mz) (seq_cons (w32_call u2) echo_test) (seq_cons u20 (seq_cons u20 (seq_cons u20 (bytes_one u20)))) mz)" (list-ref rows 11))
		(theorem F echo_rowSet12 () #"xSet (w32_jdg (bytes_one mz) (seq_cons (w32_const u20 u10) (seq_cons (w32_call u2) echo_test)) (seq_cons u20 (seq_cons u20 (bytes_one u20))) mz)" (list-ref rows 12))
		(theorem F echo_rowSet13 () #"xSet (w32_jdg (bytes_one mz) (seq_cons (w32_const u20 u1) (seq_cons (w32_const u20 u10) (seq_cons (w32_call u2) echo_test))) (seq_cons u20 (bytes_one u20)) mz)" (list-ref rows 13))
		(theorem F echo_rowSet14 () #"xSet (w32_jdg (bytes_one mz) (seq_cons (w32_const u20 mz) (seq_cons (w32_const u20 u1) (seq_cons (w32_const u20 u10) (seq_cons (w32_call u2) echo_test)))) (bytes_one u20) mz)" (list-ref rows 14))
		(theorem F echo_rowSet15 () #"xSet (w32_jdg (bytes_one mz) echo_code mz mz)" (list-ref rows 15))
		(define sets '(echo_rowSet0 echo_rowSet1 echo_rowSet2 echo_rowSet3 echo_rowSet4 echo_rowSet5 echo_rowSet6 echo_rowSet7 echo_rowSet8 echo_rowSet9 echo_rowSet10 echo_rowSet11 echo_rowSet12 echo_rowSet13 echo_rowSet14 echo_rowSet15))
		(define table (w32ex-vecSeq sets))
		(define (rowAt i) (w32ex-vecAt sets i))
		(define (prior i j) `(w32ex_priorI ,(w32ex-nat j) ,(w32ex-lt j i) ,(rowAt j)))
		(define (effect i)
			(cond ((= i 1) `(hi_callEffect ,one ,(cadr echo-imports) ,w32ex-resultSet ,z w32ex_bitsOne hi_exitOk echo_exit
					w32ex_i32Stack w32ex_emptyStack (w32ex_revOne ,t) hi_revNil))
				((or (= i 2) (= i 11)) (let ((j (if (= i 2) 0 2)))
					`(hi_callEffect ,(w32ex-nset j) ,(list-ref echo-imports j) (ws_seqSet hi_paramSeq) ,w32ex-resultSet
						,(hi-bits j) hi_ioOk ,(if (= j 0) 'echo_fd 'echo_read) ,(stack 4) w32ex_i32Stack hi_paramRev (w32ex_revOne ,t))))
				((= i 10) 'echo_loadEffect)
				(else `(w32ex_constEffect ,(hi-bits (list-ref '(0 0 0 16 1 0 1 0 0 0 0 0 16 1 0 0) i))))))
		(define (row i)
			(let* ((b `(w32ex_vecOf ,(ctx i))) (n (list-ref depths i)) (xs (ins i)) (c `(w32ex_vecOf ,(w32ex-vecSeq xs))))
				(cond ((or (= i 0) (= i 8)) `(w32ex_endRow ,b w32ex_emptyStack))
					((= i 9) `(!! w32ex_rowI h ,b ,c w32ex_i32Stack w32ex_emptyStack @ orr @ ax_mp tru @ !! xPut h ,(car xs) @ iand
						,(w32ex-transport 'congr_w32_hasAt (w32ex-vecAt xs 0) (w32ex-refl '(seq_cons echo_if mz)) zero 'anr)
						,(w32ex-transport 'congr_w32_suffixOk `(echo_ifRow ,(prior 9 6) ,(prior 9 7) ,(prior 9 8)) module zero zero
							(w32ex-refl 'echo_rows) (w32ex-refl (fold (lambda (v x) `(ms ,v)) 'mz (iota 0 1 i))) (w32ex-refl outer) 'anr
							'(La1i (w32ex_dropCons (! seq_emptySeq seq_univ))) result zero)))
					(else (let* ((all (or (< i 3) (= i 10) (= i 11))) (out (if (= i 1) 0 1)) (v `(w32ex_vecOf ,(seq n))))
						`(w32ex_effectRow ,b ,c ,(stack n) w32ex_emptyStack ,(car xs) ,(w32ex-vecAt xs 0) ,(effect i)
							,(ss (if all n 0)) ,(ss out) ,(ss (if all 0 n))
							,(if all `(w32ex_popAll ,v ,(stack n)) `(hi_popNone ,(stack n) ,v))
							(w32ex_next (w32ex_dropCons ,(w32ex-vecSeq (cdr xs)))
								,(if (or all (= n 0)) `(ws_appEmptyR ,(seq out)) 'hi_pushOne) ,(prior i (if (= i 7) 1 (- i 1))))))))))
		(theorem F echo_checks ((i j set)) #"bytes_at echo_rows i j -> w32_rowOk echo_module mz mz echo_rows i j"
			(w32ex-rows table (map rowAt indices) (map row indices)))
		(theorem F pub echo_body () #"w32_bodyOk echo_module mz mz mz echo_code"
			`(! echo_bodyI echo_rows ,(fold (lambda (v x) `(ms ,v)) 'mz (iota 0 1 15)) (w32ex_vecOf ,table)
				,(w32ex-nat 15) ,(rowAt 15) (!! ax_gen i @ !! ax_gen j echo_checks)))))
