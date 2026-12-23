(define-library (model wasm wasm32 example loop_cert)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (logic word lia) lia-nat)
		(only (model wasm wasm32 example small) w32ex-at w32ex-puts w32ex-ands w32ex-zero-set)
		(only (model wasm wasm32 example vec) w32ex-vecSeq w32ex-vecAt w32ex-lt w32ex-nat)
		(only (model wasm wasm32 example body) w32ex-pairs w32ex-pairEq w32ex-nset w32ex-refl w32ex-transport w32ex-equal)
		(only (model wasm wasm32 example program) w32ex-resultSet w32ex-programEq w32ex-fields w32ex-fset)
		(only (model wasm wasm32 example cert) w32ex-rows)
		(prefix (only (model wasm wasm32 example direct) F) direct:)
		(prefix (only (model wasm wasm32 example stack) F) stack:))
	(export F loop-code loop-cycle loop-tail loop-target loop-funcs loop-fields loop-flag)
	(begin
		(define F (unit "model/wasm/wasm32/example/loop_cert"))
		(import-unit F direct:F)
		(import-unit F stack:F)
		(def F w32ex_cycle () class
			#"seq_cons (w32_globalGet mz) (seq_cons (w32_const u20 mz) (seq_cons (w32_globalSet mz) (seq_cons (w32_brIf mz) mz)))")
		(def F w32ex_tail () class
			#"seq_cons (w32_returnCall u1) mz")
		(def F w32ex_loopCode () class
			#"seq_cons (w32_loop (w32_sig mz mz) w32ex_cycle) w32ex_tail")
		(def F w32ex_target () class
			#"seq_cons (w32_const u20 u1) mz")
		(def F w32ex_loopFuncs () class
			#"seq_cons (w32_defined mz mz w32ex_loopCode) (seq_cons (w32_defined mz mz w32ex_target) mz)")
		(def F w32ex_loopModule () class
			#"w32ex_program w32ex_loopFuncs mz mz (bytes_one (w32_global u1 (w32_val u20 u1))) mz")
		(define F (congr-lemmas F '((w32_blockType 3 #t) (w32_loop 2 #f))))
		(define z w32ex-zero-set)
		(define one (w32ex-nset 1))
		(define two (w32ex-nset 2))
		(define t (w32ex-nset 32))
		(define three `(xSetN (pSuccNat ,(lia-nat 2))))
		(define six `(xSetN (gd0 (pSuccNat ,(lia-nat 2)))))
		(define zero (w32ex-refl 'mz))
		(define module (w32ex-refl 'w32ex_loopModule))
		(define result (w32ex-refl '(bytes_one u20)))
		(define (vs sets) `(ws_seqSet ,(w32ex-vecSeq sets)))
		(define loop-cycle (list (w32ex-pairs three `(xSetN (pSuccNat ,(lia-nat 4))) z)
			(w32ex-pairs z z t z) (w32ex-pairs three six z) (w32ex-pairs two six z)))
		(define loop-tail (list (w32ex-pairs (w32ex-nset 4) two one)))
		(define loop-code (cons (w32ex-pairs two three (w32ex-pairs z z) (vs loop-cycle)) loop-tail))
		(define loop-target (list (w32ex-pairs z z t one)))
		(define loop-funcs (map (lambda (xs) (w32ex-fset (vs xs))) (list loop-code loop-target)))
		(define loop-flag (w32ex-pairs one t one))
		(define loop-fields (w32ex-fields (vs loop-funcs) z z `(xOneSet ,loop-flag) z))
		(theorem F pub w32ex_targetAt () #"w32_funcAt w32ex_loopModule u1 (w32_defined mz mz w32ex_target) (w32_sig mz (bytes_one u20))"
			`(w32ex_lookup ,(vs loop-funcs) ,z ,z (xOneSet ,loop-flag) ,z ,(vs loop-target)
				(mpbir (congr_w32_hasAt (iani mEqId (iani Tb10 mEqId))) ,(w32ex-vecAt loop-funcs 1))))

		# Both global effects inspect the declared mutable global in the module.
		(define (global-effect get)
			(let* ((j (w32ex-at 14 1)) (w (w32ex-at 14 2)) (g (w32ex-at 14 7)) (m (w32ex-at 14 12))
					(v 'anlr) (q 'anr) (eq `(opsSym ,(w32ex-pairEq (w32ex-refl '(ms u2))
						(w32ex-refl (if get '(ms u4) '(Tb0 (ms u2)))) j))) (wt `(opsSym (Lsyl congr_bytes_one ,w))))
				`(iani (iani ,(if get 'w32ex_emptyStack 'w32ex_i32Stack) ,(if get 'w32ex_i32Stack 'w32ex_emptyStack)) @
					orl @ orl @ orr @ orr @ ax_mp tru @ !! xPut j ,z @ !! xPut t ,t
					,(w32ex-ands (w32ex-transport 'xBits 'w32ex_bitsZero (w32ex-refl 'u20) 'anlr) '(orld anr)
						`(orrd ,(w32ex-puts (append loop-fields `((m1 ,one) (v (xSetP ,t ,one)) (q ,one)))
							(w32ex-ands `(opsSym ,(apply w32ex-pairEq (map (lambda (i) (w32ex-at 14 i)) (iota 3 1 12)))) `(orrd ,m)
								(w32ex-transport 'congr_w32_hasAt `(w32ex_atZero ,loop-flag) g j (w32ex-pairEq m v))
								(w32ex-ands `(orld ,w) (w32ex-transport 'xBits 'w32ex_bitsOne w q)
									`(mEqTrd ,v (opsSym ,(w32ex-pairEq w q))))
								(if get `(orld ,(w32ex-ands eq zero wt)) `(orrd ,(w32ex-ands eq m wt zero))))))))))
		(theorem F w32ex_flagGet ((B class)) #"w32_effect w32ex_loopModule mz B (w32_globalGet mz) mz (bytes_one u20)"
			(with-dummies (d) (global-effect #t)))
		(theorem F w32ex_flagSet ((B class)) #"w32_effect w32ex_loopModule mz B (w32_globalSet mz) (bytes_one u20) mz"
			(with-dummies (d) (global-effect #f)))
		(define outer '(bytes_one (bytes_one u20)))
		(define labels `(seq_cons mz ,outer))
		(define bs `(w32ex_oneSeq ,w32ex-resultSet))
		(define ds `(w32ex_consSeq ,z ,bs))
		(theorem F w32ex_brEffect () #"w32_effect w32ex_loopModule mz (seq_cons mz (bytes_one (bytes_one u20))) (w32_brIf mz) (bytes_one u20) mz"
			`(iani (iani w32ex_i32Stack w32ex_emptyStack) @ orr @ ax_mp tru @ !! xPut d ,z
				,(w32ex-ands `(opsSym ,(w32ex-pairEq (w32ex-refl 'u2) (w32ex-refl '(Tb0 (ms u2))) 'anr))
					`(iand ,(w32ex-transport 'xBits 'w32ex_bitsZero (w32ex-refl 'u20) 'anr)
						,(w32ex-transport 'congr_w32_hasAt `(w32ex_consHead ,z ,bs) (w32ex-refl labels) 'anr zero))
					`(La1i (Teqcom (w32ex_consOne ,t))))))

		# A tail transfer has no fallthrough requirement on the supplied post-stack.
		(theorem F w32ex_transferRow ((W H class)
				(p #"w32_prior W H (bytes_one (bytes_one u20)) mz (bytes_one u20) (bytes_one u20)"))
			#"w32_suffixOk w32ex_loopModule mz (bytes_one u20) W H (bytes_one (bytes_one u20)) (w32_returnCall u1) mz mz (bytes_one u20)"
			(let ((ins (w32ex-refl '(w32_returnCall u1))))
				(with-dummies (d j pp kk dd)
					`(orl @ orr @ iani
						(orl @ orr @ ax_mp tru @ !! xPut n ,z @ !! xPut k ,z @ iand
							,(w32ex-transport 'congr_w32_pop '(w32ex_popNone w32ex_emptyStack) zero 'anlr 'anr)
							(orld @ orrd ,(w32ex-transport 'congr_w32_callEffect `(w32ex_tailEffect ,(vs loop-target) w32ex_targetAt)
								module ins zero 'anlr result)))
						(ax_mp tru @ !! xPut u ,w32ex-resultSet @ iand
							,(w32ex-transport 'w32ex_stackEq 'w32ex_i32Stack 'anr)
							,(w32ex-transport 'congr_w32_prior 'p (w32ex-refl 'W) (w32ex-refl 'H) (w32ex-refl outer) zero 'anr result))))))
		(theorem F w32ex_loopRow ((W H class)
				(body #"w32_prior W H (seq_cons mz (bytes_one (bytes_one u20))) w32ex_cycle mz mz")
				(tail #"w32_prior W H (bytes_one (bytes_one u20)) w32ex_tail mz (bytes_one u20)"))
			#"w32_suffixOk w32ex_loopModule mz (bytes_one u20) W H (bytes_one (bytes_one u20)) (w32_loop (w32_sig mz mz) w32ex_cycle) w32ex_tail mz (bytes_one u20)"
			(let* ((idx (lambda (n) (w32ex-at 8 n))) (p (idx 1)) (r (idx 2)) (n (idx 3)) (u (idx 4)) (k (idx 5)) (q (idx 6))
					(w (w32ex-refl 'W)) (h (w32ex-refl 'H)) (b (w32ex-refl outer))
					(rev (lambda (e) `(mEqTrd (Lsyl ws_revEq ,e) (La1i w32ex_revNil)))))
				(with-dummies (tt ii nn uu kk dd)
					`(orr @ ax_mp tru ,(w32ex-puts `((p ,z) (r ,z) (n ,z) (u ,z) (k ,z) (q ,z) (c ,(vs loop-cycle)) (y (xSetP ,z ,z)))
						(w32ex-ands `(mEqTrd anr (opsSym ,(w32ex-pairEq p r)))
							(w32ex-transport 'congr_w32_blockType '(iani w32ex_emptySig (orl (iani mEqId (orl mEqId)))) module p r)
							`(mEqTrd ,u (opsSym ,(rev r)))
							(w32ex-transport 'congr_w32_prior 'body w h (w32ex-equal 'congr_seq_cons q b) 'anlr (rev p) u)
							(w32ex-transport 'congr_w32_pop '(w32ex_popNone w32ex_emptyStack) zero n k)
							(w32ex-transport 'congr_w32_prior 'tail w h b (w32ex-refl 'w32ex_tail)
								`(mEqTrd (sylc ws_appEq ,u ,k) (La1i (ws_appEmptyR (! seq_emptySeq seq_univ)))) result)
							`(orld @ orrd ,(w32ex-ands '(opsSym (Lsyl congr_w32_loop (iand anr anlr)))
								`(mEqTrd ,q (opsSym ,(rev p))) `(mEqTrd ,n (opsSym ,q))))))))))

		# Rows 0..2 are the return stack, target body and caller suffix. Rows 3..7
		# check the loop body under the additional label; 8 joins body and suffix.
		(define indices (iota 0 1 9))
		(define (inner i) (and (>= i 3) (< i 8)))
		(define (ctx i) (if (inner i) ds bs))
		(define (ins i) (list-ref (list '() loop-target loop-tail '() (cdddr loop-cycle)
			(cddr loop-cycle) (cdr loop-cycle) loop-cycle loop-code) i))
		(define (depth i) (list-ref '(1 0 0 0 1 2 1 0 0) i))
		(define (stack d) (list-ref '(w32ex_emptyStack w32ex_i32Stack w32ex_twoStack) d))
		(define (out i) (stack (if (inner i) 0 1)))
		(define rows (map (lambda (i) (w32ex-pairs `(ws_seqSet ,(ctx i)) (vs (ins i))
			`(w32ex_stackSet ,(stack (depth i))) `(w32ex_stackSet ,(out i)))) indices))
		(define (rowAt i) (w32ex-vecAt rows i))
		(define table (w32ex-vecSeq rows))
		(def F local w32ex_loopRows () class
			(string-append
			#"(seq_cons (w32_jdg (bytes_one (bytes_one u20)) mz (bytes_one u20) (bytes_one u20)) "
			#"(seq_cons (w32_jdg (bytes_one (bytes_one u20)) w32ex_target mz (bytes_one u20)) "
			#"(seq_cons (w32_jdg (bytes_one (bytes_one u20)) w32ex_tail mz (bytes_one u20)) "
			#"(seq_cons (w32_jdg (seq_cons mz (bytes_one (bytes_one u20))) mz mz mz) "
			#"(seq_cons (w32_jdg (seq_cons mz (bytes_one (bytes_one u20))) (seq_cons (w32_brIf mz) mz) (bytes_one u20) mz) "
			#"(seq_cons (w32_jdg (seq_cons mz (bytes_one (bytes_one u20))) (seq_cons (w32_globalSet mz) (seq_cons (w32_brIf mz) mz)) w32ex_two mz) "
			#"(seq_cons (w32_jdg (seq_cons mz (bytes_one (bytes_one u20))) (seq_cons (w32_const u20 mz) (seq_cons (w32_globalSet mz) (seq_cons (w32_brIf mz) mz))) (bytes_one u20) mz) "
			#"(seq_cons (w32_jdg (seq_cons mz (bytes_one (bytes_one u20))) w32ex_cycle mz mz) "
			#"(seq_cons (w32_jdg (bytes_one (bytes_one u20)) w32ex_loopCode mz (bytes_one u20)) " #"mz)))))))))"))
		(define (prior i j) `(w32ex_priorI ,(w32ex-nat j) ,(w32ex-lt j i) ,(rowAt j)))
		(define (check i)
			(let* ((b `(w32ex_vecOf ,(ctx i))) (xs (ins i)) (c `(w32ex_vecOf ,(w32ex-vecSeq xs)))
					(a (stack (depth i))) (zout (out i)))
				(cond ((or (= i 0) (= i 3)) `(w32ex_endRow ,b ,a))
					((or (= i 2) (= i 8))
						(let ((code (w32ex-refl (if (= i 2) 'w32ex_tail 'w32ex_loopCode)))
								(suffix (if (= i 2) `(w32ex_transferRow ,(prior 2 0)) `(w32ex_loopRow ,(prior 8 7) ,(prior 8 2)))))
							`(!! w32ex_rowI h ,b ,c ,a ,zout @ orr @ ax_mp tru @ !! xPut h ,(car xs) @ iand
								,(w32ex-transport 'congr_w32_hasAt (w32ex-vecAt xs 0) code zero 'anr)
								,(w32ex-transport 'congr_w32_suffixOk suffix module zero result (w32ex-refl 'w32ex_loopRows)
									(w32ex-refl (fold (lambda (v x) `(ms ,v)) 'mz (iota 0 1 i))) (w32ex-refl outer) 'anr
									`(La1i (w32ex_dropCons ,(w32ex-vecSeq (cdr xs)))) zero result))))
					(else
						(let* ((pop (cond ((= i 4) `(w32ex_popAll (w32ex_vecOf (w32ex_oneSeq ,t)) w32ex_i32Stack))
								((= i 5) '(w32ex_popI w32ex_i32Stack w32ex_i32Stack (Teqcom w32ex_pushOne)))
								(else `(w32ex_popNone ,a))))
								(eff (list-ref '(#f (w32ex_constEffect w32ex_bitsOne) #f #f w32ex_brEffect w32ex_flagSet
									(w32ex_constEffect w32ex_bitsZero) w32ex_flagGet) i))
								(cat (cond ((= i 4) '(ws_appEmptyR (! seq_emptySeq seq_univ)))
									((= i 5) `(ws_appEmptyL (w32ex_oneSeq ,t))) ((= i 6) 'w32ex_pushOne)
									(else `(ws_appEmptyR (w32ex_oneSeq ,t)))))
								(pops (or (= i 4) (= i 5))))
							`(w32ex_effectRow ,b ,c ,a ,zout ,(car xs) ,(w32ex-vecAt xs 0) ,eff
								,(if pops w32ex-resultSet z) ,(if pops z w32ex-resultSet) ,(if (or (= i 5) (= i 6)) w32ex-resultSet z) ,pop
								(w32ex_next (w32ex_dropCons ,(w32ex-vecSeq (cdr xs))) ,cat ,(prior i (- i 1)))))))))
		(theorem F w32ex_loopChecks ((i j set)) #"bytes_at w32ex_loopRows i j -> w32_rowOk w32ex_loopModule mz (bytes_one u20) w32ex_loopRows i j"
			(w32ex-rows table (map rowAt indices) (map check indices)))
		(define (root i)
			`(w32ex_bodyI w32ex_i32Widths (w32ex_vecOf ,table) ,(w32ex-nat i) ,(rowAt i)
				(!! ax_gen i @ !! ax_gen j w32ex_loopChecks)))
		(theorem F pub w32ex_targetBody () #"w32_bodyOk w32ex_loopModule mz (bytes_one u20) mz w32ex_target" (root 1))
		(theorem F pub w32ex_loopBody () #"w32_bodyOk w32ex_loopModule mz (bytes_one u20) mz w32ex_loopCode" (root 8))))
