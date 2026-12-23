(define-library (model wasm wasm32 example loop_control)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (model wasm wasm32 example small) w32ex-at w32ex-puts w32ex-ands w32ex-zero-set)
		(only (model wasm wasm32 example vec) w32ex-vecSeq)
		(only (model wasm wasm32 example body) w32ex-pairs w32ex-pairEq w32ex-nset w32ex-refl w32ex-transport w32ex-equal)
		(only (model wasm wasm32 example program) w32ex-resultSet)
		(only (model wasm wasm32 example edge) w32ex-labelsSet w32ex-step)
		(only (model wasm wasm32 example loop_cert) loop-code loop-cycle loop-tail)
		(only (model wasm wasm32 example loop_admit) loop-store)
		(prefix (only (model wasm wasm32 example loop_admit) F) admit:))
	(export F loop-labels loop-return loop-inside)
	(begin
		(define F (unit "model/wasm/wasm32/example/loop_control"))
		(import-unit F admit:F)
		(def F w32ex_loopLabels () class #"seq_cons (w32_label (w32_sig mz mz) (w32_some w32ex_cycle) w32ex_tail mz) w32ex_labels")
		(def F w32ex_inside ((X C V class)) class #"w32_run (w32ex_flagStore X) C V mz w32ex_loopLabels w32_afterRequest")
		(def F w32ex_test ((X class)) class #"w32ex_inside mz (seq_cons (w32_brIf mz) mz) (seq_cons (w32_val u20 X) mz)")
		(define F (congr-lemmas F '((w32_takeTyped 3 #t) (w32_enter 10 #t) (w32_leave 6 #t) (w32_branch 7 #t) (w32_i32At 3 #t))))
		(define z w32ex-zero-set)
		(define one (w32ex-nset 1))
		(define t (w32ex-nset 32))
		(define zero (w32ex-refl 'mz))
		(define es '(! seq_emptySeq seq_univ))
		(define (vs xs) `(ws_seqSet ,(w32ex-vecSeq xs)))
		(define body (vs loop-cycle))
		(define tail (vs loop-tail))
		(define sig (w32ex-pairs z z))
		(define some (w32ex-pairs z body))
		(define label (w32ex-pairs z sig some tail z))
		(define outer `(w32ex_oneSeq (xSetP ,one ,w32ex-resultSet)))
		(define labels `(w32ex_consSeq ,label ,outer))
		(define loop-labels `(ws_seqSet ,labels))
		(define loop-return (w32ex-pairs (w32ex-nset 2) z))
		(define (loop-inside x c v) (w32ex-pairs z (loop-store x) c v z loop-labels loop-return))
		(define eqSig (w32ex-refl '(w32_sig mz mz)))
		(define eqLabels (w32ex-refl 'w32ex_loopLabels))
		(define eqStore (w32ex-refl '(w32ex_flagStore mz)))
		(define eqRet (w32ex-refl 'w32_afterRequest))
		(define eqCycle (w32ex-refl 'w32ex_cycle))
		(define eqTail (w32ex-refl 'w32ex_tail))
		(define (run . es) `(opsSym ,(apply w32ex-equal (cons 'congr_w32_run es))))
		(define (rev a) `(mEqTrd (Lsyl ws_revEq ,a) (La1i w32ex_revNil)))
		(define (drop v d fact) `(mEqTrd ,(w32ex-equal 'congr_seq_drop v d) (La1i ,fact)))
		(define (frame x v b) `((g ,(loop-store x)) (v ,v) (l ,z) (b ,b) (r ,loop-return)))
		(define (fetch ws state xs proof)
			(let ((ins (car xs)) (k (w32ex-vecSeq (cdr xs))))
				(w32ex-step 4 `(xPairNe ,z)
					`(ax_mp tru ,(w32ex-puts ws `(orrd @ !! xPut i ,ins @ !! xPut k (ws_seqSet ,k) @ iand
						,(apply w32ex-transport (append (list 'congr_w32_fetch `(w32ex_fetch ,ins ,k) (w32ex-refl state))
							(map (lambda (i) (w32ex-at 7 i)) '(6 1 7 2 3 4 5))))
						(orrd (iand ,zero ,proof))))))))
		(theorem F w32ex_enterCycle () #"w32_enter (w32_sig mz mz) (w32_some w32ex_cycle) w32ex_cycle w32ex_tail mz (w32ex_flagStore u1) mz w32ex_labels w32_afterRequest (w32ex_inside u1 w32ex_cycle mz)"
			(let* ((p (w32ex-at 3 1)) (len `(mEqTrd (Lsyl ws_lenEq ,p) (La1i ws_lenEmpty)))
					(saved (drop zero len `(w32ex_dropZero ,es)))
					(lab (w32ex-pairEq zero eqSig (w32ex-refl '(w32_some w32ex_cycle)) eqTail saved)))
				`(ax_mp tru @ !! xPut p ,z @ !! xPut r ,z @ !! xPut a ,z
					,(w32ex-ands `(opsSym ,(w32ex-pairEq p 'anlr))
						(w32ex-transport 'congr_w32_takeTyped 'w32ex_takeNil zero p 'anr)
						(run (w32ex-refl '(w32ex_flagStore u1)) eqCycle (rev 'anr) zero
							(w32ex-equal 'congr_seq_cons lab (w32ex-refl 'w32ex_labels)) eqRet)))))
		(theorem F pub w32ex_loopEnter () #"w32_step w32ex_loopModule mz (w32ex_run (w32ex_flagStore u1) w32ex_loopCode mz) mz (w32ex_inside u1 w32ex_cycle mz)"
			(let ((at (lambda (i) (w32ex-at 9 i))))
				(with-dummies (d x j)
					(fetch (frame one z w32ex-labelsSet) '(w32ex_run (w32ex_flagStore u1) w32ex_loopCode mz) loop-code
						`(orld @ orrd @ !! xPut y ,sig @ !! xPut c ,body @ orld @ orrd @ iand
							(mEqTrd ,(at 6) (opsSym (Lsyl congr_w32_loop (iand anlr anr))))
							,(w32ex-transport 'congr_w32_enter 'w32ex_enterCycle 'anlr (w32ex-pairEq zero 'anr) 'anr
								(at 7) (at 2) (at 1) (at 3) (at 4) (at 5) (w32ex-refl '(w32ex_inside u1 w32ex_cycle mz))))))))
		(define saved `((p ,z) (r ,z) (q ,some) (k ,tail) (w ,z)))
		(define (top n)
			(w32ex-transport 'congr_w32_hasAt `(w32ex_consHead ,label ,outer) eqLabels zero
				(w32ex-pairEq zero (w32ex-pairEq (w32ex-at n 1) (w32ex-at n 2)) (w32ex-at n 3) (w32ex-at n 4) (w32ex-at n 5))))
		(theorem F w32ex_restart () #"w32_branch mz (w32ex_flagStore mz) mz mz w32ex_loopLabels w32_afterRequest (w32ex_inside mz w32ex_cycle mz)"
			`(iani pZeroNat @ orl @ ax_mp tru ,(w32ex-puts (append saved `((a ,z)))
				`(iand ,(top 6) @ orrd @ !! xPut c ,body
					,(w32ex-ands `(mEqTrd ,(w32ex-at 7 3) (opsSym (sylc xPairEq ,zero anr)))
						(w32ex-transport 'congr_w32_takeTyped 'w32ex_takeNil zero (w32ex-at 7 1) 'anlr)
						(run eqStore 'anr (rev 'anlr) zero `(La1i (w32ex_dropZero ,labels)) eqRet))))))
		(theorem F w32ex_oldFlag ((X class) (b #"yb_bits u20 X")) #"w32_i32At (seq_cons (w32_val u20 X) mz) mz X"
			`(iani (w32ex_consHead (xSetP ,t (xSetN (ax_mp b (Lsyl anl anr)))) ,es) b))
		(define (test taken)
			(let* ((x (if taken one z)) (at (lambda (i) (w32ex-at 9 i)))
					(v (vs (list (w32ex-pairs t x)))) (bits (if taken 'w32ex_bitsOne 'w32ex_bitsZero))
					(rest (drop (at 2) (w32ex-refl 'u1) `(w32ex_dropCons ,es))))
				(fetch (frame z v loop-labels) (if taken '(w32ex_test u1) '(w32ex_test mz)) (cdddr loop-cycle)
					`(orrd @ !! xPut d ,z @ orrd @ !! xPut x ,x @ iand
						,(w32ex-transport 'congr_w32_i32At `(w32ex_oldFlag ,bits) (at 2) zero 'anr)
						(orld @ iand (mEqTrd ,(at 6) (opsSym ,(w32ex-pairEq (w32ex-refl 'u2) (w32ex-refl '(Tb0 (ms u2))) 'anlr)))
							,(if taken
								`(orrd @ iand (mtd (La1i w32ex_nonzero) (bi1d (Lsyl Teqeq1 anr)))
									,(w32ex-transport 'congr_w32_branch 'w32ex_restart 'anlr (at 1) rest (at 3) (at 4) (at 5)
										(w32ex-refl '(w32ex_inside mz w32ex_cycle mz))))
								`(orld (iand anr ,(run (at 1) (at 7) rest (at 3) (at 4) (at 5))))))))))
		(theorem F w32ex_nonzero () #"~ u1 = mz"
			'(mt (opsSym Lid) (xLtNe pZeroNat (mpbir (ordLtCongR Tb10) (ordLtSuccSelf pZeroNat)))))
		(theorem F pub w32ex_backedge () #"w32_step w32ex_loopModule mz (w32ex_test u1) mz (w32ex_inside mz w32ex_cycle mz)"
			(with-dummies (y c j) (test #t)))
		(theorem F pub w32ex_fallThrough () #"w32_step w32ex_loopModule mz (w32ex_test mz) mz (w32ex_inside mz mz mz)"
			(with-dummies (y c j) (test #f)))
		(theorem F w32ex_leaveCycle () #"w32_leave (w32ex_flagStore mz) mz mz w32ex_loopLabels w32_afterRequest (w32ex_run (w32ex_flagStore mz) w32ex_tail mz)"
			(let ((r (w32ex-at 5 2)))
				`(ax_mp tru ,(w32ex-puts saved
					(w32ex-ands (top 5)
						`(mpbird (Lsyl seq_lenCong (mEqTrd (Lsyl ws_lenEq ,r) (La1i ws_lenEmpty))) (La1i ,es))
						(w32ex-transport 'congr_w32_typed 'w32ex_emptyTyped '(La1i w32ex_revNil) r)
						(run eqStore 'anlr `(mEqTrd (sylc ws_appEq ,zero anr) (La1i (ws_appEmptyR ,es))) zero
							`(La1i (w32ex_dropCons ,outer)) eqRet))))))
		(theorem F pub w32ex_loopLeave () #"w32_step w32ex_loopModule mz (w32ex_inside mz mz mz) mz (w32ex_run (w32ex_flagStore mz) w32ex_tail mz)"
			(let ((at (lambda (i) (w32ex-at 5 i))))
				(with-dummies (i k y c d x j)
					(w32ex-step 4 `(xPairNe ,z) `(ax_mp tru ,(w32ex-puts (frame z z loop-labels)
						`(orld ,(w32ex-ands (run (at 1) zero (at 2) (at 3) (at 4) (at 5)) zero
							(w32ex-transport 'congr_w32_leave 'w32ex_leaveCycle (at 1) (at 2) (at 3) (at 4) (at 5)
								(w32ex-refl '(w32ex_run (w32ex_flagStore mz) w32ex_tail mz)))))))))))))
