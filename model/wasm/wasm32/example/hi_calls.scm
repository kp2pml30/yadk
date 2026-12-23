(define-library (model wasm wasm32 example hi_calls)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model wasm wasm32 example edge) w32ex-step)
		(only (model wasm wasm32 example execute) w32ex-fetchWits w32ex-fetchEq)
		(only (model wasm wasm32 example hi_boot) hi-before hi-after hi-labels hi-return hi-store hi-saved)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (logic word lia) lia-nat)
		(only (model wasm wasm32 example small) w32ex-at w32ex-puts w32ex-ands w32ex-all w32ex-zero-set)
		(only (model wasm wasm32 example vec) w32ex-vecSeq)
		(only (model wasm wasm32 example body) w32ex-pairs w32ex-pairEq w32ex-nset w32ex-refl w32ex-transport)
		(only (model wasm wasm32 example program) w32ex-resultSet)
		(only (model wasm wasm32 example hi_program) hi-types hi-code hi-imports hi-name hi-writeName hi-exitName hi-io)
		(prefix (only (model wasm wasm32 example hi_boot) F) hi_boot:))
	(export F hi-status hi-out hi-end hi-args hi-id0 hi-id1 hi-exitCode)
	(begin
		(define F (unit "model/wasm/wasm32/example/hi_calls"))
		(import-unit F hi_boot:F)
		(define z w32ex-zero-set)
		(define one (w32ex-nset 1))
		(define zero (w32ex-refl 'mz))
		(def F hi_back ((K class)) class #"w32_toCaller K mz mz hi_labels w32_afterRequest")
		(def F hi_status () class #"bytes_one (w32_val u20 mz)")
		(def F hi_output () class
			#"w32_pending (w32_importId mz wp1_module wp1_write) wp1_ioSig hi_args mz (w32_store hi_before mz mz) (hi_back hi_exitCode)")
		(def F hi_terminate () class
			#"w32_pending (w32_importId u1 wp1_module wp1_exit) wp1_exitSig hi_status mz (w32_store hi_after mz mz) (hi_back mz)")
		(define t (w32ex-nset 32))
		(define val `(xSetP ,t ,z))
		(define hi-status `(xOneSet ,val))
		(define hi-args '(ws_seqSet hi_argsSeq))
		(define hi-id0 (w32ex-pairs z hi-name hi-writeName))
		(define hi-id1 (w32ex-pairs one hi-name hi-exitName))
		(define hi-exitCode `(ws_seqSet ,(w32ex-vecSeq (drop hi-code 5))))
		(define hi-out (w32ex-pairs one hi-id0 hi-io hi-args z (hi-store hi-before) (hi-saved hi-exitCode)))
		(define hi-end (w32ex-pairs one hi-id1 (cadr hi-types) hi-status z (hi-store hi-after) (hi-saved z)))
		(define module (w32ex-refl 'hi_module))
		(define u (w32ex-refl 'u1))
		(define F (congr-lemmas F '((w32_takeTyped 3 #t) (w32_callApply 10 #t))))
		(theorem F pub hi_statusTyped () #"w32_typed hi_status (bytes_one u20)"
			(let ((w '(Lsyl anr (Lsyl (bi1i bytes_oneAt) (Lsyl anr anlr))))
					(v '(Lsyl anr (Lsyl (bi1i bytes_oneAt) (Lsyl anl anlr)))))
				`(ax_mp tru @ !! xPut n ,one @ iand
					(iand (mpbird (Lsyl seq_lenCong anr) (La1i (w32ex_oneSeq ,val)))
						(mpbird (Lsyl seq_lenCong anr) (La1i (w32ex_oneSeq ,t))))
					,(w32ex-all '(i v w) `(exp @ !! xPut x ,z @ iand
						(iand (orld ,w) ,(w32ex-transport 'xBits 'w32ex_bitsZero w 'anr))
						(mEqTrd ,v (opsSym ,(w32ex-pairEq w 'anr))))))))
		(theorem F hi_takeStatus () #"w32_takeTyped hi_status (bytes_one u20) hi_status"
			(let* ((s `(w32ex_oneSeq ,val)) (sum `(Teqtr (Taddeq2 i32_len) (Tadd01 ,(lia-nat 1)))))
				`(iani (iani (iani (w32ex_vecOf ,s)
					(iani (iani pZeroNat (mpbir (bNatCong i32_len) ,(lia-nat 1)))
						(mpbir (noteqi (ax_mp (ordLtCongR ,sum) (ax_mp (word_ltCongL (ws_lenOf ,s)) bitr))) (ordIrrefl ,(lia-nat 1)))))
					(Teqcom (mEqTr (ws_revEq (mEqTr (hi_takeEq i32_len) (ws_takeAll ,s))) (w32ex_revOne ,val)))) hi_statusTyped)))
		(theorem F hi_dropStatus () #"seq_drop hi_status (w32_len (bytes_one u20)) = mz"
			`(mEqTr (hi_dropEq i32_len) (w32ex_dropOne ,val)))

		# Both signatures share the same entry pattern: consume every operand, save
		# just the code tail and empty frame, and enter the fresh pending state.
		(theorem F hi_importEntry ((I N P W A G R class) (i #"xSet I") (n #"xSet N") (p #"xSet P") (w #"xSet W")
				(fn #"w32_funcAt hi_module I (w32_import wp1_module N I) (w32_sig P W)") (typed #"w32_typed A P"))
			#"w32_enterFunc hi_module I A G R (w32_pending (w32_importId I wp1_module N) (w32_sig P W) A mz G R)"
			(let ((at (lambda (j) (w32ex-at 6 j))) (i (w32ex-refl 'I)))
				(with-dummies (l c)
					`(ax_mp tru ,(w32ex-puts `((f ,(w32ex-pairs z 'i hi-name 'n)) (p p) (w w) (j i))
						(w32ex-ands
							(w32ex-transport 'congr_w32_funcAt 'fn module i (w32ex-at 4 1) (w32ex-pairEq (w32ex-at 4 2) 'anlr))
							(w32ex-transport 'congr_w32_typed 'typed (w32ex-refl 'A) (w32ex-at 4 2))
							`(orrd @ !! xPut m ,hi-name @ !! xPut name n @ iand
								(mEqTrd ,(at 1) (opsSym ,(w32ex-pairEq zero (at 4) 'anlr 'anr)))
								(opsSym ,(w32ex-pairEq u (w32ex-pairEq i 'anlr 'anr) (w32ex-pairEq (at 2) (at 3))
									(w32ex-refl 'A) zero (w32ex-refl 'G) (w32ex-refl 'R))))))))))
		(theorem F hi_invokeImport ((I A G R T class) (s #"xSet T") (enter #"w32_enterFunc hi_module I A G R T"))
			#"w32_invoke hi_module I A G R u1 T"
			(with-dummies (i y)
				`(iani (orr mEqId) @ ax_mp tru @ !! xPut st s @ iand
					,(w32ex-transport 'congr_w32_enterFunc 'enter module (w32ex-refl 'I) (w32ex-refl 'A) (w32ex-refl 'G) (w32ex-refl 'R) 'anr)
					(orld (opsSym anr)))))
		(theorem F hi_apply ((I G K V F P W A T class) (f #"xSet F") (p #"xSet P") (w #"xSet W") (a #"xSet A")
				(fn #"w32_funcAt hi_module I F (w32_sig P W)") (take #"w32_takeTyped V P A") (drop #"seq_drop V (w32_len P) = mz")
				(inv #"w32_invoke hi_module I A G (hi_back K) u1 T"))
			#"w32_callApply hi_module I G K V mz hi_labels w32_afterRequest u1 T"
			(let ((i (w32ex-refl 'I)) (p (w32ex-at 4 2)) (v (w32ex-refl 'V)))
				(with-dummies (j) `(ax_mp tru ,(w32ex-puts '((f f) (p p) (w w) (a a))
					(w32ex-ands
						(w32ex-transport 'congr_w32_funcAt 'fn module i (w32ex-at 4 1) (w32ex-pairEq p 'anlr))
						(w32ex-transport 'congr_w32_takeTyped 'take v p 'anr)
						`(orld @ iand ,u ,(w32ex-transport 'congr_w32_invoke 'inv module i 'anr (w32ex-refl 'G)
							(w32ex-pairEq zero (w32ex-refl 'K)
								`(mEqTrd (Lsyl hi_dropEq (Lsyl ws_lenEq ,p)) (La1i drop))
								zero (w32ex-refl 'hi_labels) (w32ex-refl 'w32_afterRequest)) u (w32ex-refl 'T)))))))))
		(theorem F hi_direct ((I B K V T N class) (i #"xSet I") (b #"xSet B") (k #"seq_of K N seq_univ") (v #"xSet V")
				(ap #"w32_callApply hi_module I (w32_store B mz mz) K V mz hi_labels w32_afterRequest u1 T"))
			#"w32_step hi_module wp1_host (hi_run B (seq_cons (w32_call I) K) V) mz T"
			(let* ((ins (w32ex-pairs (w32ex-nset 4) z 'i)) (at (lambda (j) (w32ex-at 9 j)))
					(ws (w32ex-fetchWits ins (hi-store 'b) '(ws_seqSet k) 'v z hi-labels hi-return)))
				(with-dummies (j x zz)
					(w32ex-step 5 `(xPairNe ,z)
						`(ax_mp tru ,(w32ex-puts (append ws `((h ,one)))
							`(iand ,(w32ex-fetchEq 8 '(hi_run B (seq_cons (w32_call I) K) V) ins 'k)
								(orld @ !! xPut idx i @ iand
									(iand (orld (iand (mEqTrd ,(at 1) (opsSym ,(w32ex-pairEq (w32ex-refl 'u4) zero 'anr))) anlr)) ,zero)
									,(w32ex-transport 'congr_w32_callApply 'ap module 'anr (at 2) (at 3) (at 4) (at 5) (at 6) (at 7) 'anlr (w32ex-refl 'T))))))))))
		(theorem F pub hi_send () #"w32_step hi_module wp1_host (hi_run hi_before hi_calls hi_stack) mz hi_output"
			`(hi_direct ,z ,hi-before ,(w32ex-vecSeq (drop hi-code 5)) (ws_seqSet hi_stackSeq)
				(hi_apply ,(car hi-imports) (ws_seqSet hi_paramSeq) ,w32ex-resultSet ,hi-args hi_fd hi_takeTyped hi_dropStack
					(hi_invokeImport ,hi-out (hi_importEntry ,z ,hi-writeName (ws_seqSet hi_paramSeq) ,w32ex-resultSet hi_fd hi_typedArgs)))))
		(theorem F pub hi_stop () #"w32_step hi_module wp1_host (hi_run hi_after hi_exitCode hi_status) mz hi_terminate"
			`(hi_direct ,one ,hi-after (! seq_emptySeq seq_univ) ,hi-status
				(hi_apply ,(cadr hi-imports) ,w32ex-resultSet ,z ,hi-status hi_exit hi_takeStatus hi_dropStatus
					(hi_invokeImport ,hi-end (hi_importEntry ,one ,hi-exitName ,w32ex-resultSet ,z hi_exit hi_statusTyped)))))))
