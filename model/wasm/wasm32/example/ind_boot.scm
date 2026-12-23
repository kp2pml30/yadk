(define-library (model wasm wasm32 example ind_boot)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (logic word lia) lia-nat lia-add)
		(only (model wasm wasm32 example small) w32ex-at w32ex-puts w32ex-ands w32ex-zero-set)
		(only (model wasm wasm32 example body) w32ex-pairs w32ex-pairEq w32ex-nset w32ex-refl w32ex-transport w32ex-equal)
		(only (model wasm wasm32 example edge) w32ex-querySet w32ex-step)
		(only (model wasm wasm32 example program) w32ex-programEq)
		(only (model wasm wasm32 example ind_program) ind-fields ind-box ind-table ind-segment ind-elems)
		(prefix (only (model wasm wasm32 example ind_program) F) program:))
	(export F ind-blank)
	(begin
		(define F (unit "model/wasm/wasm32/example/ind_boot"))
		(import-unit F program:F)
		(define z w32ex-zero-set)
		(define one (w32ex-nset 1))
		(define zero (w32ex-refl 'mz))
		(define module (w32ex-refl 'w32ex_indModule))
		(define two (w32ex-refl 'u2))
		(define payload `(w32ex_oneSeq ,ind-box))
		(theorem F w32ex_indNull () #"seq_of (seq_rep mz u1) u1 seq_univ"
			`(ax_mp ,z @ !! opsUse x Lid
				(mpbid (Lsyl seq_ofCong (Lsyl w32ex_repX anr)) (La1i (seq_repSeq ,(lia-nat 1) seq_univAt)))))
		(define null-set '(ws_seqSet w32ex_indNull))
		(define ind-blank (w32ex-pairs z null-set z))
		(theorem F pub w32ex_indAlloc () #"w32_allocStore w32ex_indModule w32ex_indBlank"
			(with-dummies (l h)
				`(ax_mp tru ,(w32ex-puts (append ind-fields `((b ,z) (r ,null-set)))
					(w32ex-ands (w32ex-programEq 11) `(opsSym ,(w32ex-pairEq 'anlr 'anr (w32ex-at 11 5)))
						`(orld (iand ,(w32ex-at 11 4) anlr))
						`(orrd @ !! xPut n ,one @ iand
							(iand (mEqTrd ,(w32ex-at 12 3) (opsSym ,(w32ex-pairEq zero 'anr)))
								,(w32ex-transport 'xBits 'w32ex_bitsOne (w32ex-refl 'u20) 'anr))
							(mEqTrd anlr (opsSym (Lsyl w32ex_repEq anr)))))))))
		(theorem F w32ex_indWrite () #"seq_write (seq_rep mz u1) mz w32ex_indTable u1 = w32ex_indTable"
			(let ((apply-write (lambda (rule) `(,rule w32ex_indNull ,payload pZeroNat pZeroNat
					(Teqtr (Taddeq1 ,(lia-add 0 1)) ,(lia-add 1 0))))))
				`(mEqTr (Teqcom (ws_takeAll ,(apply-write 'seq_writeSeq))) ,(apply-write 'seq_writeSlice))))
		(theorem F w32ex_indWriteEq ((A P N class))
			#"A = mz /\ (P = w32ex_indTable /\ N = u1) -> seq_write (seq_rep mz u1) A P N = seq_write (seq_rep mz u1) mz w32ex_indTable u1"
			(proof (by congr)))
		(theorem F pub w32ex_indSegment () #"w32_initSegment (seq_rep mz u1) (w32_segment mz w32ex_indTable) seq_univ mz w32ex_indTable"
			(let ((a (w32ex-at 3 1)) (p 'anlr) (n 'anr))
				`(ax_mp tru ,(w32ex-puts `((a ,z) (p ,ind-table) (n ,one))
					(w32ex-ands `(opsSym ,(w32ex-pairEq a p))
						(w32ex-transport 'xBits 'w32ex_bitsZero (w32ex-refl 'u20) a)
						`(mpbird (Lsyl seq_lenCong anr) (mpbird (Lsyl seq_ofCong anlr) (La1i ,payload)))
						'(La1i (mpbir (seq_lenCong (ws_lenOf w32ex_indNull)) w32ex_indNull))
						`(orld @ iand (iand
							(mpbird (noteqd (bitrd (La1i (word_ltCongL (ws_lenOf w32ex_indNull)))
								(Lsyl ordLtCongR (mEqTrd (Lsyl Taddeq1 ,a) (mEqTrd (Lsyl Taddeq2 anr) (La1i (Tadd01 ,(lia-nat 1))))))))
								(La1i (ordIrrefl ,(lia-nat 1))))
							,zero) (opsSym (mEqTrd ,(w32ex-equal 'w32ex_indWriteEq a p n) (La1i w32ex_indWrite)))))))))
		(theorem F w32ex_indSegmentEq ((T I C class))
			#"T = seq_rep mz u1 /\ (I = w32_segment mz w32ex_indTable /\ C = w32ex_indTable) -> (w32_initSegment T I seq_univ mz C <-> w32_initSegment (seq_rep mz u1) (w32_segment mz w32ex_indTable) seq_univ mz w32ex_indTable)"
			(proof (by congr)))
		(theorem F w32ex_indElemStep ()
			#"w32_bootElemStep w32ex_indModule w32ex_query w32ex_indBlank w32ex_indElems mz mz (w32ex_elements w32ex_indStore mz)"
			(let ((at (lambda (i) (w32ex-at 6 i))))
				`(orr @ ax_mp tru ,(w32ex-puts `((b ,z) (t ,null-set) (v ,z) (i ,ind-segment) (n ,one) (c ,ind-table))
					(w32ex-ands
						`(opsSym ,(w32ex-pairEq (at 1) (at 2) (at 3)))
						(w32ex-transport 'congr_w32_tableSize 'w32ex_indSize module (at 5))
						(w32ex-transport 'congr_w32_hasAt `(w32ex_atZero ,ind-segment) (w32ex-refl 'w32ex_indElems) zero (at 4))
						(w32ex-transport 'w32ex_indSegmentEq 'w32ex_indSegment (at 2) (at 4) 'anr)
						`(orld @ iand ,zero (opsSym ,(w32ex-pairEq two (w32ex-refl 'w32ex_query) zero
							(w32ex-pairEq (at 1) 'anr (at 3)) `(La1i (w32ex_dropOne ,ind-segment)) zero))))))))
		(theorem F w32ex_indElemStepEq ((Q G L D class))
			#"Q = w32ex_query /\ (G = w32ex_indBlank /\ (L = w32ex_indElems /\ D = mz)) -> (w32_bootElemStep w32ex_indModule Q G L D mz (w32ex_elements w32ex_indStore mz) <-> w32_bootElemStep w32ex_indModule w32ex_query w32ex_indBlank w32ex_indElems mz mz (w32ex_elements w32ex_indStore mz))"
			(proof (by congr)))
		(theorem F pub w32ex_indInstall ()
			#"w32_step w32ex_indModule mz (w32ex_elements w32ex_indBlank w32ex_indElems) mz (w32ex_elements w32ex_indStore mz)"
			(let ((q (w32ex-at 4 1)) (g (w32ex-at 4 2)))
				(with-dummies (y f t m v x a)
					(w32ex-step 8 `(xPairNe ,(w32ex-nset 2))
						`(ax_mp tru @ !! xPut q ,w32ex-querySet @ !! xPut gs ,ind-blank @ orld @ orrd
							@ !! xPut l ,ind-elems @ !! xPut d ,z @ iand
							(opsSym ,(w32ex-pairEq two q zero g 'anlr 'anr))
							,(w32ex-transport 'w32ex_indElemStepEq 'w32ex_indElemStep q g 'anlr 'anr))))))))
